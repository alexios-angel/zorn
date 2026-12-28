//! Getting rid of variables that others can stand in for.
//!
//! All clauses with a variable can be replaced by what each pair of them says without it
//! (Eén and Biere, "Effective Preprocessing in SAT through Variable and Clause
//! Elimination", SAT 2005). That is done when it doesn't take more clauses: allowing a few
//! more, as others do, made sums much harder. The old clauses are kept aside. They give the
//! variable its value in a model, and they come back before the formula or the question
//! changes.

use std::mem;

use crate::clause::{ClauseRef, Watch};
use crate::lit::{Lit, Var};
use crate::solver::Solver;

/// A variable stays if one of its literals is in more clauses than this.
const MAX_OCCURRENCES: usize = 100;
/// A variable stays if a longer clause than this would replace it.
const MAX_LENGTH: usize = 100;
/// The least work, in ticks, that one round of elimination may do.
const MIN_EFFORT: u64 = 2_000_000;

/// What is known about variables that the search does without.
#[derive(Clone, Default)]
pub(crate) struct Eliminated {
    is_eliminated: Vec<bool>,
    vars: Vec<Var>,
    clauses: Vec<Removed>,
    /// For each eliminated variable its value in the model: 1, -1, or 0 for none.
    model: Vec<i8>,
}

/// A clause that went together with the variable of `pivot`, one of its literals.
#[derive(Clone)]
struct Removed {
    pivot: Lit,
    id: u32,
    lits: Box<[Lit]>,
}

impl Eliminated {
    pub(crate) fn add_variable(&mut self) {
        self.is_eliminated.push(false);
        self.model.push(0);
    }

    /// Whether the search does without any variable.
    pub(crate) fn is_used(&self) -> bool {
        !self.vars.is_empty()
    }

    pub(crate) fn contains(&self, var: Var) -> bool {
        self.is_eliminated[var.index()]
    }

    pub(crate) fn value(&self, lit: Lit) -> i8 {
        let value = self.model[lit.var().index()];
        if lit.is_positive() { value } else { -value }
    }

    pub(crate) fn bytes(&self) -> usize {
        let lits: usize = self.clauses.iter().map(|clause| clause.lits.len()).sum();
        self.clauses.capacity() * size_of::<Removed>() + lits * size_of::<Lit>()
    }
}

/// The state of one round.
struct Round {
    /// Which literals are in the clause that is being compared with others.
    marked: Vec<bool>,
    /// Clauses that may make others shorter or unnecessary.
    new_clauses: Vec<ClauseRef>,
    /// Variables with clauses that changed since they were last tried.
    touched: Vec<bool>,
    /// The number of ticks to stop at.
    limit: u64,
}

impl Round {
    fn mark(&mut self, lits: &[Lit], on: bool) {
        lits.iter().for_each(|lit| self.marked[lit.index()] = on);
    }

    fn touch(&mut self, lits: &[Lit]) {
        lits.iter().for_each(|lit| self.touched[lit.var().index()] = true);
    }
}

/// What a clause says about another one.
enum Comparison {
    Nothing,
    /// The other one isn't needed.
    Subsumes,
    /// The other one doesn't need this literal.
    Strengthens(Lit),
}

impl Solver {
    /// Forget the search, and let the formula be what the caller gave.
    pub(crate) fn start_over(&mut self) {
        self.is_paused = false;
        self.backtrack(0);
        for Removed { id, lits, .. } in mem::take(&mut self.eliminated.clauses) {
            self.enter(&lits, id);
        }
        for var in mem::take(&mut self.eliminated.vars) {
            self.eliminated.is_eliminated[var.index()] = false;
            self.eliminated.model[var.index()] = 0;
            self.queue.unassigned(var);
            self.heap.insert(var);
        }
    }

    /// Give the eliminated variables values that fit the model. The last ones come first,
    /// because the clauses of the others may name them.
    pub(crate) fn extend_model(&mut self) {
        for &var in &self.eliminated.vars {
            debug_assert_eq!(self.raw_value(var.positive()), 0, "a clause still has {var:?}");
            self.eliminated.model[var.index()] = self.phases.saved[var.index()];
        }
        for index in (0..self.eliminated.clauses.len()).rev() {
            let Removed { pivot, ref lits, .. } = self.eliminated.clauses[index];
            if lits.iter().all(|&lit| self.value(lit) == Some(false)) {
                self.eliminated.model[pivot.var().index()] =
                    if pivot.is_positive() { 1 } else { -1 };
            }
        }
    }

    /// Eliminate variables, and drop clauses and literals that others make unnecessary.
    pub(crate) fn eliminate(&mut self) {
        self.backtrack(0);
        self.collect_garbage();
        let before = self.eliminated.vars.len();
        let effort = (self.schedule.ticks.iter().sum::<u64>() / 10).max(MIN_EFFORT);
        let mut round = Round {
            marked: vec![false; self.values.len()],
            new_clauses: self.list_occurrences(),
            touched: vec![true; self.num_vars()],
            limit: self.ticks + effort,
        };
        let mut is_done = false;
        while !is_done && !self.is_over(&round) {
            self.subsume(&mut round);
            is_done = !self.eliminate_touched(&mut round);
        }
        self.statistics.eliminated += (self.eliminated.vars.len() - before) as u64;
        self.drop_clauses_of_eliminated();
        // Propagation hasn't seen the new units. It finds them through the watches, so the
        // clauses can keep them for now.
        self.refs.retain(|&clause| !self.clauses.is_garbage(clause));
        self.clauses.compact(&mut self.refs);
        self.rebuild_watches();
        self.schedule.eliminated(self.statistics.conflicts);
    }

    fn is_over(&self, round: &Round) -> bool {
        self.contradictory || self.ticks > round.limit
    }

    /// Use the watch lists to find the clauses of each literal. Returns all of them.
    /// Learned clauses aren't among them, as the formula means the same without them.
    fn list_occurrences(&mut self) -> Vec<ClauseRef> {
        self.watches.iter_mut().for_each(Vec::clear);
        let is_given = |clause: &ClauseRef| !self.clauses.is_learned(*clause);
        let clauses: Vec<ClauseRef> = self.refs.iter().copied().filter(is_given).collect();
        clauses.iter().for_each(|&clause| self.list(clause));
        clauses
    }

    fn list(&mut self, clause: ClauseRef) {
        for &lit in self.clauses.lits(clause) {
            self.watches[lit.index()].push(Watch::new(lit, clause, false));
        }
    }

    fn occurrences(&self, lit: Lit) -> Vec<ClauseRef> {
        let clauses = self.watches[lit.index()].iter().map(|watch| watch.clause());
        clauses.filter(|&clause| !self.clauses.is_garbage(clause)).collect()
    }

    fn drop_clauses_of_eliminated(&mut self) {
        for &clause in &self.refs {
            let is_gone = |lit: &Lit| self.eliminated.contains(lit.var());
            if !self.clauses.is_garbage(clause) && self.clauses.lits(clause).iter().any(is_gone) {
                self.clauses.mark_garbage(clause);
            }
        }
    }

    /// Compare the new clauses with all others.
    fn subsume(&mut self, round: &mut Round) {
        // Short clauses do the most, and the list is used from its end.
        let mut clauses = mem::take(&mut round.new_clauses);
        clauses.sort_by_key(|&clause| std::cmp::Reverse(self.clauses.len(clause)));
        while let Some(clause) = clauses.pop() {
            if self.is_over(round) {
                return;
            }
            if !self.clauses.is_garbage(clause) {
                self.subsume_with(round, clause);
            }
            clauses.append(&mut round.new_clauses);
        }
    }

    fn subsume_with(&mut self, round: &mut Round, clause: ClauseRef) {
        let lits = self.clauses.lits(clause).to_vec();
        let count = |lit: Lit| self.watches[lit.index()].len();
        let both = |lit: Lit| count(lit) + count(!lit);
        let rarest =
            lits.iter().copied().min_by_key(|&lit| both(lit)).expect("a clause has literals");
        if both(rarest) > 10 * MAX_OCCURRENCES {
            return;
        }
        round.mark(&lits, true);
        let others = [self.occurrences(rarest), self.occurrences(!rarest)].concat();
        for other in others {
            if other == clause || self.contradictory {
                continue;
            }
            match self.compare(round, lits.len(), other) {
                Comparison::Nothing => {}
                Comparison::Subsumes => {
                    round.touch(self.clauses.lits(other));
                    self.clauses.mark_garbage(other);
                }
                Comparison::Strengthens(lit) => self.strengthen(round, clause, other, lit),
            }
        }
        round.mark(&lits, false);
    }

    /// Compare the marked clause, which has `length` literals, with another one.
    fn compare(&mut self, round: &Round, length: usize, other: ClauseRef) -> Comparison {
        self.ticks += 1;
        if self.clauses.len(other) < length {
            return Comparison::Nothing;
        }
        let is_marked = |lit: Lit| round.marked[lit.index()];
        let lits = self.clauses.lits(other);
        let same = lits.iter().filter(|&&lit| is_marked(lit)).count();
        let mut flipped = lits.iter().copied().filter(|&lit| is_marked(!lit));
        match (flipped.next(), flipped.next()) {
            (None, _) if same == length => Comparison::Subsumes,
            (Some(lit), None) if same + 1 == length => Comparison::Strengthens(lit),
            _ => Comparison::Nothing,
        }
    }

    /// Drop a literal of `other`, because `clause` says that the rest is enough.
    fn strengthen(&mut self, round: &mut Round, clause: ClauseRef, other: ClauseRef, lit: Lit) {
        let lits = self.clauses.lits(other);
        round.touch(lits);
        let rest: Vec<Lit> = lits.iter().copied().filter(|&kept| kept != lit).collect();
        let hints = [self.clauses.id(clause), self.clauses.id(other)];
        if let [unit] = rest[..] {
            let id = self.derive(&rest, &hints);
            self.clauses.mark_garbage(other);
            self.fix(unit, id);
        } else {
            self.replace_lits(other, &rest, &hints);
            self.watches[lit.index()].retain(|watch| watch.clause() != other);
            round.new_clauses.push(other);
        }
    }

    /// The clause `id` says that this literal is always true.
    fn fix(&mut self, unit: Lit, id: u32) {
        match self.raw_value(unit) {
            0 => _ = self.install(&[unit], false, 0, id),
            1 => {}
            _ => {
                let id = self.derive(&[], &[self.unit_ids[unit.var().index()], id]);
                self.install(&[], false, 0, id);
            }
        }
    }

    /// Try the variables whose clauses changed, those with few clauses first. Returns
    /// whether that changed anything.
    fn eliminate_touched(&mut self, round: &mut Round) -> bool {
        let count = |var: Var| {
            self.watches[var.positive().index()].len() + self.watches[var.negative().index()].len()
        };
        let touched = mem::replace(&mut round.touched, vec![false; self.num_vars()]);
        let vars = (0..touched.len()).filter(|&index| touched[index]).map(Var::new);
        let mut vars: Vec<Var> = vars.filter(|&var| self.may_go(var)).collect();
        vars.sort_by_key(|&var| count(var));
        let before = self.eliminated.vars.len();
        for var in vars {
            if self.is_over(round) {
                break;
            }
            self.try_to_eliminate(round, var);
        }
        self.eliminated.vars.len() > before
    }

    /// The theory and the question only know the variables that they were given.
    fn may_go(&self, var: Var) -> bool {
        self.relevant[var.index()]
            && !self.observed[var.index()]
            && !self.eliminated.contains(var)
            && self.raw_value(var.positive()) == 0
            && !self.assumptions.iter().any(|lit| lit.var() == var)
    }

    fn try_to_eliminate(&mut self, round: &mut Round, var: Var) {
        if self.raw_value(var.positive()) != 0 {
            return;
        }
        let sides = [self.occurrences(var.positive()), self.occurrences(var.negative())];
        if sides.iter().any(|side| side.len() > MAX_OCCURRENCES) {
            return;
        }
        // Variables that the question doesn't depend on only get the values that follow
        // from others, so this one has to stay if it is among those others.
        let is_relevant = |lit: &Lit| self.relevant[lit.var().index()];
        if !sides.iter().flatten().all(|&clause| self.clauses.lits(clause).iter().all(is_relevant))
        {
            return;
        }
        let Some(pairs) = self.useful_pairs(round, var, &sides) else { return };
        for (first, second) in pairs {
            self.add_resolvent(round, var, first, second);
        }
        for (clauses, pivot) in sides.into_iter().zip([var.positive(), var.negative()]) {
            clauses.into_iter().for_each(|clause| self.set_aside(round, pivot, clause));
        }
        self.eliminated.is_eliminated[var.index()] = true;
        self.eliminated.vars.push(var);
    }

    fn set_aside(&mut self, round: &mut Round, pivot: Lit, clause: ClauseRef) {
        let lits = self.clauses.lits(clause);
        round.touch(lits);
        let removed = Removed { pivot, id: self.clauses.id(clause), lits: lits.into() };
        self.eliminated.clauses.push(removed);
        self.clauses.mark_garbage(clause);
    }

    /// The pairs of clauses that say something without the variable. There is no answer if
    /// they are more than the clauses with it, or if one says it in too many words.
    fn useful_pairs(
        &mut self,
        round: &mut Round,
        var: Var,
        [positive, negative]: &[Vec<ClauseRef>; 2],
    ) -> Option<Vec<(ClauseRef, ClauseRef)>> {
        let mut pairs = Vec::new();
        for &first in positive {
            let lits = self.clauses.lits(first).to_vec();
            self.ticks += negative.len() as u64;
            round.mark(&lits, true);
            let with_first = |&second: &ClauseRef| {
                let more = self.length_without(round, var, second)?;
                Some(((first, second), lits.len() - 1 + more))
            };
            let found: Vec<_> = negative.iter().filter_map(with_first).collect();
            round.mark(&lits, false);
            pairs.extend(found.iter().map(|&(pair, _)| pair));
            let is_long = found.iter().any(|&(_, length)| length > MAX_LENGTH);
            if is_long || pairs.len() > positive.len() + negative.len() {
                return None;
            }
        }
        Some(pairs)
    }

    /// How many literals a clause adds to the marked one, if both are used without `var`.
    /// There is no answer if the result is always true.
    fn length_without(&self, round: &Round, var: Var, clause: ClauseRef) -> Option<usize> {
        let mut others = self.clauses.lits(clause).iter().filter(|lit| lit.var() != var);
        let is_marked = |lit: Lit| round.marked[lit.index()];
        others.try_fold(0, |count, &lit| {
            (!is_marked(!lit)).then(|| count + usize::from(!is_marked(lit)))
        })
    }

    /// Add what two clauses say together without the variable that they disagree on.
    fn add_resolvent(&mut self, round: &mut Round, var: Var, first: ClauseRef, second: ClauseRef) {
        let lits = self.clauses.lits(first).iter().chain(self.clauses.lits(second));
        let lits: Vec<Lit> = lits.copied().filter(|lit| lit.var() != var).collect();
        let Some((lits, mut hints)) = self.simplify(&lits, self.clauses.id(first)) else { return };
        hints.push(self.clauses.id(second));
        let id = self.derive(&lits, &hints);
        match lits[..] {
            [] => _ = self.install(&lits, false, 0, id),
            [unit] => self.fix(unit, id),
            _ => {
                let clause = self.clauses.add(&lits, false, 0, id);
                self.refs.push(clause);
                self.list(clause);
                round.touch(&lits);
                round.new_clauses.push(clause);
            }
        }
    }
}
