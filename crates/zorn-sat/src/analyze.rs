//! Learning a clause from a conflict.
//!
//! The learned clause is the first unique implication point of the implication
//! graph (Marques-Silva and Sakallah, "GRASP: A Search Algorithm for
//! Propositional Satisfiability", 1999). The details follow `analyze.cpp` and
//! `minimize.cpp` of CaDiCaL.

use std::mem;

use crate::clause::ClauseRef;
use crate::lit::{Lit, Var};
use crate::reduce::MAX_USED;
use crate::solver::{Assigned, Late, Reason, Solver};
use crate::theory::Theory;

/// The variable takes part in the conflict.
const SEEN: u8 = 1;
/// The variable is in the learned clause.
const KEPT: u8 = 1 << 1;
/// The variable's value follows from the learned clause.
const REMOVABLE: u8 = 1 << 2;
/// The variable's value is known not to follow from it.
const POISON: u8 = 1 << 3;
/// The proof already explains the variable's value.
const CHAINED: u8 = 1 << 4;

/// With more levels than this to go back, the search goes back one only, and keeps what it
/// would soon decide again. The number is that of CaDiCaL (Nadel and Ryvchin, "Chronological
/// Backtracking", SAT 2018).
const MAX_JUMP: u32 = 100;

/// How deep the search for removable literals goes.
const MAX_DEPTH: u32 = 1000;

/// With more decisions than this for each conflict, bumping the reasons of the
/// learned literals costs more than it brings.
const MAX_DECISION_RATE: f64 = 100.0;

/// Reasons may add this many times more variables than the conflict had.
const MAX_REASON_SIDE: usize = 10;

impl Solver {
    /// Learn from a clause whose literals are all false, go back, and make the
    /// literal true that the learned clause forces.
    pub(crate) fn resolve(&mut self, conflict: ClauseRef, theory: &mut impl Theory) {
        let highest = self.highest_level(conflict);
        if let Some(forced) = highest.only {
            // The clause was already forcing on a lower level, without anyone
            // noticing. That happens with clauses from a theory.
            let is_late = |late: &&Late| late.lit == !forced && late.level < highest.level;
            let opposite = self.late.iter().filter(is_late).map(|late| late.level).min();
            match opposite {
                // So was a clause for the opposite value, which would come back on every level
                // down to this one.
                Some(level) => self.backtrack(level.max(highest.second)),
                None => self.jump_back(highest.level, highest.second),
            }
            self.force(forced, conflict, highest.second);
            return;
        }
        self.backtrack(highest.level);
        if self.level() == 0 {
            self.learn_empty_clause(conflict);
            return;
        }
        self.statistics.conflicts += 1;
        let uip = self.find_uip(conflict, theory);
        let glue = self.learned_levels.len() as u32 - 1;
        self.minimize(uip);
        let id = self.number_learned_clause(uip, conflict);
        self.bump_reason_side();
        self.bump_variables();
        self.schedule.learned(self.stable, glue);
        self.clear_analysis();
        self.use_learned_clause(uip, glue, id);
    }

    fn highest_level(&self, clause: ClauseRef) -> Highest {
        let mut highest = Highest { level: 0, only: None, second: 0 };
        for &lit in self.clauses.lits(clause) {
            let level = self.assigned[lit.var().index()].level;
            if level > highest.level {
                highest = Highest { level, only: Some(lit), second: highest.level };
            } else if level == highest.level && highest.only != Some(lit) {
                highest.only = None;
            } else if level < highest.level {
                highest.second = highest.second.max(level);
            }
        }
        highest
    }

    /// Resolve the conflict with reasons, until one literal of the current level
    /// is left. All other literals end up in `self.learned`.
    fn find_uip(&mut self, conflict: ClauseRef, theory: &mut impl Theory) -> Lit {
        let mut open = self.mark_literals(conflict, None);
        let mut place = self.trail.len();
        loop {
            place -= 1;
            let lit = self.trail[place];
            if self.marks[lit.var().index()] & SEEN == 0 {
                continue;
            }
            open -= 1;
            if open == 0 {
                return lit;
            }
            let reason = self.reason_of(lit, theory).expect("only one decision on each level");
            open += self.mark_literals(reason, Some(lit));
        }
    }

    /// Mark the literals of a clause that takes part in the conflict. `implied`
    /// is the one that the clause made true. Returns how many literals of the
    /// current level are new.
    fn mark_literals(&mut self, clause: ClauseRef, implied: Option<Lit>) -> usize {
        self.use_clause(clause);
        self.ticks += 1;
        let current = self.level();
        let mut open = 0;
        for &lit in self.clauses.lits(clause) {
            let var = lit.var().index();
            let Assigned { level, position, .. } = self.assigned[var];
            if Some(lit) == implied || level == 0 || self.marks[var] & SEEN != 0 {
                continue;
            }
            self.marks[var] |= SEEN;
            self.analyzed.push(lit.var());
            let on = &mut self.levels[level as usize - 1];
            if on.seen == 0 {
                self.learned_levels.push(level);
            }
            on.seen += 1;
            on.first_seen = on.first_seen.min(position);
            if level == current {
                open += 1;
            } else {
                self.learned.push(lit);
            }
        }
        open
    }

    /// The clause that made a literal true, if it wasn't a decision. The theory
    /// only has to explain itself here, when the answer matters.
    fn reason_of(&mut self, lit: Lit, theory: &mut impl Theory) -> Option<ClauseRef> {
        let var = lit.var().index();
        if self.assigned[var].reason == Reason::THEORY {
            let explanation = theory.explain(lit);
            self.assigned[var].reason = self.add_theory_clause(&explanation).into();
        }
        self.assigned[var].reason.clause()
    }

    /// A conflict used this clause, so it will be kept longer.
    fn use_clause(&mut self, clause: ClauseRef) {
        if !self.clauses.is_learned(clause) {
            return;
        }
        self.clauses.set_used(clause, MAX_USED);
        let glue = self.clauses.glue(clause);
        if self.schedule.is_worth_recounting(glue) {
            let now = self.count_levels(clause);
            if now < glue {
                self.clauses.set_glue(clause, now);
            }
        }
        self.schedule.used(self.stable, self.clauses.glue(clause));
    }

    fn count_levels(&mut self, clause: ClauseRef) -> u32 {
        self.level_stamp = self.level_stamp.wrapping_add(1);
        let mut count = 0;
        for &lit in self.clauses.lits(clause) {
            let level = self.assigned[lit.var().index()].level;
            if level > 0 && self.levels[level as usize - 1].stamp != self.level_stamp {
                self.levels[level as usize - 1].stamp = self.level_stamp;
                count += 1;
            }
        }
        count
    }

    /// Drop the literals that follow from the other ones (Sörensson and Biere,
    /// "Minimizing Learned Clauses", SAT 2009).
    fn minimize(&mut self, uip: Lit) {
        self.marks[uip.var().index()] |= KEPT;
        let mut learned = mem::take(&mut self.learned);
        learned.sort_unstable_by_key(|lit| self.assigned[lit.var().index()].position);
        learned.retain(|&lit| {
            let keep = !self.is_redundant(!lit, 0);
            if keep {
                self.marks[lit.var().index()] |= KEPT;
            }
            keep
        });
        self.learned = learned;
    }

    /// Whether a true literal follows from the kept literals being false.
    ///
    /// Failed attempts are marked too (Van Gelder, "Improved Conflict-Clause
    /// Minimization Leads to Improved Propositional Proof Traces", SAT 2009).
    fn is_redundant(&mut self, lit: Lit, depth: u32) -> bool {
        let var = lit.var().index();
        let Assigned { level, reason, position } = self.assigned[var];
        if level == 0 || self.marks[var] & (REMOVABLE | KEPT) != 0 {
            return true;
        }
        if self.marks[var] & POISON != 0 || level == self.level() || depth > MAX_DEPTH {
            return false;
        }
        let Some(reason) = reason.clause() else { return false };
        // A literal can only follow from earlier literals on its own level. This
        // idea is Knuth's.
        let on = self.levels[level as usize - 1];
        if (depth == 0 && on.seen < 2) || position <= on.first_seen {
            return false;
        }
        self.ticks += 1;
        let redundant = (0..self.clauses.len(reason)).all(|index| {
            let other = self.clauses.lits(reason)[index];
            other == lit || self.is_redundant(!other, depth + 1)
        });
        self.marks[var] |= if redundant { REMOVABLE } else { POISON };
        self.minimized.push(lit.var());
        redundant
    }

    fn number_learned_clause(&mut self, uip: Lit, conflict: ClauseRef) -> u32 {
        if self.proof.is_none() {
            return self.new_id();
        }
        let hints = self.explain(conflict);
        let mut clause = vec![!uip];
        clause.extend_from_slice(&self.learned);
        self.derive(&clause, &hints)
    }

    /// The hints for a clause that follows from `conflict` and from the reasons
    /// of its literals. The variables of that clause must be marked as kept.
    pub(crate) fn explain(&mut self, conflict: ClauseRef) -> Vec<u32> {
        let mut hints = Vec::new();
        let mut reasons = Vec::new();
        let mut open = vec![(conflict, None)];
        while let Some((clause, implied)) = open.pop() {
            for &lit in self.clauses.lits(clause) {
                let var = lit.var().index();
                if Some(lit) == implied || self.marks[var] & (KEPT | CHAINED) != 0 {
                    continue;
                }
                self.marks[var] |= CHAINED;
                self.minimized.push(lit.var());
                let Assigned { level, reason, position } = self.assigned[var];
                if level == 0 {
                    hints.push(self.unit_ids[var]);
                    continue;
                }
                let reason = reason.clause().expect("a literal without a reason is kept");
                reasons.push((position, self.clauses.id(reason)));
                open.push((reason, Some(!lit)));
            }
        }
        // In the order of the trail, each reason has one literal left.
        reasons.sort_unstable();
        hints.extend(reasons.into_iter().map(|(_, id)| id));
        hints.push(self.clauses.id(conflict));
        hints
    }

    /// Also bump the variables that led to the learned literals (Liang, Ganesh,
    /// Poupart and Czarnecki, "Learning Rate Based Branching Heuristic for SAT
    /// Solvers", SAT 2016).
    fn bump_reason_side(&mut self) {
        let mode = usize::from(self.stable);
        let decisions = self.statistics.decisions;
        self.schedule.decision_rate[mode].update((decisions - self.decisions_before) as f64);
        self.decisions_before = decisions;
        if self.learned.is_empty()
            || self.schedule.decision_rate[mode].value > MAX_DECISION_RATE
            || self.schedule.reason_side[mode].is_waiting()
        {
            return;
        }
        let before = self.analyzed.len();
        let limit = before * MAX_REASON_SIDE;
        let depth = if self.stable { 2 } else { 1 };
        for index in 0..self.learned.len() {
            self.mark_reason_side(!self.learned[index], depth, limit);
        }
        let too_many = self.analyzed.len() > limit;
        if too_many {
            for var in self.analyzed.drain(before..) {
                self.marks[var.index()] &= !SEEN;
            }
        }
        self.schedule.reason_side[mode].tried(!too_many);
    }

    fn mark_reason_side(&mut self, lit: Lit, depth: u32, limit: usize) {
        let Assigned { level, reason, .. } = self.assigned[lit.var().index()];
        let (Some(reason), true) = (reason.clause(), level > 0) else { return };
        self.ticks += 1;
        for index in 0..self.clauses.len(reason) {
            let other = self.clauses.lits(reason)[index];
            let var = other.var().index();
            if self.analyzed.len() > limit {
                return;
            }
            if other == lit || self.marks[var] & SEEN != 0 || self.assigned[var].level == 0 {
                continue;
            }
            self.marks[var] |= SEEN;
            self.analyzed.push(other.var());
            if depth > 1 {
                self.mark_reason_side(!other, depth - 1, limit);
            }
        }
    }

    /// Prefer the variables of this conflict in the next decisions.
    fn bump_variables(&mut self) {
        let mut analyzed = mem::take(&mut self.analyzed);
        if self.stable {
            for var in analyzed.iter().filter(|var| self.relevant[var.index()]) {
                self.heap.bump(*var);
            }
            self.heap.next_conflict();
        } else {
            // Keeping the old order among them works best.
            analyzed.sort_unstable_by_key(|&var| self.queue.stamp(var));
            for var in analyzed.iter().filter(|var| self.relevant[var.index()]) {
                self.queue.bump(*var, false);
            }
        }
        self.analyzed = analyzed;
    }

    /// Forget all marks, so that the next analysis starts afresh.
    fn clear_analysis(&mut self) {
        for list in [&mut self.analyzed, &mut self.minimized] {
            list.drain(..).for_each(|var| self.marks[var.index()] = 0);
        }
        for level in self.learned_levels.drain(..) {
            let on = &mut self.levels[level as usize - 1];
            on.seen = 0;
            on.first_seen = u32::MAX;
        }
    }

    /// Go back to where the learned clause forces a literal, and make it true.
    fn use_learned_clause(&mut self, uip: Lit, glue: u32, id: u32) {
        let mut clause = mem::take(&mut self.learned);
        let level_of = |lit: &Lit| self.assigned[lit.var().index()].level;
        // The literal that loses its value first has to be watched.
        let highest = (0..clause.len()).max_by_key(|&index| level_of(&clause[index]));
        let level = highest.map_or(0, |index| level_of(&clause[index]));
        if let Some(index) = highest {
            clause.swap(0, index);
        }
        clause.insert(0, !uip);
        self.news.add(&clause, glue);
        self.jump_back(self.level(), level);
        if clause.len() == 1 && (self.level() > 0 || self.raw_value(uip) != 0) {
            self.keep_fact(!uip, id);
        } else if let Some(stored) = self.install(&clause, true, glue, id) {
            self.force(!uip, stored, level);
        }
        clause.clear();
        self.learned = clause;
    }

    /// Leave the level `from`, and go back to the level `to` unless that is far away.
    fn jump_back(&mut self, from: u32, to: u32) {
        self.backtrack(if from - to > MAX_JUMP { from - 1 } else { to });
    }

    /// Find the assumptions that make the assumption `lit` false.
    pub(crate) fn blame(&mut self, lit: Lit, theory: &mut impl Theory) {
        self.failed = vec![lit];
        self.failed_id = None;
        let var = lit.var().index();
        if self.assigned[var].level == 0 {
            self.failed_id = Some(self.unit_ids[var]);
            return;
        }
        let Some(conflict) = self.reason_of(!lit, theory) else {
            // Both `lit` and its negation were assumed.
            self.failed.push(!lit);
            return;
        };
        let mut open = vec![!lit];
        self.mark_kept(lit.var());
        while let Some(implied) = open.pop() {
            let reason = self.reason_of(implied, theory).expect("only reasons are followed");
            for index in 0..self.clauses.len(reason) {
                let cause = !self.clauses.lits(reason)[index];
                let var = cause.var().index();
                if self.marks[var] & (SEEN | KEPT) != 0 || self.assigned[var].level == 0 {
                    continue;
                }
                if self.reason_of(cause, theory).is_some() {
                    self.marks[var] |= SEEN;
                    self.analyzed.push(cause.var());
                    open.push(cause);
                } else {
                    self.mark_kept(cause.var());
                    self.failed.push(cause);
                }
            }
        }
        let hints = if self.proof.is_some() { self.explain(conflict) } else { Vec::new() };
        let clause: Vec<Lit> = self.failed.iter().map(|&lit| !lit).collect();
        self.failed_id = Some(self.derive(&clause, &hints));
        self.clear_analysis();
    }

    fn mark_kept(&mut self, var: Var) {
        self.marks[var.index()] |= KEPT;
        self.analyzed.push(var);
    }
}

/// The highest decision level among the literals of a clause.
struct Highest {
    level: u32,
    /// The literal on that level, if there is only one.
    only: Option<Lit>,
    /// The next lower level.
    second: u32,
}
