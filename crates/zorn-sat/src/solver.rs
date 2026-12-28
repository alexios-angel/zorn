//! The solver's state, and how clauses enter it.

use std::cmp::Reverse;

use crate::clause::{ClauseRef, Clauses, Watch};
use crate::eliminate::Eliminated;
use crate::heap::Heap;
use crate::lit::{Lit, Var};
use crate::proof::{Origin, Proof};
use crate::queue::Queue;
use crate::random::Random;
use crate::schedule::Schedule;
use crate::share::News;

/// Why a literal is true.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Reason(u32);

impl Reason {
    /// The search chose it, or it is true whatever the search does.
    pub(crate) const NONE: Reason = Reason(u32::MAX);
    /// The theory implied it, and hasn't been asked why.
    pub(crate) const THEORY: Reason = Reason(u32::MAX - 1);

    pub(crate) fn clause(self) -> Option<ClauseRef> {
        (self.0 < Reason::THEORY.0).then_some(ClauseRef(self.0))
    }
}

impl From<ClauseRef> for Reason {
    fn from(clause: ClauseRef) -> Reason {
        Reason(clause.0)
    }
}

/// What is known about an assigned variable.
#[derive(Clone, Copy)]
pub(crate) struct Assigned {
    pub(crate) level: u32,
    pub(crate) reason: Reason,
    /// The place on the trail.
    pub(crate) position: u32,
}

/// A decision level. Level 0 has none: what is true there is always true.
#[derive(Clone, Copy)]
pub(crate) struct Level {
    /// Where the level starts on the trail.
    pub(crate) start: u32,
    /// How many literals of the clause being learned are on this level.
    pub(crate) seen: u32,
    /// The first of them on the trail.
    pub(crate) first_seen: u32,
    /// Marks the level as counted.
    pub(crate) stamp: u32,
}

/// Counters that describe the work done so far.
#[derive(Clone, Copy, Default, Debug)]
#[expect(missing_docs, reason = "the names say it")]
pub struct Statistics {
    pub conflicts: u64,
    pub decisions: u64,
    pub propagations: u64,
    pub restarts: u64,
    pub reductions: u64,
    pub eliminated: u64,
    /// The clauses that other copies of the solver found.
    pub shared: u64,
}

/// A CDCL SAT solver.
///
/// Clauses can be added between questions, and each question can assume
/// literals that only hold for it.
#[derive(Clone)]
pub struct Solver {
    pub(crate) clauses: Clauses,
    /// Every clause in the store, oldest first.
    pub(crate) refs: Vec<ClauseRef>,
    /// For each literal, the clauses to look at when it becomes false.
    pub(crate) watches: Vec<Vec<Watch>>,

    /// For each literal: 1 for true, -1 for false, 0 for neither.
    pub(crate) values: Vec<i8>,
    pub(crate) assigned: Vec<Assigned>,
    /// The true literals, in the order in which they became true.
    pub(crate) trail: Vec<Lit>,
    pub(crate) levels: Vec<Level>,
    /// Literals that got their value on a higher level than their clauses ask for. When the
    /// search goes back, they need it again.
    pub(crate) late: Vec<Late>,
    /// Whether some of them may have lost their value.
    pub(crate) has_lost_late: bool,
    /// How much of the trail propagation has looked at.
    pub(crate) propagated: usize,
    /// The formula contradicts itself, whatever is assumed.
    pub(crate) contradictory: bool,

    /// Variables that the current question depends on. Others keep no value.
    pub(crate) relevant: Vec<bool>,
    pub(crate) eliminated: Eliminated,
    /// Variables that the theory wants to hear about.
    pub(crate) observed: Vec<bool>,
    /// How much of the trail the theory has seen.
    pub(crate) told: usize,
    /// The lowest level that the search went back to since the theory was told.
    pub(crate) undone_to: Option<u32>,
    pub(crate) implied: Vec<Lit>,

    pub(crate) queue: Queue,
    pub(crate) heap: Heap,
    pub(crate) phases: Phases,
    /// In a stable phase the search restarts rarely and tries to complete an
    /// assignment. In a focused phase it restarts often and looks for conflicts.
    /// Formulas with a model like the first, others the second (Oh, "Between
    /// SAT and UNSAT", SAT 2015).
    pub(crate) stable: bool,

    pub(crate) marks: Vec<u8>,
    pub(crate) analyzed: Vec<Var>,
    pub(crate) minimized: Vec<Var>,
    pub(crate) learned: Vec<Lit>,
    pub(crate) learned_levels: Vec<u32>,
    pub(crate) level_stamp: u32,
    /// The number of decisions at the last conflict.
    pub(crate) decisions_before: u64,

    pub(crate) assumptions: Vec<Lit>,
    pub(crate) failed: Vec<Lit>,
    pub(crate) failed_id: Option<u32>,

    pub(crate) proof: Option<Proof>,
    pub(crate) next_id: u32,
    /// For each variable fixed on level 0, the number of the clause that says so.
    pub(crate) unit_ids: Vec<u32>,

    pub(crate) schedule: Schedule,
    pub(crate) random: Random,
    pub(crate) statistics: Statistics,
    /// Work since the budget was last asked.
    pub(crate) ticks: u64,
    /// Whether the search took a pause, and nothing has changed since then.
    pub(crate) is_paused: bool,
    pub(crate) news: News,
}

/// A literal that got its value late.
#[derive(Clone, Copy)]
pub(crate) struct Late {
    pub(crate) lit: Lit,
    /// All other literals of this clause are false.
    pub(crate) clause: ClauseRef,
    /// The lowest level at which that is so.
    pub(crate) level: u32,
}

/// The values that decisions try first.
#[derive(Clone, Default)]
pub(crate) struct Phases {
    /// The last value of each variable.
    pub(crate) saved: Vec<i8>,
    /// The values from the largest assignment without a conflict since the last
    /// change of phases, or 0 (Biere and Fleury, "Chasing Target Phases", 2020).
    pub(crate) target: Vec<i8>,
    /// The same, since the values were last reset from here.
    pub(crate) best: Vec<i8>,
    pub(crate) target_size: usize,
    pub(crate) best_size: usize,
    /// The part of the trail that is known to have no conflict.
    pub(crate) without_conflict: usize,
}

/// The value that a variable gets before anything is known about it.
pub(crate) const INITIAL_PHASE: i8 = 1;

impl Default for Solver {
    fn default() -> Solver {
        Solver::new()
    }
}

impl Solver {
    /// A solver without variables or clauses.
    pub fn new() -> Solver {
        Solver {
            clauses: Clauses::default(),
            refs: Vec::new(),
            watches: Vec::new(),
            values: Vec::new(),
            assigned: Vec::new(),
            trail: Vec::new(),
            levels: Vec::new(),
            late: Vec::new(),
            has_lost_late: false,
            propagated: 0,
            contradictory: false,
            relevant: Vec::new(),
            eliminated: Eliminated::default(),
            observed: Vec::new(),
            told: 0,
            undone_to: None,
            implied: Vec::new(),
            queue: Queue::default(),
            heap: Heap::default(),
            phases: Phases::default(),
            stable: false,
            marks: Vec::new(),
            analyzed: Vec::new(),
            minimized: Vec::new(),
            learned: Vec::new(),
            learned_levels: Vec::new(),
            level_stamp: 0,
            decisions_before: 0,
            assumptions: Vec::new(),
            failed: Vec::new(),
            failed_id: None,
            proof: None,
            next_id: 1,
            unit_ids: Vec::new(),
            schedule: Schedule::default(),
            random: Random::default(),
            statistics: Statistics::default(),
            ticks: 0,
            is_paused: false,
            news: News::default(),
        }
    }

    /// Record where every clause comes from. Call this before adding clauses.
    pub fn record_proof(&mut self) {
        assert!(self.next_id == 1, "a proof has to start with the first clause");
        self.proof = Some(Proof::default());
    }

    /// The recorded proof, if [`Solver::record_proof`] was called.
    pub fn proof(&self) -> Option<&Proof> {
        self.proof.as_ref()
    }

    /// Counters that describe the work done so far.
    pub fn statistics(&self) -> &Statistics {
        &self.statistics
    }

    /// Eliminate variables for the first time after this many conflicts in a question. The
    /// usual number suits hard questions, and tests want to see it happen in easy ones.
    pub fn eliminate_after(&mut self, conflicts: u64) {
        self.schedule.elimination_interval = conflicts;
    }

    /// How many variables there are.
    pub fn num_vars(&self) -> usize {
        self.assigned.len()
    }

    /// Add a variable. Every question may depend on it, until
    /// [`Solver::set_relevant`] says otherwise.
    pub fn new_var(&mut self) -> Var {
        let var = Var::new(self.num_vars());
        self.watches.extend([Vec::new(), Vec::new()]);
        self.values.extend([0, 0]);
        self.assigned.push(Assigned { level: 0, reason: Reason::NONE, position: 0 });
        self.relevant.push(true);
        self.eliminated.add_variable();
        self.observed.push(false);
        self.marks.push(0);
        self.unit_ids.push(0);
        self.phases.saved.push(INITIAL_PHASE);
        self.phases.target.push(0);
        self.phases.best.push(0);
        self.queue.add_variable();
        self.heap.add_variable();
        self.heap.insert(var);
        var
    }

    /// Tell the theory about this variable from now on.
    ///
    /// If the variable already has its final value, the theory will hear that, and
    /// may hear about others for a second time.
    pub fn observe(&mut self, var: Var) {
        self.observed[var.index()] = true;
        self.is_paused = false;
        let Assigned { level, position, .. } = self.assigned[var.index()];
        if self.raw_value(var.positive()) == 0 || position as usize >= self.told {
            return;
        }
        self.backtrack(level.saturating_sub(1));
        if level == 0 {
            self.told = 0;
        }
    }

    /// Say which variables the next questions depend on.
    ///
    /// The search then only decides these. That is sound when every other
    /// variable can still get a value: for instance the output of a circuit whose
    /// inputs don't occur in the question.
    pub fn set_relevant(&mut self, vars: impl IntoIterator<Item = Var>) {
        self.start_over();
        self.relevant.fill(false);
        self.add_relevant(vars);
    }

    /// Say that the next questions depend on these variables too.
    pub fn add_relevant(&mut self, vars: impl IntoIterator<Item = Var>) {
        self.is_paused = false;
        let mut vars: Vec<Var> = vars.into_iter().collect();
        // They keep their order, because it holds what earlier questions learned.
        vars.sort_unstable_by_key(|&var| self.queue.stamp(var));
        vars.into_iter().for_each(|var| self.make_relevant(var));
    }

    fn make_relevant(&mut self, var: Var) {
        self.relevant[var.index()] = true;
        let free = self.values[var.positive().index()] == 0;
        // Relevant variables come before all others in the queue. So the search
        // is done as soon as it meets one that isn't relevant.
        self.queue.bump(var, free);
        if free {
            self.heap.insert(var);
        }
    }

    /// The decision level of the search. Level 0 holds what is always true.
    pub(crate) fn level(&self) -> u32 {
        self.levels.len() as u32
    }

    pub(crate) fn raw_value(&self, lit: Lit) -> i8 {
        self.values[lit.index()]
    }

    /// The literal's value if it can never change, else 0.
    pub(crate) fn fixed(&self, lit: Lit) -> i8 {
        let value = self.raw_value(lit);
        if value != 0 && self.assigned[lit.var().index()].level == 0 { value } else { 0 }
    }

    /// Add a clause: at least one of these literals must be true.
    ///
    /// Returns the clause's number in the proof. A search that found a model keeps most of
    /// its values, so that a few more clauses don't cost a whole new search.
    pub fn add_clause(&mut self, lits: &[Lit]) -> u32 {
        if self.eliminated.is_used() {
            self.start_over();
        }
        let id = self.new_id();
        self.log(id, Origin::Input, lits, &[]);
        self.enter(lits, id);
        id
    }

    /// Simplify the clause with this number, and make it part of the search.
    pub(crate) fn enter(&mut self, lits: &[Lit], id: u32) {
        if self.contradictory {
            return;
        }
        if let Some((clause, hints)) = self.simplify(lits, id) {
            let id = if clause.len() == lits.len() { id } else { self.derive(&clause, &hints) };
            self.fit(clause, id);
        }
    }

    /// Install a clause whose literals can have values, and go back if they are all false.
    ///
    /// What the clause forces gets the current level, even if it was forced before. Then the
    /// values in between can stay (Nadel and Ryvchin, "Chronological Backtracking", SAT 2018).
    fn fit(&mut self, mut clause: Vec<Lit>, id: u32) {
        if clause.is_empty() || self.level() == 0 && clause.len() == 1 {
            self.backtrack(0);
            self.install(&clause, false, 0, id);
            return;
        }
        if let [fact] = clause[..] {
            return self.keep_fact(fact, id);
        }
        // The watched literals must be the last ones to lose their values.
        clause.sort_by_key(|&lit| Reverse(self.level_if_false(lit)));
        let highest = self.level_if_false(clause[0]);
        if highest != u32::MAX {
            self.backtrack(highest - 1);
            if self.level() == 0 {
                // Going back that far can give values to other literals of the clause.
                return self.enter(&clause, id);
            }
        }
        let is_forcing = self.raw_value(clause[1]) < 0;
        let installed = self.install(&clause, false, 0, id).expect("it's long enough");
        if is_forcing {
            self.force(clause[0], installed, self.level_if_false(clause[1]));
        }
    }

    /// Remember that a literal is always true, without going back to level 0 now.
    pub(crate) fn keep_fact(&mut self, fact: Lit, id: u32) {
        let clause = self.add_short_clause(&[fact], id);
        self.late.push(Late { lit: fact, clause, level: 0 });
        self.has_lost_late = true;
    }

    /// Give a literal the value that a clause asks for since the given level. It can have that
    /// value already, from a later level.
    pub(crate) fn force(&mut self, lit: Lit, clause: ClauseRef, level: u32) {
        // If it's false, it got that value on level 0 just now, and propagation will find the
        // conflict.
        if self.raw_value(lit) == 0 {
            self.assign(lit, clause.into());
        }
        if self.assigned[lit.var().index()].level > level {
            self.late.push(Late { lit, clause, level });
        }
    }

    /// The level at which a literal became false, and the largest number if it isn't false.
    pub(crate) fn level_if_false(&self, lit: Lit) -> u32 {
        if self.raw_value(lit) < 0 { self.assigned[lit.var().index()].level } else { u32::MAX }
    }

    /// Drop repeated and false literals. Returns the rest with the hints that
    /// derive it from the clause `id`, or nothing if the clause is always true.
    pub(crate) fn simplify(&self, lits: &[Lit], id: u32) -> Option<(Vec<Lit>, Vec<u32>)> {
        let mut clause = lits.to_vec();
        clause.sort_unstable();
        clause.dedup();
        let contradicts_itself = clause.windows(2).any(|pair| pair[0] == !pair[1]);
        if contradicts_itself || clause.iter().any(|&lit| self.fixed(lit) > 0) {
            return None;
        }
        let mut hints = Vec::new();
        clause.retain(|&lit| {
            let fixed = self.fixed(lit) < 0;
            if fixed {
                hints.push(self.unit_ids[lit.var().index()]);
            }
            !fixed
        });
        hints.push(id);
        Some((clause, hints))
    }

    /// Make a clause part of the search. The first two literals are watched, so they have to
    /// be the last ones to lose their values.
    pub(crate) fn install(
        &mut self,
        lits: &[Lit],
        learned: bool,
        glue: u32,
        id: u32,
    ) -> Option<ClauseRef> {
        match *lits {
            [] => {
                self.contradictory = true;
                self.failed_id = Some(id);
                None
            }
            [unit] => {
                debug_assert!(self.level() == 0 && self.raw_value(unit) == 0);
                self.unit_ids[unit.var().index()] = id;
                self.put_on_trail(unit, Reason::NONE);
                None
            }
            _ => {
                let clause = self.clauses.add(lits, learned, glue, id);
                self.refs.push(clause);
                self.watch(clause);
                Some(clause)
            }
        }
    }

    /// Put a clause on the watch lists of its first two literals.
    pub(crate) fn watch(&mut self, clause: ClauseRef) {
        let lits = self.clauses.lits(clause);
        let (first, second, binary) = (lits[0], lits[1], lits.len() == 2);
        self.watches[first.index()].push(Watch::new(second, clause, binary));
        self.watches[second.index()].push(Watch::new(first, clause, binary));
    }

    pub(crate) fn new_id(&mut self) -> u32 {
        let id = self.next_id;
        self.next_id = id.checked_add(1).expect("a proof has at most 2^32 clauses");
        id
    }

    pub(crate) fn log(&mut self, id: u32, origin: Origin, lits: &[Lit], hints: &[u32]) {
        if let Some(proof) = &mut self.proof {
            proof.add(id, origin, lits, hints);
        }
    }

    /// Record a clause that follows from the hints, and number it.
    pub(crate) fn derive(&mut self, lits: &[Lit], hints: &[u32]) -> u32 {
        let id = self.new_id();
        self.log(id, Origin::Derived, lits, hints);
        id
    }

    /// The hints that let `clause` imply `implied`, or a contradiction if that is
    /// `None`, when all of its other literals are false on level 0.
    pub(crate) fn unit_hints(&self, clause: ClauseRef, implied: Option<Lit>) -> Vec<u32> {
        let others = self.clauses.lits(clause).iter().filter(|&&lit| Some(lit) != implied);
        let mut hints: Vec<u32> = others.map(|lit| self.unit_ids[lit.var().index()]).collect();
        // A clause with one literal repeats it.
        hints.dedup();
        hints.push(self.clauses.id(clause));
        hints
    }

    /// The clause contradicts what is true on level 0.
    pub(crate) fn learn_empty_clause(&mut self, conflict: ClauseRef) {
        let hints = if self.proof.is_some() { self.unit_hints(conflict, None) } else { vec![] };
        let id = self.derive(&[], &hints);
        self.install(&[], true, 0, id);
    }

    /// Roughly how many bytes the solver's tables take.
    pub fn bytes(&self) -> usize {
        let watches: usize = self.refs.len() * 2 * size_of::<Watch>() * 3 / 2;
        self.clauses.bytes()
            + watches
            + self.num_vars() * (2 * size_of::<Vec<Watch>>() + 80)
            + self.eliminated.bytes()
            + self.proof.as_ref().map_or(0, Proof::bytes)
    }
}
