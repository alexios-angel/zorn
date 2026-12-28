//! Finding what follows from the current values, and taking values back.

use std::cmp::Reverse;
use std::mem;

use crate::budget::{Budget, Stop};
use crate::clause::{ClauseRef, Watch};
use crate::lit::Lit;
use crate::solver::{Assigned, Late, Level, Reason, Solver};
use crate::theory::{Halt, Theory};

/// How many watches fit in one line of the processor's cache. Reading a list
/// costs one step for each line.
const WATCHES_PER_STEP: usize = 8;

impl Solver {
    /// Make a literal true.
    ///
    /// On level 0 it stays true for good, so it becomes a clause of its own.
    pub(crate) fn assign(&mut self, lit: Lit, reason: Reason) {
        if self.level() > 0 {
            self.put_on_trail(lit, reason);
            return;
        }
        if let (Some(clause), true) = (reason.clause(), self.proof.is_some()) {
            let hints = self.unit_hints(clause, Some(lit));
            self.unit_ids[lit.var().index()] = self.derive(&[lit], &hints);
        }
        self.put_on_trail(lit, Reason::NONE);
    }

    pub(crate) fn put_on_trail(&mut self, lit: Lit, reason: Reason) {
        debug_assert_eq!(self.raw_value(lit), 0, "{lit:?} already has a value");
        let var = lit.var().index();
        let position = self.trail.len() as u32;
        self.assigned[var] = Assigned { level: self.level(), reason, position };
        self.values[lit.index()] = 1;
        self.values[(!lit).index()] = -1;
        self.phases.saved[var] = if lit.is_positive() { 1 } else { -1 };
        self.trail.push(lit);
    }

    pub(crate) fn new_level(&mut self) {
        let start = self.trail.len() as u32;
        self.levels.push(Level { start, seen: 0, first_seen: u32::MAX, stamp: 0 });
    }

    /// Go back to a decision level, and forget every value from later ones.
    pub(crate) fn backtrack(&mut self, level: u32) {
        if self.level() <= level {
            return;
        }
        self.remember_phases();
        let start = self.levels[level as usize].start as usize;
        for index in start..self.trail.len() {
            let lit = self.trail[index];
            self.values[lit.index()] = 0;
            self.values[(!lit).index()] = 0;
            if self.relevant[lit.var().index()] {
                self.queue.unassigned(lit.var());
                self.heap.insert(lit.var());
            }
        }
        self.trail.truncate(start);
        self.levels.truncate(level as usize);
        self.propagated = self.propagated.min(start);
        // The theory has to hear it even if no literal is lost. The level of an assumption that
        // was true already has none.
        if self.told >= start {
            self.told = start;
            self.undone_to = Some(self.undone_to.map_or(level, |before| before.min(level)));
        }
        self.late.retain(|late| late.level <= level);
        self.has_lost_late = !self.late.is_empty();
        if level == 0
            && let Some(conflict) = self.restore_late()
        {
            self.learn_empty_clause(conflict);
        }
    }

    /// Give those literals their value again that got it late and lost it. Returns the clause
    /// of one that is false, if there is any.
    fn restore_late(&mut self) -> Option<ClauseRef> {
        self.has_lost_late = false;
        for index in 0..self.late.len() {
            let Late { lit, clause, .. } = self.late[index];
            match self.raw_value(lit) {
                0 => self.assign(lit, clause.into()),
                1 => {}
                _ => return Some(clause),
            }
        }
        if self.level() == 0 {
            // They have their final place now.
            self.late.clear();
        }
        None
    }

    /// Find everything that follows from the clauses. Returns a clause whose
    /// literals are all false, if there is one.
    pub(crate) fn propagate(&mut self) -> Option<ClauseRef> {
        let start = self.propagated;
        let mut conflict = if self.has_lost_late { self.restore_late() } else { None };
        while conflict.is_none() && self.propagated < self.trail.len() {
            let falsified = !self.trail[self.propagated];
            self.propagated += 1;
            // Taking the list out of the solver costs nothing, and lets the loop
            // change the other lists. This list can't grow meanwhile, because
            // nobody starts to watch a false literal.
            let mut watches = mem::take(&mut self.watches[falsified.index()]);
            conflict = self.visit(falsified, &mut watches);
            self.watches[falsified.index()] = watches;
        }
        self.statistics.propagations += (self.propagated - start) as u64;
        match conflict {
            Some(_) => {
                let level_start = self.levels.last().map_or(0, |level| level.start as usize);
                self.phases.without_conflict = level_start;
            }
            None => self.phases.without_conflict = self.trail.len(),
        }
        conflict
    }

    /// Look at the clauses that watch a literal which just became false.
    fn visit(&mut self, falsified: Lit, watches: &mut Vec<Watch>) -> Option<ClauseRef> {
        self.ticks += 1 + (watches.len() / WATCHES_PER_STEP) as u64;
        let mut conflict = None;
        let (mut read, mut write) = (0, 0);
        while read < watches.len() {
            let mut watch = watches[read];
            read += 1;
            let blocker = self.values[watch.blocker.index()];
            if blocker <= 0 {
                if watch.is_binary() {
                    if blocker < 0 {
                        conflict = Some(watch.clause());
                    } else {
                        self.assign(watch.blocker, watch.clause().into());
                    }
                } else {
                    match self.visit_long(falsified, watch) {
                        Visit::Moved => continue,
                        Visit::Satisfied(lit) => watch.blocker = lit,
                        Visit::Unit(lit) => self.assign(lit, watch.clause().into()),
                        Visit::Conflict => conflict = Some(watch.clause()),
                    }
                }
            }
            watches[write] = watch;
            write += 1;
            if conflict.is_some() {
                break;
            }
        }
        if read > write {
            watches.copy_within(read.., write);
            watches.truncate(watches.len() - (read - write));
        }
        conflict
    }

    /// Look at a clause with three literals or more, whose watched literal
    /// `falsified` is false and whose blocker isn't true.
    fn visit_long(&mut self, falsified: Lit, watch: Watch) -> Visit {
        self.ticks += 1;
        let (lits, searched) = self.clauses.lits_and_searched(watch.clause());
        let other = if lits[0] == falsified { lits[1] } else { lits[0] };
        let other_value = self.values[other.index()];
        if other_value > 0 {
            return Visit::Satisfied(other);
        }
        let start = searched.index().min(lits.len());
        let not_false = |lit: &Lit| self.values[lit.index()] >= 0;
        let found = match lits[start..].iter().position(not_false) {
            Some(offset) => Some(start + offset),
            None => lits[2..start].iter().position(not_false).map(|offset| 2 + offset),
        };
        let Some(place) = found else {
            return if other_value < 0 { Visit::Conflict } else { Visit::Unit(other) };
        };
        *searched = Lit::from_raw(place as u32);
        let replacement = lits[place];
        if self.values[replacement.index()] > 0 {
            return Visit::Satisfied(replacement);
        }
        lits[0] = other;
        lits[1] = replacement;
        lits[place] = falsified;
        self.watches[replacement.index()].push(Watch::new(other, watch.clause(), false));
        Visit::Moved
    }

    /// Propagate through clauses and through the theory, until nothing changes.
    pub(crate) fn propagate_all(
        &mut self,
        theory: &mut impl Theory,
        budget: &mut Budget,
    ) -> Result<Option<ClauseRef>, Stop> {
        loop {
            if let Some(conflict) = self.propagate() {
                return Ok(Some(conflict));
            }
            let conflict = self.ask(theory, budget)?;
            // The theory may have more to say after it implied something, even if that isn't new.
            if conflict.is_some() || self.implied.is_empty() {
                return Ok(conflict);
            }
        }
    }

    /// Give a value to what the theory implies. Returns a conflict if there is one.
    pub(crate) fn ask(
        &mut self,
        theory: &mut impl Theory,
        budget: &mut Budget,
    ) -> Result<Option<ClauseRef>, Stop> {
        self.tell(theory);
        let mut implied = mem::take(&mut self.implied);
        implied.clear();
        let conflict = match theory.propagate(&mut implied, budget) {
            Ok(()) => implied.iter().find_map(|&lit| self.assign_implied(lit, theory)),
            Err(Halt::Conflict(clause)) => Some(self.add_theory_clause(&clause)),
            Err(Halt::Limit(stop)) => return Err(stop),
        };
        self.implied = implied;
        Ok(conflict)
    }

    /// Bring the theory up to date with the trail.
    fn tell(&mut self, theory: &mut impl Theory) {
        if let Some(level) = self.undone_to.take() {
            theory.backtrack(level);
        }
        while self.told < self.trail.len() {
            let lit = self.trail[self.told];
            self.told += 1;
            if self.observed[lit.var().index()] {
                theory.assign(lit, self.assigned[lit.var().index()].level);
            }
        }
    }

    /// Make a literal true that the theory implies. Returns a conflict if it is
    /// already false.
    fn assign_implied(&mut self, lit: Lit, theory: &mut impl Theory) -> Option<ClauseRef> {
        match self.raw_value(lit) {
            0 if self.level() > 0 => self.assign(lit, Reason::THEORY),
            0 => {
                let clause = self.add_theory_clause(&theory.explain(lit));
                self.assign(lit, clause.into());
            }
            1 => {}
            _ => return Some(self.add_theory_clause(&theory.explain(lit))),
        }
        None
    }

    /// Store a clause that the theory gave, so that analysis can use it like any
    /// other. It counts as learned, and goes away when it stops being useful.
    pub(crate) fn add_theory_clause(&mut self, lits: &[Lit]) -> ClauseRef {
        let mut lits = lits.to_vec();
        // Two terms of the theory can have the same literal.
        lits.sort_unstable();
        lits.dedup();
        let id = self.new_id();
        self.log(id, crate::proof::Origin::Theory, &lits, &[]);
        // The watched literals must be the last ones to lose their values.
        lits.sort_by_key(|&lit| Reverse(self.level_if_false(lit)));
        if lits.len() < 2 {
            return self.add_short_clause(&lits, id);
        }
        let glue = lits.len() as u32 - 1;
        let clause = self.clauses.add(&lits, true, glue, id);
        self.refs.push(clause);
        self.watch(clause);
        clause
    }

    /// The store only holds clauses with two literals or more. Repeating the
    /// literal keeps the meaning.
    pub(crate) fn add_short_clause(&mut self, lits: &[Lit], id: u32) -> ClauseRef {
        let [lit] = *lits else { panic!("a theory gave an empty clause") };
        let clause = self.clauses.add(&[lit, lit], true, 1, id);
        self.clauses.mark_garbage(clause);
        clause
    }
}

/// What came of looking at a clause.
enum Visit {
    /// Another literal is watched now.
    Moved,
    /// This literal is true.
    Satisfied(Lit),
    /// This literal has to be true.
    Unit(Lit),
    /// All literals are false.
    Conflict,
}
