//! The main loop: decide, propagate, learn, and now and then restart or tidy up.

use std::mem;

use crate::budget::{Budget, Stop};
use crate::lit::{Lit, Var};
use crate::solver::{INITIAL_PHASE, Phases, Reason, Solver};
use crate::theory::Theory;

/// The answer to a question.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Outcome {
    /// There is a model. [`Solver::value`] reads it.
    Sat,
    /// There is no model. [`Solver::failed`] says which assumptions matter.
    Unsat,
    /// A limit was reached first.
    Unknown(Stop),
}

impl Solver {
    /// Is there a model of all clauses in which the assumptions are true?
    pub fn solve(
        &mut self,
        assumptions: &[Lit],
        theory: &mut impl Theory,
        budget: &mut Budget,
    ) -> Outcome {
        self.start_over();
        self.assumptions = assumptions.to_vec();
        self.failed.clear();
        self.stable = false;
        self.phases.target_size = 0;
        self.phases.best_size = 0;
        self.schedule.begin(self.statistics.conflicts);
        let answer = self.search(theory, budget);
        if answer != Ok(true) {
            self.backtrack(0);
        }
        match answer {
            Ok(true) => {
                self.extend_model();
                Outcome::Sat
            }
            Ok(false) => Outcome::Unsat,
            Err(stop) => Outcome::Unknown(stop),
        }
    }

    /// The literal's value in the model, right after [`Outcome::Sat`]. There is
    /// none if the question doesn't depend on it.
    pub fn value(&self, lit: Lit) -> Option<bool> {
        match self.raw_value(lit) + self.eliminated.value(lit) {
            0 => None,
            value => Some(value > 0),
        }
    }

    /// The assumptions that can't be true together, after [`Outcome::Unsat`]. If
    /// there are none, the clauses alone have no model.
    pub fn failed(&self) -> &[Lit] {
        &self.failed
    }

    /// The number of the proof's last clause, after [`Outcome::Unsat`]: it says
    /// that one of the failed assumptions is false. There is none if a literal
    /// and its negation were both assumed.
    pub fn failed_clause(&self) -> Option<u32> {
        self.failed_id
    }

    fn search(&mut self, theory: &mut impl Theory, budget: &mut Budget) -> Result<bool, Stop> {
        loop {
            if self.contradictory {
                return Ok(false);
            }
            if let Some(conflict) = self.propagate_all(theory, budget)? {
                self.resolve(conflict, theory);
                continue;
            }
            self.pay(budget)?;
            if self.restarting() {
                self.restart();
            } else if self.statistics.conflicts > self.schedule.rephase {
                self.rephase();
            } else if self.statistics.conflicts >= self.schedule.eliminate {
                self.eliminate();
            } else if self.statistics.conflicts >= self.schedule.reduce {
                self.reduce();
            } else if let Some(answer) = self.decide(theory) {
                return Ok(answer);
            }
        }
    }

    /// Count the work since the last time, and stop if a limit was reached.
    pub(crate) fn pay(&mut self, budget: &mut Budget) -> Result<(), Stop> {
        let ticks = mem::take(&mut self.ticks);
        self.schedule.ticks[usize::from(self.stable)] += ticks;
        budget.spend(ticks, || self.bytes())
    }

    /// Give one more literal a value. Returns the answer if none is left.
    fn decide(&mut self, theory: &mut impl Theory) -> Option<bool> {
        while let Some(&lit) = self.assumptions.get(self.level() as usize) {
            match self.raw_value(lit) {
                0 => {
                    self.choose(lit);
                    return None;
                }
                // Assumptions keep their level, even without anything to do.
                1 => self.new_level(),
                _ => {
                    self.blame(lit, theory);
                    return Some(false);
                }
            }
        }
        let Some(var) = self.next_variable() else { return Some(true) };
        self.statistics.decisions += 1;
        let value = theory.guess(var).unwrap_or_else(|| self.phase(var) > 0);
        self.choose(Lit::new(var, value));
        None
    }

    fn choose(&mut self, lit: Lit) {
        self.ticks += 1;
        self.new_level();
        self.put_on_trail(lit, Reason::NONE);
    }

    /// The variable to decide next. There is none if all relevant ones have a
    /// value.
    fn next_variable(&mut self) -> Option<Var> {
        let (values, relevant, eliminated) = (&self.values, &self.relevant, &self.eliminated);
        let is_free = |var: Var| values[var.positive().index()] == 0 && !eliminated.contains(var);
        if self.stable {
            self.heap.highest(|var| relevant[var.index()] && is_free(var))
        } else {
            // All relevant variables come before the first one that isn't.
            self.queue.newest(is_free).filter(|var| relevant[var.index()])
        }
    }

    fn phase(&self, var: Var) -> i8 {
        match self.phases.target[var.index()] {
            target if target != 0 && self.stable => target,
            _ => self.phases.saved[var.index()],
        }
    }

    fn restarting(&mut self) -> bool {
        if (self.level() as usize) < self.assumptions.len() + 2 {
            return false;
        }
        let conflicts = self.statistics.conflicts;
        if self.schedule.switch_mode(self.stable, conflicts) {
            self.stable = !self.stable;
        }
        if self.stable {
            return self.schedule.reluctant.take();
        }
        conflicts > self.schedule.restart && self.schedule.glue_is_high()
    }

    fn restart(&mut self) {
        self.statistics.restarts += 1;
        let level = self.level_to_keep();
        self.backtrack(level);
        self.schedule.restarted(self.statistics.conflicts);
    }

    /// The search would make the first decisions again after a restart, so they
    /// can stay (Van der Tak, Ramos and Heule, "Reusing the Assignment Trail in
    /// CDCL Solvers", 2011).
    fn level_to_keep(&mut self) -> u32 {
        let mut level = self.assumptions.len() as u32;
        let Some(next) = self.next_variable() else { return level };
        while level < self.level() {
            let decision = self.trail[self.levels[level as usize].start as usize].var();
            let comes_first = if self.stable {
                self.heap.score(decision) >= self.heap.score(next)
            } else {
                self.queue.stamp(decision) >= self.queue.stamp(next)
            };
            if !comes_first {
                break;
            }
            level += 1;
        }
        level
    }

    /// Keep the values from the largest part of a trail without a conflict.
    pub(crate) fn remember_phases(&mut self) {
        let Phases { target, best, target_size, best_size, without_conflict, .. } =
            &mut self.phases;
        let size = (*without_conflict).min(self.trail.len());
        for (values, largest) in [(target, target_size), (best, best_size)] {
            if size > *largest {
                *largest = size;
                for lit in &self.trail[..size] {
                    values[lit.var().index()] = if lit.is_positive() { 1 } else { -1 };
                }
            }
        }
    }

    /// Give decisions other values to start from, so that the search doesn't stay
    /// in one corner. The order is CaDiCaL's.
    fn rephase(&mut self) {
        self.backtrack(0);
        let count = self.schedule.rephased[usize::from(self.stable)];
        let phases = match (self.stable, count) {
            (true, 0) | (false, 0) => NewPhases::Original,
            (true, 1) => NewPhases::Inverted,
            (true, _) => {
                [NewPhases::Best, NewPhases::Original, NewPhases::Best, NewPhases::Inverted]
                    [(count as usize - 2) % 4]
            }
            (false, _) => [NewPhases::Random, NewPhases::Best, NewPhases::Flipped, NewPhases::Best]
                [(count as usize - 1) % 4],
        };
        self.set_phases(phases);
        self.schedule.rephased(self.stable, self.statistics.conflicts);
    }

    fn set_phases(&mut self, phases: NewPhases) {
        let Phases { saved, target, best, target_size, best_size, .. } = &mut self.phases;
        for (value, &best) in saved.iter_mut().zip(best.iter()) {
            *value = match phases {
                NewPhases::Original => INITIAL_PHASE,
                NewPhases::Inverted => -INITIAL_PHASE,
                NewPhases::Flipped => -*value,
                NewPhases::Random => {
                    if self.random.next() & 1 == 0 {
                        1
                    } else {
                        -1
                    }
                }
                NewPhases::Best => {
                    if best == 0 {
                        *value
                    } else {
                        best
                    }
                }
            };
        }
        target.copy_from_slice(saved);
        *target_size = 0;
        if phases == NewPhases::Best {
            *best_size = 0;
        }
    }
}

/// Where the values for the next decisions come from.
#[derive(Clone, Copy, PartialEq, Eq)]
enum NewPhases {
    Original,
    Inverted,
    Flipped,
    Random,
    Best,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::random::Random;
    use crate::theory::{Halt, NoTheory};

    impl Solver {
        /// A clause that should have implied a literal, or that has only false ones.
        fn overlooked(&self) -> Option<Vec<Lit>> {
            let is_overlooked = |lits: &&[Lit]| {
                let count =
                    |value| lits.iter().filter(|&&lit| self.raw_value(lit) == value).count();
                count(1) == 0 && count(0) < 2
            };
            self.refs
                .iter()
                .map(|&clause| self.clauses.lits(clause))
                .find(is_overlooked)
                .map(Into::into)
        }
    }

    fn find_conflict(solver: &mut Solver) -> Option<crate::clause::ClauseRef> {
        solver.propagate_all(&mut NoTheory, &mut Budget::unlimited()).expect("there is no limit")
    }

    #[test]
    fn propagation_overlooks_nothing() {
        let mut random = Random::default();
        for _ in 0..20 {
            let mut solver = Solver::new();
            let vars: Vec<Var> = (0..60).map(|_| solver.new_var()).collect();
            for _ in 0..250 {
                let mut lit =
                    || Lit::new(vars[random.next() as usize % 60], random.next() & 1 == 0);
                solver.add_clause(&[lit(), lit(), lit()]);
            }
            for step in 1.. {
                if let Some(conflict) = find_conflict(&mut solver) {
                    solver.resolve(conflict, &mut NoTheory);
                    continue;
                }
                if solver.contradictory {
                    break;
                }
                assert_eq!(solver.overlooked(), None);
                if step % 500 == 0 {
                    solver.reduce();
                } else if step % 40 == 0 {
                    solver.restart();
                } else if solver.decide(&mut NoTheory).is_some() {
                    break;
                }
            }
        }
    }

    /// A theory that only wants all variables to have one value.
    struct Wish(bool);

    impl Theory for Wish {
        fn assign(&mut self, _: Lit, _: u32) {}
        fn backtrack(&mut self, _: u32) {}
        fn propagate(&mut self, _: &mut Vec<Lit>, _: &mut Budget) -> Result<(), Halt> {
            Ok(())
        }
        fn explain(&mut self, _: Lit) -> Vec<Lit> {
            unreachable!("nothing was implied")
        }
        fn guess(&self, _: Var) -> Option<bool> {
            Some(self.0)
        }
    }

    #[test]
    fn a_theory_guesses_values() {
        for wish in [false, true] {
            let mut solver = Solver::new();
            let var = solver.new_var();
            assert_eq!(solver.decide(&mut Wish(wish)), None);
            assert_eq!(solver.raw_value(var.positive()) > 0, wish);
        }
    }
}
