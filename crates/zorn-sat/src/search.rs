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
        if !mem::take(&mut self.is_paused) || self.assumptions != assumptions {
            self.begin(assumptions);
        }
        let answer = self.search(theory, budget);
        self.is_paused = answer == Err(Stop::Pause);
        if answer != Ok(true) && !self.is_paused {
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

    fn begin(&mut self, assumptions: &[Lit]) {
        // After a model, the search goes on from there if the question is still the same.
        if self.eliminated.is_used() || self.assumptions != assumptions {
            self.start_over();
        }
        self.assumptions = assumptions.to_vec();
        self.failed.clear();
        self.stable = false;
        self.phases.target_size = 0;
        self.phases.best_size = 0;
        self.schedule.begin(self.statistics.conflicts);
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
        // The theory may have new terms. It can only give reasons after it has seen what they
        // mean for the values that were kept.
        if self.level() > 0
            && let Some(conflict) = self.ask(theory, budget)?
        {
            self.resolve(conflict, theory);
        }
        loop {
            if self.contradictory {
                return Ok(false);
            }
            if let Some(conflict) = self.propagate_all(theory, budget)? {
                self.resolve(conflict, theory);
                continue;
            }
            self.pay(budget)?;
            if budget.is_pause_due() {
                return Err(Stop::Pause);
            }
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

    pub(crate) fn set_phases(&mut self, phases: NewPhases) {
        let Phases { saved, target, best, target_size, best_size, .. } = &mut self.phases;
        for (value, &best) in saved.iter_mut().zip(best.iter()) {
            *value = match phases {
                NewPhases::Original => INITIAL_PHASE,
                NewPhases::Inverted => -INITIAL_PHASE,
                NewPhases::Flipped => -*value,
                NewPhases::Random if self.random.next() & 1 == 0 => 1,
                NewPhases::Random => -1,
                NewPhases::Best if best == 0 => *value,
                NewPhases::Best => best,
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
pub(crate) enum NewPhases {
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

    impl Solver {
        /// Whether each clause that made a literal true has no other literal that isn't false.
        fn has_good_reasons(&self) -> bool {
            self.trail.iter().all(|&lit| {
                let Some(reason) = self.assigned[lit.var().index()].reason.clause() else {
                    return true;
                };
                let lits = self.clauses.lits(reason);
                lits.iter().all(|&other| other == lit || self.raw_value(other) < 0)
            })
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

    /// A theory with clauses of its own, which it only looks at now and then.
    #[derive(Default)]
    struct Slow {
        clauses: Vec<Vec<Lit>>,
        told: Vec<(Lit, u32)>,
        random: Random,
    }

    impl Slow {
        fn broken(&self) -> Option<&Vec<Lit>> {
            let is_false = |lit: &Lit| self.told.iter().any(|&(told, _)| told == !*lit);
            self.clauses.iter().find(|clause| clause.iter().all(is_false))
        }
    }

    impl Theory for Slow {
        fn assign(&mut self, lit: Lit, level: u32) {
            self.told.push((lit, level));
        }
        fn backtrack(&mut self, level: u32) {
            self.told.retain(|&(_, own)| own <= level);
        }
        fn propagate(&mut self, _: &mut Vec<Lit>, _: &mut Budget) -> Result<(), Halt> {
            if !self.random.next().is_multiple_of(50) {
                return Ok(());
            }
            self.broken().map_or(Ok(()), |clause| Err(Halt::Conflict(clause.clone())))
        }
        fn explain(&mut self, _: Lit) -> Vec<Lit> {
            unreachable!("nothing was implied")
        }
    }

    /// Conflicts far below the current level, long ways back, and clauses that come while
    /// there are values: none of it may hide what follows from a clause.
    #[test]
    fn late_clauses_are_not_overlooked() {
        let mut random = Random::default();
        (0..300).for_each(|round| {
            search_with_late_clauses(if round < 12 { 400 } else { 8 + round / 10 }, &mut random)
        });
    }

    fn random_clause(num_vars: usize, len: usize, random: &mut Random) -> Vec<Lit> {
        let mut lit =
            || Lit::new(Var::new(random.next() as usize % num_vars), random.next() & 1 == 0);
        (0..len).map(|_| lit()).collect()
    }

    fn search_with_late_clauses(num_vars: usize, random: &mut Random) {
        let mut solver = Solver::new();
        for _ in 0..num_vars {
            let var = solver.new_var();
            solver.observe(var);
        }
        let clauses = (0..num_vars * 7 / 4).map(|_| random_clause(num_vars, 3, random)).collect();
        let mut slow = Slow { clauses, ..Slow::default() };
        for step in 1..4000 {
            let conflict = solver.propagate_all(&mut slow, &mut Budget::unlimited());
            if let Some(conflict) = conflict.expect("there is no limit") {
                solver.resolve(conflict, &mut slow);
                continue;
            }
            if solver.contradictory {
                break;
            }
            assert_eq!(solver.overlooked(), None, "in step {step}");
            assert!(solver.has_good_reasons(), "in step {step}");
            match step % 70 {
                0 => _ = solver.add_clause(&random_clause(num_vars, 1, random)),
                rest if rest % 10 == 0 => {
                    solver.add_clause(&random_clause(num_vars, 4, random));
                }
                _ => _ = solver.decide(&mut slow),
            }
        }
    }

    /// A solver that decided its first literal, and then learned that the second one is true.
    fn with_a_late_fact(clauses: &[&[Lit]], decision: Lit, fact: Lit) -> Solver {
        let mut solver = Solver::new();
        (0..4).for_each(|_| _ = solver.new_var());
        clauses.iter().for_each(|clause| _ = solver.add_clause(clause));
        assert_eq!(find_conflict(&mut solver), None);
        solver.new_level();
        solver.assign(decision, crate::solver::Reason::NONE);
        solver.add_clause(&[fact]);
        assert_eq!(find_conflict(&mut solver), None);
        assert_eq!((solver.level(), solver.raw_value(fact)), (1, 1));
        solver
    }

    #[test]
    fn a_fact_that_comes_back_doesnt_make_a_clause_forcing() {
        let [first, fact, last] = [0, 1, 2].map(|index| Var::new(index).positive());
        let mut solver = with_a_late_fact(&[&[first, !last]], !first, fact);
        // All three are false. On level 0, only the one in the middle is.
        solver.add_clause(&[first, !fact, last]);
        assert_eq!((solver.level(), solver.raw_value(fact)), (0, 1));
        assert_eq!(solver.raw_value(first), 0);
    }

    #[test]
    fn a_conflict_with_a_fact_that_comes_back_is_found_again() {
        let [other, fact, known] = [0, 1, 2].map(|index| Var::new(index).positive());
        let mut solver = with_a_late_fact(&[&[known]], other, fact);
        let conflict = solver.add_theory_clause(&[!fact, !known]);
        solver.resolve(conflict, &mut NoTheory);
        assert!(solver.contradictory || find_conflict(&mut solver).is_some());
    }

    #[test]
    fn late_clauses_that_disagree_are_a_conflict_far_below() {
        let mut solver = Solver::new();
        let lits: Vec<Lit> = (0..1000).map(|_| solver.new_var().positive()).collect();
        for &lit in &lits[1..] {
            solver.new_level();
            solver.assign(lit, crate::solver::Reason::NONE);
        }
        // The first clause for each value is the one that counts. Going back to the others would
        // take a step for each of them.
        for (lit, first) in [(lits[0], 1), (!lits[0], 2)] {
            for place in (first..1000).step_by(100) {
                solver.add_clause(&[lit, !lits[place]]);
            }
        }
        let mut steps = 0;
        while let Some(conflict) = find_conflict(&mut solver) {
            solver.resolve(conflict, &mut NoTheory);
            steps += 1;
        }
        assert!(steps < 5, "the search went back in {steps} steps");
        assert_eq!((solver.level(), solver.raw_value(lits[2])), (1, -1));
    }

    /// A theory that only counts levels, as those do that take their steps back.
    #[derive(Default)]
    struct Count(u32);

    impl Theory for Count {
        fn assign(&mut self, _: Lit, level: u32) {
            assert!(self.0 <= level, "level {} is gone, and nobody said so", self.0);
            self.0 = level;
        }
        fn backtrack(&mut self, level: u32) {
            self.0 = self.0.min(level);
        }
        fn propagate(&mut self, _: &mut Vec<Lit>, _: &mut Budget) -> Result<(), Halt> {
            Ok(())
        }
        fn explain(&mut self, _: Lit) -> Vec<Lit> {
            unreachable!("nothing was implied")
        }
    }

    #[test]
    fn a_theory_hears_that_an_empty_level_is_gone() {
        let mut solver = Solver::new();
        let [first, last, late] = [(); 3].map(|()| {
            let var = solver.new_var();
            solver.observe(var);
            var.positive()
        });
        let mut count = Count::default();
        let mut ask = |solver: &mut Solver| {
            assert_eq!(solver.ask(&mut count, &mut Budget::unlimited()), Ok(None));
        };
        solver.choose(first);
        solver.new_level();
        solver.choose(last);
        ask(&mut solver);
        solver.backtrack(2);
        ask(&mut solver);
        solver.backtrack(1);
        solver.assign(late, crate::solver::Reason::NONE);
        ask(&mut solver);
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
