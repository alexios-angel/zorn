//! What copies of one solver tell each other.
//!
//! Several copies look for the same answer in different ways, and each tells the others the
//! best clauses that it learned (Hamadi, Jabbour and Sais, "ManySAT: a Parallel SAT Solver",
//! JSAT 2009). A variable that came after the copies were made means something else in each of
//! them, so clauses about such variables stay where they are.

use std::mem;

use crate::lit::Lit;
use crate::random::Random;
use crate::search::NewPhases;
use crate::solver::Solver;

/// Clauses with a higher glue than this are too weak to tell.
const MAX_GLUE: u32 = 4;

/// A copy keeps what others found as long as a clause of its own with this glue.
const GLUE_OF_NEWS: u32 = 2;

/// How many literals a copy tells between two meetings. HordeSat takes 1500 (Balyo, Sanders and
/// Sinz, SAT 2015), but it has many more copies.
const MAX_LITERALS: usize = 6000;

/// Learned clauses that the other copies should know.
#[derive(Clone, Default)]
pub(crate) struct News {
    /// All copies have the variables before this one. Without copies there are none.
    num_vars: usize,
    clauses: Vec<Vec<Lit>>,
    num_literals: usize,
}

impl News {
    /// Remember a clause that was just learned, if the others can use it.
    pub(crate) fn add(&mut self, clause: &[Lit], glue: u32) {
        let is_known = |lit: &Lit| lit.var().index() < self.num_vars;
        if glue <= MAX_GLUE
            && self.num_literals + clause.len() <= MAX_LITERALS
            && clause.iter().all(is_known)
        {
            self.num_literals += clause.len();
            self.clauses.push(clause.to_vec());
        }
    }
}

impl Solver {
    /// Collect what copies of this solver should know. They are made next.
    pub fn expect_copies(&mut self) {
        assert!(self.proof.is_none(), "a proof can't use what others learned");
        self.news = News { num_vars: self.num_vars(), ..News::default() };
    }

    /// The clauses for the other copies that are new since the last call.
    pub fn take_news(&mut self) -> Vec<Vec<Lit>> {
        self.news.num_literals = 0;
        mem::take(&mut self.news.clauses)
    }

    /// Learn clauses that other copies found. Without any, the search goes on where it is. So it
    /// can't happen that all start again and again, and never have the time for something new.
    pub fn hear<'a>(&mut self, clauses: impl IntoIterator<Item = &'a Vec<Lit>>) {
        let mut clauses = clauses.into_iter().peekable();
        if clauses.peek().is_none() {
            return;
        }
        self.backtrack(0);
        for clause in clauses {
            let is_gone = |lit: &Lit| self.eliminated.contains(lit.var());
            if self.contradictory || clause.iter().any(is_gone) {
                continue;
            }
            let id = self.new_id();
            if let Some((clause, _)) = self.simplify(clause, id) {
                self.install(&clause, true, GLUE_OF_NEWS, id);
                self.statistics.shared += 1;
            }
        }
    }

    /// Search in another way than the other copies. Each one has a number, and the first one
    /// goes on in the usual way.
    pub fn vary(&mut self, number: usize) {
        self.schedule.only_stable = (number > 0).then_some(number % 2 == 1);
        if number > 0 {
            self.random = Random::new(number as u64);
            self.set_phases([NewPhases::Random, NewPhases::Best, NewPhases::Original][number % 3]);
            self.is_paused = false;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::{Budget, Stop};
    use crate::lit::Var;
    use crate::search::Outcome;
    use crate::theory::NoTheory;

    fn random_clause(num_vars: usize, random: &mut Random) -> Vec<Lit> {
        let mut lit =
            || Lit::new(Var::new(random.next() as usize % num_vars), random.next() & 1 == 0);
        (0..3).map(|_| lit()).collect()
    }

    fn solver_for(num_vars: usize, clauses: &[Vec<Lit>]) -> Solver {
        let mut solver = Solver::new();
        (0..num_vars).for_each(|_| _ = solver.new_var());
        clauses.iter().for_each(|clause| _ = solver.add_clause(clause));
        solver
    }

    fn answer(solver: &mut Solver, assumptions: &[Lit]) -> Outcome {
        solver.solve(assumptions, &mut NoTheory, &mut Budget::unlimited())
    }

    /// The answer, if there is one after so many steps.
    fn answer_soon(solver: &mut Solver, steps: u64) -> Option<Outcome> {
        let mut budget = Budget::unlimited();
        budget.set_pause(Some(steps));
        let outcome = solver.solve(&[], &mut NoTheory, &mut budget);
        Some(outcome).filter(|&outcome| outcome != Outcome::Unknown(Stop::Pause))
    }

    /// Three copies that meet after a few steps, until one has an answer. Everything that they
    /// tell has to follow from the clauses.
    fn answer_together(mut solver: Solver, clauses: &[Vec<Lit>]) -> Outcome {
        let num_vars = solver.num_vars();
        solver.expect_copies();
        let mut copies = [solver.clone(), solver.clone(), solver];
        copies.iter_mut().enumerate().for_each(|(number, copy)| copy.vary(number));
        loop {
            if let Some(found) = copies.iter_mut().find_map(|copy| answer_soon(copy, 50)) {
                return found;
            }
            let news: Vec<Vec<Lit>> = copies.iter_mut().flat_map(Solver::take_news).collect();
            for clause in &news {
                let denied: Vec<Lit> = clause.iter().map(|&lit| !lit).collect();
                let outcome = answer(&mut solver_for(num_vars, clauses), &denied);
                assert_eq!(outcome, Outcome::Unsat, "{clause:?} doesn't follow");
            }
            copies.iter_mut().for_each(|copy| copy.hear(&news));
        }
    }

    #[test]
    fn copies_give_the_same_answer_together() {
        let mut random = Random::default();
        let mut counts = [0, 0];
        for round in 0..60 {
            let num_vars = 20 + round;
            let clauses: Vec<Vec<Lit>> =
                (0..num_vars * 21 / 5).map(|_| random_clause(num_vars, &mut random)).collect();
            let solver = solver_for(num_vars, &clauses);
            let expected = answer(&mut solver.clone(), &[]);
            assert_eq!(answer_together(solver, &clauses), expected);
            counts[usize::from(expected == Outcome::Sat)] += 1;
        }
        assert!(counts.iter().all(|&count| count > 10), "both answers are common: {counts:?}");
    }

    #[test]
    fn only_good_clauses_are_told() {
        let mut solver = solver_for(100, &[]);
        let clause = |len| -> Vec<Lit> { (0..len).map(|var| Var::new(var).positive()).collect() };
        solver.news.add(&clause(3), 1);
        assert_eq!(solver.take_news().len(), 0, "there are no copies");
        solver.expect_copies();
        solver.news.add(&clause(3), MAX_GLUE);
        solver.news.add(&clause(4), MAX_GLUE + 1);
        solver.news.add(&clause(101), 1);
        assert_eq!(solver.take_news(), [clause(3)], "the others don't have a variable 100");
        (0..1000).for_each(|_| solver.news.add(&clause(100), 1));
        assert_eq!(solver.take_news().len(), MAX_LITERALS / 100);
        solver.news.add(&clause(3), 1);
        assert_eq!(solver.take_news().len(), 1, "the count starts again");
    }

    #[test]
    fn only_the_first_copy_searches_as_usual() {
        let mut solver = Solver::new();
        let modes = [1, 2, 0].map(|number| {
            solver.vary(number);
            solver.schedule.only_stable
        });
        assert_eq!(modes, [Some(true), Some(false), None]);
    }

    #[test]
    fn a_pause_changes_nothing() {
        let mut random = Random::default();
        let clauses: Vec<Vec<Lit>> = (0..500).map(|_| random_clause(120, &mut random)).collect();
        let mut solver = solver_for(120, &clauses);
        let (mut with_pauses, mut pauses) = (solver.clone(), 0);
        let expected = answer(&mut solver, &[]);
        let found = loop {
            if let Some(found) = answer_soon(&mut with_pauses, 1000) {
                break found;
            }
            // The others have nothing to say.
            with_pauses.hear(&[]);
            pauses += 1;
        };
        assert!(pauses > 10, "there were {pauses} pauses");
        assert_eq!(found, expected);
        assert_eq!(with_pauses.statistics().conflicts, solver.statistics().conflicts);
    }

    #[test]
    fn another_question_doesnt_go_on_from_a_pause() {
        let mut random = Random::default();
        let clauses: Vec<Vec<Lit>> = (0..500).map(|_| random_clause(120, &mut random)).collect();
        let mut solver = solver_for(120, &clauses);
        let mut counts = [0, 0];
        for _ in 0..40 {
            let assumptions = random_clause(120, &mut random);
            let expected = answer(&mut solver_for(120, &clauses), &assumptions);
            let is_paused = answer_soon(&mut solver, 10).is_none();
            assert_eq!(answer(&mut solver, &assumptions), expected, "{assumptions:?}");
            counts[usize::from(expected == Outcome::Sat)] += u32::from(is_paused);
        }
        assert!(counts.iter().all(|&count| count > 5), "both answers are common: {counts:?}");
    }
}
