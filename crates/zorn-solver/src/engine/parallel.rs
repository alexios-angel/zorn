//! Several searches for the same answer at once.
//!
//! A question first runs alone, because most have an answer before another thread is worth its
//! start. Then copies of the engine go on, each in its own way. After the same number of steps
//! all wait for each other, and tell what they learned (Hamadi, Jabbour, Piette and Sais,
//! "Deterministic Parallel DPLL", JSAT 2011). The answer is that of the copy that needed the
//! fewest steps. So the clock makes no difference to it.

use std::mem;
use std::panic::resume_unwind;
use std::thread::{Builder, ScopedJoinHandle, scope};

use zorn_bv::Circuits;
use zorn_proof::Context;
use zorn_rewrite::Rewriter;
use zorn_sat::{Budget, Lit, Stop};
use zorn_term::Terms;

use super::Engine;
use crate::answer::Reason;

/// How many steps a question runs alone. Tests ask small questions, so they split them early.
const STEPS_ALONE: u64 = if cfg!(debug_assertions) { 10 } else { 2_000_000 };

/// How many steps the copies take between two meetings.
const STEPS_BETWEEN: u64 = if cfg!(debug_assertions) { 100 } else { 2_000_000 };

/// The first thread of a program usually has a stack of this size, and others a smaller one.
const STACK: usize = 8 << 20;

/// What a search found, or why it ended without an answer. A search that only takes a pause has
/// nothing.
type Found = Option<Result<bool, Reason>>;

/// One of the searches.
struct Copy {
    engine: Engine<Circuits>,
    terms: Terms,
    rewriter: Rewriter,
    budget: Budget,
}

impl Copy {
    /// Search until the next meeting.
    fn run(&mut self, assumptions: &[Lit]) -> Found {
        let Copy { engine, terms, rewriter, budget } = self;
        let found =
            engine.search_for(&mut Context { terms, rewriter, budget }, assumptions, STEPS_BETWEEN);
        if let Some(Ok(_)) = found {
            self.budget.done();
        }
        found
    }
}

impl Engine<Circuits> {
    /// Is there a model in which these literals are true?
    pub(crate) fn solve(
        &mut self,
        cx: &mut Context<'_>,
        assumptions: &[Lit],
    ) -> Result<bool, Reason> {
        // One of the searches can ask another engine something. That has no pauses.
        let pause = cx.budget.set_pause(None);
        let found = if cx.budget.threads() == 1 {
            self.search(cx, assumptions)
        } else {
            let found = self.search_for(cx, assumptions, STEPS_ALONE);
            found.unwrap_or_else(|| self.search_together(cx, assumptions))
        };
        cx.budget.set_pause(pause);
        found
    }

    /// Search until there is an answer, or a pause after so many steps.
    fn search_for(&mut self, cx: &mut Context<'_>, assumptions: &[Lit], steps: u64) -> Found {
        let end = cx.budget.steps() + steps;
        cx.budget.set_pause(Some(end));
        let found = self.search(cx, assumptions);
        cx.budget.set_pause(None);
        Some(found).filter(|found| *found != Err(Reason::Stopped(Stop::Pause)))
    }

    /// Go on with copies of this engine. In the end, this is the one that has the answer.
    fn search_together(
        &mut self,
        cx: &mut Context<'_>,
        assumptions: &[Lit],
    ) -> Result<bool, Reason> {
        let mut copies = self.split(cx);
        let (last, answer) = loop {
            let found = run_all(&mut copies, assumptions);
            if let Some(end) = end(&copies, &found) {
                break end;
            }
            // Those that have no more memory drop out, or that met something unsupported.
            let mut found = found.into_iter();
            copies.retain(|_| found.next() == Some(None));
            tell_news(&mut copies);
        };
        let Copy { engine, terms, rewriter, budget } = copies.swap_remove(last);
        (*self, *cx.terms, *cx.rewriter) = (engine, terms, rewriter);
        self.sat.vary(0);
        cx.budget.use_steps_of(&budget);
        answer
    }

    /// Copies of this engine, which is empty afterwards.
    fn split(&mut self, cx: &mut Context<'_>) -> Vec<Copy> {
        self.sat.expect_copies();
        let mut budgets = cx.budget.split(self.bytes() + cx.terms.bytes());
        self.num_copies += budgets.len() as u64;
        let first = Copy {
            engine: mem::take(self),
            terms: mem::take(cx.terms),
            rewriter: mem::take(cx.rewriter),
            budget: budgets.remove(0),
        };
        let mut copies = vec![first];
        for budget in budgets {
            // The rewriter only remembers what it did, to save time.
            let (engine, terms) = (copies[0].engine.clone(), copies[0].terms.clone());
            let mut copy = Copy { engine, terms, rewriter: Rewriter::new(), budget };
            copy.engine.sat.vary(copies.len());
            copies.push(copy);
        }
        copies
    }
}

/// Let all copies search at the same time.
fn run_all(copies: &mut [Copy], assumptions: &[Lit]) -> Vec<Found> {
    scope(|scope| {
        let [first, others @ ..] = copies else { unreachable!("there is at least one") };
        let start = |copy| {
            let thread = Builder::new().stack_size(STACK);
            thread.spawn_scoped(scope, || Copy::run(copy, assumptions)).expect("a thread can start")
        };
        let threads: Vec<ScopedJoinHandle<'_, Found>> = others.iter_mut().map(start).collect();
        let mut found = vec![first.run(assumptions)];
        found
            .extend(threads.into_iter().map(|one| one.join().unwrap_or_else(|e| resume_unwind(e))));
        found
    })
}

/// If the search is over, the copy that ends it and what it found.
fn end(copies: &[Copy], found: &[Found]) -> Option<(usize, Result<bool, Reason>)> {
    let pairs = || found.iter().enumerate().filter_map(|(place, one)| Some((place, one.clone()?)));
    let answers = pairs().filter(|(_, found)| found.is_ok());
    let is_limit = |reason: &Reason| {
        matches!(reason, Reason::Stopped(Stop::Steps | Stop::Time | Stop::Cancelled))
    };
    let first = answers.min_by_key(|&(place, _)| copies[place].budget.steps());
    let limit = || pairs().find(|(_, found)| found.as_ref().is_err_and(is_limit));
    // If all have dropped out, the first one says why.
    let none = || pairs().next().filter(|_| found.iter().all(Option::is_some));
    first.or_else(limit).or_else(none)
}

/// Let every copy learn what the others found out. Each has instances of quantifiers of its own,
/// and what follows from them would be missing in a proof that another copy gives. So with
/// quantifiers, nobody hears anything.
fn tell_news(copies: &mut [Copy]) {
    let news: Vec<Vec<Vec<Lit>>> =
        copies.iter_mut().map(|copy| copy.engine.sat.take_news()).collect();
    if copies.iter().any(|copy| !copy.engine.quantifiers.is_empty()) {
        return;
    }
    for (number, copy) in copies.iter_mut().enumerate() {
        let others = news.iter().enumerate().filter(|&(other, _)| other != number);
        copy.engine.sat.hear(others.flat_map(|(_, clauses)| clauses));
    }
}

#[cfg(test)]
mod tests {
    use zorn_term::{Bits, Op, Term};

    use super::*;

    /// Asks for two factors of a prime number with 32 bits, which are smaller than 2^16.
    fn factors(terms: &mut Terms) -> Term {
        let half = terms.bit_vec_sort(16);
        let [x, y] = ["x", "y"].map(|name| {
            let factor = terms.constant(name, half);
            terms.make_indexed(Op::ZeroExtend, &[16], &[factor])
        });
        let product = terms.make(Op::BvMul, &[x, y]);
        let number = terms.bits(&Bits::new(32, 3_999_999_979));
        terms.make(Op::Eq, &[product, number])
    }

    /// Three copies of a search. As in a real one, its first steps remove most variables.
    fn copies_of_a_search() -> Vec<Copy> {
        let (mut terms, mut rewriter) = (Terms::new(), Rewriter::new());
        let mut budget = Budget::unlimited().with_threads(3);
        let formula = factors(&mut terms);
        let formula = rewriter.rewrite(&mut terms, formula);
        let cx = &mut Context { terms: &mut terms, rewriter: &mut rewriter, budget: &mut budget };
        let mut engine = Engine::<Circuits>::default();
        engine.assert(cx, formula, None).unwrap();
        cx.budget.set_pause(Some(100_000));
        assert_eq!(engine.search(cx, &[]), Err(Reason::Stopped(Stop::Pause)));
        cx.budget.set_pause(None);
        engine.split(cx)
    }

    /// The conflicts of each copy after some meetings, and how many clauses it heard.
    fn work_after(meetings: usize, copies: &mut [Copy]) -> Vec<(u64, u64)> {
        for _ in 0..meetings {
            run_all(copies, &[]);
            tell_news(copies);
        }
        let work = copies.iter().map(|copy| copy.engine.sat.statistics());
        work.map(|one| (one.conflicts, one.shared)).collect()
    }

    #[test]
    fn each_copy_searches_in_its_own_way_and_hears_the_others() {
        let mut copies = copies_of_a_search();
        let work = work_after(200, &mut copies);
        // The last one only goes another way once the first one changes its mode.
        assert!(work[0].0 != work[1].0 && work[1].0 != work[2].0, "{work:?}");
        assert!(work.iter().all(|&(_, heard)| heard > 0), "{work:?}");
        let alone = work_after(200, &mut copies[..1]);
        assert!(alone[0].0 > work[0].0, "it goes on: {alone:?}");
        assert_eq!(alone[0].1, work[0].1, "nobody hears what it said itself");
    }

    #[test]
    fn the_engine_with_the_answer_heard_the_others() {
        let Copy { mut engine, mut terms, mut rewriter, .. } = copies_of_a_search().remove(0);
        let mut budget = Budget::unlimited().with_threads(3).with_steps(2_000_000);
        let cx = &mut Context { terms: &mut terms, rewriter: &mut rewriter, budget: &mut budget };
        assert_eq!(engine.search_together(cx, &[]), Err(Reason::Stopped(Stop::Steps)));
        assert!(engine.sat.statistics().shared > 0);
        assert!(budget.steps() >= 2_000_000, "those of a copy count too");
    }

    #[test]
    fn a_question_in_between_has_no_pause_and_keeps_it() {
        let (mut terms, mut rewriter) = (Terms::new(), Rewriter::new());
        let mut budget = Budget::unlimited();
        budget.set_pause(Some(0));
        let cx = &mut Context { terms: &mut terms, rewriter: &mut rewriter, budget: &mut budget };
        assert_eq!(Engine::<Circuits>::default().solve(cx, &[]), Ok(true));
        assert_eq!(budget.set_pause(None), Some(0));
    }

    /// A copy without a question that took so many steps.
    fn copy_after(steps: u64) -> Copy {
        let mut budget = Budget::unlimited();
        budget.spend(steps, || 0).unwrap();
        let (terms, rewriter) = (Terms::new(), Rewriter::new());
        Copy { engine: Engine::default(), terms, rewriter, budget }
    }

    #[test]
    fn the_shortest_search_has_the_answer() {
        let copies = [30, 10, 20].map(copy_after);
        let is_end = |found: [Found; 3]| end(&copies, &found);
        let stopped = |stop| Err(Reason::Stopped(stop));
        let (limit, no_room) = (|| stopped(Stop::Steps), || Some(stopped(Stop::Memory)));
        assert_eq!(is_end([Some(Ok(true)), None, Some(Ok(false))]), Some((2, Ok(false))));
        assert_eq!(is_end([Some(limit()), None, Some(Ok(true))]), Some((2, Ok(true))));
        assert_eq!(is_end([None, Some(limit()), None]), Some((1, limit())));
        // The others go on without one that has no more memory.
        assert_eq!(is_end([None, no_room(), None]), None);
        assert_eq!(is_end([no_room(), no_room(), no_room()]), Some((0, stopped(Stop::Memory))));
    }
}
