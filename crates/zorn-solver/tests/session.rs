//! Limits, and definitions that random sessions don't reach.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use zorn_solver::{Answer, Limits, Reason, Solver, Stop};
use zorn_term::{Bits, Evaluator, Op, Sort, Term, Terms, Value};

const STOPPED: fn(Stop) -> Answer = |stop| Answer::Unknown(Reason::Stopped(stop));

/// Asks for the factors of a product of two large primes. That takes very long.
fn hard_question() -> Solver {
    let mut solver = Solver::new();
    let terms = solver.terms_mut();
    let (half, word) = (terms.bit_vec_sort(40), 80);
    let [x, y] = ["x", "y"].map(|name| terms.constant(name, half));
    let [wide_x, wide_y] = [x, y].map(|term| terms.make_indexed(Op::ZeroExtend, &[40], &[term]));
    let product = terms.make(Op::BvMul, &[wide_x, wide_y]);
    let primes = [655_136_624_683, 821_626_242_989].map(|prime| Bits::new(word, prime));
    let number = terms.bits(&primes[0].mul(&primes[1]));
    let one = terms.bits(&Bits::one(40));
    for formula in [
        terms.make(Op::Eq, &[product, number]),
        terms.make(Op::Distinct, &[x, one]),
        terms.make(Op::Distinct, &[y, one]),
    ] {
        solver.assert(formula);
    }
    solver
}

/// What the statistics say about something.
fn count(solver: &Solver, what: &str) -> u64 {
    let statistics = solver.statistics();
    statistics.iter().find(|(name, _)| *name == what).expect("it is counted").1
}

#[test]
fn every_limit_stops_a_hard_question() {
    for threads in [None, Some(3)] {
        let mut solver = hard_question();
        let none = Limits { threads, ..Limits::default() };
        let start = Instant::now();
        let time = Some(Duration::from_millis(100));
        assert_eq!(solver.check(&[], &Limits { time, ..none }), STOPPED(Stop::Time));
        let (before, steps) = (count(&solver, "steps"), Some(20_000));
        assert_eq!(solver.check(&[], &Limits { steps, ..none }), STOPPED(Stop::Steps));
        assert!(count(&solver, "steps") - before >= 20_000, "those of a copy count too");
        assert_eq!(count(&solver, "copies"), if threads.is_some() { 6 } else { 0 });
        let bytes = Some(1 << 20);
        assert_eq!(solver.check(&[], &Limits { bytes, ..none }), STOPPED(Stop::Memory));
        assert!(start.elapsed() < Duration::from_secs(20), "a limit came late");
    }
}

/// Asks for two numbers of 16 bits with a product that wraps around. There are many.
fn question_with_many_models() -> (Solver, [Term; 2]) {
    let mut solver = Solver::new();
    let terms = solver.terms_mut();
    let word = terms.bit_vec_sort(16);
    let [x, y] = ["x", "y"].map(|name| terms.constant(name, word));
    let (product, number) = (terms.make(Op::BvMul, &[x, y]), terms.bits(&Bits::new(16, 0xABCD)));
    for (op, args) in [(Op::Eq, [product, number]), (Op::BvUlt, [x, y])] {
        let formula = solver.terms_mut().make(op, &args);
        solver.assert(formula);
    }
    (solver, [x, y])
}

/// Which model it is depends on which thread is done first, but that isn't a matter of time.
#[test]
fn the_same_number_of_threads_gives_the_same_model() {
    let ask = |threads| {
        let (mut solver, numbers) = question_with_many_models();
        assert_eq!(solver.check(&[], &Limits { threads, ..Limits::default() }), Answer::Sat);
        let mut values = Evaluator::new(solver.terms(), solver.model().expect("a model"));
        (numbers.map(|term| values.value(term)), solver.statistics())
    };
    for threads in [None, Some(2), Some(4)] {
        let first = ask(threads);
        assert!((0..5).all(|_| ask(threads) == first), "{threads:?}");
    }
}

#[test]
fn another_thread_can_cancel_a_question() {
    for threads in [None, Some(3)] {
        let mut solver = hard_question();
        let flag = Arc::new(AtomicBool::new(false));
        let is_over = Arc::clone(&flag);
        solver.set_interrupt(move || is_over.load(Ordering::Relaxed));
        let set_soon = || {
            thread::sleep(Duration::from_millis(100));
            flag.store(true, Ordering::Relaxed);
        };
        let limits = Limits { time: Some(Duration::from_secs(20)), threads, ..Limits::default() };
        thread::scope(|scope| {
            scope.spawn(set_soon);
            assert_eq!(solver.check(&[], &limits), STOPPED(Stop::Cancelled));
        });
        // The session goes on once the flag is cleared.
        flag.store(false, Ordering::Relaxed);
        solver.clear();
        assert_eq!(solver.check(&[], &Limits::default()), Answer::Sat);
    }
}

#[test]
fn a_solver_aside_knows_the_terms_and_can_be_cancelled() {
    let mut solver = hard_question();
    let formulas: Vec<Term> = solver.assertions().collect();
    let ask = |solver: &mut Solver| {
        solver.aside(|other| {
            assert_eq!(other.assertions().len(), 0);
            let first = other.check(&formulas[1..2], &Limits::default());
            (first, other.check(&formulas, &Limits { steps: Some(20_000), ..Limits::default() }))
        })
    };
    assert_eq!(ask(&mut solver), (Answer::Sat, STOPPED(Stop::Steps)));
    solver.set_interrupt(|| true);
    assert_eq!(ask(&mut solver).1, STOPPED(Stop::Cancelled));
    assert!(solver.assertions().eq(formulas) && !solver.terms().is_empty());
}

/// If a product is 12, then functions have to agree on the product and on 12.
fn question_about_functions() -> Solver {
    let mut solver = Solver::new();
    let terms = solver.terms_mut();
    let (word, element) = (terms.bit_vec_sort(4), terms.uninterpreted_sort("U", &[]));
    let [x, y] = ["x", "y"].map(|name| terms.constant(name, word));
    let (product, twelve) = (terms.make(Op::BvMul, &[x, y]), terms.bits(&Bits::new(4, 12)));
    let (is_twelve, yes) = (terms.make(Op::Eq, &[product, twelve]), terms.bool(true));
    let mut differences = Vec::new();
    for (param, result, pair) in [
        (word, word, [product, twelve]),
        (word, element, [product, twelve]),
        (Sort::BOOL, element, [is_twelve, yes]),
    ] {
        let function = terms.declare("f", &[param], result);
        let results = pair.map(|arg| terms.apply(function, &[arg]).unwrap());
        differences.push(terms.make(Op::Distinct, &results));
    }
    let differs = terms.make(Op::Or, &differences);
    solver.assert(is_twelve);
    solver.assert(differs);
    solver
}

#[test]
fn a_question_can_be_stopped_anywhere_and_asked_again() {
    for steps in 0.. {
        let mut solver = question_about_functions();
        let limits = Limits { steps: Some(steps), ..Limits::default() };
        let answer = solver.check(&[], &limits);
        if answer == Answer::Unsat {
            assert!(steps > 100, "{steps}");
            return;
        }
        assert_eq!(answer, STOPPED(Stop::Steps));
        assert_eq!(solver.check(&[], &Limits::default()), Answer::Unsat, "after {steps} steps");
    }
}

/// Formulas that make 80 numbers 1, and what they say about the last one. Each definition
/// only shows once the one before it is known.
fn chain_of_definitions(terms: &mut Terms) -> (Vec<Term>, Term) {
    let word = terms.bit_vec_sort(8);
    let [one, two] = [1, 2].map(|number| terms.bits(&Bits::new(8, number)));
    let mut formulas = Vec::new();
    let mut is_small = terms.bool(true);
    let mut is_one = is_small;
    for place in 0..80 {
        let x = terms.constant(&format!("x{place}"), word);
        let other = terms.constant(&format!("q{place}"), Sort::BOOL);
        is_one = terms.make(Op::Eq, &[x, one]);
        formulas.push(terms.make(Op::Ite, &[is_small, is_one, other]));
        is_small = terms.make(Op::BvUlt, &[x, two]);
    }
    (formulas, is_one)
}

/// The simplifier gives up on so many, and the search has to finish the work.
#[test]
fn long_chains_of_definitions_keep_their_meaning() {
    let mut solver = Solver::new();
    let (formulas, last) = chain_of_definitions(solver.terms_mut());
    formulas.into_iter().for_each(|formula| solver.assert(formula));
    assert_eq!(solver.check(&[], &Limits::default()), Answer::Sat);
    let not_last = solver.terms_mut().make(Op::Not, &[last]);
    assert_eq!(solver.check(&[not_last], &Limits::default()), Answer::Unsat);
    assert_eq!(solver.core().assumptions, [0]);
}

/// `x = f(x)` can't define `x`, but `x = 5` still can, and then there is nothing to search.
#[test]
fn a_constant_can_have_a_definition_after_a_circular_one() {
    let mut solver = Solver::new();
    let terms = solver.terms_mut();
    let word = terms.bit_vec_sort(8);
    let function = terms.declare("f", &[word], word);
    let x = terms.constant("x", word);
    let [three, five] = [3, 5].map(|number| terms.bits(&Bits::new(8, number)));
    let result = terms.apply(function, &[x]).unwrap();
    for formula in [
        terms.make(Op::Eq, &[x, result]),
        terms.make(Op::Eq, &[x, five]),
        terms.make(Op::BvUlt, &[x, three]),
    ] {
        solver.assert(formula);
    }
    assert_eq!(solver.check(&[], &Limits::default()), Answer::Unsat);
    assert!(solver.statistics().contains(&("variables", 0)), "{:?}", solver.statistics());
}

/// Whether `a` holds or not, `x` is 5, and then there is nothing to search.
#[test]
fn what_all_cases_say_is_a_fact() {
    let mut solver = Solver::new();
    let terms = solver.terms_mut();
    let word = terms.bit_vec_sort(8);
    let (x, a) = (terms.constant("x", word), terms.constant("a", Sort::BOOL));
    let [three, five] = [3, 5].map(|number| terms.bits(&Bits::new(8, number)));
    let is_five = terms.make(Op::Eq, &[x, five]);
    for formula in [
        terms.make(Op::Or, &[a, is_five]),
        terms.make(Op::Implies, &[a, is_five]),
        terms.make(Op::BvUlt, &[x, three]),
    ] {
        solver.assert(formula);
    }
    assert_eq!(solver.check(&[], &Limits::default()), Answer::Unsat);
    assert!(solver.statistics().contains(&("variables", 0)), "{:?}", solver.statistics());
}

/// `x` is `y + 1`. That `y` is 3 only shows after this, when `b` is known.
#[test]
fn a_definition_can_name_a_constant_that_is_defined_later() {
    let mut solver = Solver::new();
    let terms = solver.terms_mut();
    let word = terms.bit_vec_sort(8);
    let (x, y) = (terms.constant("x", word), terms.constant("y", word));
    let b = terms.constant("b", Sort::BOOL);
    let [one, three] = [1, 3].map(|number| terms.bits(&Bits::new(8, number)));
    let next = terms.make(Op::BvAdd, &[y, one]);
    let is_three = terms.make(Op::Eq, &[y, three]);
    for formula in [
        terms.make(Op::Eq, &[x, next]),
        terms.make(Op::Or, &[b, is_three]),
        terms.make(Op::Not, &[b]),
    ] {
        solver.assert(formula);
    }
    assert_eq!(solver.check(&[], &Limits::default()), Answer::Sat);
    let x = solver.terms().function(x).unwrap();
    let value = solver.model().unwrap().apply(solver.terms(), x, &[]);
    assert_eq!(value, Value::Bits(Bits::new(8, 4)));
}
