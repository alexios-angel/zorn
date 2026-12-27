//! How long the small parts take. Run `cargo bench` before and after a change to one.

// The macro makes a function that has no comment.
#![allow(missing_docs)]

use std::hint::black_box;

use criterion::{BatchSize, Criterion, criterion_group, criterion_main};
use zorn_bv::Circuits;
use zorn_sat::{Budget, Lit, NoTheory, Outcome, Var};
use zorn_smtlib::{Command, Reader, Script};
use zorn_solver::{Answer, Limits, Solver};
use zorn_term::{Bits, Op, Term, Terms};

/// A store of terms and the formulas of a script.
fn read(text: &str) -> (Terms, Vec<Term>) {
    let (mut reader, mut script) = (Reader::new(text.as_bytes()), Script::new());
    let (mut terms, mut formulas) = (Terms::new(), Vec::new());
    while let Some(chunk) = reader.next_chunk().expect("the text can be read") {
        if let Command::Assert { formula, .. } = script.command(&mut terms, &chunk).expect("valid")
        {
            formulas.push(formula);
        }
    }
    (terms, formulas)
}

/// What a tool for machine code asserts: registers that change step by step, and memory.
fn machine_code(steps: usize) -> String {
    let mut text = String::from(
        "(declare-const r0 (_ BitVec 32)) (declare-const m (Array (_ BitVec 32) (_ BitVec 8)))",
    );
    for step in 0..steps {
        let next = step + 1;
        text += &format!(
            "(declare-const r{next} (_ BitVec 32))
             (assert (= r{next} (bvadd (bvxor r{step} #x0000ff00)
                 ((_ zero_extend 24) (select m (bvadd r{step} #x00000004))))))",
        );
    }
    text
}

fn terms(criterion: &mut Criterion) {
    let text = machine_code(100);
    criterion.bench_function("read 100 steps", |bencher| {
        bencher.iter(|| read(black_box(&text)));
    });
    criterion.bench_function("simplify 100 steps", |bencher| {
        let start = || {
            let (terms, formulas) = read(&text);
            let mut solver = Solver::new();
            *solver.terms_mut() = terms;
            (solver, formulas)
        };
        let simplify = |(mut solver, formulas): (Solver, Vec<Term>)| {
            formulas.iter().for_each(|&formula| _ = black_box(solver.simplify(formula)));
            solver
        };
        bencher.iter_batched(start, simplify, BatchSize::SmallInput);
    });
}

fn circuit(criterion: &mut Criterion) {
    let mut terms = Terms::new();
    let word = terms.bit_vec_sort(64);
    let args = ["x", "y"].map(|name| terms.constant(name, word));
    let product = terms.make(Op::BvMul, &args);
    criterion.bench_function("circuit of a 64-bit product", |bencher| {
        bencher.iter(|| {
            let mut circuits = Circuits::with_products();
            circuits.build(&terms, product, &mut Budget::unlimited()).expect("there is no limit");
            circuits
        });
    });
}

/// Eight pigeons don't fit into seven holes. That is all search and no theory.
fn pigeons() -> zorn_sat::Solver {
    let mut solver = zorn_sat::Solver::new();
    let vars: Vec<Vec<Var>> = (0..8).map(|_| (0..7).map(|_| solver.new_var()).collect()).collect();
    for (place, holes) in vars.iter().enumerate() {
        solver.add_clause(&holes.iter().map(|var| var.positive()).collect::<Vec<Lit>>());
        for (one, other) in vars[..place].iter().flat_map(|others| others.iter().zip(holes)) {
            solver.add_clause(&[!one.positive(), !other.positive()]);
        }
    }
    solver
}

fn search(criterion: &mut Criterion) {
    let solve = |mut solver: zorn_sat::Solver| {
        let outcome = solver.solve(&[], &mut NoTheory, &mut Budget::unlimited());
        assert_eq!(outcome, Outcome::Unsat);
        solver
    };
    criterion.bench_function("8 pigeons in 7 holes", |bencher| {
        bencher.iter_batched(pigeons, solve, BatchSize::SmallInput);
    });
}

/// One more question in a session that has seen the program already.
fn question(criterion: &mut Criterion) {
    let (terms, formulas) = read(&machine_code(100));
    let mut solver = Solver::new();
    *solver.terms_mut() = terms;
    formulas.into_iter().for_each(|formula| solver.assert(formula));
    let (limits, mut number) = (Limits::default(), 0);
    solver.check(&[], &limits);
    criterion.bench_function("a question after 100 steps", |bencher| {
        bencher.iter(|| {
            number += 1;
            let terms = solver.terms_mut();
            let word = terms.bit_vec_sort(32);
            let (last, value) = (terms.constant("r100", word), terms.bits(&Bits::new(32, number)));
            let formula = terms.make(Op::Eq, &[last, value]);
            solver.push();
            solver.assert(formula);
            assert_eq!(solver.check(&[], &limits), Answer::Sat);
            solver.pop(1);
        });
    });
}

/// A chain of jobs, each of which takes some time and has to wait for one before it, or for the
/// one before that. They can't all end in time.
fn jobs(count: usize) -> String {
    let mut text = String::from("(declare-const t0 Real) (declare-const t1 Real)");
    text += "(assert (>= t0 0.0)) (assert (>= t1 (+ t0 1.0)))";
    for job in 2..count {
        let (last, earlier) = (job - 1, job - 2);
        text += &format!(
            "(declare-const t{job} Real)
             (assert (or (>= t{job} (+ t{last} 1.0)) (>= t{job} (+ t{earlier} 2.0))))",
        );
    }
    text + &format!("(assert (< t{} {}.0))", count - 1, count - 1)
}

/// Bounds of real numbers, and nothing for the other theories.
fn numbers(criterion: &mut Criterion) {
    let text = jobs(12);
    let start = || {
        let (terms, formulas) = read(&text);
        let mut solver = Solver::new();
        *solver.terms_mut() = terms;
        formulas.into_iter().for_each(|formula| solver.assert(formula));
        solver
    };
    let check = |mut solver: Solver| {
        assert_eq!(solver.check(&[], &Limits::default()), Answer::Unsat);
        solver
    };
    criterion.bench_function("12 jobs without enough time", |bencher| {
        bencher.iter_batched(start, check, BatchSize::SmallInput);
    });
}

criterion_group!(parts, terms, circuit, search, question, numbers);
criterion_main!(parts);
