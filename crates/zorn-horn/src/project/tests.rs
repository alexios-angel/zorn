//! What a projection keeps, and what it must not lose.

use zorn_smtlib::Script;
use zorn_solver::{Answer, Limits, Solver};

use super::*;

/// Numbers and trees, and a small random number generator, the same one in every run.
struct World {
    random: u64,
    tree: Sort,
    numbers: Vec<Term>,
    trees: Vec<Term>,
}

impl World {
    /// Whole numbers and real ones take turns.
    fn new(terms: &mut Terms, seed: u64) -> World {
        let number = if seed.is_multiple_of(2) { Sort::INT } else { Sort::REAL };
        let tree = terms.new_datatype("Tree", &[]);
        let field = |name: &str, sort| (name.to_string(), sort);
        let node = vec![field("left", tree), field("right", tree)];
        let leaf = vec![field("mark", number)];
        let all = [("leaf".into(), leaf), ("node".into(), node), ("none".into(), vec![])];
        terms.set_constructors(tree, &all);
        terms.finish_datatypes().unwrap();
        let numbers = ["a", "b", "c", "d"].map(|name| terms.constant(name, number)).to_vec();
        let trees = ["s", "t", "u", "v"].map(|name| terms.constant(name, tree)).to_vec();
        World { random: seed * 0x9e37_79b9, tree, numbers, trees }
    }

    /// A world of its own that has only the first two numbers and trees.
    fn with_two(&self, random: u64) -> World {
        let (numbers, trees) = (self.numbers[..2].to_vec(), self.trees[..2].to_vec());
        World { random, tree: self.tree, numbers, trees }
    }

    fn below(&mut self, limit: usize) -> usize {
        self.random ^= self.random << 13;
        self.random ^= self.random >> 7;
        self.random ^= self.random << 17;
        (self.random % limit as u64) as usize
    }

    fn two(&mut self, is_tree: bool) -> [Term; 2] {
        let count = if is_tree { self.trees.len() } else { self.numbers.len() };
        let places = [self.below(count), self.below(count)];
        places.map(|place| if is_tree { self.trees[place] } else { self.numbers[place] })
    }

    /// Add a term that is made of others.
    fn grow(&mut self, terms: &mut Terms) {
        let (numbers, trees) = (self.two(false), self.two(true));
        let [leaf, node] = [0, 1].map(|place| terms.constructors(self.tree)[place].clone());
        let term = match self.below(8) {
            0 => terms.apply(leaf.function, &numbers[..1]),
            1 | 2 => terms.apply(node.function, &trees),
            3 => terms.apply(leaf.fields[0], &trees[..1]),
            4 => terms.apply(node.fields[self.below(2)], &trees[..1]),
            5 => Ok(self.choice(terms, &numbers)),
            6 => Ok(self.choice(terms, &trees)),
            _ => Ok(terms.make(Op::Sub, &numbers)),
        };
        let term = term.unwrap();
        let is_tree = terms.sort(term) == self.tree;
        if is_tree { &mut self.trees } else { &mut self.numbers }.push(term);
    }

    fn choice(&mut self, terms: &mut Terms, between: &[Term; 2]) -> Term {
        let condition = self.literal(terms);
        terms.make(Op::Ite, &[condition, between[0], between[1]])
    }

    fn literal(&mut self, terms: &mut Terms) -> Term {
        let atom = match self.below(9) {
            0 | 1 => terms.make(Op::Le, &self.two(false)),
            2 => terms.make(Op::Lt, &self.two(false)),
            3 => terms.make(Op::Eq, &self.two(false)),
            4 | 5 => terms.make(Op::Eq, &self.two(true)),
            6 => terms.make(Op::Eq, &[self.two(false), self.two(false)].concat()),
            7 => terms.make(Op::Distinct, &[self.two(true), self.two(true)].concat()[1..]),
            _ => {
                let tester = terms.constructors(self.tree)[self.below(3)].tester;
                terms.apply(tester, &self.two(true)[..1]).unwrap()
            }
        };
        if self.below(3) == 0 { terms.make(Op::Not, &[atom]) } else { atom }
    }

    /// Four literals, and two choices.
    fn literals(&mut self, terms: &mut Terms) -> Vec<Term> {
        let [a, b, c, d, rest @ ..] = [(); 8].map(|()| self.literal(terms));
        let either = terms.make(Op::Or, &[a, b]);
        let choice = self.choice(terms, &[c, d]);
        rest.into_iter().chain([either, choice]).collect()
    }
}

/// Whether these formulas can be true, together with what a model says about some constants.
fn fits(solver: &mut Solver, model: &Model, formulas: &[Term], kept: &[Term]) -> bool {
    let mut parts = formulas.to_vec();
    for &constant in kept {
        let value = Evaluator::new(solver.terms(), model).value(constant);
        let terms = solver.terms_mut();
        let value = terms.value_term(terms.sort(constant), &value).unwrap();
        parts.push(terms.make(Op::Eq, &[constant, value]));
    }
    solver.check(&parts, &Limits::default()) == Answer::Sat
}

fn values(solver: &Solver, model: &Model, constants: &[Term]) -> Vec<Value> {
    let mut values = Evaluator::new(solver.terms(), model);
    constants.iter().map(|&constant| values.value(constant)).collect()
}

/// Project the model of a random question. Wherever the projection is true, the constants that
/// went have values. Returns in how many other models that was tried.
fn try_question(seed: u64) -> usize {
    let mut solver = Solver::new();
    let world = &mut World::new(solver.terms_mut(), seed);
    let few = &mut world.with_two(seed);
    let kept = [&few.numbers[..], &few.trees].concat();
    (0..8).for_each(|_| world.grow(solver.terms_mut()));
    (0..3).for_each(|_| few.grow(solver.terms_mut()));
    let formulas = world.literals(solver.terms_mut());
    if solver.check(&formulas, &Limits::default()) != Answer::Sat {
        return 0;
    }
    let model = solver.model().unwrap().clone();
    let cube = project(solver.terms_mut(), model.clone(), &formulas, &kept).unwrap();
    assert!(constants(solver.terms(), &cube).iter().all(|one| kept.contains(one)));
    assert!(fits(&mut solver, &model, &cube, &kept), "it isn't true in the model");
    let is_elsewhere = |_: &i32| {
        let place = [&cube[..], &[few.literal(solver.terms_mut())]].concat();
        if solver.check(&place, &Limits::default()) != Answer::Sat {
            return false;
        }
        let other = solver.model().unwrap().clone();
        assert!(fits(&mut solver, &other, &formulas, &kept), "question {seed}");
        values(&solver, &other, &kept) != values(&solver, &model, &kept)
    };
    (0..4).filter(is_elsewhere).count()
}

#[test]
fn wherever_a_projection_is_true_the_other_constants_have_values() {
    let count: usize = (1..=3000).map(try_question).sum();
    assert!(count > 2500, "only {count} models");
}

/// The constants that start with `old` have to go.
const DECLARATIONS: &str = "
    (declare-datatype Tree ((leaf (mark Int)) (node (left Tree) (right Tree)) (none)))
    (declare-datatype Bit ((zero) (one)))
    (declare-const old-n Int) (declare-const a Int) (declare-const b Int)
    (declare-const old-r Real) (declare-const p Real) (declare-const q Real) (declare-const r Real)
    (declare-const old-t Tree) (declare-const s Tree) (declare-const t Tree)
    (declare-const old-b Bit) (declare-const e Bit) (declare-const f Bit)
    (declare-const old-w (_ BitVec 2)) (declare-const v (_ BitVec 2)) (declare-const w (_ BitVec 2))";

/// A solver, and a script that knows the declarations.
struct Session {
    solver: Solver,
    script: Script,
}

impl Session {
    fn new() -> Session {
        let (solver, script) = crate::read(DECLARATIONS);
        Session { solver, script }
    }

    fn read(&mut self, formulas: &[&str]) -> Vec<Term> {
        let terms = self.solver.terms_mut();
        formulas.iter().map(|text| self.script.proof_term(terms, text).unwrap()).collect()
    }

    /// Project the first model of these formulas.
    fn project(&mut self, formulas: &[&str]) -> Vec<Term> {
        let formulas = self.read(formulas);
        assert_eq!(self.solver.check(&formulas, &Limits::default()), Answer::Sat);
        let model = self.solver.model().unwrap().clone();
        let mut kept: Vec<Term> = constants(self.solver.terms(), &formulas).into_iter().collect();
        let old = self.read(&["old-n", "old-r", "old-t", "old-b", "old-w"]);
        kept.retain(|constant| !old.contains(constant));
        project(self.solver.terms_mut(), model, &formulas, &kept).unwrap()
    }
}

#[test]
fn some_projections_say_all_there_is_to_say() {
    let is_other = ["(= (right s) t)", "(not ((_ is leaf) s))", "(not ((_ is none) s))"];
    let differs = "(not (= (node old-t t) s))";
    for (formulas, expected) in [
        // What is in a value that goes can be a part of one that stays.
        (
            &["(= s (left (node old-t t)))", "((_ is leaf) old-t)", "(= (mark old-t) a)"][..],
            &["((_ is leaf) s)", "(= (mark s) a)"][..],
        ),
        // A field that has to differ from something only counts where there is one.
        (&[&is_other[..], &[differs]].concat(), &[&is_other[..], &["((_ is node) s)"]].concat()),
        (&["(not (= (node old-t t) (leaf a)))"], &[]),
        (&["((_ is leaf) old-t)", "(= (mark old-t) a)"], &[]),
        // There are four values, and two of them are left.
        (&["(not (= old-w v))", "(not (= old-w w))"], &[]),
    ] {
        let mut session = Session::new();
        let found = FxHashSet::from_iter(session.project(formulas));
        assert_eq!(found, FxHashSet::from_iter(session.read(expected)), "{formulas:?}");
    }
}

#[test]
fn projections_are_true_in_the_right_places() {
    let first = &["(= (bvadd old-w v) w)", "(not (= old-w v))"][..];
    let last = &["(= w (bvadd old-w v))", "(not (= old-w v))"][..];
    for (formulas, place, answer) in [
        (&["(< a old-n)", "(<= old-n b)"][..], &["(= a 1000)", "(= b 1001)"][..], Answer::Sat),
        (&["(< a old-n)", "(<= old-n b)"], &["(= a 1000)", "(= b 1000)"], Answer::Unsat),
        (&["(< p old-r)", "(<= old-r q)"], &["(= p 1000)", "(= q 1001)"], Answer::Sat),
        (&["(< p old-r)", "(<= old-r q)"], &["(= p 1000)", "(= q 1000)"], Answer::Unsat),
        // In the first model, `q` is the largest lower bound.
        (&["(< p old-r)", "(<= q old-r)", "(<= old-r r)"], &["(= p q r)"], Answer::Unsat),
        // There is no whole number between 1 / 2 and 1 / 2.
        (&["(<= a (* 2 old-n))", "(<= (* 2 old-n) b)"], &["(= a 1)", "(= b 1)"], Answer::Unsat),
        // One of two values is left only if the others are the same.
        (&["(not (= old-b e))", "(not (= old-b f))"], &["(not (= e f))"], Answer::Unsat),
        (&["(not (= old-w (bvadd old-w v)))"], &["(= v #b00)"], Answer::Unsat),
        // The sum says what the constant is, whatever it is in the first model.
        (first, &["(= v #b00)", "(= w #b10)"], Answer::Sat),
        (first, &["(= v #b00)", "(= w #b11)"], Answer::Sat),
        (first, &["(= v #b01)", "(= w #b10)"], Answer::Unsat),
        (last, &["(= v #b00)", "(= w #b10)"], Answer::Sat),
        (last, &["(= v #b00)", "(= w #b11)"], Answer::Sat),
    ] {
        let mut session = Session::new();
        let mut found = session.project(formulas);
        found.extend(session.read(place));
        assert_eq!(session.solver.check(&found, &Limits::default()), answer, "{formulas:?}");
    }
}
