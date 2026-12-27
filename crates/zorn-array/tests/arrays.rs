//! What the check of arrays finds in models that are given by hand.

use std::collections::HashSet;

use zorn_array::{Clash, Parts, check_arrays};
use zorn_smtlib::{Reader, Script};
use zorn_term::{Bits, Evaluator, Model, Op, SortKind, Term, Terms, Value};

const DECLARATIONS: &str = "
    (define-sort Memory () (Array (_ BitVec 1) (_ BitVec 8)))
    (declare-const a Memory) (declare-const b Memory) (declare-const p Bool)
    (declare-const i (_ BitVec 1)) (declare-const j (_ BitVec 1)) (declare-const k (_ BitVec 1))
    (declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))";

/// A store of terms, and a script that knows the declarations.
struct World {
    terms: Terms,
    script: Script,
}

/// The elements of an array at 0 and 1.
fn elements(array: &Value) -> [u64; 2] {
    let element = |place| array.as_array().select(&Value::Bits(Bits::new(1, place)));
    [0, 1].map(|place| element(place).as_bits().to_biguint().try_into().unwrap())
}

impl World {
    fn new() -> World {
        let (mut terms, mut script) = (Terms::new(), Script::new());
        let mut reader = Reader::new(DECLARATIONS.as_bytes());
        while let Some(chunk) = reader.next_chunk().unwrap() {
            script.command(&mut terms, &chunk).unwrap();
        }
        World { terms, script }
    }

    fn term(&mut self, text: &str) -> Term {
        self.script.proof_term(&mut self.terms, text).unwrap()
    }

    /// Everything in some terms that says something about arrays.
    fn parts(&self, roots: &[Term]) -> Parts {
        let (terms, mut seen) = (&self.terms, HashSet::new());
        let is_array =
            |term: Term| matches!(terms.sort_kind(terms.sort(term)), SortKind::Array { .. });
        let mut parts = Parts::default();
        terms.visit(
            roots,
            |term| seen.insert(term),
            |term| match terms.op(term) {
                _ if is_array(term) => parts.arrays.push(term),
                Op::Select => parts.reads.push(term),
                Op::Eq if is_array(terms.args(term)[0]) => parts.equations.push(term),
                _ => {}
            },
        );
        parts
    }

    /// Check a model with these values. Returns the clauses of the lemmas, or what it says
    /// about `a` at 0 and 1.
    fn check(&mut self, known: &[(&str, u64)]) -> Result<[u64; 2], Vec<HashSet<Term>>> {
        let known: Vec<(Term, u64)> =
            known.iter().map(|&(text, number)| (self.term(text), number)).collect();
        let roots: Vec<Term> = known.iter().map(|&(term, _)| term).collect();
        let (parts, model) = (self.parts(&roots), Model::default());
        let mut values = Evaluator::new(&self.terms, &model);
        for (term, number) in known {
            values.set(term, self.value(term, number));
        }
        match check_arrays(&self.terms, &parts, &mut values) {
            Ok(arrays) => Ok(elements(&values.value(arrays[0]))),
            Err(clashes) => Err(clashes.iter().map(|clash| self.lemma(clash)).collect()),
        }
    }

    fn lemma(&mut self, clash: &Clash) -> HashSet<Term> {
        clash.lemma(&mut self.terms).clause.into_iter().collect()
    }

    fn value(&self, term: Term, number: u64) -> Value {
        match *self.terms.sort_kind(self.terms.sort(term)) {
            SortKind::BitVec(width) => Value::Bits(Bits::new(width, number)),
            _ => Value::Bool(number == 1),
        }
    }

    /// Check that a model with these values gives exactly one lemma.
    fn check_lemma(&mut self, known: &[(&str, u64)], lemma: &[&str]) {
        let expected = lemma.iter().map(|formula| self.term(formula)).collect();
        assert_eq!(self.check(known), Err(vec![expected]), "{lemma:?}");
    }
}

#[test]
fn a_read_looks_past_writes_to_other_places() {
    let read = "(select (store (store a i x) j y) k)";
    let mut world = World::new();
    world.check_lemma(
        &[("i", 0), ("j", 1), ("k", 0), ("x", 3), ("y", 4), (read, 5)],
        &["(not (= k i))", "(= k j)", &format!("(= {read} x)")],
    );
    // The base only has elements that something says.
    let known = [("i", 1), ("j", 1), ("k", 0), ("x", 3), ("y", 4), (read, 5)];
    assert_eq!(world.check(&known), Ok([5, 0]));
}

#[test]
fn choices_and_equations_share_elements() {
    let mut world = World::new();
    let read = "(select (ite p a b) i)";
    world.check_lemma(
        &[("p", 1), ("i", 0), (read, 5), ("(select a i)", 6)],
        &["(not p)", "(= (select a i) (select (ite p a b) i))"],
    );
    let known = [("p", 0), ("i", 0), (read, 5), ("(select a i)", 6)];
    assert_eq!(world.check(&known), Ok([6, 0]));
    // The equation is true, so what is written to `b` can be read from `a`.
    world.check_lemma(
        &[("(= a (store b i x))", 1), ("i", 1), ("j", 1), ("x", 3), ("(select a j)", 4)],
        &["(not (= a (store b i x)))", "(not (= j i))", "(= (select a j) x)"],
    );
}

#[test]
fn a_constant_array_has_one_element_everywhere() {
    let mut world = World::new();
    let everywhere = "((as const Memory) x)";
    let read = format!("(select {everywhere} i)");
    world.check_lemma(&[("i", 0), ("x", 1), (&read, 2)], &[&format!("(= {read} x)")]);
    // Two of them can only be equal if every place where they differ is written.
    let equation = format!("(= (store {everywhere} i y) ((as const Memory) y))");
    let known = [(&equation[..], 1), ("i", 0), ("x", 1), ("y", 2)];
    let excuses = [format!("(not {equation})"), "(= #b1 i)".into()];
    for lemma in world.check(&known).unwrap_err() {
        assert!(excuses.iter().all(|excuse| lemma.contains(&world.term(excuse))));
    }
    let known = [(&equation[..], 1), ("i", 0), ("x", 2), ("y", 2), ("(select a i)", 7)];
    assert_eq!(world.check(&known), Ok([7, 0]));
}
