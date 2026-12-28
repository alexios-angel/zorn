//! What is true for every product and quotient, without working them out.
//!
//! The circuit of a wide multiplication is large, and few questions depend on all of it. So
//! the search can treat a product as unknown first, and add one of these facts when a model
//! contradicts it (Niemetz, Preiner and Zohar, "Scalable Bit-Blasting with Abstractions",
//! CAV 2024). The facts are those of Bitwuzla, whose source is under the MIT licence.

use rustc_hash::FxHashMap;
use zorn_term::{Bits, Evaluator, Model, Op, Term, Terms, Value};

use crate::Rewriter;
use crate::matching::{Letters, build};
use crate::pattern::{Pattern, claim};

/// Facts about `t`, which is the operator with the arguments `x` and `s`. They hold for all
/// widths from 3 on. To add one, add a line. A test tries each of them for all inputs at
/// small widths.
const FACTS: &[(Op, &[&str])] = &[
    (
        Op::BvMul,
        &[
            "(= (bvand (bvor (bvneg s) s) t) t)",
            "(= (extract 0 0 t) (bvand (extract 0 0 x) (extract 0 0 s)))",
            "(distinct s (bvnot (bvor t (bvand 1 (bvor x s)))))",
            "(distinct (bvand x t) (bvor s (bvnot t)))",
            "(distinct t (bvshl (bvor s 1) (bvshl t x)))",
            "(= s (bvshl s (bvand x (bvlshr 1 t))))",
            "(bvuge t (bvand 1 (bvlshr (bvand x s) 1)))",
            "(distinct x (bvxor 1 (bvshl x (bvxor s t))))",
            "(distinct t (bvor 1 (bvnot (bvxor x s))))",
            "(distinct t (bvor (bvxor x s) (bvnot 1)))",
            "(distinct x (bvsub (bvshl x (bvadd s t)) 1))",
            "(distinct x (bvsub 1 (bvshl x (bvsub s t))))",
            "(distinct s (bvadd 1 (bvshl s (bvsub t x))))",
            "(distinct s (bvsub 1 (bvshl s (bvsub t x))))",
            "(distinct s (bvadd 1 (bvshl s (bvsub x t))))",
            "(distinct t (bvor 1 (bvadd x s)))",
            "(distinct x (bvnot (bvshl x (bvadd s t))))",
        ],
    ),
    (
        Op::BvUdiv,
        &[
            "(=> (= s 1) (= t x))",
            "(=> (= s x) (distinct s 0) (= t 1))",
            "(=> (= s 0) (= t -1))",
            "(=> (= x 0) (distinct s 0) (= t 0))",
            "(=> (distinct s 0) (bvule t x))",
            "(=> (= s -1) (distinct x -1) (= t 0))",
            "(bvuge x (bvneg (bvand (bvneg s) (bvneg t))))",
            "(bvuge (bvneg (bvor s 1)) t)",
            "(distinct t (bvneg (bvand s (bvnot x))))",
            "(distinct (bvor s t) (bvand x (bvnot 1)))",
            "(distinct (bvor s 1) (bvand x (bvnot t)))",
            "(bvuge (bvand x (bvneg t)) (bvand s t))",
            "(bvuge s (bvlshr x t))",
            "(bvuge x (bvshl (bvlshr s (bvshl s t)) 1))",
            "(bvuge x (bvlshr (bvshl t 1) (bvshl t s)))",
            "(bvuge t (bvshl (bvlshr x s) 1))",
            "(bvuge x (bvand (bvor x t) (bvshl s 1)))",
            "(bvuge x (bvand (bvor x s) (bvshl t 1)))",
            "(distinct (bvlshr x t) (bvor s t))",
            "(distinct s (bvnot (bvlshr s (bvlshr t 1))))",
            "(distinct x (bvnot (bvand x (bvshl t 1))))",
            "(bvuge t (bvlshr (bvshl x 1) s))",
            "(bvuge x (bvshl s (bvnot (bvor x t))))",
            "(bvuge x (bvshl t (bvnot (bvor x s))))",
            "(bvuge x (bvxor t (bvlshr t (bvlshr s 1))))",
            "(bvuge x (bvxor s (bvlshr s (bvlshr t 1))))",
            "(bvuge x (bvshl s (bvnot (bvxor x t))))",
            "(bvuge x (bvshl t (bvnot (bvxor x s))))",
            "(distinct x (bvadd t (bvor s (bvadd x s))))",
            "(distinct x (bvadd t (bvadd 1 (bvshl 1 x))))",
            "(bvuge s (bvlshr (bvadd x t) t))",
            "(distinct x (bvadd t (bvadd t (bvor x s))))",
            "(bvuge (bvxor s (bvor x t)) (bvxor t 1))",
            "(bvuge t (bvlshr x (bvsub s 1)))",
            "(bvuge (bvsub s 1) (bvlshr x t))",
            "(distinct x (bvsub 1 (bvshl x (bvsub x t))))",
        ],
    ),
    (
        Op::BvUrem,
        &[
            "(=> (distinct s 0) (bvult t s))",
            "(=> (= x 0) (= t 0))",
            "(=> (= s 0) (= t x))",
            "(=> (= s x) (= t 0))",
            "(=> (bvult x s) (= t x))",
            "(= x (bvand x (bvor s (bvor t (bvneg s)))))",
            "(bvuge x (bvor t (bvand x s)))",
            "(distinct 1 (bvand t (bvnot (bvor x s))))",
            "(distinct t (bvor (bvnot x) (bvneg s)))",
            "(bvuge (bvand t (bvor x s)) (bvand t 1))",
            "(distinct x (bvor (bvneg x) (bvneg (bvnot t))))",
            "(bvuge (bvadd x (bvneg s)) t)",
            "(bvuge (bvxor (bvneg s) (bvor x s)) t)",
        ],
    ),
];

/// The facts about one operator at one width, about three constants.
#[derive(Clone)]
struct Claims {
    /// They stand for `x`, `s` and `t`.
    constants: [Term; 3],
    /// Each fact in its simplest form.
    formulas: Vec<Term>,
}

/// Finds facts about products, quotients and remainders.
#[derive(Clone, Default)]
pub struct Facts(FxHashMap<(Op, u32), Claims>);

impl Facts {
    /// A formula that is true for the real value of a term, but not with these values for
    /// its arguments and for the term itself.
    ///
    /// The formula isn't simplified again: the rewriter knows facts about the term too, and
    /// could leave nothing of it.
    pub fn broken(
        &mut self,
        terms: &mut Terms,
        rewriter: &mut Rewriter,
        term: Term,
        values: &[Bits; 3],
    ) -> Option<Term> {
        let &[x, s] = terms.args(term) else { unreachable!("two arguments") };
        let kind = (terms.op(term), terms.width(term));
        let claims = self.0.entry(kind).or_insert_with(|| Claims::new(terms, rewriter, kind));
        let mut find = |names: [Term; 3], values: [&Bits; 3]| {
            let broken = claims.broken(terms, values)?;
            let replaced = claims.constants.into_iter().zip(names).collect();
            Some(terms.substitute(broken, &replaced))
        };
        let found = find([x, s, term], values.each_ref());
        if found.is_some() || !kind.0.is_commutative() {
            return found;
        }
        find([s, x, term], [&values[1], &values[0], &values[2]])
    }
}

impl Claims {
    fn new(terms: &mut Terms, rewriter: &mut Rewriter, (op, width): (Op, u32)) -> Claims {
        let sort = terms.bit_vec_sort(width);
        let constants = ["@x", "@s", "@t"].map(|name| terms.constant(name, sort));
        let formulas = patterns(op).map(|pattern| {
            let formula = instance(terms, &pattern, constants);
            rewriter.rewrite(terms, formula)
        });
        Claims { constants, formulas: formulas.collect() }
    }

    fn broken(&self, terms: &Terms, values: [&Bits; 3]) -> Option<Term> {
        let nothing = Model::default();
        let mut evaluator = Evaluator::new(terms, &nothing);
        for (constant, value) in self.constants.into_iter().zip(values) {
            evaluator.set(constant, Value::Bits(value.clone()));
        }
        self.formulas.iter().copied().find(|&formula| !evaluator.value(formula).as_bool())
    }
}

fn patterns(op: Op) -> impl Iterator<Item = Pattern> {
    let facts = FACTS.iter().filter(move |(other, _)| *other == op);
    facts.flat_map(|(_, texts)| texts.iter().map(|text| claim("(x s t)", text)))
}

fn instance(terms: &mut Terms, pattern: &Pattern, constants: [Term; 3]) -> Term {
    let mut letters = Letters::default();
    letters.terms.iter_mut().zip(constants).for_each(|(letter, term)| *letter = Some(term));
    build(terms, pattern, None, &letters).unwrap_or_else(|error| panic!("{pattern:?}: {error}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn is_true(terms: &Terms, constants: [Term; 3], values: [&Bits; 3], formula: Term) -> bool {
        let nothing = Model::default();
        let mut evaluator = Evaluator::new(terms, &nothing);
        for (constant, value) in constants.into_iter().zip(values) {
            evaluator.set(constant, Value::Bits(value.clone()));
        }
        evaluator.value(formula).as_bool()
    }

    /// How many of all possible results a fact rules out. It must never be the right one.
    fn count_broken(terms: &Terms, constants: [Term; 3], op: Op, formula: Term) -> usize {
        let width = terms.width(constants[0]);
        let numbers = || (0..1 << width).map(|number| Bits::new(width, number));
        let mut count = 0;
        for (a, b) in numbers().flat_map(|a| numbers().map(move |b| (a.clone(), b))) {
            let right = match op {
                Op::BvMul => a.mul(&b),
                Op::BvUdiv => a.udiv(&b),
                _ => a.urem(&b),
            };
            assert!(is_true(terms, constants, [&a, &b, &right], formula), "{op:?} {a:?} {b:?}");
            let is_broken = |t: &Bits| !is_true(terms, constants, [&a, &b, t], formula);
            count += numbers().filter(is_broken).count();
        }
        count
    }

    #[test]
    fn every_fact_is_true_and_says_something() {
        let mut terms = Terms::new();
        for (width, (op, texts)) in
            [3, 4].into_iter().flat_map(|width| FACTS.iter().map(move |facts| (width, facts)))
        {
            let sort = terms.bit_vec_sort(width);
            let constants = ["x", "s", "t"].map(|name| terms.constant(name, sort));
            for (pattern, text) in patterns(*op).zip(*texts) {
                let formula = instance(&mut terms, &pattern, constants);
                let count = count_broken(&terms, constants, *op, formula);
                assert!(count > 0, "{text} is true for every result");
            }
        }
    }

    #[test]
    fn a_broken_fact_is_about_the_term() {
        let mut terms = Terms::new();
        let sort = terms.bit_vec_sort(40);
        let args = ["x", "y"].map(|name| terms.constant(name, sort));
        let product = terms.make(Op::BvMul, &args);
        let (mut facts, mut rewriter) = (Facts::default(), Rewriter::new());
        let mut broken = |terms: &mut Terms, values: [u64; 3]| {
            facts.broken(terms, &mut rewriter, product, &values.map(|value| Bits::new(40, value)))
        };
        assert_eq!(broken(&mut terms, [3, 5, 15]), None);
        // The product of a number and 0 is 0, in both orders.
        for values in [[3, 0, 7], [0, 3, 7]] {
            let formula = broken(&mut terms, values).expect("7 is wrong");
            let mut seen = rustc_hash::FxHashSet::default();
            terms.visit(&[formula], |term| seen.insert(term), |_| {});
            assert!(seen.contains(&product));
        }
    }
}
