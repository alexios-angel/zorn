//! What terms about numbers mean, in comparisons that the simplex method understands.

use zorn_arith::{Limit, Numbers, Unknown};
use zorn_term::{Linear, Op, Rational, Sort, Term, Terms};

use rustc_hash::FxHashMap;

use crate::answer::Reason;

/// The terms that are unknown numbers. All others are sums of them.
#[derive(Default)]
pub(crate) struct NumberTerms {
    unknowns: FxHashMap<Term, Unknown>,
    names: FxHashMap<Unknown, Term>,
    /// The unknowns that have to be whole.
    whole: Vec<Term>,
}

impl NumberTerms {
    /// Add an unknown. Returns whether it's new.
    pub(crate) fn add(&mut self, terms: &Terms, numbers: &mut Numbers, term: Term) -> bool {
        if self.unknowns.contains_key(&term) {
            return false;
        }
        let is_whole = terms.sort(term) == Sort::INT;
        let unknown = numbers.add(is_whole);
        self.unknowns.insert(term, unknown);
        self.names.insert(unknown, term);
        if is_whole {
            self.whole.push(term);
        }
        true
    }

    /// The unknown for a sum of terms that are known here.
    pub(crate) fn sum(&self, numbers: &mut Numbers, parts: Vec<(Term, Rational)>) -> Unknown {
        let parts = parts.into_iter().map(|(term, factor)| (self.unknowns[&term], factor));
        numbers.sum(parts.collect())
    }

    /// The value of a term that is an unknown number.
    pub(crate) fn value(&self, numbers: &Numbers, term: Term, step: &Rational) -> Option<Rational> {
        self.unknowns.get(&term).map(|&unknown| numbers.value(unknown, step))
    }

    /// Give unknowns that are only equal by accident other values.
    pub(crate) fn spread(&self, numbers: &mut Numbers, terms: impl Iterator<Item = Term>) {
        let unknowns: Vec<Unknown> =
            terms.filter_map(|term| self.unknowns.get(&term)).copied().collect();
        numbers.spread(&unknowns);
    }

    /// A formula that the values can't decide, if a relevant unknown has to be whole and isn't.
    /// They make neither the formula true nor its negation.
    pub(crate) fn branch(
        &self,
        terms: &mut Terms,
        numbers: &mut Numbers,
        is_relevant: impl Fn(Term) -> bool,
    ) -> Option<Term> {
        let broken = |numbers: &Numbers| {
            let step = numbers.step();
            self.whole.iter().filter(|&&term| is_relevant(term)).find_map(|&term| {
                let value = self.value(numbers, term, &step).expect("it is an unknown");
                (!value.is_integer()).then_some((term, value))
            })
        };
        broken(numbers)?;
        numbers.patch();
        let (first, value) = broken(numbers)?;
        let (sum, value) = match numbers.split() {
            Some((parts, value)) => {
                let name = |(unknown, factor)| (self.names[&unknown], factor);
                let parts = parts.into_iter().map(name).collect();
                let mut sum = Linear { parts, constant: Rational::ZERO };
                sum.tidy();
                (sum.build(terms, Sort::INT), value)
            }
            None => (first, value),
        };
        let limit = terms.number(Sort::INT, &value.floor());
        Some(terms.make(Op::Le, &[sum, limit]))
    }
}

/// A comparison as a sum of unknown numbers with a limit from above.
pub(crate) fn comparison(terms: &Terms, formula: Term) -> (Vec<(Term, Rational)>, Limit) {
    let args = terms.args(formula);
    let mut sum = Linear::of(terms, args[0]);
    sum.add(terms, args[1], &Rational::from(-1));
    sum.tidy();
    sum.parts.iter_mut().for_each(|(term, _)| *term = unconverted(terms, *term));
    (sum.parts, Limit { number: -&sum.constant, is_strict: terms.op(formula) == Op::Lt })
}

/// A whole number is the same number as a real one.
fn unconverted(terms: &Terms, term: Term) -> Term {
    if terms.op(term) == Op::ToReal { terms.args(term)[0] } else { term }
}

/// Whether a term is an unknown number, and not a sum of others.
pub(crate) fn is_unknown_number(terms: &Terms, term: Term) -> bool {
    let is_number = matches!(terms.sort(term), Sort::INT | Sort::REAL);
    let is_sum = matches!(terms.op(term), Op::NumValue | Op::Add | Op::ToReal);
    is_number && !is_sum && terms.multiple(term).is_none()
}

/// The two comparisons that are both true exactly if an equation of numbers is.
pub(crate) fn sides(terms: &mut Terms, equation: Term) -> [Term; 2] {
    let &[a, b] = terms.args(equation) else { unreachable!("an equation has two sides") };
    [terms.make(Op::Le, &[a, b]), terms.make(Op::Le, &[b, a])]
}

/// Clauses that say what a choice, a quotient or a whole part is.
pub(crate) fn definition(terms: &mut Terms, term: Term) -> Result<Vec<Vec<Term>>, Reason> {
    let args = terms.args(term).to_vec();
    match (terms.op(term), &args[..]) {
        (Op::Ite, &[condition, then, other]) => Ok(choice(terms, term, [condition, then, other])),
        (Op::IntDiv, &[a, by]) if terms.number_of(by).is_some() => {
            let product = terms.make(Op::Mul, &[by, term]);
            Ok(steps_around(terms, product, a, by))
        }
        (Op::ToInt, &[a]) => {
            let whole = terms.make(Op::ToReal, &[term]);
            let one = terms.number(Sort::REAL, &Rational::ONE);
            Ok(steps_around(terms, whole, a, one))
        }
        (Op::Mul, _) => Err(Reason::Unsupported("a product of unknown numbers".into())),
        _ => Err(Reason::Unsupported("a division by an unknown number".into())),
    }
}

/// A choice is equal to one of two numbers.
fn choice(terms: &mut Terms, term: Term, [condition, then, other]: [Term; 3]) -> Vec<Vec<Term>> {
    let negation = terms.make(Op::Not, &[condition]);
    let mut clauses = Vec::new();
    for (unless, value) in [(negation, then), (condition, other)] {
        clauses.push(vec![unless, terms.make(Op::Le, &[term, value])]);
        clauses.push(vec![unless, terms.make(Op::Le, &[value, term])]);
    }
    clauses
}

/// `low <= a` and `a < low + step`.
fn steps_around(terms: &mut Terms, low: Term, a: Term, step: Term) -> Vec<Vec<Term>> {
    let next = terms.make(Op::Add, &[low, step]);
    vec![vec![terms.make(Op::Le, &[low, a])], vec![terms.make(Op::Lt, &[a, next])]]
}
