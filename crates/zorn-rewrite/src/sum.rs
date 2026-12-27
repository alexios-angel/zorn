//! Sums of bit-vectors: `3x + 2y - 5`, modulo a power of two.
//!
//! Two sums with the same parts must become the same term, so that they are equal
//! without any search. That takes more than a table: like terms are collected here,
//! and equations are solved.

use zorn_term::{Bits, Op, Term, Terms};

use crate::expand::without_products;

/// Larger sums keep the shape that they have. Otherwise every sum that uses a long
/// one would get a copy of it.
const MAX_PARTS: usize = 12;

/// Terms with their factors, and a constant.
#[derive(Clone)]
pub(crate) struct Sum {
    pub(crate) parts: Vec<(Term, Bits)>,
    pub(crate) constant: Bits,
}

impl Sum {
    /// The sum that a term stands for. Nothing, if it's too large.
    pub(crate) fn of(terms: &Terms, term: Term) -> Option<Sum> {
        let width = terms.width(term);
        let mut sum = Sum { parts: Vec::new(), constant: Bits::zero(width) };
        let mut open = vec![(term, Bits::one(width))];
        while let Some((term, factor)) = open.pop() {
            if sum.parts.len() + open.len() > MAX_PARTS {
                return None;
            }
            sum.take(terms, term, factor, &mut open);
        }
        sum.sort();
        Some(sum)
    }

    /// Add a multiple of a term. What it consists of goes to `open`.
    fn take(&mut self, terms: &Terms, term: Term, factor: Bits, open: &mut Vec<(Term, Bits)>) {
        let args = terms.args(term);
        match terms.op(term) {
            Op::BvValue => {
                let value = terms.bits_of(term).expect("a value");
                self.constant = self.constant.add(&value.mul(&factor));
            }
            Op::BvAdd => open.extend(args.iter().map(|&arg| (arg, factor.clone()))),
            // -x - 1
            Op::BvNot => {
                self.constant = self.constant.sub(&factor);
                open.push((args[0], factor.neg()));
            }
            _ => match multiple(terms, term) {
                Some((inner, by)) if is_sum(terms, inner) && !is_cheap(terms, &by, inner) => {
                    self.parts.push((inner, factor.mul(&by)));
                }
                Some((inner, by)) => open.push((inner, factor.mul(&by))),
                None => self.parts.push((term, factor)),
            },
        }
    }

    /// Put the parts in order, and add up the factors of each term.
    fn sort(&mut self) {
        self.parts.sort_unstable_by_key(|(term, _)| *term);
        self.parts.dedup_by(|next, kept| {
            let is_same = next.0 == kept.0;
            if is_same {
                kept.1 = kept.1.add(&next.1);
            }
            is_same
        });
        self.parts.retain(|(_, factor)| !factor.is_zero());
    }

    fn negate(&mut self) {
        self.parts.iter_mut().for_each(|(_, factor)| *factor = factor.neg());
        self.constant = self.constant.neg();
    }

    fn minus(mut self, other: Sum) -> Sum {
        self.parts.extend(other.parts.into_iter().map(|(term, factor)| (term, factor.neg())));
        self.constant = self.constant.sub(&other.constant);
        self.sort();
        self
    }

    /// The term for this sum: the parts in order, and the constant at the end.
    fn build(&self, terms: &mut Terms) -> Term {
        if let [(term, factor)] = &self.parts[..]
            && factor.is_ones()
            && self.constant.is_ones()
        {
            return terms.make(Op::BvNot, &[*term]);
        }
        let mut sum = None;
        for (term, factor) in &self.parts {
            let part = times(terms, *term, factor);
            sum = Some(match sum {
                Some(sum) => terms.make(Op::BvAdd, &[sum, part]),
                None => part,
            });
        }
        match sum {
            Some(sum) if self.constant.is_zero() => sum,
            Some(sum) => {
                let constant = terms.bits(&self.constant);
                terms.make(Op::BvAdd, &[sum, constant])
            }
            None => terms.bits(&self.constant),
        }
    }
}

pub(crate) fn is_sum(terms: &Terms, term: Term) -> bool {
    matches!(terms.op(term), Op::BvAdd | Op::BvNot)
}

/// Whether multiplying each part of a sum costs no more than multiplying the sum.
fn is_cheap(terms: &Terms, factor: &Bits, sum: Term) -> bool {
    let has_constant = || {
        let args = terms.args(sum);
        args.iter().any(|&arg| terms.op(arg) == Op::BvValue)
            && !args.iter().any(|&arg| is_sum(terms, arg))
    };
    factor.is_ones() || factor.power_of_two().is_some() || has_constant()
}

/// If a term is another one times a constant: that term, and the constant.
fn multiple(terms: &Terms, term: Term) -> Option<(Term, Bits)> {
    let &[a, b] = terms.args(term) else { return None };
    match terms.op(term) {
        Op::BvMul => match (terms.bits_of(a), terms.bits_of(b)) {
            (Some(factor), _) => Some((b, factor)),
            (_, Some(factor)) => Some((a, factor)),
            _ => None,
        },
        // A shift to the left: the low bits of a term, and then zeros.
        Op::Concat if terms.op(a) == Op::Extract => {
            let (inner, shift) = (terms.args(a)[0], terms.width(b));
            let is_shift = terms.bits_of(b).is_some_and(|low| low.is_zero())
                && terms.param(a, 1) == 0
                && terms.width(inner) == terms.width(term);
            is_shift.then(|| {
                let width = terms.width(term);
                (inner, Bits::one(width).shl(&Bits::new(width, shift.into())))
            })
        }
        _ => None,
    }
}

/// A term times a constant that isn't zero.
fn times(terms: &mut Terms, term: Term, factor: &Bits) -> Term {
    let width = factor.width();
    match factor.power_of_two() {
        Some(0) => term,
        Some(shift) => {
            let low = terms.make_indexed(Op::Extract, &[width - 1 - shift, 0], &[term]);
            let zeros = terms.bits(&Bits::zero(shift));
            terms.make(Op::Concat, &[low, zeros])
        }
        None => {
            let factor = terms.bits(factor);
            terms.make(Op::BvMul, &[term, factor])
        }
    }
}

/// The sum of two terms, or a multiple of one, with like terms collected.
pub(crate) fn simplify_sum(terms: &mut Terms, term: Term) -> Option<Term> {
    if terms.op(term) == Op::BvMul && multiple(terms, term).is_none() {
        return None;
    }
    let sum = match Sum::of(terms, term) {
        Some(sum) => sum,
        None => shallow(terms, term)?,
    };
    let result = sum.build(terms);
    (result != term).then_some(result)
}

/// A sum that is too large: only the constants of the two sides are put together.
fn shallow(terms: &Terms, term: Term) -> Option<Sum> {
    if terms.op(term) != Op::BvAdd {
        return None;
    }
    let width = terms.width(term);
    let mut sum = Sum { parts: Vec::new(), constant: Bits::zero(width) };
    for &arg in terms.args(term) {
        let (part, constant) = match (terms.op(arg), terms.args(arg)) {
            (Op::BvAdd, &[part, constant]) if terms.op(constant) == Op::BvValue => {
                (part, terms.bits_of(constant).expect("a value"))
            }
            _ => (arg, Bits::zero(width)),
        };
        sum.constant = sum.constant.add(&constant);
        sum.parts.push((part, Bits::one(width)));
    }
    sum.sort();
    Some(sum)
}

/// Whether two terms have a different value whatever the letters in them are.
pub(crate) fn differ(terms: &Terms, a: Term, b: Term) -> bool {
    use Op::*;
    match (terms.op(a), terms.op(b)) {
        (BvValue, BvValue) | (True, False) | (False, True) => a != b,
        (BvAdd | BvNot, _) | (_, BvAdd | BvNot) => {
            let (Some(a), Some(b)) = (Sum::of(terms, a), Sum::of(terms, b)) else { return false };
            let difference = a.minus(b);
            difference.parts.is_empty() && !difference.constant.is_zero()
        }
        _ => false,
    }
}

/// An equation between sums: equal parts cancel, and one unknown is solved for.
pub(crate) fn simplify_equation(terms: &mut Terms, term: Term) -> Option<Term> {
    let &[a, b] = terms.args(term) else { return None };
    let is_interesting = |term| matches!(terms.op(term), Op::BvAdd | Op::BvMul);
    if !is_interesting(a) && !is_interesting(b) {
        return None;
    }
    let mut sum = Sum::of(terms, a)?.minus(Sum::of(terms, b)?);
    if let Some(simpler) = without_products(terms, &sum) {
        sum = simpler;
    }
    let result = match &sum.parts[..] {
        [] => terms.bool(sum.constant.is_zero()),
        [(unknown, factor)] => solve(terms, *unknown, factor, &sum.constant.neg()),
        _ => {
            let (left, right) = two_sides(terms, sum);
            if (left, right) == (a, b) || (right, left) == (a, b) {
                return None;
            }
            terms.make(Op::Eq, &[left, right])
        }
    };
    (result != term).then_some(result)
}

/// The two sides of the equation that says that a sum is zero. No factor has a sign, apart
/// from the lowest number, which is its own opposite.
fn two_sides(terms: &mut Terms, mut sum: Sum) -> (Term, Term) {
    // Turn the signs around if that makes the first part positive.
    let lowest = Bits::min_signed(sum.constant.width());
    let first = sum.parts.iter().find(|(_, factor)| *factor != lowest);
    if first.is_some_and(|(_, factor)| factor.is_negative()) {
        sum.negate();
    }
    let is_left = |(_, factor): &(Term, Bits)| !factor.is_negative() || *factor == lowest;
    let (left, right) = sum.parts.into_iter().partition(is_left);
    let left = Sum { parts: left, constant: Bits::zero(lowest.width()) };
    let mut right = Sum { parts: right, constant: sum.constant };
    right.negate();
    (left.build(terms), right.build(terms))
}

/// The solution of `factor * unknown = constant`. The factor isn't zero.
fn solve(terms: &mut Terms, unknown: Term, factor: &Bits, constant: &Bits) -> Term {
    let width = factor.width();
    let twos = (0..width).find(|&place| factor.bit(place)).expect("the factor isn't zero");
    if (0..twos).any(|place| constant.bit(place)) {
        return terms.bool(false);
    }
    // An odd number has an inverse. Without the high bits, which are lost, the
    // factor is odd.
    let odd = factor.extract(width - 1, twos);
    let solution = terms.bits(&constant.extract(width - 1, twos).mul(&inverse(&odd)));
    let low = if twos == 0 {
        unknown
    } else {
        terms.make_indexed(Op::Extract, &[width - 1 - twos, 0], &[unknown])
    };
    terms.make(Op::Eq, &[low, solution])
}

/// The number that gives 1 when it's multiplied with an odd one. Each round of
/// Newton's method doubles the number of right bits.
fn inverse(odd: &Bits) -> Bits {
    let two = Bits::one(odd.width()).add(&Bits::one(odd.width()));
    let mut inverse = odd.clone();
    while !odd.mul(&inverse).is_one() {
        inverse = inverse.mul(&two.sub(&odd.mul(&inverse)));
    }
    inverse
}

/// A product with its factors in order, and all constants in one at the end.
pub(crate) fn simplify_product(terms: &mut Terms, term: Term) -> Option<Term> {
    let width = terms.width(term);
    let (mut factors, mut constant) = (Vec::new(), Bits::one(width));
    let mut open = terms.args(term).to_vec();
    while let Some(term) = open.pop() {
        if factors.len() + open.len() > MAX_PARTS {
            // Too large: only the order of the two factors counts.
            factors = terms.args(term).to_vec();
            constant = Bits::one(width);
            break;
        }
        match multiple(terms, term) {
            _ if terms.op(term) == Op::BvValue => {
                constant = constant.mul(&terms.bits_of(term).expect("a value"));
            }
            Some((inner, by)) => {
                constant = constant.mul(&by);
                open.push(inner);
            }
            None if terms.op(term) == Op::BvMul => open.extend(terms.args(term)),
            None => factors.push(term),
        }
    }
    if constant.is_zero() {
        return Some(terms.bits(&constant));
    }
    factors.sort_unstable();
    let product = factors.into_iter().reduce(|a, b| terms.make(Op::BvMul, &[a, b]));
    let result = match product {
        Some(product) => times(terms, product, &constant),
        None => terms.bits(&constant),
    };
    (result != term).then_some(result)
}
