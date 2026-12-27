//! Differences and multiples with small circuits.

use zorn_term::{Bits, Op, Term, Terms};

/// A term with the same value as a difference or as a multiple, but with a smaller circuit.
/// The rule `polynomial` says that they are equal. Other terms have none.
pub(crate) fn with_small_circuit(terms: &mut Terms, term: Term) -> Option<Term> {
    if let Some((x, y)) = terms.difference(term) {
        return Some(subtract(terms, Some(x), y));
    }
    let (Op::BvMul, &[x, factor]) = (terms.op(term), terms.args(term)) else { return None };
    let digits = terms.bits_of(factor)?.digits();
    let mut sum = |negative| {
        let digits = digits.iter().filter(|digit| digit.1 == negative);
        let parts: Vec<Term> = digits.map(|&(place, _)| shifted(terms, x, place)).collect();
        parts.into_iter().reduce(|sum, part| terms.make(Op::BvAdd, &[sum, part]))
    };
    match (sum(false), sum(true)) {
        (plus, Some(minus)) => Some(subtract(terms, plus, minus)),
        (plus, None) => plus,
    }
}

/// `x - y` as `(bvnot (bvadd (bvnot x) y))`, which has a single addition. Without `x`, it's
/// zero.
fn subtract(terms: &mut Terms, x: Option<Term>, y: Term) -> Term {
    let not_x = match x {
        Some(x) => terms.make(Op::BvNot, &[x]),
        None => terms.bits(&Bits::ones(terms.width(y))),
    };
    let sum = terms.make(Op::BvAdd, &[not_x, y]);
    terms.make(Op::BvNot, &[sum])
}

/// `x` times a power of two.
fn shifted(terms: &mut Terms, x: Term, place: u32) -> Term {
    if place == 0 {
        return x;
    }
    let low = terms.make_indexed(Op::Extract, &[terms.width(x) - 1 - place, 0], &[x]);
    let zeros = terms.bits(&Bits::zero(place));
    terms.make(Op::Concat, &[low, zeros])
}
