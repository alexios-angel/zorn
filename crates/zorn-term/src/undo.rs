//! Solving equations of bit-vectors for a part of one side.

use rustc_hash::FxHashSet;

use crate::bits::Bits;
use crate::op::Op;
use crate::terms::{Term, Terms};

impl Terms {
    /// The term that `part` equals exactly if `whole` equals `target`. There is none if an
    /// operation on the way to the part can't be undone, or if the part occurs elsewhere too.
    pub fn undo(&mut self, whole: Term, target: Term, part: Term) -> Option<Term> {
        let (mut whole, mut target) = (whole, target);
        while whole != part {
            let args = self.args(whole).to_vec();
            let place = args.iter().position(|&arg| self.contains(arg, part))?;
            let mut others = args.clone();
            let inner = others.remove(place);
            if others.iter().any(|&other| self.contains(other, part)) {
                return None;
            }
            target = self.undo_one(self.op(whole), target, &others, place)?;
            whole = inner;
        }
        (!self.contains(target, part)).then_some(target)
    }

    /// Undo one operation, given its other arguments and the place of the missing one.
    fn undo_one(&mut self, op: Op, target: Term, others: &[Term], place: usize) -> Option<Term> {
        match (op, others) {
            (Op::BvNot | Op::BvNeg, []) => Some(self.make(op, &[target])),
            (Op::BvXor, _) => Some(self.make(op, &[&[target], others].concat())),
            (Op::BvAdd, _) => {
                let less = others.iter().map(|&other| self.make(Op::BvNeg, &[other]));
                let less: Vec<Term> = less.collect();
                Some(self.make(op, &[&[target], &less[..]].concat()))
            }
            (Op::BvSub, &[other]) if place == 0 => Some(self.make(Op::BvAdd, &[target, other])),
            (Op::BvSub, &[other]) => Some(self.make(op, &[other, target])),
            (Op::BvMul, &[factor]) => {
                let inverse = inverse(&self.bits_of(factor)?)?;
                let inverse = self.bits(&inverse);
                Some(self.make(op, &[inverse, target]))
            }
            _ => None,
        }
    }

    /// Whether a term is part of another one, outside of quantifiers or inside.
    fn contains(&self, term: Term, part: Term) -> bool {
        let (mut seen, mut found) = (FxHashSet::default(), false);
        self.visit_all(&[term], |term| seen.insert(term), |term| found |= term == part);
        found
    }
}

/// The number whose product with this one is 1. Only odd numbers have one.
fn inverse(number: &Bits) -> Option<Bits> {
    let one = Bits::one(number.width());
    if !number.bit(0) {
        return None;
    }
    // Each step doubles how many of the lowest bits are right (Newton's method).
    let mut inverse = number.clone();
    while number.mul(&inverse) != one {
        let two = one.add(&one);
        inverse = inverse.mul(&two.sub(&number.mul(&inverse)));
    }
    Some(inverse)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Evaluator, Model, Value};

    /// `x` is what makes the whole equal to `t`, for all values of three bits.
    fn check(terms: &mut Terms, whole: Term, [x, y, t]: [Term; 3]) {
        let solution = terms.undo(whole, t, x).expect("it can be undone");
        for number in 0..512 {
            let mut model = Model::default();
            for (place, term) in [x, y, t].into_iter().enumerate() {
                let value = Value::Bits(Bits::new(3, number >> (3 * place) & 7));
                model.set(terms, terms.function(term).unwrap(), vec![], value);
            }
            let mut values = Evaluator::new(terms, &model);
            let is_equal = values.value(whole) == values.value(t);
            assert_eq!(values.value(x) == values.value(solution), is_equal);
        }
    }

    #[test]
    fn undoing_gives_the_only_solution() {
        let mut terms = Terms::new();
        let sort = terms.bit_vec_sort(3);
        let [x, y, t] = ["x", "y", "t"].map(|name| terms.constant(name, sort));
        let five = terms.bits(&Bits::new(3, 5));
        for (op, args) in [
            (Op::BvNot, vec![x]),
            (Op::BvNeg, vec![x]),
            (Op::BvXor, vec![y, x, five]),
            (Op::BvAdd, vec![y, five, x]),
            (Op::BvSub, vec![x, y]),
            (Op::BvSub, vec![y, x]),
            (Op::BvMul, vec![x, five]),
        ] {
            let whole = terms.make(op, &args);
            check(&mut terms, whole, [x, y, t]);
            let outer = terms.make(Op::BvSub, &[y, whole]);
            check(&mut terms, outer, [x, y, t]);
        }
    }

    #[test]
    fn what_has_no_or_many_solutions_stays() {
        let mut terms = Terms::new();
        let sort = terms.bit_vec_sort(3);
        let [x, y, t] = ["x", "y", "t"].map(|name| terms.constant(name, sort));
        let six = terms.bits(&Bits::new(3, 6));
        for (op, args) in [
            (Op::BvMul, [x, six]),
            (Op::BvMul, [x, y]),
            (Op::BvAnd, [x, y]),
            (Op::BvAdd, [x, x]),
            (Op::BvSub, [y, t]),
        ] {
            let whole = terms.make(op, &args);
            assert_eq!(terms.undo(whole, t, x), None, "{op:?}");
        }
        let sum = terms.make(Op::BvAdd, &[x, y]);
        assert_eq!(terms.undo(sum, x, x), None);
    }
}
