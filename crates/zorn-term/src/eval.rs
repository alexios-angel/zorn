//! The value of a term in a model.
//!
//! This follows the definitions of SMT-LIB word by word, and never looks at how a
//! solver simplifies or encodes a term. Every answer "sat" is checked with it.

use std::sync::Arc;

use num_bigint::BigInt;
use rustc_hash::FxHashMap;

use crate::bits::Bits;
use crate::model::{ArrayValue, Model, Value, values_equal};
use crate::op::Op;
use crate::terms::{Term, Terms};

/// Works out the values of terms in one model. Each term is only worked out once.
pub struct Evaluator<'a> {
    terms: &'a Terms,
    model: &'a Model,
    values: FxHashMap<Term, Value>,
}

impl<'a> Evaluator<'a> {
    /// An evaluator for this model.
    pub fn new(terms: &'a Terms, model: &'a Model) -> Evaluator<'a> {
        Evaluator { terms, model, values: FxHashMap::default() }
    }

    /// Take this value for a term, and never look inside the term.
    pub fn set(&mut self, term: Term, value: Value) {
        self.values.insert(term, value);
    }

    /// The value of a term.
    pub fn value(&mut self, term: Term) -> Value {
        let mut open = vec![term];
        while let Some(&next) = open.last() {
            if self.values.contains_key(&next) {
                open.pop();
                continue;
            }
            let before = open.len();
            let is_missing = |arg: &Term| !self.values.contains_key(arg);
            open.extend(self.terms.args(next).iter().copied().filter(is_missing));
            if open.len() == before {
                let value = self.apply(next);
                self.values.insert(next, value);
                open.pop();
            }
        }
        self.values[&term].clone()
    }

    /// The value of a term whose arguments all have values.
    fn apply(&self, term: Term) -> Value {
        use Op::*;
        let terms = self.terms;
        let args = terms.args(term);
        let value = |index: usize| &self.values[&args[index]];
        let bool = |index: usize| value(index).as_bool();
        let bits = |index: usize| value(index).as_bits();
        let bools = || (0..args.len()).map(bool);
        let equal =
            |a: usize, b: usize| values_equal(terms, terms.sort(args[a]), value(a), value(b));
        // The operators of the theory that take two arguments, or more from the left.
        let fold = |operation: fn(&Bits, &Bits) -> Bits| {
            let first = bits(0).clone();
            Value::Bits(
                (1..args.len()).fold(first, |result, index| operation(&result, bits(index))),
            )
        };
        let compare = |relation: fn(&Bits, &Bits) -> bool| Value::Bool(relation(bits(0), bits(1)));
        match terms.op(term) {
            Apply => {
                let args: Vec<Value> = (0..args.len()).map(|index| value(index).clone()).collect();
                self.model.apply(terms, terms.function(term).expect("an application"), &args)
            }
            BvValue => Value::Bits(terms.bits_of(term).expect("a value")),
            True => Value::Bool(true),
            False => Value::Bool(false),
            Not => Value::Bool(!bool(0)),
            And => Value::Bool(bools().all(|value| value)),
            Or => Value::Bool(bools().any(|value| value)),
            Xor => Value::Bool(bools().fold(false, |a, b| a != b)),
            // The last argument is the conclusion.
            Implies => Value::Bool(
                bools().take(args.len() - 1).any(|value| !value) || bool(args.len() - 1),
            ),
            Eq => Value::Bool((1..args.len()).all(|index| equal(index - 1, index))),
            Distinct => {
                let pairs = (0..args.len()).flat_map(|b| (0..b).map(move |a| (a, b)));
                Value::Bool(!pairs.into_iter().any(|(a, b)| equal(a, b)))
            }
            Ite => value(if bool(0) { 1 } else { 2 }).clone(),
            BvNot => Value::Bits(bits(0).not()),
            BvNeg => Value::Bits(bits(0).neg()),
            BvAnd => fold(Bits::and),
            BvOr => fold(Bits::or),
            BvXor => fold(Bits::xor),
            BvNand => fold(|a, b| a.and(b).not()),
            BvNor => fold(|a, b| a.or(b).not()),
            BvXnor => fold(|a, b| a.xor(b).not()),
            BvAdd => fold(Bits::add),
            BvSub => fold(Bits::sub),
            BvMul => fold(Bits::mul),
            BvUdiv => fold(Bits::udiv),
            BvUrem => fold(Bits::urem),
            BvSdiv => fold(Bits::sdiv),
            BvSrem => fold(Bits::srem),
            BvSmod => fold(Bits::smod),
            BvShl => fold(Bits::shl),
            BvLshr => fold(Bits::lshr),
            BvAshr => fold(Bits::ashr),
            Concat => fold(Bits::concat),
            Extract => Value::Bits(bits(0).extract(terms.param(term, 0), terms.param(term, 1))),
            ZeroExtend => Value::Bits(bits(0).zero_extend(terms.param(term, 0))),
            SignExtend => Value::Bits(bits(0).sign_extend(terms.param(term, 0))),
            RotateLeft => Value::Bits(bits(0).rotate_left(terms.param(term, 0))),
            RotateRight => {
                let width = bits(0).width();
                Value::Bits(bits(0).rotate_left(width - terms.param(term, 0) % width))
            }
            Repeat => {
                let copies = 1..terms.param(term, 0);
                Value::Bits(copies.fold(bits(0).clone(), |result, _| result.concat(bits(0))))
            }
            BvComp => Value::Bits(Bits::new(1, (bits(0) == bits(1)).into())),
            BvUlt => compare(Bits::ult),
            BvUle => compare(|a, b| !b.ult(a)),
            BvUgt => compare(|a, b| b.ult(a)),
            BvUge => compare(|a, b| !a.ult(b)),
            BvSlt => compare(Bits::slt),
            BvSle => compare(|a, b| !b.slt(a)),
            BvSgt => compare(|a, b| b.slt(a)),
            BvSge => compare(|a, b| !a.slt(b)),
            BvNego => Value::Bool(*bits(0) == Bits::min_signed(bits(0).width())),
            BvUaddo => compare(|a, b| !fits_unsigned(a, unsigned(a) + unsigned(b))),
            BvUsubo => compare(|a, b| !fits_unsigned(a, unsigned(a) - unsigned(b))),
            BvUmulo => compare(|a, b| !fits_unsigned(a, unsigned(a) * unsigned(b))),
            BvSaddo => compare(|a, b| !fits_signed(a, a.to_signed() + b.to_signed())),
            BvSsubo => compare(|a, b| !fits_signed(a, a.to_signed() - b.to_signed())),
            BvSmulo => compare(|a, b| !fits_signed(a, a.to_signed() * b.to_signed())),
            // Only the lowest number divided by -1 is too large.
            BvSdivo => compare(|a, b| *a == Bits::min_signed(a.width()) && b.is_ones()),
            Select => value(0).as_array().select(value(1)).clone(),
            Store => {
                let array = value(0).as_array().store(value(1).clone(), value(2).clone());
                Value::Array(Arc::new(array.canonical(terms, terms.sort(term))))
            }
            ConstArray => Value::Array(Arc::new(ArrayValue::constant(value(0).clone()))),
            BitOf => Value::Bool(bits(0).bit(terms.param(term, 0))),
            FromBits => Value::Bits(Bits::from_bits(&bools().collect::<Vec<bool>>())),
        }
    }
}

fn unsigned(bits: &Bits) -> BigInt {
    bits.to_biguint().into()
}

fn fits_unsigned(like: &Bits, number: BigInt) -> bool {
    unsigned(&Bits::from_bigint(like.width(), &number)) == number
}

fn fits_signed(like: &Bits, number: BigInt) -> bool {
    Bits::from_bigint(like.width(), &number).to_signed() == number
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sort::Sort;

    fn number(terms: &mut Terms, width: u32, number: u64) -> Term {
        terms.bits(&Bits::new(width, number))
    }

    fn holds(terms: &Terms, formula: Term) -> bool {
        Evaluator::new(terms, &Model::default()).value(formula).as_bool()
    }

    #[test]
    fn overflow_is_seen_for_all_small_numbers() {
        let mut terms = Terms::new();
        for (a, b) in (0..8).flat_map(|a| (0..8).map(move |b| (a, b))) {
            let signed = |n: i64| if n >= 4 { n - 8 } else { n };
            let (x, y) = (number(&mut terms, 3, a as u64), number(&mut terms, 3, b as u64));
            let outside = |n: i64| !(0..8).contains(&n);
            let signed_outside = |n: i64| !(-4..4).contains(&n);
            for (op, expected) in [
                (Op::BvUaddo, outside(a + b)),
                (Op::BvUsubo, outside(a - b)),
                (Op::BvUmulo, outside(a * b)),
                (Op::BvSaddo, signed_outside(signed(a) + signed(b))),
                (Op::BvSsubo, signed_outside(signed(a) - signed(b))),
                (Op::BvSmulo, signed_outside(signed(a) * signed(b))),
                (
                    Op::BvSdivo,
                    b != 0 && signed_outside(signed(a) / signed(b).pow(u32::from(b != 0))),
                ),
            ] {
                let formula = terms.make(op, &[x, y]);
                assert_eq!(holds(&terms, formula), expected, "{op:?} {a} {b}");
            }
        }
    }

    #[test]
    fn functions_have_the_values_of_the_model() {
        let mut terms = Terms::new();
        let bit = terms.bit_vec_sort(1);
        let f = terms.declare("f", &[bit], bit);
        let zero = number(&mut terms, 1, 0);
        let f_of_zero = terms.apply(f, &[zero]).unwrap();
        let mut model = Model::default();
        model.set(&terms, f, vec![Value::Bits(Bits::zero(1))], Value::Bits(Bits::one(1)));
        assert_eq!(Evaluator::new(&terms, &model).value(f_of_zero), Value::Bits(Bits::one(1)));
    }

    /// These have other defaults, but the same elements in both places.
    #[test]
    fn equal_arrays_are_one_value() {
        let mut terms = Terms::new();
        let places = [0, 1].map(|place| number(&mut terms, 1, place));
        let sort = terms.array_sort(terms.sort(places[0]), Sort::BOOL);
        let elements = [false, true].map(|element| terms.bool(element));
        let [none, all] =
            elements.map(|element| terms.make_indexed(Op::ConstArray, &[sort.0], &[element]));
        let once = terms.make(Op::Store, &[all, places[0], elements[0]]);
        let twice = terms.make(Op::Store, &[once, places[1], elements[0]]);
        let equations = [twice, once].map(|array| terms.make(Op::Eq, &[array, none]));
        assert_eq!(equations.map(|equation| holds(&terms, equation)), [true, false]);
        // A function can't tell them apart.
        let value = |term| Evaluator::new(&terms, &Model::default()).value(term);
        assert_eq!(value(twice), value(none));
    }

    #[test]
    fn more_than_two_arguments() {
        let mut terms = Terms::new();
        let (yes, no) = (terms.bool(true), terms.bool(false));
        for (op, args, expected) in [
            (Op::Implies, vec![yes, no, no], true),
            (Op::Implies, vec![yes, yes, no], false),
            (Op::Xor, vec![yes, yes, yes], true),
            (Op::Distinct, vec![yes, no, yes], false),
            (Op::Eq, vec![yes, yes, no], false),
            (Op::And, vec![yes, yes], true),
            (Op::Or, vec![no, no], false),
        ] {
            let formula = terms.make(op, &args);
            assert_eq!(holds(&terms, formula), expected, "{op:?} {args:?}");
        }
    }

    #[test]
    fn single_bits_make_the_number_again() {
        let mut terms = Terms::new();
        let five = number(&mut terms, 3, 5);
        let bits: Vec<Term> =
            (0..3).map(|place| terms.make_indexed(Op::BitOf, &[place], &[five])).collect();
        assert_eq!([0, 1, 2].map(|place| holds(&terms, bits[place])), [true, false, true]);
        let again = terms.make(Op::FromBits, &bits);
        assert_eq!(terms.width(again), 3);
        let value = Evaluator::new(&terms, &Model::default()).value(again);
        assert_eq!(value, Value::Bits(Bits::new(3, 5)));
        assert!(terms.add(Op::BitOf, &[3], &[five]).is_err());
    }

    #[test]
    fn deep_terms_dont_overflow_the_stack() {
        let mut terms = Terms::new();
        let mut formula = terms.bool(true);
        for _ in 0..200_000 {
            formula = terms.make(Op::Not, &[formula]);
        }
        assert!(holds(&terms, formula));
    }
}
