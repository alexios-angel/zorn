//! The value of a term in a model.
//!
//! This follows the definitions of SMT-LIB word by word, and never looks at how a
//! solver simplifies or encodes a term. Every answer "sat" is checked with it.

use std::sync::Arc;

use num_bigint::BigInt;
use rustc_hash::FxHashMap;

use crate::bits::Bits;
use crate::datatype::Role;
use crate::float::Float;
use crate::model::{ArrayValue, Model, Value, values_equal};
use crate::op::Op;
use crate::rational::Rational;
use crate::terms::{Function, Term, Terms};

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

    /// The terms that this evaluator knows.
    pub fn terms(&self) -> &'a Terms {
        self.terms
    }

    /// The model that this evaluator works with.
    pub fn model(&self) -> &'a Model {
        self.model
    }

    /// Work out some terms once more, arguments first, because what they are made of has got
    /// other values since.
    pub fn work_out_again(&mut self, terms: &[Term]) {
        for &term in terms {
            self.values.remove(&term);
            self.value(term);
        }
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
            open.extend(self.terms.open_args(next).iter().copied().filter(is_missing));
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
        let args = self.terms.open_args(term).iter();
        let args: Vec<&Value> = args.map(|arg| &self.values[arg]).collect();
        let bools = || args.iter().map(|value| value.as_bool());
        match self.terms.op(term) {
            Apply => {
                let function = self.terms.function(term).expect("an application");
                let args: Vec<Value> = args.into_iter().cloned().collect();
                self.apply_function(function, args)
            }
            BvValue | NumValue | True | False | RoundNearestEven | RoundNearestAway
            | RoundPositive | RoundNegative | RoundToZero => self.literal(term),
            Not => Value::Bool(!args[0].as_bool()),
            And => Value::Bool(bools().all(|value| value)),
            Or => Value::Bool(bools().any(|value| value)),
            Xor => Value::Bool(bools().fold(false, |a, b| a != b)),
            // The last argument is the conclusion.
            Implies => Value::Bool(
                bools().rev().skip(1).any(|value| !value) || args[args.len() - 1].as_bool(),
            ),
            Eq | Distinct => Value::Bool(self.compare(term, &args)),
            Ite => args[if args[0].as_bool() { 1 } else { 2 }].clone(),
            Add | Sub | Mul | Div | IntDiv | Mod | Abs | Le | Lt | Ge | Gt | ToReal | ToInt
            | IsInt | Divisible => {
                let numbers: Vec<&Rational> = args.iter().map(|arg| arg.as_number()).collect();
                self.apply_to_numbers(term, &numbers)
            }
            Select => args[0].as_array().select(args[1]).clone(),
            Store => {
                let array = args[0].as_array().store(args[1].clone(), args[2].clone());
                Value::Array(Arc::new(array.canonical(self.terms, self.terms.sort(term))))
            }
            ConstArray => Value::Array(Arc::new(ArrayValue::constant(args[0].clone()))),
            Forall | Exists | Var | Pattern | ArrayDiff => unreachable!("its value has to be set"),
            op if op.is_about_floats() => self.apply_to_floats(term, &args),
            FromBits => Value::Bits(Bits::from_bits(&bools().collect::<Vec<bool>>())),
            _ => {
                let bits: Vec<&Bits> = args.iter().map(|arg| arg.as_bits()).collect();
                match bits[..] {
                    [a, b] if self.terms.is_bool(term) => {
                        Value::Bool(compare_bits(self.terms.op(term), a, b))
                    }
                    _ => self.apply_to_bits(term, &bits),
                }
            }
        }
    }

    /// What a function gives. The model decides that, unless a datatype does.
    fn apply_function(&self, function: Function, args: Vec<Value>) -> Value {
        let place = |value: &Value| match value {
            Value::Data(place, _) => *place as usize,
            other => panic!("expected a value of a datatype, not {other:?}"),
        };
        match self.terms.role(function) {
            Some(Role::Constructor(place)) => Value::Data(place as u32, args.into()),
            Some(Role::Tester(tested)) => Value::Bool(place(&args[0]) == tested),
            Some(Role::Field(constructor, number)) if place(&args[0]) == constructor => {
                let Value::Data(_, fields) = &args[0] else { unreachable!("it has a place") };
                fields[number].clone()
            }
            _ => self.model.apply(self.terms, function, &args),
        }
    }

    /// The value of a term that is written as one.
    fn literal(&self, term: Term) -> Value {
        match self.terms.op(term) {
            Op::BvValue => Value::Bits(self.terms.bits_of(term).expect("a value")),
            Op::NumValue => Value::Number(self.terms.number_of(term).expect("a value")),
            Op::True => Value::Bool(true),
            Op::False => Value::Bool(false),
            _ => Value::Rounding(self.terms.rounding_of(term).expect("a value")),
        }
    }

    /// Whether all arguments of `=` are equal, or no two of `distinct` are.
    fn compare(&self, term: Term, args: &[&Value]) -> bool {
        let sort = self.terms.sort(self.terms.args(term)[0]);
        let equal = |a: usize, b: usize| values_equal(self.terms, sort, args[a], args[b]);
        match self.terms.op(term) {
            Op::Eq => (1..args.len()).all(|place| equal(place - 1, place)),
            _ => (0..args.len()).all(|b| !(0..b).any(|a| equal(a, b))),
        }
    }

    fn apply_to_bits(&self, term: Term, args: &[&Bits]) -> Value {
        use Op::*;
        let (first, param) = (args[0], |place| self.terms.param(term, place));
        // The operators of the theory that take two arguments, or more from the left.
        let fold = |operation: fn(&Bits, &Bits) -> Bits| {
            args[1..].iter().fold(first.clone(), |result, arg| operation(&result, arg))
        };
        Value::Bits(match self.terms.op(term) {
            BvNego => return Value::Bool(*first == Bits::min_signed(first.width())),
            BitOf => return Value::Bool(first.bit(param(0))),
            BvNot => first.not(),
            BvNeg => first.neg(),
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
            BvComp => Bits::new(1, (first == args[1]).into()),
            Extract => first.extract(param(0), param(1)),
            ZeroExtend => first.zero_extend(param(0)),
            SignExtend => first.sign_extend(param(0)),
            RotateLeft => first.rotate_left(param(0)),
            RotateRight => first.rotate_left(first.width() - param(0) % first.width()),
            Repeat => (1..param(0)).fold(first.clone(), |result, _| result.concat(first)),
            op => unreachable!("{} doesn't give a bit-vector", op.name()),
        })
    }

    fn apply_to_floats(&self, term: Term, args: &[&Value]) -> Value {
        use Op::*;
        let op = self.terms.op(term);
        let mode = || args[0].as_rounding();
        let float = |place: usize| args[place].as_float();
        let ordered = |fits: fn(&Float, &Float) -> bool| {
            Value::Bool(args.windows(2).all(|pair| fits(pair[0].as_float(), pair[1].as_float())))
        };
        let is = |test: fn(&Float) -> bool| Value::Bool(test(float(0)));
        Value::Float(match op {
            FpAbs => float(0).abs(),
            FpNeg => float(0).neg(),
            FpAdd => float(1).add(mode(), float(2)),
            FpSub => float(1).add(mode(), &float(2).neg()),
            FpMul => float(1).mul(mode(), float(2)),
            FpDiv => float(1).div(mode(), float(2)),
            FpFma => float(1).fma(mode(), float(2), float(3)),
            FpSqrt => float(1).sqrt(mode()),
            FpRem => float(0).rem(float(1)),
            FpRound => float(1).round_to_integral(mode()),
            FpMin | FpMax => self.min_or_max(term, float(0), float(1)),
            Fp | ToFp | ToFpUnsigned => self.make_float(term, args),
            FpLe => return ordered(|a, b| a.is_less(b) || a.is_same_number(b)),
            FpLt => return ordered(Float::is_less),
            FpGe => return ordered(|a, b| b.is_less(a) || a.is_same_number(b)),
            FpGt => return ordered(|a, b| b.is_less(a)),
            FpEq => return ordered(Float::is_same_number),
            FpIsNormal => return is(Float::is_normal),
            FpIsSubnormal => return is(Float::is_subnormal),
            FpIsZero => return is(Float::is_zero),
            FpIsInfinite => return is(Float::is_infinite),
            FpIsNan => return is(Float::is_nan),
            FpIsNegative => return is(Float::is_negative),
            FpIsPositive => return is(Float::is_positive),
            FpToBits => return Value::Bits(float(0).bits().clone()),
            // SMT-LIB leaves open what this is for NaN and infinity. This solver only takes
            // terms for which it doesn't matter.
            FpToReal => return Value::Number(float(0).number().unwrap_or(Rational::ZERO)),
            _ => return self.to_whole(term, args),
        })
    }

    /// A number from its parts, from its bits, or from a number of another kind.
    fn make_float(&self, term: Term, args: &[&Value]) -> Float {
        let format = self.terms.format(term);
        match args {
            [bits] => Float::from_bits(format, bits.as_bits()),
            [sign, exponent, digits] => {
                let bits = sign.as_bits().concat(exponent.as_bits()).concat(digits.as_bits());
                Float::from_bits(format, &bits)
            }
            [mode, number] => {
                let number = match number {
                    Value::Float(float) => return float.convert(format, mode.as_rounding()),
                    Value::Number(number) => number.clone(),
                    Value::Bits(bits) if self.terms.op(term) == Op::ToFp => bits.to_signed().into(),
                    bits => unsigned(bits.as_bits()).into(),
                };
                Float::round(format, mode.as_rounding(), &number)
            }
            _ => unreachable!("it has another sort"),
        }
    }

    /// The smaller or the larger number. A number is preferred to NaN.
    fn min_or_max(&self, term: Term, a: &Float, b: &Float) -> Float {
        if a.is_zero() && b.is_zero() && a != b {
            return match self.terms.known_open_case(term) {
                Some(function) => {
                    let args = [Value::Float(a.clone())];
                    let is_negative = self.model.apply(self.terms, function, &args).as_bool();
                    Float::zero(a.format(), is_negative)
                }
                None => Float::zero(a.format(), false),
            };
        }
        let is_first = match self.terms.op(term) {
            _ if a.is_nan() || b.is_nan() => b.is_nan(),
            Op::FpMin => a.is_less(b),
            _ => b.is_less(a),
        };
        if is_first { a.clone() } else { b.clone() }
    }

    /// The nearest whole number as a bit-vector.
    fn to_whole(&self, term: Term, args: &[&Value]) -> Value {
        let width = self.terms.width(term);
        let is_signed = self.terms.op(term) == Op::FpToSbv;
        let number = args[1].as_float().to_integer(args[0].as_rounding());
        if let Some(bits) = number.and_then(|number| Bits::fitting(width, &number, is_signed)) {
            return Value::Bits(bits);
        }
        match self.terms.known_open_case(term) {
            Some(function) => {
                let args: Vec<Value> = args.iter().map(|&arg| arg.clone()).collect();
                self.model.apply(self.terms, function, &args)
            }
            None => Value::Bits(Bits::zero(width)),
        }
    }

    fn apply_to_numbers(&self, term: Term, args: &[&Rational]) -> Value {
        use Op::*;
        let op = self.terms.op(term);
        let first = args[0];
        let ordered = |fits: fn(&Rational, &Rational) -> bool| {
            Value::Bool(args.windows(2).all(|pair| fits(pair[0], pair[1])))
        };
        let from_the_left = |step: &dyn Fn(Rational, &Rational) -> Rational| {
            Value::Number(args[1..].iter().fold(first.clone(), |result, &arg| step(result, arg)))
        };
        match op {
            Add => from_the_left(&|a, b| &a + b),
            Sub if args.len() == 1 => Value::Number(-first),
            Sub => from_the_left(&|a, b| &a - b),
            Mul => from_the_left(&|a, b| &a * b),
            Div | IntDiv | Mod => from_the_left(&|a, b| self.divide(op, a, b)),
            Abs => Value::Number(first.abs()),
            Le => ordered(|a, b| a <= b),
            Lt => ordered(|a, b| a < b),
            Ge => ordered(|a, b| a >= b),
            Gt => ordered(|a, b| a > b),
            ToReal => Value::Number(first.clone()),
            ToInt => Value::Number(first.floor()),
            IsInt => Value::Bool(first.is_integer()),
            _ => {
                // Only zero is a multiple of zero.
                let by = Rational::from(i64::from(self.terms.param(term, 0)));
                Value::Bool(first.is_zero() || (!by.is_zero() && (first / &by).is_integer()))
            }
        }
    }

    fn divide(&self, op: Op, number: Rational, by: &Rational) -> Rational {
        match op {
            _ if by.is_zero() => match self.terms.known_by_zero(op) {
                Some(function) => {
                    let args = [Value::Number(number)];
                    self.model.apply(self.terms, function, &args).as_number().clone()
                }
                None => Rational::ZERO,
            },
            Op::Div => &number / by,
            Op::IntDiv => number.euclidean_div(by),
            _ => &number - &(by * &number.euclidean_div(by)),
        }
    }
}

fn compare_bits(op: Op, a: &Bits, b: &Bits) -> bool {
    use Op::*;
    match op {
        BvUlt => a.ult(b),
        BvUle => !b.ult(a),
        BvUgt => b.ult(a),
        BvUge => !a.ult(b),
        BvSlt => a.slt(b),
        BvSle => !b.slt(a),
        BvSgt => b.slt(a),
        BvSge => !a.slt(b),
        BvUaddo => !fits_unsigned(a, unsigned(a) + unsigned(b)),
        BvUsubo => !fits_unsigned(a, unsigned(a) - unsigned(b)),
        BvUmulo => !fits_unsigned(a, unsigned(a) * unsigned(b)),
        BvSaddo => !fits_signed(a, a.to_signed() + b.to_signed()),
        BvSsubo => !fits_signed(a, a.to_signed() - b.to_signed()),
        BvSmulo => !fits_signed(a, a.to_signed() * b.to_signed()),
        // Only the lowest number divided by -1 is too large.
        BvSdivo => *a == Bits::min_signed(a.width()) && b.is_ones(),
        _ => unreachable!("{} doesn't compare two bit-vectors", op.name()),
    }
}

fn unsigned(bits: &Bits) -> BigInt {
    bits.to_biguint().into()
}

fn fits_unsigned(like: &Bits, number: BigInt) -> bool {
    Bits::fitting(like.width(), &number, false).is_some()
}

fn fits_signed(like: &Bits, number: BigInt) -> bool {
    Bits::fitting(like.width(), &number, true).is_some()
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

    fn with_numbers(terms: &mut Terms, op: Op, params: &[u32], args: &[i64]) -> Term {
        let args: Vec<Term> =
            args.iter().map(|&number| terms.number(Sort::INT, &number.into())).collect();
        terms.make_indexed(op, params, &args)
    }

    #[test]
    fn numbers_follow_smt_lib() {
        let mut terms = Terms::new();
        for (op, args, expected) in [
            (Op::IntDiv, &[7, 2][..], 3),
            (Op::IntDiv, &[-7, 2], -4),
            (Op::IntDiv, &[7, -2], -3),
            (Op::IntDiv, &[-7, -2], 4),
            (Op::Mod, &[-7, 2], 1),
            (Op::Mod, &[-7, -2], 1),
            (Op::Sub, &[7], -7),
            (Op::Sub, &[7, 2, 1], 4),
            (Op::Mul, &[7, 2, -2], -28),
            (Op::Abs, &[-7], 7),
        ] {
            let term = with_numbers(&mut terms, op, &[], args);
            let value = Evaluator::new(&terms, &Model::default()).value(term);
            assert_eq!(value, Value::Number(expected.into()), "{op:?} {args:?}");
        }
    }

    #[test]
    fn numbers_are_compared_as_in_smt_lib() {
        let mut terms = Terms::new();
        for (op, params, args, expected) in [
            (Op::Lt, &[][..], &[1, 2, 7][..], true),
            (Op::Lt, &[], &[1, 7, 2], false),
            (Op::Le, &[], &[2, 2], true),
            (Op::Gt, &[], &[2, 2], false),
            (Op::Divisible, &[7], &[-7], true),
            (Op::Divisible, &[2], &[7], false),
            (Op::Divisible, &[0], &[7], false),
        ] {
            let formula = with_numbers(&mut terms, op, params, args);
            assert_eq!(holds(&terms, formula), expected, "{op:?} {args:?}");
        }
        let half = terms.number(Sort::REAL, &Rational::new((-1).into(), 2.into()));
        let is_whole = terms.make(Op::IsInt, &[half]);
        assert!(!holds(&terms, is_whole));
        let floor = terms.make(Op::ToInt, &[half]);
        let value = Evaluator::new(&terms, &Model::default()).value(floor);
        assert_eq!(value, Value::Number((-1).into()));
    }

    /// The result is a function of the first argument, and a model says which one.
    #[test]
    fn a_model_says_what_a_division_by_zero_gives() {
        let mut terms = Terms::new();
        let [zero, five] = [0, 5].map(|number| terms.number(Sort::INT, &number.into()));
        let quotient = terms.make(Op::IntDiv, &[five, zero]);
        let rest = terms.make(Op::Mod, &[five, zero]);
        let mut model = Model::default();
        assert_eq!(Evaluator::new(&terms, &model).value(quotient), Value::Number(0.into()));
        let function = terms.by_zero(Op::IntDiv);
        model.set(&terms, function, vec![Value::Number(5.into())], Value::Number(9.into()));
        let mut values = Evaluator::new(&terms, &model);
        assert_eq!(values.value(quotient), Value::Number(9.into()));
        assert_eq!(values.value(rest), Value::Number(0.into()));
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
