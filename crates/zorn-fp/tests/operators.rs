//! Every operator, compared with exact numbers.

use zorn_fp::Floats;
use zorn_rewrite::Rewriter;
use zorn_term::{Bits, Evaluator, Float, Format, Model, Op, Rounding, Sort, Term, Terms, Value};

use Op::*;

/// An operator on constants, before and after the translation.
struct Case {
    terms: Terms,
    floats: Floats,
    constants: Vec<Term>,
    original: Term,
    plain: Term,
}

impl Case {
    fn new(op: Op, params: &[u32], sorts: impl Fn(&mut Terms) -> Vec<Sort>) -> Case {
        let mut terms = Terms::new();
        let sorts = sorts(&mut terms).into_iter().enumerate();
        let constants: Vec<Term> =
            sorts.map(|(place, sort)| terms.constant(&format!("x{place}"), sort)).collect();
        let original = terms.make_indexed(op, params, &constants);
        // The bits of the result have to be right, so ask for these.
        let is_float = !terms.is_bool(original) && !matches!(op, FpToUbv | FpToSbv | FpToBits);
        let original = if is_float { terms.make(FpToBits, &[original]) } else { original };
        let (mut floats, mut rewriter) = (Floats::default(), Rewriter::new());
        let plain = floats.translate(&mut terms, &mut rewriter, original).expect("supported");
        Case { terms, floats, constants, original, plain }
    }

    /// Whether both terms have the same value for these arguments.
    fn check(&self, values: &[Value]) {
        let mut plain = Model::default();
        for (constant, value) in self.constants.iter().zip(values) {
            let copy = self.floats.plain(self.terms.function(*constant).expect("a constant"));
            plain.set(&self.terms, copy, Vec::new(), Value::Bits(stored(value)));
        }
        let model = self.floats.model(&self.terms, plain.clone());
        for (&constant, value) in self.constants.iter().zip(values) {
            let function = self.terms.function(constant).expect("a constant");
            assert_eq!(model.apply(&self.terms, function, &[]), *value);
        }
        let expected = Evaluator::new(&self.terms, &model).value(self.original);
        let found = Evaluator::new(&self.terms, &plain).value(self.plain);
        assert_eq!(found, expected, "{:?} {values:?}", self.terms.op(self.original));
    }
}

/// The bits that stand for a value.
fn stored(value: &Value) -> Bits {
    match value {
        Value::Float(float) => float.bits().clone(),
        Value::Rounding(mode) => {
            let place = Rounding::ALL.iter().position(|other| other == mode);
            Bits::new(3, place.expect("it is there") as u64)
        }
        other => other.as_bits().clone(),
    }
}

fn floats(format: Format) -> Vec<Value> {
    let all = (0..1u64 << format.width()).map(|bits| Bits::new(format.width(), bits));
    let floats = all.filter_map(|bits| {
        let float = Float::from_bits(format, &bits);
        (*float.bits() == bits).then_some(Value::Float(float))
    });
    floats.collect()
}

/// Try all combinations of values.
fn check_all(case: &Case, choices: &[Vec<Value>]) {
    let count: usize = choices.iter().map(Vec::len).product();
    for mut number in 0..count {
        let values: Vec<Value> = choices
            .iter()
            .map(|choices| {
                let value = choices[number % choices.len()].clone();
                number /= choices.len();
                value
            })
            .collect();
        case.check(&values);
    }
}

fn modes() -> Vec<Value> {
    Rounding::ALL.map(Value::Rounding).into()
}

fn format(exponent: u32, digits: u32) -> Format {
    Format { exponent, digits }
}

/// Try an operator on all numbers of a format.
fn check_floats(op: Op, params: &[u32], format: Format, is_rounded: bool, count: usize) {
    let case = Case::new(op, params, |terms| {
        let sort = terms.float_sort(format);
        let mode = is_rounded.then(|| terms.rounding_sort());
        mode.into_iter().chain(vec![sort; count]).collect()
    });
    let mode = is_rounded.then(modes);
    let choices: Vec<Vec<Value>> = mode.into_iter().chain(vec![floats(format); count]).collect();
    check_all(&case, &choices);
}

#[test]
fn sums_and_products() {
    for format in [format(2, 2), format(2, 4), format(3, 2), format(3, 3), format(4, 2)] {
        for op in [FpAdd, FpSub, FpMul] {
            check_floats(op, &[], format, true, 2);
        }
    }
}

#[test]
fn quotients_and_rests() {
    for format in [format(2, 2), format(2, 4), format(3, 2), format(3, 3), format(4, 2)] {
        check_floats(FpDiv, &[], format, true, 2);
        check_floats(FpRem, &[], format, false, 2);
    }
}

#[test]
fn products_with_a_sum() {
    for format in [format(2, 2), format(2, 3), format(3, 2)] {
        check_floats(FpFma, &[], format, true, 3);
    }
}

#[test]
fn operators_on_one_number() {
    for format in [format(2, 2), format(2, 5), format(3, 3), format(3, 5), format(4, 4)] {
        for op in [FpSqrt, FpRound] {
            check_floats(op, &[], format, true, 1);
        }
        for op in [
            FpAbs,
            FpNeg,
            FpIsNormal,
            FpIsSubnormal,
            FpIsZero,
            FpIsInfinite,
            FpIsNan,
            FpIsNegative,
            FpIsPositive,
            FpToBits,
        ] {
            check_floats(op, &[], format, false, 1);
        }
    }
}

#[test]
fn comparisons() {
    for op in [FpLe, FpLt, FpGe, FpGt, FpEq, FpMin, FpMax, Eq, Distinct] {
        check_floats(op, &[], format(2, 2), false, 2);
        check_floats(op, &[], format(3, 3), false, 2);
    }
    for op in [FpLe, FpGt, FpEq, Eq, Distinct] {
        check_floats(op, &[], format(2, 2), false, 3);
    }
}

#[test]
fn conversions_between_formats() {
    let formats = [format(2, 2), format(2, 5), format(3, 3), format(4, 2), format(4, 6)];
    for from in formats {
        for to in formats {
            check_floats(ToFp, &[to.exponent, to.digits], from, true, 1);
        }
    }
}

#[test]
fn conversions_to_and_from_words() {
    for format in [format(2, 2), format(2, 5), format(3, 3), format(4, 2), format(4, 6)] {
        for width in 1..=9 {
            check_floats(FpToUbv, &[width], format, true, 1);
            check_floats(FpToSbv, &[width], format, true, 1);
            check_words(ToFp, format, width);
            check_words(ToFpUnsigned, format, width);
        }
    }
}

/// Convert all words of a width.
fn check_words(op: Op, format: Format, width: u32) {
    let words = (0..1u64 << width).map(|bits| Value::Bits(Bits::new(width, bits)));
    let case = Case::new(op, &[format.exponent, format.digits], |terms| {
        vec![terms.rounding_sort(), terms.bit_vec_sort(width)]
    });
    check_all(&case, &[modes(), words.collect()]);
}

/// A few random numbers of the usual size.
struct Singles(u64);

impl Singles {
    fn below(&mut self, limit: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        (self.0 >> 33) % limit
    }

    /// A number whose exponent isn't far from this one.
    fn next(&mut self, exponent: u64) -> Value {
        let exponent = exponent + self.below(25);
        let digits = [0, 1, (1 << 23) - 1, self.below(1 << 23)][self.below(4) as usize];
        let bits = self.below(2) << 31 | exponent << 23 | digits;
        Value::Float(Float::from_bits(format(8, 24), &Bits::new(32, bits)))
    }
}

#[test]
fn single_numbers() {
    let mut random = Singles(1);
    for (op, count) in [(FpAdd, 2), (FpMul, 2), (FpDiv, 2), (FpFma, 3), (FpSqrt, 1), (FpRound, 1)] {
        let case = Case::new(op, &[], |terms| {
            let sorts = vec![terms.float_sort(format(8, 24)); count];
            [terms.rounding_sort()].into_iter().chain(sorts).collect()
        });
        for round in 0..400 {
            let exponent = [1, 100, 127, 150, 230][round % 5];
            let mode = Value::Rounding(Rounding::ALL[random.below(5) as usize]);
            let numbers = (0..count).map(|_| random.next(exponent));
            case.check(&[mode].into_iter().chain(numbers).collect::<Vec<Value>>());
        }
    }
}
