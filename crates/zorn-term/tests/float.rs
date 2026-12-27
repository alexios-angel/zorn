//! Exact floating-point numbers, compared with those of the processor.

use zorn_term::{Bits, Float, Format, Rational, Rounding};

const SINGLE: Format = Format { exponent: 8, digits: 24 };
const DOUBLE: Format = Format { exponent: 11, digits: 53 };
const EVEN: Rounding = Rounding::NearestEven;

/// A small random number generator, the same one in every run.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    /// Numbers with few digits, and those next to where the exponent changes, find more than
    /// numbers of which every bit is random.
    fn stored(&mut self, format: Format) -> u64 {
        let digits = format.digits - 1;
        let largest = (1u64 << format.exponent) - 1;
        let exponent = match self.next() % 8 {
            0 => 0,
            1 => 1,
            2 => largest,
            3 => largest - 1,
            4 => self.next() & largest,
            _ => largest / 2 + self.next() % 60 - 30,
        };
        let fraction = match self.next() % 4 {
            0 => 0,
            1 => self.next() % 4,
            2 => (self.next() % 4).wrapping_neg(),
            _ => self.next(),
        };
        let fraction = fraction & ((1 << digits) - 1);
        (self.next() & 1) << (format.width() - 1) | exponent << digits | fraction
    }

    fn single(&mut self) -> f32 {
        f32::from_bits(self.stored(SINGLE) as u32)
    }

    fn double(&mut self) -> f64 {
        f64::from_bits(self.stored(DOUBLE))
    }
}

fn single(number: f32) -> Float {
    Float::from_bits(SINGLE, &Bits::new(32, number.to_bits().into()))
}

fn double(number: f64) -> Float {
    Float::from_bits(DOUBLE, &Bits::new(64, number.to_bits()))
}

#[test]
fn single_numbers_are_those_of_the_processor() {
    let mut random = Random(1);
    for _ in 0..20_000 {
        let (x, y, z) = (random.single(), random.single(), random.single());
        let (a, b, c) = (single(x), single(y), single(z));
        assert_eq!(a.add(EVEN, &b), single(x + y), "{x:e} + {y:e}");
        assert_eq!(a.mul(EVEN, &b), single(x * y), "{x:e} * {y:e}");
        assert_eq!(a.div(EVEN, &b), single(x / y), "{x:e} / {y:e}");
        assert_eq!(a.fma(EVEN, &b, &c), single(x.mul_add(y, z)), "{x:e} * {y:e} + {z:e}");
        assert_eq!(a.sqrt(EVEN), single(x.sqrt()), "{x:e}");
        assert_eq!(a.convert(DOUBLE, EVEN), double(x.into()), "{x:e}");
        for (mode, whole) in [
            (EVEN, x.round_ties_even()),
            (Rounding::NearestAway, x.round()),
            (Rounding::Positive, x.ceil()),
            (Rounding::Negative, x.floor()),
            (Rounding::Zero, x.trunc()),
        ] {
            assert_eq!(a.round_to_integral(mode), single(whole), "{x:e} {mode:?}");
        }
        assert_eq!((a.neg(), a.abs()), (single(-x), single(x.abs())), "{x:e}");
    }
}

#[test]
fn double_numbers_are_those_of_the_processor() {
    let mut random = Random(2);
    for _ in 0..10_000 {
        let (x, y, z) = (random.double(), random.double(), random.double());
        let (a, b, c) = (double(x), double(y), double(z));
        assert_eq!(a.add(EVEN, &b), double(x + y), "{x:e} + {y:e}");
        assert_eq!(a.mul(EVEN, &b), double(x * y), "{x:e} * {y:e}");
        assert_eq!(a.div(EVEN, &b), double(x / y), "{x:e} / {y:e}");
        assert_eq!(a.fma(EVEN, &b, &c), double(x.mul_add(y, z)), "{x:e} * {y:e} + {z:e}");
        assert_eq!(a.sqrt(EVEN), double(x.sqrt()), "{x:e}");
        assert_eq!(a.convert(SINGLE, EVEN), single(x as f32), "{x:e}");
    }
}

#[test]
fn numbers_are_ordered_and_named_as_by_the_processor() {
    let mut random = Random(3);
    for round in 0..50_000 {
        let x = random.single();
        let y = if round % 4 == 0 { -x } else { random.single() };
        let (a, b) = (single(x), single(y));
        assert_eq!((a.is_less(&b), a.is_same_number(&b)), (x < y, x == y), "{x:e} {y:e}");
        assert_eq!((a.is_nan(), a.is_infinite()), (x.is_nan(), x.is_infinite()), "{x:e}");
        assert_eq!((a.is_normal(), a.is_subnormal()), (x.is_normal(), x.is_subnormal()), "{x:e}");
        assert_eq!(a.is_zero(), x == 0.0, "{x:e}");
        let signs = (x.is_sign_negative() && !x.is_nan(), x.is_sign_positive() && !x.is_nan());
        assert_eq!((a.is_negative(), a.is_positive()), signs, "{x:e}");
    }
}

/// Round an exact number in all ways, and compare with the sorted numbers of the format.
fn check_directions(known: &[Rational], round: impl Fn(Rounding) -> Rational, exact: &Rational) {
    let below = known.iter().rfind(|&number| number <= exact).expect("it is small").clone();
    let above = known.iter().find(|&number| number >= exact).expect("it is small").clone();
    assert_eq!((round(Rounding::Negative), round(Rounding::Positive)), (below, above));
    let nearer = if exact.is_negative() { Rounding::Positive } else { Rounding::Negative };
    assert_eq!(round(Rounding::Zero), round(nearer));
    let distance = |number: &Rational| (exact - number).abs();
    let least = known.iter().map(distance).min().expect("there are some");
    assert_eq!(distance(&round(EVEN)), least);
    let away = round(Rounding::NearestAway);
    assert_eq!(distance(&away), least);
    assert!(known.iter().all(|other| distance(other) > least || other.abs() <= away.abs()));
}

/// For each way to round, no number of the format is between the result and the exact number.
#[test]
fn directions_agree_with_the_order_of_the_numbers() {
    let format = Format { exponent: 3, digits: 3 };
    let floats = (0..64).map(|bits| Float::from_bits(format, &Bits::new(6, bits)));
    let mut known: Vec<Rational> = floats.filter_map(|float| float.number()).collect();
    known.sort();
    let largest = known.last().expect("there are some").clone();
    for sixteenths in -300..=300i64 {
        let exact = &Rational::from(sixteenths) / &Rational::from(64);
        assert!(exact.abs() <= largest);
        let round = |mode| Float::round(format, mode, &exact).number().expect("it is small");
        check_directions(&known, round, &exact);
    }
}

#[test]
fn too_large_numbers_become_infinite_or_the_largest_one() {
    let largest = single(f32::MAX);
    for (mode, up, down) in [
        (EVEN, true, true),
        (Rounding::NearestAway, true, true),
        (Rounding::Positive, true, false),
        (Rounding::Negative, false, true),
        (Rounding::Zero, false, false),
    ] {
        let expected = |is_infinite| match is_infinite {
            true => single(f32::INFINITY),
            false => largest.clone(),
        };
        assert_eq!(largest.add(mode, &largest), expected(up), "{mode:?}");
        let sum = largest.neg().add(mode, &largest.neg());
        assert_eq!(sum, expected(down).neg(), "{mode:?}");
    }
}

#[test]
fn the_rest_is_from_the_nearest_multiple() {
    for (x, y, rest) in [
        (5.0, 3.0, -1.0),
        (-5.0, 3.0, 1.0),
        (6.0, 4.0, -2.0),
        (2.0, 4.0, 2.0),
        (-3.0, 3.0, -0.0),
        (3.0, f32::INFINITY, 3.0),
        (3.0, 0.0, f32::NAN),
        (f32::INFINITY, 3.0, f32::NAN),
        (f32::MAX, 3.0, 0.0),
        (1e30, f32::from_bits(1), 0.0),
    ] {
        assert_eq!(single(x).rem(&single(y)), single(rest), "{x:e} {y:e}");
    }
}
