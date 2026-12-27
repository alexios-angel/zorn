//! Floating-point numbers of any size.
//!
//! This follows the definitions of SMT-LIB and IEEE 754: work with exact numbers, and round
//! the result once. It is slow and simple on purpose, because it checks the circuits.

use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, ToPrimitive, Zero};

use crate::bits::Bits;
use crate::rational::Rational;

/// Which of the two nearest numbers a result becomes.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Rounding {
    /// To the nearest one, and to the even one of two.
    NearestEven,
    /// To the nearest one, and away from zero if both are as near.
    NearestAway,
    /// Up.
    Positive,
    /// Down.
    Negative,
    /// Towards zero.
    Zero,
}

impl Rounding {
    /// All of them. The place of each one is also its number in circuits.
    pub const ALL: [Rounding; 5] = [
        Rounding::NearestEven,
        Rounding::NearestAway,
        Rounding::Positive,
        Rounding::Negative,
        Rounding::Zero,
    ];

    /// Whether a number between two others gets the size of the larger one. `is_odd` says so
    /// of the smaller one, and `rest` compares what is left of the number with the middle.
    fn is_up(self, is_negative: bool, is_odd: bool, rest: &Rational) -> bool {
        let half = Rational::new(1.into(), 2.into());
        match self {
            Rounding::NearestEven => *rest > half || (*rest == half && is_odd),
            Rounding::NearestAway => *rest >= half,
            _ => !rest.is_zero() && self.is_outwards(is_negative),
        }
    }

    /// Whether numbers beyond the largest one become infinite.
    fn is_outwards(self, is_negative: bool) -> bool {
        match self {
            Rounding::NearestEven | Rounding::NearestAway => true,
            Rounding::Positive => !is_negative,
            Rounding::Negative => is_negative,
            Rounding::Zero => false,
        }
    }

    /// The nearest whole number in this direction.
    fn whole(self, number: &Rational) -> Rational {
        let (size, floor) = (number.abs(), number.abs().floor());
        let is_odd = floor.numer().bit(0);
        let is_up = self.is_up(number.is_negative(), is_odd, &(&size - &floor));
        let size = if is_up { &floor + &Rational::ONE } else { floor };
        if number.is_negative() { -&size } else { size }
    }
}

/// How many bits a number has for its exponent and for its digits. One of the digits isn't
/// stored, and the sign takes its place.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Format {
    /// The bits of the exponent.
    pub exponent: u32,
    /// The digits, with the one that isn't stored.
    pub digits: u32,
}

impl Format {
    /// All bits.
    pub fn width(self) -> u32 {
        self.exponent + self.digits
    }

    /// What is added to an exponent before it's stored.
    pub fn bias(self) -> i64 {
        (1 << (self.exponent - 1)) - 1
    }

    /// The exponent of the last digit of the smallest numbers.
    fn lowest(self) -> i64 {
        2 - self.bias() - i64::from(self.digits)
    }

    /// The stored bits of infinity.
    fn infinity(self) -> BigUint {
        ((BigUint::one() << self.exponent) - 1u32) << (self.digits - 1)
    }
}

fn power_of_two(exponent: i64) -> Rational {
    let power = BigInt::one() << exponent.unsigned_abs();
    if exponent < 0 { Rational::new(1.into(), power) } else { Rational::new(power, 1.into()) }
}

/// A floating-point number. There is only one NaN.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Float {
    format: Format,
    bits: Bits,
}

impl Float {
    /// The number that is stored as these bits.
    pub fn from_bits(format: Format, bits: &Bits) -> Float {
        assert_eq!(bits.width(), format.width());
        let size = bits.extract(format.width() - 2, 0).to_biguint();
        if size > format.infinity() {
            return Float::nan(format);
        }
        Float { format, bits: bits.clone() }
    }

    fn from_size(format: Format, is_negative: bool, size: BigUint) -> Float {
        let sign = Bits::new(1, is_negative.into());
        let bits = sign.concat(&Bits::from_biguint(format.width() - 1, size));
        Float { format, bits }
    }

    /// The value that isn't a number.
    pub fn nan(format: Format) -> Float {
        let quiet = BigUint::one() << (format.digits - 2);
        Float::from_size(format, false, format.infinity() + quiet)
    }

    /// Zero, which has a sign.
    pub fn zero(format: Format, is_negative: bool) -> Float {
        Float::from_size(format, is_negative, BigUint::zero())
    }

    /// Infinity.
    pub fn infinity(format: Format, is_negative: bool) -> Float {
        Float::from_size(format, is_negative, format.infinity())
    }

    /// The number of the format that is next to an exact one.
    pub fn round(format: Format, rounding: Rounding, number: &Rational) -> Float {
        if number.is_zero() {
            return Float::zero(format, false);
        }
        let is_negative = number.is_negative();
        let stored = Float::rounded_size(format, rounding, number);
        let largest = format.infinity() - 1u32;
        if stored <= largest {
            Float::from_size(format, is_negative, stored)
        } else if rounding.is_outwards(is_negative) {
            Float::infinity(format, is_negative)
        } else {
            Float::from_size(format, is_negative, largest)
        }
    }

    /// The bits without the sign, if there were no largest number.
    fn rounded_size(format: Format, rounding: Rounding, number: &Rational) -> BigUint {
        let size = number.abs();
        // The number is less than twice this power of two.
        let length = size.numer().bits() as i64 - size.denom().bits() as i64;
        let top = length - i64::from(size < power_of_two(length));
        let last = (top + 1 - i64::from(format.digits)).max(format.lowest());
        let scaled = &size * &power_of_two(-last);
        let digits = scaled.floor();
        let is_odd = digits.numer().bit(0);
        let is_up = rounding.is_up(number.is_negative(), is_odd, &(&scaled - &digits));
        let exponent = BigUint::from((last - format.lowest()) as u64);
        // If a digit more is needed, it's added to the exponent.
        (exponent << (format.digits - 1)) + digits.numer().magnitude() + u32::from(is_up)
    }

    /// Like [`Float::round`], but a zero gets this sign.
    fn round_with_sign(&self, mode: Rounding, number: &Rational, is_negative: bool) -> Float {
        match number.is_zero() {
            true => Float::zero(self.format, is_negative),
            false => Float::round(self.format, mode, number),
        }
    }

    /// How the number is stored.
    pub fn bits(&self) -> &Bits {
        &self.bits
    }

    /// Its format.
    pub fn format(&self) -> Format {
        self.format
    }

    fn size(&self) -> BigUint {
        self.bits.extract(self.format.width() - 2, 0).to_biguint()
    }

    /// Whether it is NaN.
    pub fn is_nan(&self) -> bool {
        self.size() > self.format.infinity()
    }

    /// Whether it is infinite.
    pub fn is_infinite(&self) -> bool {
        self.size() == self.format.infinity()
    }

    /// Whether it is one of the two zeros.
    pub fn is_zero(&self) -> bool {
        self.size().is_zero()
    }

    /// Whether it has as many digits as the format allows.
    pub fn is_normal(&self) -> bool {
        self.number().is_some() && self.size().bits() >= u64::from(self.format.digits)
    }

    /// Whether it is so small that it has fewer digits.
    pub fn is_subnormal(&self) -> bool {
        !self.is_zero() && self.size().bits() < u64::from(self.format.digits)
    }

    /// Whether it has a minus sign. NaN has no sign.
    pub fn is_negative(&self) -> bool {
        !self.is_nan() && self.bits.is_negative()
    }

    /// Whether it has no minus sign. NaN has no sign.
    pub fn is_positive(&self) -> bool {
        !self.is_nan() && !self.bits.is_negative()
    }

    /// The exact number, unless it's NaN or infinite.
    pub fn number(&self) -> Option<Rational> {
        let size = self.size();
        if size >= self.format.infinity() {
            return None;
        }
        let place = self.format.digits - 1;
        let field = (&size >> place).to_i64().expect("the exponent is small");
        let fraction = size % (BigUint::one() << place);
        let digits = if field == 0 { fraction } else { fraction + (BigUint::one() << place) };
        let last = self.format.lowest() + (field - 1).max(0);
        let sign = if self.bits.is_negative() { Sign::Minus } else { Sign::Plus };
        let digits = Rational::new(BigInt::from_biguint(sign, digits), 1.into());
        Some(&digits * &power_of_two(last))
    }

    /// The number with another sign.
    #[must_use]
    pub fn neg(&self) -> Float {
        match self.is_nan() {
            true => self.clone(),
            false => Float::from_size(self.format, !self.bits.is_negative(), self.size()),
        }
    }

    /// The number without its sign.
    #[must_use]
    pub fn abs(&self) -> Float {
        if self.is_negative() { self.neg() } else { self.clone() }
    }

    /// The sum.
    pub fn add(&self, mode: Rounding, other: &Float) -> Float {
        let (Some(a), Some(b)) = (self.number(), other.number()) else {
            return match (self.is_infinite(), other.is_infinite()) {
                _ if self.is_nan() || other.is_nan() => Float::nan(self.format),
                (true, true) if self != other => Float::nan(self.format),
                (true, _) => self.clone(),
                _ => other.clone(),
            };
        };
        let both = (self.is_negative(), other.is_negative());
        self.round_with_sign(mode, &(&a + &b), sign_of_zero(mode, both))
    }

    /// The product.
    pub fn mul(&self, mode: Rounding, other: &Float) -> Float {
        let is_negative = self.bits.is_negative() != other.bits.is_negative();
        match (self.number(), other.number()) {
            (Some(a), Some(b)) => self.round_with_sign(mode, &(&a * &b), is_negative),
            _ if self.is_nan() || other.is_nan() || self.is_zero() || other.is_zero() => {
                Float::nan(self.format)
            }
            _ => Float::infinity(self.format, is_negative),
        }
    }

    /// The quotient.
    pub fn div(&self, mode: Rounding, by: &Float) -> Float {
        let is_negative = self.bits.is_negative() != by.bits.is_negative();
        match (self.number(), by.number()) {
            _ if self.is_nan() || by.is_nan() => Float::nan(self.format),
            (Some(a), Some(b)) if a.is_zero() && b.is_zero() => Float::nan(self.format),
            (None, None) => Float::nan(self.format),
            (Some(_), None) => Float::zero(self.format, is_negative),
            (Some(a), Some(b)) if !b.is_zero() => {
                self.round_with_sign(mode, &(&a / &b), is_negative)
            }
            _ => Float::infinity(self.format, is_negative),
        }
    }

    /// `self * factor + other`, rounded once.
    pub fn fma(&self, mode: Rounding, factor: &Float, other: &Float) -> Float {
        let (Some(a), Some(b)) = (self.number(), factor.number()) else {
            // The product is infinite or NaN, so it doesn't need rounding.
            return self.mul(mode, factor).add(mode, other);
        };
        let Some(c) = other.number() else { return other.clone() };
        let is_negative = self.is_negative() != factor.is_negative();
        let sign = sign_of_zero(mode, (is_negative, other.is_negative()));
        self.round_with_sign(mode, &(&(&a * &b) + &c), sign)
    }

    /// The square root.
    pub fn sqrt(&self, mode: Rounding) -> Float {
        if self.is_nan() || self.is_zero() || (self.is_infinite() && self.is_positive()) {
            return self.clone();
        }
        let Some(number) = self.number().filter(|number| !number.is_negative()) else {
            return Float::nan(self.format);
        };
        // Move an even number of digits in front of the point, until there are enough. If the
        // root isn't exact, any digit behind them rounds in the same way.
        let places = i64::from(2 * self.format.digits) - self.format.lowest();
        let large = &number * &power_of_two(2 * places);
        let root = large.numer().sqrt();
        let is_exact = &root * &root == large.numer();
        let root = Rational::new(root * 2 + i32::from(!is_exact), 2.into());
        Float::round(self.format, mode, &(&root * &power_of_two(-places)))
    }

    /// What is left if the nearest whole multiple is taken away. This is always exact.
    pub fn rem(&self, by: &Float) -> Float {
        let Some(a) = self.number().filter(|_| !by.is_nan() && !by.is_zero()) else {
            return Float::nan(self.format);
        };
        let Some(b) = by.number() else { return self.clone() };
        let times = Rounding::NearestEven.whole(&(&a / &b));
        let rest = &a - &(&times * &b);
        self.round_with_sign(Rounding::NearestEven, &rest, self.is_negative())
    }

    /// The nearest whole number.
    pub fn round_to_integral(&self, mode: Rounding) -> Float {
        match self.number() {
            Some(number) => self.round_with_sign(mode, &mode.whole(&number), self.is_negative()),
            None => self.clone(),
        }
    }

    /// The nearest whole number, unless it's NaN or infinite.
    pub fn to_integer(&self, mode: Rounding) -> Option<BigInt> {
        self.number().map(|number| mode.whole(&number).numer())
    }

    /// The nearest number of another format.
    pub fn convert(&self, format: Format, mode: Rounding) -> Float {
        match self.number() {
            Some(number) => {
                Float::zero(format, false).round_with_sign(mode, &number, self.is_negative())
            }
            None if self.is_nan() => Float::nan(format),
            None => Float::infinity(format, self.is_negative()),
        }
    }

    /// Whether it is less. Nothing is less than NaN, or greater.
    pub fn is_less(&self, other: &Float) -> bool {
        match (self.number(), other.number()) {
            _ if self.is_nan() || other.is_nan() => false,
            (Some(a), Some(b)) => a < b,
            (None, _) if self.is_negative() => *self != *other,
            (_, None) if other.is_positive() => *self != *other,
            _ => false,
        }
    }

    /// Whether both are the same number. Both zeros are, but NaN isn't the same as itself.
    pub fn is_same_number(&self, other: &Float) -> bool {
        !self.is_nan() && (self == other || (self.is_zero() && other.is_zero()))
    }
}

/// The sign of a sum that is exactly zero.
fn sign_of_zero(mode: Rounding, (a, b): (bool, bool)) -> bool {
    if a == b { a } else { mode == Rounding::Negative }
}
