//! Bit-vector values.
//!
//! The operations are those of the SMT-LIB theory `FixedSizeBitVectors`. Values
//! of up to 64 bits are plain machine numbers, and longer ones are big numbers.

use std::fmt;

use num_bigint::{BigInt, BigUint};
use num_traits::{One, ToPrimitive, Zero};

/// A bit-vector: a width and a number below 2^width.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Bits {
    width: u32,
    number: Number,
}

/// A number is small exactly when the width is at most 64, so that equal values
/// always look the same.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Number {
    Small(u64),
    Large(BigUint),
}

use Number::{Large, Small};

/// The number with the lowest `width` bits set.
fn mask(width: u32) -> u64 {
    if width >= 64 { u64::MAX } else { (1 << width) - 1 }
}

impl Bits {
    /// The lowest `width` bits of a number.
    pub fn new(width: u32, number: u64) -> Bits {
        assert!(width > 0, "a bit-vector has at least one bit");
        if width <= 64 {
            Bits { width, number: Small(number & mask(width)) }
        } else {
            Bits { width, number: Large(number.into()) }
        }
    }

    /// The lowest `width` bits of a number of any size.
    pub fn from_biguint(width: u32, number: BigUint) -> Bits {
        assert!(width > 0, "a bit-vector has at least one bit");
        if width <= 64 {
            let lowest = number.iter_u64_digits().next().unwrap_or(0);
            return Bits::new(width, lowest);
        }
        let fits = number.bits() <= u64::from(width);
        let number = if fits { number } else { number % (BigUint::one() << width) };
        Bits { width, number: Large(number) }
    }

    /// The lowest `width` bits of a signed number in two's complement.
    pub fn from_bigint(width: u32, number: &BigInt) -> Bits {
        let bits = Bits::from_biguint(width, number.magnitude().clone());
        if number.sign() == num_bigint::Sign::Minus { bits.neg() } else { bits }
    }

    /// The bits of a number, if there are enough of them for it.
    pub fn fitting(width: u32, number: &BigInt, is_signed: bool) -> Option<Bits> {
        let bits = Bits::from_bigint(width, number);
        let same = if is_signed { bits.to_signed() } else { bits.to_biguint().into() };
        (same == *number).then_some(bits)
    }

    /// All bits are 0.
    pub fn zero(width: u32) -> Bits {
        Bits::new(width, 0)
    }

    /// The number 1.
    pub fn one(width: u32) -> Bits {
        Bits::new(width, 1)
    }

    /// All bits are 1.
    pub fn ones(width: u32) -> Bits {
        Bits::zero(width).not()
    }

    /// Only the highest bit is 1: the lowest signed number.
    pub fn min_signed(width: u32) -> Bits {
        Bits::one(width).shl(&Bits::new(width, u64::from(width) - 1))
    }

    /// Bits from the lowest to the highest.
    pub fn from_bits(bits: &[bool]) -> Bits {
        let digits: Vec<u32> = bits
            .chunks(32)
            .map(|chunk| chunk.iter().rev().fold(0, |word, &bit| word << 1 | u32::from(bit)))
            .collect();
        Bits::from_biguint(bits.len() as u32, BigUint::new(digits))
    }

    /// How many bits there are.
    pub fn width(&self) -> u32 {
        self.width
    }

    /// Whether the bit at this place is 1. The lowest bit has the place 0.
    pub fn bit(&self, place: u32) -> bool {
        match &self.number {
            Small(number) => place < 64 && number >> place & 1 == 1,
            Large(number) => number.bit(place.into()),
        }
    }

    /// Whether the number is negative when read as a signed one.
    pub fn is_negative(&self) -> bool {
        self.bit(self.width - 1)
    }

    /// Whether all bits are 0.
    pub fn is_zero(&self) -> bool {
        match &self.number {
            Small(number) => *number == 0,
            Large(number) => number.is_zero(),
        }
    }

    /// Whether this is the number 1.
    pub fn is_one(&self) -> bool {
        self.to_u64() == Some(1)
    }

    /// Whether all bits are 1.
    pub fn is_ones(&self) -> bool {
        self.trailing_ones() == self.width
    }

    /// How many of the lowest bits are 1, before the first 0.
    pub fn trailing_ones(&self) -> u32 {
        (0..self.width).find(|&place| !self.bit(place)).unwrap_or(self.width)
    }

    /// The powers of two that add up to the number, given by their exponents, and whether
    /// each is subtracted instead. That is done if it takes fewer: 7 is `8 - 1`.
    pub fn digits(&self) -> Vec<(u32, bool)> {
        let bit = |place: u32| place < self.width() && self.bit(place);
        let ones: Vec<_> = (0..self.width()).filter(|&place| bit(place)).collect();
        let (mut digits, mut carry) = (Vec::new(), false);
        for place in 0..self.width() {
            if bit(place) != carry {
                // Another one follows, so this one starts a block.
                carry = bit(place + 1);
                digits.push((place, carry));
            }
        }
        if digits.len() < ones.len() {
            digits
        } else {
            ones.into_iter().map(|place| (place, false)).collect()
        }
    }

    /// If the number is 2^k, this is k.
    pub fn power_of_two(&self) -> Option<u32> {
        let ones = match &self.number {
            Small(number) => u64::from(number.count_ones()),
            Large(number) => number.count_ones(),
        };
        if ones == 1 { (0..self.width).find(|&place| self.bit(place)) } else { None }
    }

    /// The number, if it fits.
    pub fn to_u64(&self) -> Option<u64> {
        match &self.number {
            Small(number) => Some(*number),
            Large(number) => number.to_u64(),
        }
    }

    /// The number.
    pub fn to_biguint(&self) -> BigUint {
        match &self.number {
            Small(number) => (*number).into(),
            Large(number) => number.clone(),
        }
    }

    /// The number, read as a signed one in two's complement.
    pub fn to_signed(&self) -> BigInt {
        let number = BigInt::from(self.to_biguint());
        if self.is_negative() { number - (BigInt::one() << self.width) } else { number }
    }

    /// The number in words of 32 bits, the lowest first. All widths up to a
    /// multiple of 32 have the same count of words.
    pub fn words(&self) -> Vec<u32> {
        let mut words = match &self.number {
            Small(number) => vec![*number as u32, (*number >> 32) as u32],
            Large(number) => number.to_u32_digits(),
        };
        words.resize(self.width.div_ceil(32) as usize, 0);
        words
    }

    /// The opposite of [`Bits::words`].
    pub fn from_words(width: u32, words: impl Iterator<Item = u32>) -> Bits {
        Bits::from_biguint(width, BigUint::new(words.collect()))
    }

    /// Apply an operation to two numbers of one width, and cut the result down to
    /// that width.
    fn combine(
        &self,
        other: &Bits,
        small: impl Fn(u64, u64) -> u64,
        large: impl Fn(&BigUint, &BigUint) -> BigUint,
    ) -> Bits {
        assert_eq!(self.width, other.width, "both bit-vectors need the same width");
        match (&self.number, &other.number) {
            (&Small(a), &Small(b)) => Bits::new(self.width, small(a, b)),
            _ => Bits::from_biguint(self.width, large(&self.to_biguint(), &other.to_biguint())),
        }
    }

    /// `bvnot`
    pub fn not(&self) -> Bits {
        match &self.number {
            Small(number) => Bits::new(self.width, !number),
            Large(number) => {
                Bits::from_biguint(self.width, (BigUint::one() << self.width) - 1u32 - number)
            }
        }
    }

    /// `bvneg`
    pub fn neg(&self) -> Bits {
        self.not().add(&Bits::one(self.width))
    }

    /// `bvand`
    pub fn and(&self, other: &Bits) -> Bits {
        self.combine(other, |a, b| a & b, |a, b| a & b)
    }

    /// `bvor`
    pub fn or(&self, other: &Bits) -> Bits {
        self.combine(other, |a, b| a | b, |a, b| a | b)
    }

    /// `bvxor`
    pub fn xor(&self, other: &Bits) -> Bits {
        self.combine(other, |a, b| a ^ b, |a, b| a ^ b)
    }

    /// `bvadd`
    pub fn add(&self, other: &Bits) -> Bits {
        self.combine(other, u64::wrapping_add, |a, b| a + b)
    }

    /// `bvsub`
    pub fn sub(&self, other: &Bits) -> Bits {
        self.combine(other, u64::wrapping_sub, |a, b| (BigUint::one() << self.width) + a - b)
    }

    /// `bvmul`
    pub fn mul(&self, other: &Bits) -> Bits {
        self.combine(other, u64::wrapping_mul, |a, b| a * b)
    }

    /// `bvudiv`: dividing by zero gives all ones.
    pub fn udiv(&self, other: &Bits) -> Bits {
        if other.is_zero() {
            return Bits::ones(self.width);
        }
        self.combine(other, |a, b| a / b, |a, b| a / b)
    }

    /// `bvurem`: dividing by zero leaves the number itself.
    pub fn urem(&self, other: &Bits) -> Bits {
        if other.is_zero() {
            return self.clone();
        }
        self.combine(other, |a, b| a % b, |a, b| a % b)
    }

    /// The number without its sign.
    fn abs(&self) -> Bits {
        if self.is_negative() { self.neg() } else { self.clone() }
    }

    fn neg_if(self, negative: bool) -> Bits {
        if negative { self.neg() } else { self }
    }

    /// `bvsdiv`: the quotient is rounded towards zero.
    pub fn sdiv(&self, other: &Bits) -> Bits {
        self.abs().udiv(&other.abs()).neg_if(self.is_negative() != other.is_negative())
    }

    /// `bvsrem`: the remainder has the sign of the first number.
    pub fn srem(&self, other: &Bits) -> Bits {
        self.abs().urem(&other.abs()).neg_if(self.is_negative())
    }

    /// `bvsmod`: the remainder has the sign of the second number.
    pub fn smod(&self, other: &Bits) -> Bits {
        let rest = self.srem(other);
        if rest.is_zero() || self.is_negative() == other.is_negative() {
            rest
        } else {
            rest.add(other)
        }
    }

    /// By how much to shift, if that is less than the width.
    fn shift(&self, amount: &Bits) -> Option<u32> {
        assert_eq!(self.width, amount.width, "both bit-vectors need the same width");
        amount.to_u64().filter(|&amount| amount < self.width.into()).map(|amount| amount as u32)
    }

    /// `bvshl`
    pub fn shl(&self, amount: &Bits) -> Bits {
        match (self.shift(amount), &self.number) {
            (None, _) => Bits::zero(self.width),
            (Some(amount), Small(number)) => Bits::new(self.width, number << amount),
            (Some(amount), Large(number)) => Bits::from_biguint(self.width, number << amount),
        }
    }

    /// `bvlshr`: zeros enter from the left.
    pub fn lshr(&self, amount: &Bits) -> Bits {
        match (self.shift(amount), &self.number) {
            (None, _) => Bits::zero(self.width),
            (Some(amount), Small(number)) => Bits::new(self.width, number >> amount),
            (Some(amount), Large(number)) => Bits::from_biguint(self.width, number >> amount),
        }
    }

    /// `bvashr`: copies of the highest bit enter from the left.
    pub fn ashr(&self, amount: &Bits) -> Bits {
        if self.is_negative() { self.not().lshr(amount).not() } else { self.lshr(amount) }
    }

    /// `bvult`
    pub fn ult(&self, other: &Bits) -> bool {
        assert_eq!(self.width, other.width, "both bit-vectors need the same width");
        self.number < other.number
    }

    /// `bvslt`
    pub fn slt(&self, other: &Bits) -> bool {
        match (self.is_negative(), other.is_negative()) {
            (true, false) => true,
            (false, true) => false,
            _ => self.ult(other),
        }
    }

    /// `concat`: this one becomes the higher part.
    pub fn concat(&self, low: &Bits) -> Bits {
        let width = self.width + low.width;
        match (&self.number, &low.number) {
            (Small(high), Small(low_number)) if width <= 64 => {
                Bits::new(width, high << low.width | low_number)
            }
            _ => Bits::from_biguint(width, (self.to_biguint() << low.width) | low.to_biguint()),
        }
    }

    /// `(_ extract high low)`: the bits from place `low` to place `high`.
    pub fn extract(&self, high: u32, low: u32) -> Bits {
        assert!(low <= high && high < self.width, "extract needs places inside the bit-vector");
        let width = high - low + 1;
        match &self.number {
            Small(number) => Bits::new(width, number >> low),
            Large(number) => Bits::from_biguint(width, number >> low),
        }
    }

    /// `(_ zero_extend extra)`
    pub fn zero_extend(&self, extra: u32) -> Bits {
        Bits::from_biguint(self.width + extra, self.to_biguint())
    }

    /// `(_ sign_extend extra)`
    pub fn sign_extend(&self, extra: u32) -> Bits {
        if self.is_negative() {
            self.not().zero_extend(extra).not()
        } else {
            self.zero_extend(extra)
        }
    }

    /// `(_ rotate_left amount)`
    pub fn rotate_left(&self, amount: u32) -> Bits {
        match amount % self.width {
            0 => self.clone(),
            amount => {
                let split = self.width - amount;
                self.extract(split - 1, 0).concat(&self.extract(self.width - 1, split))
            }
        }
    }
}

/// Prints the value as SMT-LIB does: in hexadecimal if the width allows it.
impl fmt::Display for Bits {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (hex, number) = (self.width.is_multiple_of(4), self.to_biguint());
        let digits = if hex { self.width / 4 } else { self.width } as usize;
        if hex { write!(f, "#x{number:0digits$x}") } else { write!(f, "#b{number:0digits$b}") }
    }
}

impl fmt::Debug for Bits {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The definitions of the theory, on plain signed numbers. `a` and `b` are
    /// below 2^width.
    fn expected(name: &str, width: u32, a: i64, b: i64) -> i64 {
        let size = 1_i64 << width;
        let signed = |n: i64| if n >= size / 2 { n - size } else { n };
        let (sa, sb) = (signed(a), signed(b));
        let shift_out = b >= width.into();
        let result = match name {
            "add" => a + b,
            "sub" => a - b,
            "mul" => a * b,
            "udiv" => {
                if b == 0 {
                    -1
                } else {
                    a / b
                }
            }
            "urem" => {
                if b == 0 {
                    a
                } else {
                    a % b
                }
            }
            "sdiv" => {
                if b == 0 {
                    if sa >= 0 { -1 } else { 1 }
                } else {
                    sa / sb
                }
            }
            "srem" => {
                if b == 0 {
                    sa
                } else {
                    sa % sb
                }
            }
            "smod" => {
                if b == 0 {
                    sa
                } else {
                    sa - sb * (sa as f64 / sb as f64).floor() as i64
                }
            }
            "shl" => {
                if shift_out {
                    0
                } else {
                    a << b
                }
            }
            "lshr" => {
                if shift_out {
                    0
                } else {
                    a >> b
                }
            }
            "ashr" => {
                if shift_out {
                    if sa < 0 { -1 } else { 0 }
                } else {
                    sa >> b
                }
            }
            "and" => a & b,
            "or" => a | b,
            "xor" => a ^ b,
            "ult" => i64::from(a < b),
            "slt" => i64::from(sa < sb),
            _ => unreachable!("{name}"),
        };
        result.rem_euclid(size)
    }

    type Operation = fn(&Bits, &Bits) -> Bits;

    const OPERATIONS: [(&str, Operation); 16] = [
        ("add", Bits::add),
        ("sub", Bits::sub),
        ("mul", Bits::mul),
        ("udiv", Bits::udiv),
        ("urem", Bits::urem),
        ("sdiv", Bits::sdiv),
        ("srem", Bits::srem),
        ("smod", Bits::smod),
        ("shl", Bits::shl),
        ("lshr", Bits::lshr),
        ("ashr", Bits::ashr),
        ("and", Bits::and),
        ("or", Bits::or),
        ("xor", Bits::xor),
        ("ult", |a, b| Bits::new(a.width, a.ult(b).into())),
        ("slt", |a, b| Bits::new(a.width, a.slt(b).into())),
    ];

    #[test]
    fn all_small_values_follow_the_definitions() {
        for width in 1..=5 {
            for (a, b) in (0..1 << width).flat_map(|a| (0..1 << width).map(move |b| (a, b))) {
                for (name, operation) in OPERATIONS {
                    let result = operation(&Bits::new(width, a), &Bits::new(width, b));
                    let expected =
                        Bits::new(width, expected(name, width, a as i64, b as i64) as u64);
                    assert_eq!(result, expected, "{name} at width {width} of {a} and {b}");
                }
            }
        }
    }

    /// Short and long numbers use different code, so one can check the other.
    #[test]
    fn long_values_agree_with_short_ones() {
        let interesting =
            [0, 1, 2, 5, 63, 64, 1 << 31, (1 << 63) - 1, 1 << 63, u64::MAX - 1, u64::MAX];
        for (a, b) in interesting.iter().flat_map(|&a| interesting.map(|b| (a, b))) {
            for (name, operation) in OPERATIONS {
                let (short_a, short_b) = (Bits::new(64, a), Bits::new(64, b));
                // Signed operations need the sign, and unsigned ones need zeros.
                let extend: fn(&Bits, u32) -> Bits = match name {
                    "sdiv" | "srem" | "smod" | "slt" | "ashr" => Bits::sign_extend,
                    _ => Bits::zero_extend,
                };
                let shift_by_a_lot = ["shl", "lshr", "ashr"].contains(&name) && b >= 64;
                let divides_by_zero = b == 0 && ["udiv", "sdiv"].contains(&name);
                if shift_by_a_lot || divides_by_zero {
                    continue;
                }
                let long = operation(&extend(&short_a, 70), &extend(&short_b, 70));
                assert_eq!(long.extract(63, 0), operation(&short_a, &short_b), "{name} {a} {b}");
            }
        }
    }

    #[test]
    fn digits_are_few_and_add_up() {
        for number in 0..256u64 {
            let digits = Bits::new(8, number).digits();
            let sum = digits.iter().fold(0i64, |sum, &(place, is_negative)| {
                if is_negative { sum - (1 << place) } else { sum + (1 << place) }
            });
            assert_eq!(sum.rem_euclid(256), number as i64);
            assert!(digits.len() <= number.count_ones() as usize, "{number}: {digits:?}");
        }
        assert_eq!(Bits::new(8, 7).digits(), [(0, true), (3, false)]);
        assert_eq!(Bits::ones(8).digits(), [(0, true)]);
    }

    #[test]
    fn parts_and_signs() {
        let long = Bits::from_biguint(100, BigUint::from(0xabcd_u32) << 80);
        assert_eq!(long.extract(95, 80), Bits::new(16, 0xabcd));
        assert_eq!(long.extract(95, 80).concat(&Bits::zero(80)).zero_extend(4), long);
        assert_eq!(Bits::new(4, 0b1001).rotate_left(1), Bits::new(4, 0b0011));
        assert_eq!(Bits::new(4, 0b1001).sign_extend(4), Bits::new(8, 0b1111_1001));
        assert_eq!(Bits::new(8, 0xff).to_signed(), BigInt::from(-1));
        assert_eq!(Bits::from_bigint(8, &BigInt::from(-2)), Bits::new(8, 0xfe));
        assert_eq!(Bits::min_signed(70).power_of_two(), Some(69));
        assert_eq!(Bits::ones(70).trailing_ones(), 70);
        assert_eq!(Bits::from_bits(&[true, false, true]), Bits::new(3, 5));
        assert_eq!(
            Bits::from_words(40, Bits::new(40, 1 << 39).words().into_iter()),
            Bits::new(40, 1 << 39)
        );
    }

    #[test]
    fn values_print_as_in_smt_lib() {
        assert_eq!(Bits::new(8, 10).to_string(), "#x0a");
        assert_eq!(Bits::new(5, 10).to_string(), "#b01010");
        assert_eq!(Bits::one(68).to_string(), format!("#x{}1", "0".repeat(16)));
    }
}
