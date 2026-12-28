//! Exact numbers: the values of the sorts `Int` and `Real`.
//!
//! Nearly all numbers in a search are small, so a fraction of two machine numbers is
//! stored in place, and only larger ones take memory of their own.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};

/// A fraction in lowest terms.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Rational(Form);

/// A fraction is small whenever it can be, so that equal ones always look the same. The
/// denominator is positive.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Form {
    Small(i64, i64),
    Large(Box<BigRational>),
}

use Form::{Large, Small};

impl Rational {
    /// Zero.
    pub const ZERO: Rational = Rational(Small(0, 1));
    /// One.
    pub const ONE: Rational = Rational(Small(1, 1));

    /// A numerator over a denominator, which can't be zero.
    pub fn new(numer: BigInt, denom: BigInt) -> Rational {
        Rational::from_big(BigRational::new(numer, denom))
    }

    fn from_big(number: BigRational) -> Rational {
        match (number.numer().to_i64(), number.denom().to_i64()) {
            (Some(numer), Some(denom)) => Rational(Small(numer, denom)),
            _ => Rational(Large(Box::new(number))),
        }
    }

    /// Two products of machine numbers, of which the second one is positive.
    fn from_wide(numer: i128, denom: i128) -> Rational {
        if let (1, Ok(numer)) = (denom, i64::try_from(numer)) {
            return Rational(Small(numer, 1));
        }
        let common = match (u64::try_from(numer.unsigned_abs()), u64::try_from(denom)) {
            // This is many times faster than for wide numbers.
            (Ok(numer), Ok(denom)) => i128::from(numer.gcd(&denom)),
            _ => numer.gcd(&denom),
        };
        let (numer, denom) = (numer / common, denom / common);
        match (i64::try_from(numer), i64::try_from(denom)) {
            (Ok(numer), Ok(denom)) => Rational(Small(numer, denom)),
            _ => Rational(Large(Box::new(BigRational::new_raw(numer.into(), denom.into())))),
        }
    }

    fn to_big(&self) -> BigRational {
        match &self.0 {
            Small(numer, denom) => BigRational::new_raw((*numer).into(), (*denom).into()),
            Large(number) => (**number).clone(),
        }
    }

    /// The numerator, which has the sign.
    pub fn numer(&self) -> BigInt {
        match &self.0 {
            Small(numer, _) => (*numer).into(),
            Large(number) => number.numer().clone(),
        }
    }

    /// The denominator, which is positive.
    pub fn denom(&self) -> BigInt {
        match &self.0 {
            Small(_, denom) => (*denom).into(),
            Large(number) => number.denom().clone(),
        }
    }

    /// Whether this is zero.
    pub fn is_zero(&self) -> bool {
        *self == Rational::ZERO
    }

    /// Whether this is less than zero.
    pub fn is_negative(&self) -> bool {
        match &self.0 {
            Small(numer, _) => *numer < 0,
            Large(number) => number.is_negative(),
        }
    }

    /// Whether this is greater than zero.
    pub fn is_positive(&self) -> bool {
        !self.is_negative() && !self.is_zero()
    }

    /// Whether this is a whole number.
    pub fn is_integer(&self) -> bool {
        match &self.0 {
            Small(_, denom) => *denom == 1,
            Large(number) => number.denom().is_one(),
        }
    }

    /// The number, if it is whole and small.
    pub(crate) fn word(&self) -> Option<i64> {
        if let Small(numer, 1) = self.0 { Some(numer) } else { None }
    }

    /// The number without its sign.
    pub fn abs(&self) -> Rational {
        if self.is_negative() { -self } else { self.clone() }
    }

    /// The largest whole number that isn't greater.
    pub fn floor(&self) -> Rational {
        match &self.0 {
            Small(numer, denom) => Rational(Small(numer.div_floor(denom), 1)),
            Large(number) => Rational::from_big(number.floor()),
        }
    }

    /// The smallest whole number that isn't less.
    pub fn ceil(&self) -> Rational {
        -&(-self).floor()
    }

    /// The quotient of `div`: the rest that it leaves is never negative. The divisor can't
    /// be zero.
    pub fn euclidean_div(&self, by: &Rational) -> Rational {
        let quotient = self / by;
        if by.is_negative() { quotient.ceil() } else { quotient.floor() }
    }

    /// Roughly how many bytes this takes beside its own place.
    pub fn extra_bytes(&self) -> usize {
        match &self.0 {
            Small(..) => 0,
            Large(number) => ((number.numer().bits() + number.denom().bits()) / 8) as usize + 64,
        }
    }
}

impl Default for Rational {
    fn default() -> Rational {
        Rational::ZERO
    }
}

impl From<i64> for Rational {
    fn from(number: i64) -> Rational {
        Rational(Small(number, 1))
    }
}

impl From<BigInt> for Rational {
    fn from(number: BigInt) -> Rational {
        Rational::from_big(number.into())
    }
}

/// Machine numbers have fewer than 64 bits beside the sign, so no product of two of them, and
/// no sum of two products, is too large for `i128`.
macro_rules! operator {
    ($trait:ident, $method:ident, $whole:ident, |$a:ident, $b:ident, $c:ident, $d:ident| $numer:expr, $denom:expr) => {
        impl $trait for &Rational {
            type Output = Rational;

            #[inline]
            fn $method(self, other: &Rational) -> Rational {
                // Most numbers are whole.
                if let (Small(a, 1), Small(c, 1)) = (&self.0, &other.0)
                    && let Some(result) = a.$whole(*c)
                {
                    return Rational(Small(result, 1));
                }
                if let (Small(a, b), Small(c, d)) = (&self.0, &other.0) {
                    let ($a, $b) = (i128::from(*a), i128::from(*b));
                    let ($c, $d) = (i128::from(*c), i128::from(*d));
                    return Rational::from_wide($numer, $denom);
                }
                if self.is_integer() && other.is_integer() {
                    // Looking for a common divisor with 1 takes long for large numbers.
                    return self.numer().$method(other.numer()).into();
                }
                Rational::from_big(self.to_big().$method(other.to_big()))
            }
        }
    };
}

operator!(Add, add, checked_add, |a, b, c, d| a * d + c * b, b * d);
operator!(Sub, sub, checked_sub, |a, b, c, d| a * d - c * b, b * d);
operator!(Mul, mul, checked_mul, |a, b, c, d| a * c, b * d);

impl Div for &Rational {
    type Output = Rational;

    fn div(self, other: &Rational) -> Rational {
        assert!(!other.is_zero(), "a division by zero");
        if let (Small(a, b), Small(c, d)) = (&self.0, &other.0) {
            let numer = i128::from(*a) * i128::from(*d) * i128::from(c.signum());
            return Rational::from_wide(numer, i128::from(*b) * i128::from(*c).abs());
        }
        if self.is_integer() && other.is_integer() {
            let (quotient, rest) = self.numer().div_rem(&other.numer());
            if rest.is_zero() {
                return quotient.into();
            }
        }
        Rational::from_big(self.to_big() / other.to_big())
    }
}

impl Neg for &Rational {
    type Output = Rational;

    fn neg(self) -> Rational {
        match &self.0 {
            Small(numer, denom) if *numer != i64::MIN => Rational(Small(-numer, *denom)),
            _ => Rational::from_big(-self.to_big()),
        }
    }
}

impl Ord for Rational {
    fn cmp(&self, other: &Rational) -> Ordering {
        match (&self.0, &other.0) {
            (Small(a, b), Small(c, d)) if b == d => a.cmp(c),
            (Small(a, b), Small(c, d)) => {
                (i128::from(*a) * i128::from(*d)).cmp(&(i128::from(*c) * i128::from(*b)))
            }
            _ => self.to_big().cmp(&other.to_big()),
        }
    }
}

impl PartialOrd for Rational {
    fn partial_cmp(&self, other: &Rational) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// `-3` or `1/3`.
impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.is_integer() {
            true => write!(f, "{}", self.numer()),
            false => write!(f, "{}/{}", self.numer(), self.denom()),
        }
    }
}

impl fmt::Debug for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Numbers around zero and around the place where they stop being small.
    fn examples() -> Vec<BigRational> {
        let ends = [i64::MIN, i64::MIN + 1, -7, -2, -1, 0, 1, 2, 3, i64::MAX - 1, i64::MAX];
        let mut numers: Vec<BigInt> = ends.map(BigInt::from).into();
        numers.extend([BigInt::from(i64::MAX) + 1, BigInt::from(i64::MIN) - 1]);
        let denoms = [1, 2, 6, i64::MAX].map(BigInt::from);
        let pairs = numers.iter().flat_map(|numer| denoms.iter().map(move |denom| (numer, denom)));
        pairs.map(|(numer, denom)| BigRational::new(numer.clone(), denom.clone())).collect()
    }

    #[test]
    fn small_and_large_numbers_agree() {
        for a in examples() {
            let x = Rational::from_big(a.clone());
            assert_eq!((-&x).to_big(), -a.clone());
            assert_eq!((x.floor().to_big(), x.ceil().to_big()), (a.floor(), a.ceil()));
            assert_eq!((x.is_negative(), x.is_positive()), (a.is_negative(), a.is_positive()));
            assert_eq!(x.is_integer(), a.is_integer());
            examples().iter().for_each(|b| check_pair(&a, b));
        }
    }

    fn check_pair(a: &BigRational, b: &BigRational) {
        let [x, y] = [a, b].map(|number| Rational::from_big(number.clone()));
        // Equality of the results also says that each has its only form.
        assert_eq!(&x + &y, Rational::from_big(a + b), "{x} + {y}");
        assert_eq!(&x - &y, Rational::from_big(a - b), "{x} - {y}");
        assert_eq!(&x * &y, Rational::from_big(a * b), "{x} * {y}");
        assert_eq!(x.cmp(&y), a.cmp(b), "{x} {y}");
        if !b.is_zero() {
            assert_eq!(&x / &y, Rational::from_big(a / b), "{x} / {y}");
        }
    }

    #[test]
    fn a_rest_is_never_negative() {
        for (a, b) in (-9..=9).flat_map(|a| (-4..=4).map(move |b| (a, b))).filter(|&(_, b)| b != 0)
        {
            let (x, y) = (Rational::from(a), Rational::from(b));
            let quotient = x.euclidean_div(&y);
            let rest = &x - &(&y * &quotient);
            assert!(quotient.is_integer() && !rest.is_negative() && rest < y.abs(), "{a} {b}");
        }
    }
}
