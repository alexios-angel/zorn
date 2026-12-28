//! Real numbers that are roots of polynomials, such as the square root of 2.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_traits::{One, Signed};
use zorn_budget::{Budget, Stop};

use crate::divide::gcd;
use crate::poly::{Poly, Var};
use crate::rational::Rational;

/// A real number that is a root of a polynomial with whole factors.
#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Real {
    /// A quotient of two whole numbers.
    Rational(Rational),
    /// Any other root.
    Root(Root),
}

/// A root that isn't rational: a polynomial, and a short interval in which it has no other root.
#[derive(Clone)]
pub struct Root {
    /// The whole factors of the powers, from the power 0 on. The polynomial has no root twice, and
    /// no rational root.
    pub(crate) factors: Arc<[BigInt]>,
    /// The root is between this and the next whole number, both divided by 2^`bits`.
    pub(crate) low: BigInt,
    pub(crate) bits: u32,
}

/// The value at `x / 2^bits`, times the power of two that makes it whole.
fn value(factors: &[BigInt], x: &BigInt, bits: u32) -> BigInt {
    let mut shift = 0;
    factors.iter().rev().fold(BigInt::ZERO, |sum, factor| {
        let value = sum * x + (factor << shift);
        shift += bits as usize;
        value
    })
}

/// The sign of the value at a rational number.
pub(crate) fn sign_at(factors: &[BigInt], x: &Rational) -> Sign {
    let (numer, denom) = (x.numer(), x.denom());
    let mut scale = BigInt::one();
    let value = factors.iter().rev().fold(BigInt::ZERO, |sum, factor| {
        let value = sum * &numer + factor * &scale;
        scale *= &denom;
        value
    });
    value.sign()
}

impl Root {
    pub(crate) fn new(factors: Arc<[BigInt]>, low: BigInt, bits: u32) -> Root {
        Root { factors, low, bits }
    }

    /// The polynomial with this root, in a variable.
    pub fn poly(&self, var: Var) -> Poly {
        let number = |factor: &BigInt| Poly::Number(factor.clone().into());
        Poly::from_powers(var, self.factors.iter().map(number).collect())
    }

    /// The whole factors of the polynomial's powers, from the power 0 on.
    pub fn factors(&self) -> &[BigInt] {
        &self.factors
    }

    /// This number with the other sign.
    pub fn negated(&self) -> Root {
        let turn = |(power, factor): (usize, &BigInt)| {
            if power % 2 == 1 { -factor } else { factor.clone() }
        };
        let factors = self.factors.iter().enumerate().map(turn).collect();
        Root::new(factors, -&self.low - 1u32, self.bits)
    }

    /// The highest power in the polynomial.
    pub fn degree(&self) -> usize {
        self.factors.len() - 1
    }

    /// Which of the polynomial's real roots this is. The lowest one has the number 1.
    pub fn number(&self) -> usize {
        let roots = crate::isolate::real_roots(&self.poly(0));
        1 + roots.iter().filter(|root| **root < Real::Root(self.clone())).count()
    }

    /// Two numbers on both sides of this one, with no other root of the polynomial between them.
    pub fn limits(&self) -> [Rational; 2] {
        let roots = crate::isolate::real_roots(&self.poly(0));
        let place = self.number() - 1;
        let before = place.checked_sub(1).map(|place| &roots[place]);
        let this = Some(&roots[place]);
        [between(before, this), between(this, roots.get(place + 1))]
    }

    /// Make the interval so short that it's at most 2^-`bits` long. When it is short enough, its
    /// polynomial is nearly a line there, and that line tells where the root is (Abbott,
    /// "Quadratic Interval Refinement for Real Roots", ISSAC 2006).
    pub(crate) fn refine(&mut self, bits: u32) {
        let mut step = 1;
        while self.bits < bits {
            step = step.min(bits - self.bits);
            step = if self.try_step(step) { 2 * step } else { step / 2 };
        }
    }

    /// Do the same if there are steps left for it. Nearly all of them are for the last bits.
    pub(crate) fn refine_within(&mut self, bits: u32, budget: &mut Budget) -> Result<(), Stop> {
        if self.bits < bits {
            let (degree, words) = (self.degree() as u64, u64::from(bits.div_ceil(64)));
            budget.spend(degree * (5 + degree * words * words / 12), || 0)?;
        }
        self.refine(bits);
        Ok(())
    }

    /// Try to get this many more bits. That always works for a single one.
    fn try_step(&mut self, step: u32) -> bool {
        let ends =
            [self.low.clone(), &self.low + 1u32].map(|x| value(&self.factors, &x, self.bits));
        let is_low = ends[0].is_negative();
        let (start, bits) = (&self.low << step, self.bits + step);
        let guess = (&ends[0] << step) / (&ends[0] - &ends[1]);
        // Whether the root comes after a place.
        let is_after =
            |place: &BigInt| value(&self.factors, &(&start + place), bits).is_negative() == is_low;
        let next: BigInt = &guess + 1u32;
        let place = match (is_after(&guess), is_after(&next)) {
            (true, false) => guess,
            (true, true) if !is_after(&(&next + 1u32)) => next,
            (false, _) if is_after(&(&guess - 1u32)) => guess - 1u32,
            _ => return false,
        };
        (self.low, self.bits) = (start + place, bits);
        true
    }

    /// The largest whole number that isn't above this times 2^`bits`.
    fn floor_at(&self, bits: u32) -> BigInt {
        if self.bits >= bits {
            return &self.low >> (self.bits - bits);
        }
        let mut root = self.clone();
        root.refine(bits);
        root.low >> (root.bits - bits)
    }

    /// Positive multiples of what remains of a polynomial with two rational numbers in the place of
    /// a variable. They are right before and after this one, and no other root of this number's
    /// polynomial is between them.
    pub(crate) fn at_ends(&self, poly: &Poly, var: Var) -> [Poly; 2] {
        let denom = BigInt::one() << self.bits;
        [self.low.clone(), &self.low + 1u32].map(|end| poly.with_quotient(var, &end, &denom))
    }

    /// A root is never equal to a rational number.
    fn compare_to_rational(&self, other: &Rational) -> Ordering {
        let place = other * &Rational::from(BigInt::one() << self.bits);
        if place <= Rational::from(self.low.clone()) {
            return Ordering::Greater;
        }
        if place >= Rational::from(&self.low + 1u32) {
            return Ordering::Less;
        }
        let at_low = value(&self.factors, &self.low, self.bits).sign();
        if sign_at(&self.factors, other) == at_low { Ordering::Greater } else { Ordering::Less }
    }

    fn compare(&self, other: &Root) -> Ordering {
        let (mut a, mut b, mut bits) = (self.clone(), other.clone(), self.bits.max(other.bits));
        a.refine(bits);
        b.refine(bits);
        if a.low == b.low && a.is_root_of(&b) {
            return Ordering::Equal;
        }
        while a.low == b.low {
            bits *= 2;
            a.refine(bits);
            b.refine(bits);
        }
        a.low.cmp(&b.low)
    }

    /// Whether this is a root of another number's polynomial.
    fn is_root_of(&self, other: &Root) -> bool {
        if self.factors == other.factors {
            return true;
        }
        let common = gcd(&self.poly(0), &other.poly(0), &mut Budget::unlimited());
        let common = common.expect("there is no limit");
        // It has no root twice, and no other one between the ends of the interval.
        let [low, high] = self.at_ends(&common, 0);
        low.number().map(Rational::is_negative) != high.number().map(Rational::is_negative)
    }
}

impl Real {
    /// The largest whole number that isn't above this.
    pub fn floor(&self) -> BigInt {
        self.floor_at(0)
    }

    /// The largest whole number that isn't above this times 2^`bits`.
    pub fn floor_at(&self, bits: u32) -> BigInt {
        match self {
            Real::Rational(number) => (number.numer() << bits).div_floor(&number.denom()),
            Real::Root(root) => root.floor_at(bits),
        }
    }

    /// This number with the other sign.
    pub fn negated(&self) -> Real {
        match self {
            Real::Rational(number) => Real::Rational(-number),
            Real::Root(root) => Real::Root(root.negated()),
        }
    }

    /// The rational number that this is, if it is one.
    pub fn rational(&self) -> Option<&Rational> {
        if let Real::Rational(number) = self { Some(number) } else { None }
    }

    /// The first digits after the point, without rounding.
    pub fn decimal(&self, digits: u32) -> String {
        let scale = BigInt::from(10u32).pow(digits);
        let scaled = match self {
            Real::Rational(number) => (number.numer() * &scale).abs() / number.denom(),
            Real::Root(root) => root.scaled(&scale),
        };
        let (whole, part) = scaled.div_rem(&scale);
        let sign = if *self < Real::Rational(Rational::ZERO) { "-" } else { "" };
        format!("{sign}{whole}.{part:0>width$}", width = digits as usize)
    }

    /// The nearest number that a `f64` can hold, or one of its neighbors.
    pub fn to_f64(&self) -> f64 {
        self.decimal(20).parse().expect("it is a number")
    }
}

impl Root {
    /// The whole part of its size times this number.
    fn scaled(&self, scale: &BigInt) -> BigInt {
        // This many bits are enough to know the digits, unless the root is very close to the next
        // number with so many digits. Then there are more of them.
        let mut bits = scale.bits() as u32 + 8;
        loop {
            let low = self.floor_at(bits);
            let ends = [low.clone(), low + 1u32].map(|end| (end * scale).abs() >> bits);
            if ends[0] == ends[1] {
                return ends[0].clone();
            }
            bits *= 2;
        }
    }
}

/// A rational number between two others, with as few digits as possible. `None` stands for no
/// limit. The first limit has to be less than the second one.
pub fn between(low: Option<&Real>, high: Option<&Real>) -> Rational {
    let zero = Real::Rational(Rational::ZERO);
    if low.is_none_or(|low| *low < zero) && high.is_none_or(|high| zero < *high) {
        return Rational::ZERO;
    }
    // Look on the side of zero, which gives small numbers.
    if low.is_none_or(|low| *low < zero) {
        let turned = [high, low].map(|limit| limit.map(Real::negated));
        return -&between(turned[0].as_ref(), turned[1].as_ref());
    }
    let low = low.expect("zero is below the numbers");
    let is_below =
        |number: &Rational| high.is_none_or(|high| Real::Rational(number.clone()) < *high);
    let next = |bits: u32| Rational::new(low.floor_at(bits) + 1u32, BigInt::one() << bits);
    (0..).map(next).find(is_below).expect("there is a number between them")
}

impl From<Rational> for Real {
    fn from(number: Rational) -> Real {
        Real::Rational(number)
    }
}

impl Ord for Real {
    fn cmp(&self, other: &Real) -> Ordering {
        match (self, other) {
            (Real::Rational(a), Real::Rational(b)) => a.cmp(b),
            (Real::Root(a), Real::Root(b)) => a.compare(b),
            (Real::Root(a), Real::Rational(b)) => a.compare_to_rational(b),
            (Real::Rational(a), Real::Root(b)) => b.compare_to_rational(a).reverse(),
        }
    }
}

impl PartialOrd for Real {
    fn partial_cmp(&self, other: &Real) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// `1.4142135623?`, as Z3 writes numbers that have more digits.
impl fmt::Debug for Real {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Real::Rational(number) => write!(f, "{number}"),
            Real::Root(_) => write!(f, "{}?", self.decimal(10)),
        }
    }
}

impl fmt::Debug for Root {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Real::Root(self.clone()).fmt(f)
    }
}

impl Ord for Root {
    fn cmp(&self, other: &Root) -> Ordering {
        self.compare(other)
    }
}

impl PartialOrd for Root {
    fn partial_cmp(&self, other: &Root) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for Root {
    fn eq(&self, other: &Root) -> bool {
        self.compare(other).is_eq()
    }
}

impl Eq for Root {}

/// Equal numbers can have different polynomials, but the same whole part.
impl Hash for Root {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.floor_at(0).hash(state);
    }
}
