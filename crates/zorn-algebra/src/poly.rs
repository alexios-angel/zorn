//! Polynomials in several variables.

use std::cmp::Ordering;
use std::ops::{Add, Mul, Neg, Sub};
use std::slice;

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

use crate::rational::Rational;

/// The number of a variable. Polynomials are about the powers of their highest one first.
pub type Var = u32;

/// A polynomial with rational factors.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Poly {
    /// A number.
    Number(Rational),
    /// The highest variable, and the factors of its powers from the power 0 on. They are about
    /// lower variables. There are at least two, and the last one isn't zero.
    Powers(Var, Vec<Poly>),
}

use Poly::{Number, Powers};

/// How many products of machine words take as long as one step, which is an access to memory.
pub(crate) const WORD_PRODUCTS: u64 = 32;

impl Poly {
    /// Zero.
    pub const ZERO: Poly = Number(Rational::ZERO);
    /// One.
    pub const ONE: Poly = Number(Rational::ONE);

    /// A variable.
    pub fn var(var: Var) -> Poly {
        Powers(var, vec![Poly::ZERO, Poly::ONE])
    }

    /// The sum of the powers of a variable, from the power 0 on, with these factors.
    pub fn from_powers(var: Var, mut factors: Vec<Poly>) -> Poly {
        while factors.last().is_some_and(Poly::is_zero) {
            factors.pop();
        }
        match factors.len() {
            0 => Poly::ZERO,
            1 => factors.remove(0),
            _ => Powers(var, factors),
        }
    }

    /// Whether this is zero.
    pub fn is_zero(&self) -> bool {
        *self == Poly::ZERO
    }

    /// The number that this is, if it has no variable.
    pub fn number(&self) -> Option<&Rational> {
        if let Number(number) = self { Some(number) } else { None }
    }

    /// The highest variable.
    pub fn top(&self) -> Option<Var> {
        if let Powers(var, _) = self { Some(*var) } else { None }
    }

    /// The factors of the powers of a variable. No higher one can occur.
    pub fn powers_of(&self, var: Var) -> &[Poly] {
        debug_assert!(self.top().is_none_or(|top| top <= var), "{self:?} has a higher variable");
        match self {
            Powers(top, factors) if *top == var => factors,
            _ => slice::from_ref(self),
        }
    }

    /// The highest power of a variable. No higher variable can occur.
    pub fn degree_in(&self, var: Var) -> usize {
        self.powers_of(var).len() - 1
    }

    /// The factor of the highest power of a variable. No higher variable can occur.
    pub fn leading_in(&self, var: Var) -> &Poly {
        self.powers_of(var).last().expect("there is a power")
    }

    /// How many numbers are in it, and how many machine words they take.
    pub(crate) fn size(&self) -> [u64; 2] {
        match self {
            Number(number) => [1, 1 + number.extra_bytes() as u64 / 8],
            Powers(_, factors) => {
                let sizes = factors.iter().map(Poly::size);
                sizes.fold([0, 0], |sum, size| [sum[0] + size[0], sum[1] + size[1]])
            }
        }
    }

    /// How many steps it takes to multiply this with another one, or to divide the product by it
    /// again. For small numbers that's one for each pair of them. In large ones, a step is enough
    /// for some pairs of words.
    pub(crate) fn steps_with(&self, other: &Poly) -> u64 {
        let (a, b) = (self.size(), other.size());
        a[0] * b[0] + a[1] * b[1] / WORD_PRODUCTS
    }

    /// Call a function for each product that this adds up: with its number, and with its
    /// variables and their powers.
    pub fn each_product(&self, see: &mut impl FnMut(&Rational, &[(Var, usize)])) {
        self.each_multiple(&mut Vec::new(), see);
    }

    fn each_multiple(
        &self,
        product: &mut Vec<(Var, usize)>,
        see: &mut impl FnMut(&Rational, &[(Var, usize)]),
    ) {
        match self {
            Number(number) if number.is_zero() => {}
            Number(number) => see(number, product),
            Powers(var, factors) => {
                factors[0].each_multiple(product, see);
                for (power, factor) in factors.iter().enumerate().skip(1) {
                    product.push((*var, power));
                    factor.each_multiple(product, see);
                    product.pop();
                }
            }
        }
    }

    /// The same polynomial with other names for its variables. Different ones stay different.
    pub fn renamed(&self, name: &impl Fn(Var) -> Var) -> Poly {
        let Powers(var, factors) = self else { return self.clone() };
        let (x, factors) = (Poly::var(name(*var)), factors.iter().rev());
        factors.fold(Poly::ZERO, |sum, factor| &(&sum * &x) + &factor.renamed(name))
    }

    /// Call a function for each of its numbers.
    fn each_number(&self, see: &mut impl FnMut(&Rational)) {
        match self {
            Number(number) => see(number),
            Powers(_, factors) => factors.iter().for_each(|factor| factor.each_number(see)),
        }
    }

    /// The same polynomial with each number changed. Zero has to stay zero, and nothing else can
    /// become zero.
    fn map(&self, change: &impl Fn(&Rational) -> Rational) -> Poly {
        match self {
            Number(number) => Number(change(number)),
            Powers(var, factors) => {
                Powers(*var, factors.iter().map(|factor| factor.map(change)).collect())
            }
        }
    }

    /// This times a number.
    pub fn scale(&self, by: &Rational) -> Poly {
        if by.is_zero() { Poly::ZERO } else { self.map(&|number| number * by) }
    }

    /// The number at the highest power of the highest variable, of the next one, and so on.
    pub fn first_number(&self) -> &Rational {
        match self {
            Number(number) => number,
            Powers(_, factors) => factors[factors.len() - 1].first_number(),
        }
    }

    /// The greatest common divisor of its numbers and another one, if all are whole and small.
    fn small_divisor(&self, divisor: u64) -> Option<u64> {
        match self {
            Number(number) if divisor == 1 => number.word().map(|_| 1),
            Number(number) => Some(number.word()?.unsigned_abs().gcd(&divisor)),
            Powers(_, factors) => {
                factors.iter().try_fold(divisor, |divisor, factor| factor.small_divisor(divisor))
            }
        }
    }

    /// A positive multiple with whole numbers that have no common divisor.
    pub fn whole(self) -> Poly {
        if let Some(divisor) = self.small_divisor(0) {
            let divisor = BigInt::from(divisor).into();
            return if divisor <= Rational::ONE {
                self
            } else {
                self.map(&|number| number / &divisor)
            };
        }
        let (mut divisor, mut multiple) = (BigInt::ZERO, BigInt::one());
        self.each_number(&mut |number| {
            divisor = common_divisor(&number.numer(), &divisor);
            if !number.is_integer() {
                multiple = number.denom().lcm(&multiple);
            }
        });
        if divisor.is_one() && multiple.is_one() {
            return self;
        }
        self.map(&|number| (number.numer() * (&multiple / number.denom()) / &divisor).into())
    }

    /// The same for all polynomials that differ by a factor that is a number: with whole numbers
    /// that have no common divisor, and a positive one at the highest power.
    pub fn normal(self) -> Poly {
        let whole = self.whole();
        if whole.first_number().is_negative() { -&whole } else { whole }
    }

    /// How this changes with its highest variable.
    pub fn derivative(&self) -> Poly {
        let Powers(var, factors) = self else { return Poly::ZERO };
        let powers = factors.iter().enumerate().skip(1);
        let scaled = powers.map(|(power, factor)| factor.scale(&Rational::from(power as i64)));
        Poly::from_powers(*var, scaled.collect())
    }

    /// Put a polynomial, such as a number, in the place of a variable.
    pub fn with(&self, var: Var, value: &Poly) -> Poly {
        let Powers(top, factors) = self else { return self.clone() };
        if *top < var {
            return self.clone();
        }
        let x = if *top == var { value } else { &Poly::var(*top) };
        let steps = factors.iter().rev();
        steps.fold(Poly::ZERO, |sum, factor| &(&sum * x) + &factor.with(var, value))
    }

    /// The highest power of a variable that doesn't have to be the highest one.
    fn highest_power(&self, var: Var) -> usize {
        match self {
            Powers(top, factors) if *top > var => {
                factors.iter().map(|factor| factor.highest_power(var)).max().unwrap_or(0)
            }
            _ => self.degree_in(var),
        }
    }

    /// A positive multiple of what remains with a rational number in the place of a variable. Whole
    /// numbers stay whole, so nothing has to be reduced.
    pub(crate) fn with_quotient(&self, var: Var, numer: &BigInt, denom: &BigInt) -> Poly {
        let mut scales = vec![Rational::ONE];
        let [numer, denom] = [numer, denom].map(|number| Rational::from(number.clone()));
        for _ in 0..self.highest_power(var) {
            scales.push(&scales[scales.len() - 1] * &denom);
        }
        self.with_scales(var, &numer, &scales)
    }

    fn with_scales(&self, var: Var, numer: &Rational, scales: &[Rational]) -> Poly {
        match self {
            Powers(top, factors) if *top > var => {
                let inside = factors.iter().map(|factor| factor.with_scales(var, numer, scales));
                Poly::from_powers(*top, inside.collect())
            }
            _ => {
                let factors = self.powers_of(var);
                // The factor of the highest power gets the lowest power of the denominator.
                let scales = &scales[scales.len() - factors.len()..];
                let terms = factors.iter().rev().zip(scales);
                terms.fold(Poly::ZERO, |sum, (factor, scale)| {
                    &sum.scale(numer) + &factor.scale(scale)
                })
            }
        }
    }

    /// The factors of the powers of a variable that doesn't have to be the highest one.
    pub fn collect(&self, var: Var) -> Vec<Poly> {
        let Powers(top, factors) = self else { return vec![self.clone()] };
        if *top <= var {
            return self.powers_of(var).to_vec();
        }
        let inside: Vec<Vec<Poly>> = factors.iter().map(|factor| factor.collect(var)).collect();
        let degree = inside.iter().map(Vec::len).max().expect("there is a power");
        let part = |power: usize| {
            let factor = |inner: &Vec<Poly>| inner.get(power).cloned().unwrap_or(Poly::ZERO);
            Poly::from_powers(*top, inside.iter().map(factor).collect())
        };
        (0..degree).map(part).collect()
    }

    /// The quotient, if nothing is left over. The divisor can't be zero.
    pub fn divide(&self, by: &Poly) -> Option<Poly> {
        if let Number(by) = by {
            return Some(self.map(&|number| number / by));
        }
        let Powers(var, factors) = self else { return self.is_zero().then_some(Poly::ZERO) };
        match by.top().cmp(&Some(*var)) {
            Ordering::Greater => None,
            Ordering::Less => {
                let quotients = factors.iter().map(|factor| factor.divide(by));
                Some(Powers(*var, quotients.collect::<Option<_>>()?))
            }
            Ordering::Equal => divide_powers(*var, factors, by.powers_of(*var)),
        }
    }
}

/// The greatest common divisor. The library takes very long for a large number and a small one, so
/// the large one is divided first.
fn common_divisor(number: &BigInt, divisor: &BigInt) -> BigInt {
    if divisor.is_zero() { number.abs() } else { (number % divisor).gcd(divisor) }
}

/// Division as one learns it at school, for the powers of a variable.
fn divide_powers(var: Var, factors: &[Poly], by: &[Poly]) -> Option<Poly> {
    let (mut rest, degree) = (factors.to_vec(), by.len() - 1);
    let mut quotient = vec![Poly::ZERO; rest.len().checked_sub(degree)?];
    for place in (0..quotient.len()).rev() {
        let factor = rest[place + degree].divide(&by[degree])?;
        for (part, other) in rest[place..].iter_mut().zip(by) {
            *part = &*part - &(&factor * other);
        }
        quotient[place] = factor;
    }
    rest.iter().all(Poly::is_zero).then(|| Poly::from_powers(var, quotient))
}

/// Do something with the factors of each power that at least one of the two has.
fn combine(a: &Poly, b: &Poly, both: impl Fn(&Poly, &Poly) -> Poly) -> Poly {
    let var = a.top().max(b.top()).expect("one of them has a variable");
    let (a, b) = (a.powers_of(var), b.powers_of(var));
    let factor = |factors: &[Poly], power| factors.get(power).cloned().unwrap_or(Poly::ZERO);
    let powers = 0..a.len().max(b.len());
    Poly::from_powers(var, powers.map(|power| both(&factor(a, power), &factor(b, power))).collect())
}

impl Add for &Poly {
    type Output = Poly;

    fn add(self, other: &Poly) -> Poly {
        match (self, other) {
            (Number(a), Number(b)) => Number(a + b),
            _ => combine(self, other, |a, b| a + b),
        }
    }
}

impl Sub for &Poly {
    type Output = Poly;

    fn sub(self, other: &Poly) -> Poly {
        match (self, other) {
            (Number(a), Number(b)) => Number(a - b),
            _ => combine(self, other, |a, b| a - b),
        }
    }
}

impl Mul for &Poly {
    type Output = Poly;

    fn mul(self, other: &Poly) -> Poly {
        let var = match (self, other) {
            (Number(by), other) | (other, Number(by)) => return other.scale(by),
            _ => self.top().max(other.top()).expect("both have a variable"),
        };
        let (a, b) = (self.powers_of(var), other.powers_of(var));
        let mut product = vec![Poly::ZERO; a.len() + b.len() - 1];
        for (left, factor) in a.iter().enumerate().filter(|(_, factor)| !factor.is_zero()) {
            for (right, other) in b.iter().enumerate() {
                product[left + right] = &product[left + right] + &(factor * other);
            }
        }
        Poly::from_powers(var, product)
    }
}

impl Neg for &Poly {
    type Output = Poly;

    fn neg(self) -> Poly {
        self.map(&|number| -number)
    }
}
