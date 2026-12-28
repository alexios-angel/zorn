//! The signs and roots of polynomials whose variables have values that can be irrational.
//!
//! A sign comes from intervals around the values that get shorter until zero isn't between the
//! limits of the result any more. If the result is zero, that never happens. So once the intervals
//! are short, a common divisor tells whether it is (Collins and Loos, "Real Zeros of Polynomials",
//! in "Computer Algebra", 1982).

use std::cmp::Ordering;

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::Signed;
use zorn_budget::{Budget, Stop};

use crate::divide::{content, last_remainder, resultant};
use crate::isolate::real_roots_within;
use crate::poly::{Poly, Var, WORD_PRODUCTS};
use crate::rational::Rational;
use crate::root::Real;

/// A positive multiple of what remains with a point's rational values in the places of their
/// variables. The variables are the places in the point, and later ones stay as they are.
fn with_rationals(poly: &Poly, point: &[Real]) -> Poly {
    let mut poly = with_whole_numbers(poly, point).whole();
    for (var, value) in point.iter().enumerate() {
        if let Real::Rational(value) = value
            && !value.is_integer()
        {
            poly = poly.with_quotient(var as Var, &value.numer(), &value.denom());
        }
    }
    poly.whole()
}

/// What remains with a point's whole values in the places of their variables.
fn with_whole_numbers(poly: &Poly, point: &[Real]) -> Poly {
    let Poly::Powers(var, factors) = poly else { return poly.clone() };
    let factors = factors.iter().map(|factor| with_whole_numbers(factor, point));
    match point.get(*var as usize) {
        Some(Real::Rational(value)) if value.is_integer() => {
            factors.rev().fold(Poly::ZERO, |sum, factor| &sum.scale(value) + &factor)
        }
        _ => Poly::from_powers(*var, factors.collect()),
    }
}

/// Make the intervals around all irrational values this short.
fn refine_all(point: &mut [Real], bits: u32, budget: &mut Budget) -> Result<(), Stop> {
    for value in point {
        if let Real::Root(root) = value {
            root.refine_within(bits, budget)?;
        }
    }
    Ok(())
}

/// If intervals of this many bits don't tell the sign of a value, then it's probably zero.
const BITS_OF_ZERO: u32 = 128;

/// The sign of a polynomial at a point, which has a value for each variable: whether it is less
/// than, equal to or greater than zero. The point gets more exact on the way.
pub fn sign(poly: &Poly, point: &mut [Real], budget: &mut Budget) -> Result<Ordering, Stop> {
    let poly = with_rationals(poly, point);
    if let Some(number) = poly.number() {
        return Ok(number.cmp(&Rational::ZERO));
    }
    let mut bits = 32;
    loop {
        refine_all(point, bits, budget)?;
        let words = u64::from(bits / 32);
        budget.spend(poly.size()[0] * (4 + words * words / WORD_PRODUCTS), || 0)?;
        let [low, high] = enclose(&poly, point, bits);
        if low.is_positive() {
            return Ok(Ordering::Greater);
        }
        if high.is_negative() {
            return Ok(Ordering::Less);
        }
        if bits == BITS_OF_ZERO && is_zero_at(&poly, point, budget)? {
            return Ok(Ordering::Equal);
        }
        bits *= 2;
    }
}

/// Whether a polynomial is zero at a point. It only has variables with irrational values.
///
/// The value of the highest variable is a root of a polynomial that belongs to it. It is a root of
/// this one too exactly if it's a root of the greatest common divisor of both, with the values of
/// the lower variables in them. That is the first of their subresultants whose principal
/// coefficient isn't zero.
fn is_zero_at(poly: &Poly, point: &mut [Real], budget: &mut Budget) -> Result<bool, Stop> {
    let Some(var) = poly.top() else { return Ok(poly.is_zero()) };
    let (lower, others) = point.split_at_mut(var as usize);
    let Real::Root(root) = &others[0] else { unreachable!("rational values are in their places") };
    let mut factors = poly.powers_of(var).to_vec();
    while let Some(factor) = factors.last() {
        if sign(factor, lower, budget)?.is_ne() {
            break;
        }
        factors.pop();
    }
    if factors.len() < 2 {
        return Ok(factors.is_empty());
    }
    let mut found = Vec::new();
    let see = &mut |divisor: &Poly, factor: &Poly| found.push([divisor.clone(), factor.clone()]);
    last_remainder(&Poly::from_powers(var, factors), &root.poly(var), var, budget, see)?;
    while let Some([divisor, factor]) = found.pop() {
        if sign(&factor, lower, budget)?.is_eq() {
            continue;
        }
        // It has no root twice, and no other one between the ends of the interval.
        let ends = root.at_ends(&divisor, var);
        return Ok(sign(&ends[0], lower, budget)? != sign(&ends[1], lower, budget)?);
    }
    unreachable!("both leading factors aren't zero")
}

/// Limits of the value of a polynomial with whole factors, times 2^`bits`.
fn enclose(poly: &Poly, point: &[Real], bits: u32) -> [BigInt; 2] {
    let (var, factors) = match poly {
        Poly::Number(number) => return [number.numer() << bits, number.numer() << bits],
        Poly::Powers(var, factors) => (var, factors),
    };
    let x = point[*var as usize].floor_at(bits);
    let x = [x.clone(), x + 1u32];
    let mut result = [BigInt::ZERO, BigInt::ZERO];
    for factor in factors.iter().rev() {
        let products =
            [&result[0] * &x[0], &result[0] * &x[1], &result[1] * &x[0], &result[1] * &x[1]];
        let lowest = products.iter().min().expect("there are four") >> bits;
        let highest: BigInt = products.iter().max().expect("there are four").clone();
        let highest = highest.div_ceil(&(BigInt::from(1u32) << bits));
        let rest = enclose(factor, point, bits);
        result = [lowest + &rest[0], highest + &rest[1]];
    }
    result
}

/// The real roots of a polynomial in the variable after those of a point, in their order. Nothing
/// if all numbers are roots.
pub fn roots_at(
    poly: &Poly,
    point: &mut Vec<Real>,
    budget: &mut Budget,
) -> Result<Option<Vec<Real>>, Stop> {
    let var = point.len() as Var;
    let poly = with_rationals(poly, point);
    let mut is_zero = true;
    for factor in poly.powers_of(var) {
        is_zero = is_zero && sign(factor, point, budget)?.is_eq();
    }
    if is_zero {
        return Ok(None);
    }
    let candidates = real_roots_within(&norm(&poly, point, budget)?, budget)?;
    if poly.powers_of(var).iter().all(|factor| factor.number().is_some()) {
        return Ok(Some(candidates));
    }
    only_roots(&poly, candidates, point, budget).map(Some)
}

/// A polynomial in the variable after those of a point that has all roots of another one, but no
/// other variable. It is what remains after eliminating the irrational values.
fn norm(poly: &Poly, point: &[Real], budget: &mut Budget) -> Result<Poly, Stop> {
    let var = point.len() as Var;
    let mut norm = poly.clone();
    for (place, value) in point.iter().enumerate().rev() {
        let Real::Root(root) = value else { continue };
        norm = primitive(&norm, var, budget)?;
        // The variable that goes away has to be the highest one.
        let factors = norm.collect(place as Var);
        if factors.len() > 1 {
            let raised = Poly::from_powers(var + 1, factors);
            norm = resultant(&raised, &root.poly(var + 1), var + 1, budget)?;
        }
    }
    Ok(norm)
}

/// Divide by what is the same for all powers of a variable. It isn't zero at the point, or all
/// numbers would be roots.
fn primitive(poly: &Poly, var: Var, budget: &mut Budget) -> Result<Poly, Stop> {
    let common = content(poly, var, budget)?;
    Ok(poly.divide(&common).expect("the content divides it"))
}

/// Those of some numbers that are roots of a polynomial at a point. All its roots are among them.
fn only_roots(
    poly: &Poly,
    candidates: Vec<Real>,
    point: &mut Vec<Real>,
    budget: &mut Budget,
) -> Result<Vec<Real>, Stop> {
    let mut roots = Vec::new();
    for candidate in candidates {
        if turns_around(poly, &candidate, point, budget)? {
            roots.push(candidate);
            continue;
        }
        point.push(candidate);
        let found = sign(poly, point, budget);
        let candidate = point.pop().expect("it was just added");
        if found?.is_eq() {
            roots.push(candidate);
        }
    }
    Ok(roots)
}

/// Whether a polynomial has another sign before a number than after it. Then this is a root, as
/// there is no other candidate close to it.
fn turns_around(
    poly: &Poly,
    candidate: &Real,
    point: &mut [Real],
    budget: &mut Budget,
) -> Result<bool, Stop> {
    let Real::Root(root) = candidate else { return Ok(false) };
    let [low, high] = root.at_ends(poly, point.len() as Var);
    Ok(sign(&low, point, budget)? != sign(&high, point, budget)?)
}

/// The only root at a point of a polynomial that has one.
fn only_root(poly: &Poly, mut point: Vec<Real>, budget: &mut Budget) -> Result<Real, Stop> {
    let mut roots = roots_at(poly, &mut point, budget)?.expect("one number is a root");
    Ok(roots.pop().expect("there is a root"))
}

/// A variable times itself.
fn monomial(var: Var, times: u32) -> Poly {
    let mut factors = vec![Poly::ZERO; times as usize];
    factors.push(Poly::ONE);
    Poly::from_powers(var, factors)
}

impl Real {
    /// The sum of two numbers.
    pub fn plus(&self, other: &Real, budget: &mut Budget) -> Result<Real, Stop> {
        if let (Real::Rational(a), Real::Rational(b)) = (self, other) {
            return Ok((a + b).into());
        }
        if self == other {
            return self.times(&Rational::from(2).into(), budget);
        }
        let sum = &(&Poly::var(2) - &Poly::var(0)) - &Poly::var(1);
        only_root(&sum, vec![self.clone(), other.clone()], budget)
    }

    /// The product of two numbers.
    pub fn times(&self, other: &Real, budget: &mut Budget) -> Result<Real, Stop> {
        if let (Real::Rational(a), Real::Rational(b)) = (self, other) {
            return Ok((a * b).into());
        }
        if self == other {
            let square = &Poly::var(1) - &(&Poly::var(0) * &Poly::var(0));
            return only_root(&square, vec![self.clone()], budget);
        }
        let product = &Poly::var(2) - &(&Poly::var(0) * &Poly::var(1));
        only_root(&product, vec![self.clone(), other.clone()], budget)
    }

    /// This number times itself, so that there are `times` factors.
    pub fn power(&self, times: u32, budget: &mut Budget) -> Result<Real, Stop> {
        if let Real::Rational(number) = self {
            let [numer, denom] = [number.numer(), number.denom()].map(|part| part.pow(times));
            return Ok(Rational::new(numer, denom).into());
        }
        let power = monomial(0, times);
        only_root(&(&Poly::var(1) - &power), vec![self.clone()], budget)
    }

    /// The number whose power with `times` factors is this one. If there are two, it's the one that
    /// isn't negative. There is none for a negative number and an even `times`.
    pub fn root(&self, times: u32, budget: &mut Budget) -> Result<Option<Real>, Stop> {
        if *self < Rational::ZERO.into() {
            let root =
                if times.is_multiple_of(2) { None } else { self.negated().root(times, budget)? };
            return Ok(root.map(|root| root.negated()));
        }
        let equation = &monomial(1, times) - &Poly::var(0);
        let roots = roots_at(&equation, &mut vec![self.clone()], budget)?;
        // The last one is the largest one.
        Ok(roots.and_then(|mut roots| roots.pop()))
    }

    /// The quotient of two numbers. The second one can't be zero.
    pub fn over(&self, other: &Real, budget: &mut Budget) -> Result<Real, Stop> {
        if let (Real::Rational(a), Real::Rational(b)) = (self, other) {
            return Ok((a / b).into());
        }
        let quotient = &(&Poly::var(2) * &Poly::var(1)) - &Poly::var(0);
        only_root(&quotient, vec![self.clone(), other.clone()], budget)
    }
}
