//! Finding all real roots of a polynomial in one variable.
//!
//! Descartes' rule bounds the number of roots in an interval by the number of times that the sign
//! changes in a list of factors. If the bound isn't 0 or 1, the interval is cut in half (Collins
//! and Akritas, "Polynomial Real Root Isolation Using Descarte's Rule of Signs", SYMSAC 1976).

use std::sync::Arc;

use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use zorn_budget::{Budget, Stop};

use crate::divide::square_free;
use crate::poly::{Poly, WORD_PRODUCTS};
use crate::rational::Rational;
use crate::root::{Real, Root, sign_at};

/// The real roots of a polynomial in one variable that isn't zero, in their order. Each one is
/// there once.
pub fn real_roots(poly: &Poly) -> Vec<Real> {
    real_roots_within(poly, &mut Budget::unlimited()).expect("there is no limit")
}

/// The same, with a limit.
pub(crate) fn real_roots_within(poly: &Poly, budget: &mut Budget) -> Result<Vec<Real>, Stop> {
    let poly = square_free(poly, budget)?;
    let Some(var) = poly.top() else { return Ok(Vec::new()) };
    let whole = |factor: &Poly| factor.number().expect("there is one variable").numer();
    let factors: Vec<BigInt> = poly.powers_of(var).iter().map(whole).collect();
    let mut search = Search::default();
    search.run(&factors, budget)?;
    let mut roots = search.roots(factors);
    roots.sort_unstable();
    Ok(roots)
}

/// The value of an interval's root if it's a quotient of two whole numbers. The denominator then
/// divides the polynomial's leading factor, so once the interval is short there is hardly a choice.
fn rational_root(root: &mut Root) -> Option<Rational> {
    let leading = root.factors.last().expect("there is a power").abs();
    root.refine(leading.bits() as u32 + 1);
    let one = BigInt::one() << root.bits;
    let mut numer = (&root.low * &leading).div_ceil(&one);
    let last = (&root.low + 1u32) * &leading;
    while &numer * &one <= last {
        let number = Rational::new(numer.clone(), leading.clone());
        if sign_at(&root.factors, &number) == Sign::NoSign {
            return Some(number);
        }
        numer += 1u32;
    }
    None
}

/// The polynomial divided by `denom * x - numer`, which has this root.
fn without(factors: &[BigInt], root: &Rational) -> Vec<BigInt> {
    let (numer, denom) = (root.numer(), root.denom());
    let mut quotient = vec![BigInt::ZERO; factors.len() - 1];
    let mut carry = BigInt::ZERO;
    for place in (0..quotient.len()).rev() {
        carry = (&factors[place + 1] + carry * &numer) / &denom;
        quotient[place] = carry.clone();
    }
    quotient
}

/// What was found out about the roots so far.
#[derive(Default)]
struct Search {
    exact: Vec<Rational>,
    /// Intervals with one root each, as in [`Root`].
    cells: Vec<(BigInt, u32)>,
}

impl Search {
    fn run(&mut self, factors: &[BigInt], budget: &mut Budget) -> Result<(), Stop> {
        let mut factors = factors;
        if factors[0].is_zero() {
            self.exact.push(Rational::ZERO);
            factors = &factors[1..];
        }
        let size = size_of_roots(factors);
        for is_negative in [false, true] {
            // Stretch it so that all roots on one side of zero come between 0 and 1.
            let stretch = |(power, factor): (usize, &BigInt)| {
                let turns = is_negative && power % 2 == 1;
                (if turns { -factor } else { factor.clone() }) << (size as usize * power)
            };
            let start = factors.iter().enumerate().map(stretch).collect();
            self.split(start, size, is_negative, budget)?;
        }
        Ok(())
    }

    /// All roots of the polynomial with these factors. It gets divided by those that are quotients
    /// of whole numbers, so the others belong to a smaller one.
    fn roots(self, mut factors: Vec<BigInt>) -> Vec<Real> {
        let mut numbers = self.exact;
        numbers.iter().for_each(|root| factors = without(&factors, root));
        let rest: Arc<[BigInt]> = factors.clone().into();
        let mut others = Vec::new();
        for (low, bits) in self.cells {
            let mut root = Root::new(Arc::clone(&rest), low, bits);
            match rational_root(&mut root) {
                Some(number) => {
                    factors = without(&factors, &number);
                    numbers.push(number);
                }
                None => others.push(root),
            }
        }
        let rest: Arc<[BigInt]> = factors.into();
        others.iter_mut().for_each(|root| root.factors = Arc::clone(&rest));
        let numbers = numbers.into_iter().map(Real::Rational);
        numbers.chain(others.into_iter().map(Real::Root)).collect()
    }

    /// Look for the roots between 0 and 1 of a polynomial that was stretched by 2^`size`.
    fn split(
        &mut self,
        start: Vec<BigInt>,
        size: u32,
        is_negative: bool,
        budget: &mut Budget,
    ) -> Result<(), Stop> {
        let mut open = vec![Part { factors: start, low: BigInt::ZERO, depth: 0 }];
        while let Some(part) = open.pop() {
            let (count, words) = (part.factors.len() as u64, part.factors[0].bits() / 64);
            budget.spend(count * count * (1 + words / WORD_PRODUCTS), || 0)?;
            let most = most_roots(&part.factors);
            if most == 1 && part.depth >= size {
                let low = if is_negative { -part.low - 1u32 } else { part.low };
                self.cells.push((low, part.depth - size));
            } else if most > 0 {
                let (halves, is_root) = part.halves();
                self.exact.extend(is_root.then(|| halves[1].start(size, is_negative)));
                open.extend(halves);
            }
        }
        Ok(())
    }
}

/// The numbers from `low / 2^depth` on, up to the next number with so many bits.
struct Part {
    /// The polynomial, moved and stretched so that this part lies between 0 and 1.
    factors: Vec<BigInt>,
    low: BigInt,
    depth: u32,
}

impl Part {
    /// The number that it begins with, before the polynomial was stretched by 2^`size`.
    fn start(&self, size: u32, is_negative: bool) -> Rational {
        let numer = &self.low << size;
        Rational::new(if is_negative { -numer } else { numer }, BigInt::one() << self.depth)
    }

    /// Both halves, and whether the number between them is a root.
    fn halves(self) -> ([Part; 2], bool) {
        let degree = self.factors.len() - 1;
        let halve = |(power, factor)| factor << (degree - power);
        let left: Vec<BigInt> = self.factors.into_iter().enumerate().map(halve).collect();
        let mut right = moved(left.clone());
        let is_root = right[0].is_zero();
        if is_root {
            right.remove(0);
        }
        let (low, depth): (BigInt, u32) = (2u32 * self.low, self.depth + 1);
        let right = Part { factors: right, low: &low + 1u32, depth };
        ([Part { factors: left, low, depth }, right], is_root)
    }
}

/// The number of bits before the point that all roots have at most (Fujiwara's bound).
fn size_of_roots(factors: &[BigInt]) -> u32 {
    let (leading, others) = factors.split_last().expect("there is a power");
    let bits = |(place, factor): (usize, &BigInt)| {
        let more = factor.bits() as i64 - leading.bits() as i64 + 1;
        Integer::div_ceil(&more, &(place as i64 + 1)) + 1
    };
    let most = others.iter().rev().enumerate().filter(|(_, factor)| !factor.is_zero()).map(bits);
    most.max().unwrap_or(0).max(0) as u32
}

/// At least as many as there are roots between 0 and 1. If this is 0 or 1, it is their number.
fn most_roots(factors: &[BigInt]) -> usize {
    let mut turned = factors.to_vec();
    turned.reverse();
    let signs: Vec<Sign> = moved(turned).iter().map(BigInt::sign).collect();
    let signs: Vec<Sign> = signs.into_iter().filter(|sign| *sign != Sign::NoSign).collect();
    signs.windows(2).filter(|pair| pair[0] != pair[1]).count()
}

/// The polynomial with `x + 1` in the place of `x`.
fn moved(mut factors: Vec<BigInt>) -> Vec<BigInt> {
    let degree = factors.len() - 1;
    for start in 0..degree {
        for place in (start..degree).rev() {
            let next = factors[place + 1].clone();
            factors[place] += next;
        }
    }
    factors
}
