//! Common divisors and common roots of polynomials.
//!
//! Both come from sequences of remainders, as in Euclid's algorithm. They stay polynomials, because
//! each one is multiplied with what the next division needs (Collins, "Subresultants and Reduced
//! Polynomial Remainder Sequences", JACM 1967; Cohen, "A Course in Computational Algebraic Number
//! Theory", 1993).

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::ToPrimitive;
use zorn_budget::{Budget, Stop};

use crate::poly::{Poly, Var};

/// The rest of a division by `by` in the powers of a variable, after multiplying with a power of
/// the divisor's leading factor.
fn rest(a: &Poly, by: &Poly, var: Var, budget: &mut Budget) -> Result<Poly, Stop> {
    let (mut rest, by) = (a.powers_of(var).to_vec(), by.powers_of(var));
    let (leading, others) = by.split_last().expect("there is a power");
    while rest.len() > others.len() {
        let first = rest.pop().expect("there is a power");
        let steps = |factors: &[Poly], by: &Poly| -> u64 {
            factors.iter().map(|factor| factor.steps_with(by)).sum()
        };
        budget.spend(steps(&rest, leading) + steps(others, &first), || 0)?;
        rest.iter_mut().for_each(|factor| *factor = &*factor * leading);
        let start = rest.len() - others.len();
        for (factor, other) in rest[start..].iter_mut().zip(others) {
            *factor = &*factor - &(&first * other);
        }
    }
    Ok(Poly::from_powers(var, rest))
}

fn power(base: &Poly, exponent: usize) -> Poly {
    (0..exponent).fold(Poly::ONE, |product, _| &product * base)
}

/// Remainders as in Euclid's algorithm, for two polynomials in the powers of a variable. Each one is
/// divided by what always divides it, which makes it a subresultant. `see` gets it, and up to its
/// sign the principal coefficient for its degree. The last one that isn't zero comes back.
pub(crate) fn last_remainder(
    a: &Poly,
    b: &Poly,
    var: Var,
    budget: &mut Budget,
    see: &mut impl FnMut(&Poly, &Poly),
) -> Result<Poly, Stop> {
    let (mut a, mut b) = (a.clone(), b.clone());
    if a.degree_in(var) < b.degree_in(var) {
        (a, b) = (b, a);
    }
    let (mut leading, mut scale) = (Poly::ONE, Poly::ONE);
    while !b.is_zero() {
        let degrees = [a.degree_in(var), b.degree_in(var)];
        let steps = degrees[0] - degrees[1];
        let mut next = Poly::ZERO;
        if degrees[1] > 0 {
            let divisor = &leading * &power(&scale, steps);
            next = rest(&a, &b, var, budget)?;
            budget.spend(next.steps_with(&divisor), || 0)?;
            next = next.divide(&divisor).expect("this divides every remainder");
        }
        leading = b.leading_in(var).clone();
        if steps > 0 {
            let all = power(&leading, steps);
            scale = all.divide(&power(&scale, steps - 1)).expect("this is a subresultant");
        }
        see(&b, if steps > 0 { &scale } else { &leading });
        (a, b) = (b, next);
    }
    Ok(a)
}

/// The principal subresultant coefficients of two polynomials in a variable that aren't zero for
/// all values of the lower ones, up to their signs. No higher variable can occur. Each comes with
/// its number, and the lowest one is the first.
///
/// At a point where the leading factors aren't zero, the degree of the common divisor is the number
/// of the first one that isn't zero there.
pub fn subresultants(
    a: &Poly,
    b: &Poly,
    var: Var,
    budget: &mut Budget,
) -> Result<Vec<(usize, Poly)>, Stop> {
    let mut found = Vec::new();
    last_remainder(a, b, var, budget, &mut |remainder, factor| {
        found.push((remainder.degree_in(var), factor.clone()));
    })?;
    found.reverse();
    Ok(found)
}

/// The resultant of two polynomials in a variable, up to its sign. No higher variable can occur.
/// It is zero exactly where both have a common root, or where both leading factors are zero.
pub fn resultant(a: &Poly, b: &Poly, var: Var, budget: &mut Budget) -> Result<Poly, Stop> {
    let first = subresultants(a, b, var, budget)?.into_iter().next();
    Ok(first.filter(|(degree, _)| *degree == 0).map_or(Poly::ZERO, |(_, last)| last))
}

/// The greatest common divisor of the factors of a variable's powers.
pub fn content(poly: &Poly, var: Var, budget: &mut Budget) -> Result<Poly, Stop> {
    let mut common = Poly::ZERO;
    for factor in poly.powers_of(var) {
        common = gcd(&common, factor, budget)?;
        if common == Poly::ONE {
            break;
        }
    }
    Ok(common)
}

/// The greatest common divisor, in its normal form.
pub fn gcd(a: &Poly, b: &Poly, budget: &mut Budget) -> Result<Poly, Stop> {
    if a.is_zero() || b.is_zero() || a == b {
        return Ok(if a.is_zero() { b } else { a }.clone().normal());
    }
    let Some(var) = a.top().max(b.top()) else { return Ok(Poly::ONE) };
    let contents = [content(a, var, budget)?, content(b, var, budget)?];
    let common = gcd(&contents[0], &contents[1], budget)?;
    if have_no_common_divisor(a, b, var) {
        return Ok(common);
    }
    let a = a.divide(&contents[0]).expect("the content divides it").whole();
    let b = b.divide(&contents[1]).expect("the content divides it").whole();
    let last = last_remainder(&a, &b, var, budget, &mut |_, _| ())?;
    if last.degree_in(var) == 0 {
        return Ok(common);
    }
    // The last divisor divides both, if it wasn't for factors without the variable.
    let last = last.whole();
    let content = content(&last, var, budget)?;
    Ok((&common * &last.divide(&content).expect("the content divides it")).normal())
}

/// The product of the different factors of a polynomial in its highest variable, as far as they
/// have this variable. In its powers, no root occurs twice.
pub fn square_free(poly: &Poly, budget: &mut Budget) -> Result<Poly, Stop> {
    let Some(var) = poly.top() else { return Ok(Poly::ONE) };
    let whole = poly.divide(&content(poly, var, budget)?).expect("the content divides it");
    let repeated = gcd(&whole, &whole.derivative(), budget)?;
    Ok(whole.divide(&repeated).expect("a common divisor").normal())
}

/// A prime number whose products fit in 64 bits.
const PRIME: u64 = (1 << 31) - 1;

/// Whether two polynomials surely have no common divisor with this variable in it. If there was
/// one, there would also be one after the other variables get some values, and with the remainders
/// of all numbers by a prime.
fn have_no_common_divisor(a: &Poly, b: &Poly, var: Var) -> bool {
    let image =
        |poly: &Poly| poly.powers_of(var).iter().map(remainder).collect::<Option<Vec<u64>>>();
    let (Some(mut a), Some(mut b)) = (image(a), image(b)) else { return false };
    if a.last() == Some(&0) || b.last() == Some(&0) {
        return false;
    }
    while b.len() > 1 {
        if a.len() < b.len() {
            (a, b) = (b, a);
            continue;
        }
        let factor = PRIME - a[a.len() - 1] * inverse(b[b.len() - 1]) % PRIME;
        let start = a.len() - b.len();
        for (place, &other) in b.iter().enumerate() {
            a[start + place] = (a[start + place] + factor * other) % PRIME;
        }
        while a.last() == Some(&0) {
            a.pop();
        }
        if a.is_empty() {
            return false;
        }
    }
    true
}

/// The remainder by the prime number, after each variable got a value. There is none if the prime
/// divides a denominator.
fn remainder(poly: &Poly) -> Option<u64> {
    match poly {
        Poly::Number(number) => {
            if let Some(small) = number.word().and_then(|word| u64::try_from(word).ok()) {
                return Some(small % PRIME);
            }
            let remainder = |part: BigInt| part.mod_floor(&PRIME.into()).to_u64();
            let denom = remainder(number.denom()).filter(|&denom| denom > 0)?;
            Some(remainder(number.numer())? * inverse(denom) % PRIME)
        }
        Poly::Powers(var, factors) => {
            let value = (u64::from(*var) + 1) * 1_234_567 % PRIME;
            let mut factors = factors.iter().rev();
            factors.try_fold(0, |sum, factor| Some((sum * value + remainder(factor)?) % PRIME))
        }
    }
}

/// The inverse modulo the prime number, by Fermat's little theorem.
fn inverse(number: u64) -> u64 {
    let (mut result, mut square, mut exponent) = (1, number, PRIME - 2);
    while exponent > 0 {
        if exponent % 2 == 1 {
            result = result * square % PRIME;
        }
        (square, exponent) = (square * square % PRIME, exponent / 2);
    }
    result
}
