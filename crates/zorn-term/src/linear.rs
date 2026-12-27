//! Sums of numbers: `3x + 2y - 5`.

use num_bigint::BigInt;
use num_integer::Integer;

use crate::op::Op;
use crate::rational::Rational;
use crate::sort::Sort;
use crate::terms::{Term, Terms};

/// Terms with their factors, and a constant.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Linear {
    /// The terms with their factors. The factors aren't zero, and the terms are in the order of
    /// their numbers, once [`Linear::tidy`] has been called.
    pub parts: Vec<(Term, Rational)>,
    /// What is added to them.
    pub constant: Rational,
}

impl Linear {
    /// The sum that a term stands for. All products with a constant have it in front, as
    /// [`Linear::build`] writes them.
    pub fn of(terms: &Terms, term: Term) -> Linear {
        let mut sum = Linear::default();
        sum.add(terms, term, &Rational::ONE);
        sum.tidy();
        sum
    }

    /// Add a multiple of a term.
    pub fn add(&mut self, terms: &Terms, term: Term, factor: &Rational) {
        let args = terms.args(term);
        match terms.op(term) {
            Op::NumValue => {
                let value = terms.number_of(term).expect("a value");
                self.constant = &self.constant + &(&value * factor);
            }
            // A sum has no sums among its parts, so this doesn't go deep.
            Op::Add => args.iter().for_each(|&arg| self.add(terms, arg, factor)),
            _ => match terms.multiple(term) {
                Some((inner, by)) => self.parts.push((inner, &by * factor)),
                None => self.parts.push((term, factor.clone())),
            },
        }
    }

    /// Add up the factors of each term.
    pub fn tidy(&mut self) {
        self.parts.sort_unstable_by_key(|&(term, _)| term);
        self.parts.dedup_by(|next, kept| {
            let is_same = next.0 == kept.0;
            if is_same {
                kept.1 = &kept.1 + &next.1;
            }
            is_same
        });
        self.parts.retain(|(_, factor)| !factor.is_zero());
    }

    /// Multiply all by a number that isn't zero.
    pub fn scale(&mut self, by: &Rational) {
        self.parts.iter_mut().for_each(|(_, factor)| *factor = &*factor * by);
        self.constant = &self.constant * by;
    }

    /// The positive number that makes all factors whole when it's multiplied with them, without
    /// a common divisor. There has to be a factor.
    pub fn common_scale(&self) -> Rational {
        let mut factors = self.parts.iter().map(|(_, factor)| (factor.numer(), factor.denom()));
        let first = factors.next().expect("there is a factor");
        let (divisor, multiple): (BigInt, BigInt) =
            factors.fold(first, |sum, one| (sum.0.gcd(&one.0), sum.1.lcm(&one.1)));
        Rational::new(multiple, divisor).abs()
    }

    /// The term for this sum: the parts in order, and the constant at the end.
    pub fn build(&self, terms: &mut Terms, sort: Sort) -> Term {
        let mut parts = Vec::with_capacity(self.parts.len() + 1);
        for (term, factor) in &self.parts {
            parts.push(if *factor == Rational::ONE {
                *term
            } else {
                let factor = terms.number(sort, factor);
                terms.make(Op::Mul, &[factor, *term])
            });
        }
        if parts.is_empty() || !self.constant.is_zero() {
            parts.push(terms.number(sort, &self.constant));
        }
        if let [only] = parts[..] { only } else { terms.make(Op::Add, &parts) }
    }
}

impl Terms {
    /// `x` and `c` if the term is `c * x`, which is how rewriting writes multiples of a number.
    pub fn multiple(&self, term: Term) -> Option<(Term, Rational)> {
        let (Op::Mul, &[factor, inner]) = (self.op(term), self.args(term)) else { return None };
        self.number_of(factor).map(|factor| (inner, factor))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_sum_is_read_as_it_was_built() {
        let mut terms = Terms::new();
        let [x, y] = ["x", "y"].map(|name| terms.constant(name, Sort::REAL));
        let number = |numer: i64, denom: i64| Rational::new(numer.into(), denom.into());
        let mut sum = Linear { constant: number(5, 3), ..Linear::default() };
        for (term, factor) in [(y, 2), (x, 3), (y, -1), (x, -3), (x, 4)] {
            sum.parts.push((term, factor.into()));
        }
        sum.tidy();
        assert_eq!(sum.parts, [(x, 4.into()), (y, 1.into())]);
        let term = sum.build(&mut terms, Sort::REAL);
        assert_eq!(terms.args(term).len(), 3);
        assert_eq!(Linear::of(&terms, term), sum);

        sum.parts = vec![(x, number(-4, 3)), (y, number(2, 5))];
        assert_eq!(sum.common_scale(), number(15, 2));
        let nothing = Linear::default().build(&mut terms, Sort::INT);
        assert_eq!(terms.number_of(nothing), Some(Rational::ZERO));
    }
}
