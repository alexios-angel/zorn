//! Exact numbers, polynomials with several variables, and their real roots.
//!
//! [`Rational`] is a quotient of two whole numbers, and [`Real`] also a root of a polynomial, such
//! as the square root of 2. All calculations with them are exact. [`sign`] tells whether a
//! polynomial is zero at a point or on which side of zero it is, and [`roots_at`] finds where that
//! changes.

mod divide;
mod isolate;
mod poly;
mod rational;
mod root;
mod signs;

pub use divide::{content, gcd, resultant, square_free, subresultants};
pub use isolate::real_roots;
pub use poly::{Poly, Var};
pub use rational::Rational;
pub use root::{Real, Root, between};
pub use signs::{roots_at, sign};

use zorn_budget::{Budget, Stop};

/// Do some work without a limit.
pub fn unlimited<T>(work: impl FnOnce(&mut Budget) -> Result<T, Stop>) -> T {
    work(&mut Budget::unlimited()).expect("nothing stops it")
}
