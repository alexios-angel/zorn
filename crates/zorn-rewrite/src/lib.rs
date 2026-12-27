//! Simplifying terms.
//!
//! ```
//! use zorn_rewrite::Rewriter;
//! use zorn_term::{Bits, Op, Terms};
//!
//! let mut terms = Terms::new();
//! let byte = terms.bit_vec_sort(8);
//! let (x, three) = (terms.constant("x", byte), terms.bits(&Bits::new(8, 3)));
//! let sum = terms.make(Op::BvAdd, &[x, three]);
//! let difference = terms.make(Op::BvSub, &[sum, x]);
//! assert_eq!(Rewriter::new().rewrite(&mut terms, difference), three);
//! ```

#[cfg(test)]
mod check;
mod data;
mod expand;
mod facts;
mod linear;
mod matching;
mod pattern;
mod quantifier;
mod rewriter;
mod rules;
mod sum;

pub use facts::Facts;
pub use linear::solve_equation;
pub use quantifier::known_value;
pub use rewriter::{Reason, Rewriter, letters};
pub use rules::{RULES, RuleText};
