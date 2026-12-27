//! Proofs that formulas have no model, in the Alethe format (Schurr, Fleury, Barbosa and
//! Fontaine, "Alethe: Towards a Generic SMT Proof Format", PxTP 2021).
//!
//! [`Textbook`] turns formulas into clauses for a SAT solver. It does that in the simplest
//! way, so that each clause follows from a rule that is easy to check. When the SAT solver
//! has found a contradiction, its record of learned clauses completes the proof.
//!
//! Alethe has no rules for some things that Zorn does. These are the ones that it adds:
//!
//! - `rewrite`: one rule of the table in `zorn-rewrite`. The arguments are its name, and the
//!   terms that its letters stand for, in the order in which its pattern first has them.
//! - `number`: two sums of whole or real numbers that are equal, or comparisons of such that say
//!   the same.
//! - `define`: an operator with one argument, or with more than two, in terms of others.
//! - `conjunction`: two conjunctions with the same parts, or a contradiction.
//! - `polynomial`: two sums or products that are the same number for all inputs, or two
//!   equations between such that say the same.
//! - `commute`: the arguments of a commutative operator in another order.
//! - `bitblast_ite`: the bits of a choice between bit-vectors.
//! - `ite_then` and `ite_else`: what a choice is equal to, if its condition is true or false.
//! - `array_read`: two elements are equal, because arrays that must agree at one place have
//!   them there. The other formulas of the clause say why they might not have to.
//! - `la_equality`: two numbers are equal exactly if neither is larger.
//! - `la_definition`: what a choice between numbers, a quotient or a whole part is.
//! - `array_ext`: two arrays are equal, or `@array_deq_diff` of them is a place where they
//!   differ.

mod circuits;
mod equality;
mod facts;
mod gates;
mod proof;
mod rewriting;
mod sums;
mod textbook;

pub use circuits::circuit;
pub use proof::{Arg, Proof, Step, StepId};
pub use textbook::{Context, Textbook};
