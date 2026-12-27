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
//! - `quantifier`: one step that makes a quantifier simpler. If a variable disappears because its
//!   value is known, the arguments are both.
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
//! - `forall_example`: a quantified formula is true, or it's false for its example. The
//!   arguments are the example: constants that are defined as `(@quantifiers_skolemize F n)`,
//!   the value of the variable with place `n` in `F`.
//! - `fp_bits`: a term about floating-point numbers is equal to one about bit-vectors. The
//!   premises say the same about its parts. This is the only rule for which a checker can't see
//!   that a step is right: it can only try it. `@fp.bits.x` gives the bits of `x`, in the order
//!   in which IEEE 754 stores them, and a way to round has its place in the list RNE, RNA, RTP,
//!   RTN, RTZ, from 0 on.
//! - `dt_simplify`: what a field or a tester gives for a term that a constructor made, or what an
//!   equation between two such terms says.
//! - `dt_collapse`: the same for a term that is equal to one that a constructor made.
//! - `dt_distinct` and `dt_injective`: two constructors never make equal terms, and the same one
//!   only does for equal arguments.
//! - `dt_split` and `dt_unique`: a value was built by one of the constructors, and by no more.
//! - `dt_inst`: a value that was built by a constructor is what that makes of the value's fields.
//! - `dt_cycle`: no value is inside of itself. Each equation has a part of a term on the left that
//!   is inside of the term on the right of the equation before.
//! - `array_ext`: two arrays are equal, or `@array_deq_diff` of them is a place where they
//!   differ.
//!
//! In a proof, each variable of a quantifier is written with its number, as `x@3`, and as
//! `(as x@3 Int)` where it is used. So a step can say that two terms inside of a quantifier are
//! equal, for all values of the variables, and `cong` can use that for the whole formula.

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
