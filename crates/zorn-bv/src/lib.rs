//! From formulas and bit-vectors to clauses.
//!
//! [`Circuits`] turns each term into wires, one for each bit. The [`Graph`] behind
//! them keeps each gate once and simplifies it. Clauses are only written for gates
//! that a question needs.
//!
//! Terms must have been simplified by `zorn-rewrite` before, which leaves few
//! operators to build circuits for.

mod circuits;
mod clauses;
mod graph;
mod terms;

pub use graph::{Gate, Graph, Wire};
pub use terms::Circuits;
