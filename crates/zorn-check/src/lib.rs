//! Checks what Zorn answers.
//!
//! It shares no code with the search. It uses how terms are stored, read and worked out,
//! and two definitions: the text of the rewrite rules, and the circuits of the operators.
//! Tests try both of these for all inputs.

mod arrays;
mod data;
mod floats;
mod instances;
pub mod lrat;
mod model;
mod numbers;
mod polynomial;
mod proof;
mod quantifier;
pub mod replay;
mod rewriting;
