//! Quantified formulas: which values they have to be tried for.
//!
//! A formula that is true for all values can only be used for some of them. The first way to
//! find those is by triggers: terms of the formula that look like terms of the question
//! (Detlefs, Nelson and Saxe, "Simplify: A Theorem Prover for Program Checking", JACM 52,
//! 2005). They are compared by their values in a model, so there is no need to know which
//! terms are always equal. If all that match are true, the model itself says where to look:
//! put its functions into the formula, and ask for values that make it false (Ge and de Moura,
//! "Complete Instantiation for Quantified Formulas in Satisfiability Modulo Theories",
//! CAV 2009). If there are none, the formula is true in the model.

mod choice;
mod matching;
mod tables;
mod triggers;

pub use choice::choose;
pub use matching::{Ground, Match};
pub use tables::{Tables, has_elements_as_places};
pub use triggers::triggers;
