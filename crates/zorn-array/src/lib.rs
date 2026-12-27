//! Lemmas for functions and arrays.
//!
//! The search first treats the result of a function as any other unknown. When it has
//! found a model, this crate compares the results with each other. If two contradict
//! what a function is, it gives a lemma that rules this out, and the search goes on.
//! So an easy question never pays for facts that it doesn't need (Brummayer and
//! Biere, "Lemmas on Demand for the Extensional Theory of Arrays", JSAT 6, 2009).

mod functions;

pub use functions::{congruence, wrong_applications};

use zorn_term::Term;

/// Formulas of which at least one is true, whatever the functions mean.
pub type Lemma = Vec<Term>;
