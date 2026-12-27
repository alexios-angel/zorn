//! What a theory tells the search.

use crate::terms::Term;

/// Formulas of which at least one is true, whatever the functions mean.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Lemma {
    /// The rule that says so. The names are those of Alethe, where it has the rule.
    pub rule: &'static str,
    /// The formulas.
    pub clause: Vec<Term>,
}
