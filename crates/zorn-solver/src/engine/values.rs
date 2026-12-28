//! Values for the arrays and datatypes in a model of the search.
//!
//! They are made of what the search knows: bits, numbers, and classes of equal terms. They get
//! their values from the inside to the outside. So everything in an array or in a datatype has
//! its value already, and two of them are equal exactly if they look the same.

use zorn_array::{Clash, Parts, check_arrays, congruence, wrong_applications};
use zorn_data::{Broken, check_datatypes};
use zorn_term::{Evaluator, Lemma, SortKind, Term, Terms};

use super::is_array;
use crate::answer::Reason;

/// What is wrong with a model of the search.
#[derive(Debug)]
pub(super) enum Wrong {
    Arrays(Vec<Clash>),
    Datatypes(Vec<Broken>),
    /// Applications with equal arguments but different results.
    Functions(Vec<(Term, Term)>),
}

impl Wrong {
    /// The lemmas that rule it out.
    pub(super) fn lemmas(&self, terms: &mut Terms) -> Result<Vec<Lemma>, Reason> {
        let refuse = |what: &str| Err(Reason::Unsupported(what.into()));
        Ok(match self {
            Wrong::Arrays(clashes) if clashes.is_empty() => {
                return refuse(
                    "a constant array that has to be equal to another one at all values of a sort",
                );
            }
            Wrong::Datatypes(broken) if broken.is_empty() => {
                return refuse("so many terms of a datatype with different values");
            }
            Wrong::Arrays(clashes) => clashes.iter().map(|clash| clash.lemma(terms)).collect(),
            Wrong::Datatypes(broken) => broken.iter().map(|one| one.lemma(terms)).collect(),
            Wrong::Functions(pairs) => {
                pairs.iter().map(|&(a, b)| congruence(terms, a, b)).collect()
            }
        })
    }
}

/// Works out the values of all arrays and datatypes.
pub(super) struct Builder<'a> {
    /// Knows what the search says. A term of a datatype has the number of its class.
    pub(super) values: Evaluator<'a>,
    pub(super) parts: Parts,
    /// Everything that the search has a value for, and all arrays.
    pub(super) unknowns: Vec<Term>,
    /// The applications that weren't compared with others yet.
    pub(super) applications: Vec<Term>,
    /// The arrays that aren't made of others.
    pub(super) free: Vec<Term>,
}

impl Builder<'_> {
    pub(super) fn build(&mut self) -> Result<(), Wrong> {
        let terms = self.values.terms();
        let depths = self.unknowns.iter().map(|&term| terms.depth(terms.sort(term)));
        // Datatypes can have arrays of the same depth in them, but not the other way around.
        for depth in 0..=depths.max().unwrap_or(0) {
            self.build_arrays(depth)?;
            self.build_datatypes(depth)?;
        }
        let rest = std::mem::take(&mut self.applications);
        self.compare(&rest)
    }

    fn build_arrays(&mut self, depth: usize) -> Result<(), Wrong> {
        let new = check_arrays(self.values.terms(), depth, &self.parts, &mut self.values);
        for (array, value) in new.map_err(Wrong::Arrays)? {
            self.values.set(array, value);
            self.free.push(array);
        }
        Ok(())
    }

    fn build_datatypes(&mut self, depth: usize) -> Result<(), Wrong> {
        let terms = self.values.terms();
        let is_data = |&term: &Term| {
            let sort = terms.sort(term);
            matches!(terms.sort_kind(sort), SortKind::Datatype { .. }) && terms.depth(sort) == depth
        };
        if !self.unknowns.iter().any(is_data) {
            return Ok(());
        }
        // The search doesn't compare arguments that are arrays or numbers. Terms of a constructor
        // that are equal because of these have to be in the same class before it gets a value.
        let is_deeper =
            |&term: &Term| is_array(terms, term) && terms.depth(terms.sort(term)) > depth;
        let is_ready = |one: &mut Term| !is_deeper(one) && !terms.args(*one).iter().any(is_deeper);
        let ready: Vec<Term> = self.applications.extract_if(.., is_ready).collect();
        self.compare(&ready)?;
        let new = check_datatypes(terms, depth, &self.unknowns, &mut self.values);
        for (term, value) in new.map_err(Wrong::Datatypes)? {
            self.values.set(term, value);
        }
        Ok(())
    }

    fn compare(&mut self, applications: &[Term]) -> Result<(), Wrong> {
        let wrong = wrong_applications(self.values.terms(), applications, &mut self.values);
        if wrong.is_empty() { Ok(()) } else { Err(Wrong::Functions(wrong)) }
    }
}
