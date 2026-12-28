//! How a theory takes part in the search.
//!
//! The interface follows IPASIR-UP (Fazekas, Niemetz, Preiner, Kirchweger,
//! Szeider and Biere, "IPASIR-UP: User Propagators for CDCL", SAT 2023). A
//! theory only sees the literals of variables that were given to
//! [`Solver::observe`](crate::Solver::observe).

use crate::budget::{Budget, Stop};
use crate::lit::{Lit, Var};

/// Why a theory doesn't know all that follows.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Halt {
    /// The literals contradict each other. This is the clause that says so, and all of its
    /// literals are false at that moment.
    Conflict(Vec<Lit>),
    /// A limit was reached first. The theory goes on from there when it's asked again.
    Limit(Stop),
}

/// Reasoning that clauses don't express, such as equality.
pub trait Theory {
    /// `lit` became true at the decision level `level`. No literal before it has a higher one,
    /// or the theory was told to go back.
    fn assign(&mut self, lit: Lit, level: u32);

    /// Forget every literal above the decision level `level`.
    fn backtrack(&mut self, level: u32);

    /// Say what follows from the literals so far, by adding to `implied`.
    ///
    /// Only theories with long computations have to count their steps in the budget.
    fn propagate(&mut self, implied: &mut Vec<Lit>, budget: &mut Budget) -> Result<(), Halt>;

    /// Why `lit` was implied: a clause of `lit` and of literals that were false
    /// before `lit` became true. The search only asks when it needs to know.
    fn explain(&mut self, lit: Lit) -> Vec<Lit>;

    /// The value for which this theory has the least to do, if it cares.
    fn guess(&self, _: Var) -> Option<bool> {
        None
    }
}

/// For formulas that need no theory.
pub struct NoTheory;

impl Theory for NoTheory {
    fn assign(&mut self, _: Lit, _: u32) {}

    fn backtrack(&mut self, _: u32) {}

    fn propagate(&mut self, _: &mut Vec<Lit>, _: &mut Budget) -> Result<(), Halt> {
        Ok(())
    }

    fn explain(&mut self, lit: Lit) -> Vec<Lit> {
        unreachable!("no theory implied {lit:?}")
    }
}
