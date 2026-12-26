//! How a theory takes part in the search.
//!
//! The interface follows IPASIR-UP (Fazekas, Niemetz, Preiner, Kirchweger,
//! Szeider and Biere, "IPASIR-UP: User Propagators for CDCL", SAT 2023). A
//! theory only sees the literals of variables that were given to
//! [`Solver::observe`](crate::Solver::observe).

use crate::lit::Lit;

/// Reasoning that clauses don't express, such as equality.
pub trait Theory {
    /// `lit` became true at the decision level `level`.
    fn assign(&mut self, lit: Lit, level: u32);

    /// Forget every literal above the decision level `level`.
    fn backtrack(&mut self, level: u32);

    /// Say what follows from the literals so far, by adding to `implied`.
    ///
    /// If the literals contradict each other, return the clause that says so.
    /// All of its literals are false at that moment.
    fn propagate(&mut self, implied: &mut Vec<Lit>) -> Result<(), Vec<Lit>>;

    /// Why `lit` was implied: a clause of `lit` and of literals that were false
    /// before `lit` became true. The search only asks when it needs to know.
    fn explain(&mut self, lit: Lit) -> Vec<Lit>;
}

/// For formulas that need no theory.
pub struct NoTheory;

impl Theory for NoTheory {
    fn assign(&mut self, _: Lit, _: u32) {}

    fn backtrack(&mut self, _: u32) {}

    fn propagate(&mut self, _: &mut Vec<Lit>) -> Result<(), Vec<Lit>> {
        Ok(())
    }

    fn explain(&mut self, lit: Lit) -> Vec<Lit> {
        unreachable!("no theory implied {lit:?}")
    }
}
