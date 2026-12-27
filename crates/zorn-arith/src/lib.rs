//! Linear arithmetic over integers and reals.
//!
//! [`Numbers`] keeps a bound from below and one from above for each unknown number and for
//! each sum of them, and looks for values within all bounds with the simplex method. The
//! way to do that beside a SAT solver is from Dutertre and de Moura, "A Fast Linear-Arithmetic
//! Solver for DPLL(T)", CAV 2006.

mod bounds;
mod grow;
mod imply;
mod patch;
mod point;
mod proof;
mod simplex;
mod split;
mod table;

pub use bounds::{Limit, Numbers, Unknown};
pub use grow::{Growth, Path};
pub use proof::{comparison, farkas_factors};
