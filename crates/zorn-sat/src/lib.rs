//! Zorn's SAT solver.
//!
//! It learns clauses from conflicts (CDCL), simplifies the formula between
//! searches, answers many related questions, lets a theory take part in the
//! search, and can record a proof of every answer "unsat".
//!
//! The design follows CaDiCaL (Biere, Faller, Fazekas, Fleury, Froleyks and
//! Pollitt, "CaDiCaL 2.0", CAV 2024). Its licence is in `LICENSES/CaDiCaL.txt`.
//!
//! ```
//! use zorn_sat::{Budget, NoTheory, Outcome, Solver};
//!
//! let mut solver = Solver::new();
//! let (a, b) = (solver.new_var().positive(), solver.new_var().positive());
//! solver.add_clause(&[a, b]);
//! solver.add_clause(&[!a, b]);
//! assert_eq!(solver.solve(&[], &mut NoTheory, &mut Budget::unlimited()), Outcome::Sat);
//! assert_eq!(solver.value(b), Some(true));
//! ```

mod analyze;
mod average;
mod budget;
mod clause;
mod dimacs;
mod eliminate;
mod heap;
mod lit;
mod proof;
mod propagate;
mod queue;
mod random;
mod reduce;
mod schedule;
mod search;
mod share;
mod solver;
mod theory;

pub use budget::{Budget, Interrupt, Stop};
pub use dimacs::{Cnf, parse_dimacs};
pub use lit::{Lit, Var};
pub use proof::{Origin, Proof, Step};
pub use search::Outcome;
pub use solver::{Solver, Statistics};
pub use theory::{Halt, NoTheory, Theory};
