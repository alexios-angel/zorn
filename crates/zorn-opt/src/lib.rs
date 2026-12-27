//! Finding the best model instead of any model.
//!
//! This only asks the solver more questions, so it needs no trust: a model shows that a value
//! can be reached, and an "unsat" shows that nothing better can.
//!
//! ```
//! use zorn_opt::{Goal, Optimizer, Optimum};
//! use zorn_solver::{Answer, Limits, Solver};
//! use zorn_term::{Op, Sort};
//!
//! let mut solver = Solver::new();
//! let terms = solver.terms_mut();
//! let x = terms.constant("x", Sort::INT);
//! let five = terms.number(Sort::INT, &5.into());
//! let is_small = terms.make(Op::Lt, &[x, five]);
//! solver.assert(is_small);
//! let mut optimizer = Optimizer::default();
//! optimizer.add(solver.terms(), Goal::Maximize(x)).unwrap();
//! assert_eq!(optimizer.check(&mut solver, &[], &Limits::default()), Answer::Sat);
//! assert_eq!(optimizer.optima(), [Optimum::Number(4.into())]);
//! ```

mod goals;
mod search;
mod soft;

pub use goals::{Goal, Optimizer, Optimum, Priority};
