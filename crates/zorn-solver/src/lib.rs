//! Questions about formulas: is there a model, and which one?
//!
//! ```
//! use zorn_solver::{Answer, Limits, Solver};
//! use zorn_term::{Bits, Op, Value};
//!
//! let mut solver = Solver::new();
//! let terms = solver.terms_mut();
//! let word = terms.bit_vec_sort(32);
//! let x = terms.constant("x", word);
//! let (square, small) = (terms.make(Op::BvMul, &[x, x]), terms.bits(&Bits::new(32, 100)));
//! let nine = terms.bits(&Bits::new(32, 9));
//! let is_nine = terms.make(Op::Eq, &[square, nine]);
//! let is_small = terms.make(Op::BvUlt, &[x, small]);
//! solver.assert(is_nine);
//! solver.assert(is_small);
//! assert_eq!(solver.check(&[], &Limits::default()), Answer::Sat);
//! let x = solver.terms().function(x).unwrap();
//! let value = solver.model().unwrap().apply(solver.terms(), x, &[]);
//! assert_eq!(value, Value::Bits(Bits::new(32, 3)));
//! ```

mod answer;
mod encoder;
mod engine;
mod floats;
mod numbers;
mod session;
mod simplify;
mod skeleton;
mod theories;

pub use answer::{Answer, Limits, Reason};
pub use engine::Room;
pub use session::{Core, Solver};
pub use zorn_proof::Proof;
pub use zorn_sat::Stop;
