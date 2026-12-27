//! Terms of SMT-LIB, their sorts, and their values.
//!
//! ```
//! use zorn_term::{Bits, Evaluator, Model, Op, Terms, Value};
//!
//! let mut terms = Terms::new();
//! let (two, three) = (terms.bits(&Bits::new(8, 2)), terms.bits(&Bits::new(8, 3)));
//! let sum = terms.make(Op::BvAdd, &[two, three]);
//! let value = Evaluator::new(&terms, &Model::default()).value(sum);
//! assert_eq!(value, Value::Bits(Bits::new(8, 5)));
//! ```

mod bits;
mod copies;
mod datatype;
mod eval;
mod float;
mod float_terms;
mod lemma;
mod linear;
mod model;
mod op;
mod quantifiers;
mod rational;
mod sort;
mod terms;
mod typing;
mod undo;

pub use bits::Bits;
pub use copies::Copies;
pub use datatype::{Constructor, NewConstructor, Role, combinations};
pub use eval::Evaluator;
pub use float::{Float, Format, Rounding};
pub use lemma::Lemma;
pub use linear::Linear;
pub use model::{
    ArrayValue, FunctionValue, Model, Value, default_element, default_value, num_values,
    values_equal,
};
pub use op::Op;
pub use rational::Rational;
pub use sort::{Sort, SortKind};
pub use terms::{Function, ShowSort, Signature, Term, Terms, quoted};
