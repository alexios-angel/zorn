//! Equality between terms of uninterpreted sorts, and the functions on them.
//!
//! [`Congruence`] keeps classes of equal terms: when two become equal, so do the
//! results of every function that is applied to them. It can say which literals an
//! equality follows from, and it can take its last steps back. The method is the one
//! of Nieuwenhuis and Oliveras, "Fast Congruence Closure and Extensions",
//! Information and Computation 205 (2007).
//!
//! An equation is treated as one more function, whose result is true once both sides
//! are in one class. So equations need no rules of their own: when one is false,
//! every other equation between the same two classes becomes false too.

mod cases;
mod classes;
mod explain;
mod table;

pub use cases::shared_equations;
pub use classes::Congruence;
