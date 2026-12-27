//! Lemmas for datatypes such as lists and trees.
//!
//! The search first treats constructors, fields and testers like functions of which nothing is
//! known. It finds classes of equal terms, and this crate looks at them. Either a class breaks
//! what a datatype is, and a lemma says how, or each class gets a value of its own. The rules
//! are those of Barrett, Shikanian and Tinelli, "An Abstract Decision Procedure for a Theory of
//! Inductive Data Types", JSAT 3, 2007. As there, the constructor of a class is only guessed if
//! something depends on it.

mod classes;
mod values;

pub use classes::{Broken, check_datatypes};
pub use values::Built;
