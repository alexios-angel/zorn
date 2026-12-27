//! Floating-point numbers as bit-vectors.
//!
//! Every number becomes the bits that IEEE 754 stores for it. An operator takes its arguments
//! apart, works on their digits with more room than needed, and rounds once at the end. This
//! is how Brain, Schanda and Sun describe it in "Building Better Bit-Blasting for
//! Floating-Point Problems", TACAS 2019. The circuits here are simpler than theirs, because
//! numbers are always packed again between two operators.

mod operators;
mod parts;
mod translate;
mod words;

pub use translate::Floats;
