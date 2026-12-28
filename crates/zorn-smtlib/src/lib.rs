//! Reading and printing SMT-LIB 2.7.
//!
//! ```
//! use zorn_smtlib::{Command, Reader, Script, show_term};
//! use zorn_term::Terms;
//!
//! let text = "(declare-const x (_ BitVec 8)) (assert (= (bvadd x x) #x10))";
//! let (mut reader, mut script, mut terms) =
//!     (Reader::new(text.as_bytes()), Script::new(), Terms::new());
//! while let Some(chunk) = reader.next_chunk()? {
//!     if let Command::Assert { formula, .. } = script.command(&mut terms, &chunk)? {
//!         assert_eq!(show_term(&terms, formula), "(= (bvadd x x) #x10)");
//!     }
//! }
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

mod command;
mod datatypes;
mod floats;
mod lexer;
mod names;
mod print;
mod reader;
mod term;

pub use command::{Command, Error, Script, Written};
pub use floats::show_rounding;
pub use print::{show_model, show_predicates, show_term, show_value, write_term};
pub use reader::{Chunk, Reader, items};
