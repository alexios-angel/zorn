//! What Python sees of Zorn. Only conversions belong here.
//!
//! The terms of all Python code are in one store, and a term in Python is a number in it.
//! Each solver has a store of its own and copies what it needs, so a long question doesn't
//! keep other threads from building terms.

mod answer;
mod build;
mod float;
mod number;
mod solver;
mod store;
mod term;

use pyo3::pymodule;

/// The compiled half of the package.
#[pymodule]
mod _native {
    #[pymodule_export]
    use crate::answer::{PyAnswer, PyModel, PyOptimum};
    #[pymodule_export]
    use crate::build::{
        and, apply, array, array_sort, bit_vec, bit_vec_sort, bit_vec_value, bool_constant,
        bool_sort, bool_value, concat, const_array, constant, declare_datatypes, declare_sort,
        distinct, exists, for_all, implies, int, int_sort, int_value, ite, not, or, parse, real,
        real_sort, real_value, simplify, substitute, xor,
    };
    #[pymodule_export]
    use crate::float::{float, float_sort, float_value, rounding_sort};
    #[pymodule_export]
    use crate::solver::{PyScope, PySolver};
    #[pymodule_export]
    use crate::term::{PyFunction, PySort, PyTerm};
}
