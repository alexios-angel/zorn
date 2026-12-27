//! Integers and fractions, as they go from Python to Rust and back.

use num_bigint::{BigInt, Sign};
use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::PyFloat;
use zorn_term::{Bits, Op, Rational, Sort, SortKind, Term, Terms};

/// The exact number that an `int` or a `Fraction` is.
pub(crate) fn read(object: Borrowed<'_, '_, PyAny>) -> PyResult<Option<Rational>> {
    if let Ok(float) = object.cast::<PyFloat>() {
        let float = float.value();
        return Err(PyTypeError::new_err(format!(
            "a float such as {float} isn't exact. Write Fraction(\"{float}\") for a real number"
        )));
    }
    let part = |name| object.getattr(name).and_then(|part| part.extract::<BigInt>());
    Ok(match (part("numerator"), part("denominator")) {
        (Ok(numer), Ok(denom)) => Some(Rational::new(numer, denom)),
        _ => None,
    })
}

/// A number as Python has it: an `int` if the sort says that it's whole, or else a `Fraction`.
pub(crate) fn write<'py>(
    py: Python<'py>,
    sort: Sort,
    number: &Rational,
) -> PyResult<Bound<'py, PyAny>> {
    if sort == Sort::REAL {
        return py
            .import("fractions")?
            .getattr("Fraction")?
            .call1((number.numer(), number.denom()));
    }
    Ok(number.numer().into_pyobject(py)?.into_any())
}

/// The term of a sort that a number stands for.
pub(crate) fn term(terms: &mut Terms, number: &Rational, sort: Option<Sort>) -> PyResult<Term> {
    let Some(sort) = sort else {
        let message = format!(
            "which sort has {number} here? Write BitVecVal({number}, width), IntVal({number}) or \
             RealVal({number})"
        );
        return Err(PyTypeError::new_err(message));
    };
    match *terms.sort_kind(sort) {
        SortKind::Real => Ok(terms.number(sort, number)),
        SortKind::Int if number.is_integer() => Ok(terms.number(sort, number)),
        SortKind::BitVec(width) if number.is_integer() => bits(terms, &number.numer(), width),
        _ => {
            let sort = terms.show_sort(sort);
            let message = format!("{number} can't stand for a term of sort {sort}");
            Err(PyTypeError::new_err(message))
        }
    }
}

fn bits(terms: &mut Terms, number: &BigInt, width: u32) -> PyResult<Term> {
    // The lowest number is -2^(width - 1).
    let fits = match number.sign() {
        Sign::Minus => (-number - 1u32).bits() < u64::from(width),
        _ => number.bits() <= u64::from(width),
    };
    if !fits {
        let message = format!(
            "{number} doesn't fit into {width} bits. If you want its lowest bits, write \
             {number} % 2**{width}"
        );
        return Err(PyValueError::new_err(message));
    }
    Ok(terms.bits(&Bits::from_bigint(width, number)))
}

/// Make real numbers of the whole ones.
pub(crate) fn make_real(terms: &mut Terms, args: &mut [Term]) {
    for arg in args {
        if terms.sort(*arg) == Sort::INT {
            *arg = terms.make(Op::ToReal, &[*arg]);
        }
    }
}
