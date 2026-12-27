//! Floating-point numbers, as they go from Python to Rust and back.

use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::PyFloat;
use zorn_term::{Bits, Float, Format, Op, Rational, Rounding, Sort, SortKind, Term, Terms};

use crate::build::constant;
use crate::number;
use crate::store::with_store;
use crate::term::{Arg, PySort, PyTerm};

/// The format of Python's own numbers.
const DOUBLE: Format = Format { exponent: 11, digits: 53 };

/// What says how a floating-point number is stored: one of the usual widths, or a sort.
pub(crate) enum FormatArg {
    Width(u32),
    Sort(Sort),
}

impl FromPyObject<'_, '_> for FormatArg {
    type Error = PyErr;

    fn extract(object: Borrowed<'_, '_, PyAny>) -> PyResult<FormatArg> {
        if let Ok(sort) = object.cast::<PySort>() {
            Ok(FormatArg::Sort(sort.get().0))
        } else {
            object.extract().map(FormatArg::Width).map_err(|_| no_format())
        }
    }
}

fn no_format() -> PyErr {
    PyTypeError::new_err(
        "the format is one of the widths 16, 32, 64 and 128, or a FloatSort(exponent, digits)",
    )
}

/// The format that an argument stands for.
pub(crate) fn format(py: Python<'_>, format: &FormatArg) -> PyResult<Format> {
    let (exponent, digits) = match *format {
        FormatArg::Width(16) => (5, 11),
        FormatArg::Width(32) => (8, 24),
        FormatArg::Width(64) => (11, 53),
        FormatArg::Width(128) => (15, 113),
        FormatArg::Width(_) => return Err(no_format()),
        FormatArg::Sort(sort) => {
            return with_store(py, |store| match *store.terms.sort_kind(sort) {
                SortKind::Float(format) => Ok(format),
                _ => Err(no_format()),
            });
        }
    };
    Ok(Format { exponent, digits })
}

/// The sort of floating-point numbers with this many bits for the exponent and for the
/// digits. The digits count the first one, which isn't stored: `FloatSort(8, 24)` has 32 bits.
#[pyfunction(name = "FloatSort")]
pub(crate) fn float_sort(py: Python<'_>, exponent: u32, digits: u32) -> PyResult<PySort> {
    let sort = with_store(py, |store| store.terms.sort_of_format(exponent, digits));
    sort.map(PySort).map_err(PyValueError::new_err)
}

/// The sort of the ways to round. `RNE`, `RNA`, `RTP`, `RTN` and `RTZ` are its values.
#[pyfunction(name = "RoundingSort")]
pub(crate) fn rounding_sort(py: Python<'_>) -> PySort {
    PySort(with_store(py, |store| store.terms.rounding_sort()))
}

/// A floating-point number with 16, 32, 64 or 128 bits, or of a `FloatSort`.
#[pyfunction(name = "Float")]
pub(crate) fn float(py: Python<'_>, name: &str, format: FormatArg) -> PyResult<PyTerm> {
    let format = self::format(py, &format)?;
    let sort = with_store(py, |store| store.terms.float_sort(format));
    Ok(constant(py, name, &PySort(sort)))
}

/// The floating-point number next to an `int`, a `float` or a `Fraction`. Without `rounding`,
/// it is the nearest one.
#[pyfunction(name = "FloatVal", signature = (value, format, rounding = None))]
pub(crate) fn float_value(
    py: Python<'_>,
    value: Arg,
    format: FormatArg,
    rounding: Option<PyRef<'_, PyTerm>>,
) -> PyResult<PyTerm> {
    let format = self::format(py, &format)?;
    with_store(py, |store| {
        let terms = &mut store.terms;
        let mode = match rounding {
            Some(term) => terms.rounding_of(term.0).ok_or_else(|| {
                PyTypeError::new_err("rounding has to be one of RNE, RNA, RTP, RTN and RTZ")
            })?,
            None => Rounding::NearestEven,
        };
        let float = match value {
            Arg::Float(value) => of_python(value).convert(format, mode),
            Arg::Number(number) => Float::round(format, mode, &number),
            _ => return Err(PyTypeError::new_err("FloatVal takes a number")),
        };
        Ok(PyTerm(terms.float(&float)))
    })
}

/// The exact number that Python's `float` is.
fn of_python(value: f64) -> Float {
    Float::from_bits(DOUBLE, &Bits::new(64, value.to_bits()))
}

/// The term for a number that has to be exactly one of the format.
pub(crate) fn exact_term(terms: &mut Terms, number: &Arg, format: Format) -> PyResult<Term> {
    let (float, is_exact, shown) = match number {
        Arg::Float(value) => {
            let exact = of_python(*value);
            let float = exact.convert(format, Rounding::NearestEven);
            let is_exact = float.number() == exact.number() && float.is_nan() == exact.is_nan();
            (float, is_exact, value.to_string())
        }
        Arg::Number(number) => {
            let float = Float::round(format, Rounding::NearestEven, number);
            let is_exact = float.number().as_ref() == Some(number);
            (float, is_exact, number.to_string())
        }
        _ => unreachable!("only numbers get here"),
    };
    if is_exact {
        return Ok(terms.float(&float));
    }
    let sort = terms.float_sort(format);
    let message = format!(
        "{shown} isn't exactly a number of sort {}. FloatVal({shown}, format) gives the nearest \
         one",
        terms.show_sort(sort)
    );
    Err(PyValueError::new_err(message))
}

/// A number as Python has it: a `float`. One that a `float` can't hold is a `Fraction`.
pub(crate) fn write<'py>(py: Python<'py>, float: &Float) -> PyResult<Bound<'py, PyAny>> {
    let double = float.convert(DOUBLE, Rounding::NearestEven);
    match float.number() {
        Some(number) if double.number().as_ref() != Some(&number) => {
            number::write(py, Sort::REAL, &number)
        }
        _ => {
            let bits = double.bits().to_u64().expect("it has 64 bits");
            Ok(PyFloat::new(py, f64::from_bits(bits)).into_any())
        }
    }
}

/// Whether an operator takes a way to round before its other arguments.
pub(crate) fn is_rounded(op: Op) -> bool {
    use Op::*;
    matches!(op, FpAdd | FpSub | FpMul | FpDiv | FpSqrt | FpRound)
}

/// The error for a `float` where exact numbers are needed.
pub(crate) fn not_exact(value: f64) -> PyErr {
    PyTypeError::new_err(format!(
        "a float such as {value} isn't exact. Write Fraction(\"{value}\") for a real number, or \
         FloatVal({value}, 32) for a floating-point one"
    ))
}

/// The sort of the numbers among some arguments, if one is a floating-point number.
pub(crate) fn shared_format(terms: &Terms, mut sorts: impl Iterator<Item = Sort>) -> Option<Sort> {
    sorts.find(|&sort| matches!(terms.sort_kind(sort), SortKind::Float(_)))
}

/// Read a `float`, or an exact number.
pub(crate) fn read(object: Borrowed<'_, '_, PyAny>) -> Option<Arg> {
    if let Ok(float) = object.cast::<PyFloat>() {
        return Some(Arg::Float(float.value()));
    }
    number::read(object).map(Arg::Number)
}

/// A zero to compare with.
pub(crate) const ZERO: Arg = Arg::Number(Rational::ZERO);
