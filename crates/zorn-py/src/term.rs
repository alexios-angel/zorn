//! Terms, sorts and functions, as handles.

use pyo3::basic::CompareOp;
use pyo3::exceptions::PyTypeError;
use pyo3::prelude::*;
use pyo3::types::{PyBool, PyTuple};
use zorn_smtlib::show_term;
use zorn_term::{Function, Op, Rational, Sort, SortKind, Term, Terms};

use crate::number;
use crate::store::with_store;

/// The sort of a term, such as `BitVecSort(32)`.
#[pyclass(frozen, eq, hash, name = "Sort", module = "zorn")]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct PySort(pub(crate) Sort);

#[pymethods]
impl PySort {
    /// How many bits a bit-vector of this sort has. Other sorts have no width.
    #[getter]
    fn width(&self, py: Python<'_>) -> Option<u32> {
        with_store(py, |store| match store.terms.sort_kind(self.0) {
            SortKind::BitVec(width) => Some(*width),
            _ => None,
        })
    }

    /// The name of a declared sort. Other sorts have none.
    #[getter]
    fn name(&self, py: Python<'_>) -> Option<String> {
        with_store(py, |store| match store.terms.sort_kind(self.0) {
            SortKind::Uninterpreted { .. } => Some(store.terms.show_sort(self.0).to_string()),
            _ => None,
        })
    }

    /// The sorts of the index and of the element, if this is a sort of arrays.
    #[getter]
    fn parts(&self, py: Python<'_>) -> Option<(PySort, PySort)> {
        with_store(py, |store| match *store.terms.sort_kind(self.0) {
            SortKind::Array { index, element } => Some((PySort(index), PySort(element))),
            _ => None,
        })
    }

    fn __repr__(&self, py: Python<'_>) -> String {
        with_store(py, |store| store.terms.show_sort(self.0).to_string())
    }
}

/// A declared function. Call it with terms to get a term.
#[pyclass(frozen, eq, hash, name = "Function", module = "zorn")]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct PyFunction(pub(crate) Function);

#[pymethods]
impl PyFunction {
    /// The last sort is that of the result. The same name and sorts give the same function.
    #[new]
    #[pyo3(signature = (name, *sorts))]
    fn new(py: Python<'_>, name: &str, sorts: Vec<PyRef<'_, PySort>>) -> PyResult<PyFunction> {
        let sorts: Vec<Sort> = sorts.iter().map(|sort| sort.0).collect();
        let Some((&result, params)) = sorts.split_last() else {
            return Err(PyTypeError::new_err("a function needs at least the sort of its result"));
        };
        Ok(PyFunction(with_store(py, |store| store.terms.declare(name, params, result))))
    }

    /// The declared name.
    #[getter]
    pub(crate) fn name(&self, py: Python<'_>) -> String {
        with_store(py, |store| store.terms.signature(self.0).name.to_string())
    }

    /// The sorts of the arguments, and at the end that of the result.
    #[getter]
    fn sorts(&self, py: Python<'_>) -> Vec<PySort> {
        with_store(py, |store| {
            let signature = store.terms.signature(self.0);
            signature.params.iter().copied().chain([signature.result]).map(PySort).collect()
        })
    }

    #[pyo3(signature = (*args))]
    fn __call__(&self, py: Python<'_>, args: Vec<Arg>) -> PyResult<PyTerm> {
        with_store(py, |store| {
            let terms = &mut store.terms;
            let sorts: Vec<_> = terms.signature(self.0).params.iter().copied().map(Some).collect();
            let args = fit(terms, &args, &sorts)?;
            terms.apply(self.0, &args).map(PyTerm).map_err(PyTypeError::new_err)
        })
    }

    fn __repr__(&self, py: Python<'_>) -> String {
        self.name(py)
    }
}

/// What can be written for a term: a number or a truth value stands for one, too.
pub(crate) enum Arg {
    Term(Term),
    Bool(bool),
    Number(Rational),
}

impl FromPyObject<'_, '_> for Arg {
    type Error = PyErr;

    fn extract(object: Borrowed<'_, '_, PyAny>) -> PyResult<Arg> {
        if let Ok(term) = object.cast::<PyTerm>() {
            Ok(Arg::Term(term.get().0))
        } else if let Ok(value) = object.cast::<PyBool>() {
            Ok(Arg::Bool(value.is_true()))
        } else if let Some(number) = number::read(object)? {
            Ok(Arg::Number(number))
        } else {
            let name = object.get_type().name()?;
            let message = format!("expected a term, a number or a truth value, not {name}");
            Err(PyTypeError::new_err(message))
        }
    }
}

/// The terms that arguments stand for. Numbers need to know their sorts.
pub(crate) fn fit(terms: &mut Terms, args: &[Arg], sorts: &[Option<Sort>]) -> PyResult<Vec<Term>> {
    let sorts = sorts.iter().copied().chain(std::iter::repeat(None));
    let fitting = args.iter().zip(sorts).map(|(arg, sort)| match arg {
        Arg::Term(term) => Ok(*term),
        Arg::Bool(value) => Ok(terms.bool(*value)),
        Arg::Number(number) => number::term(terms, number, sort),
    });
    fitting.collect()
}

/// Build a term. A number gets the sort that fits the other arguments, and a whole number
/// becomes a real one beside others.
pub(crate) fn build(py: Python<'_>, op: Op, params: &[u32], args: &[Arg]) -> PyResult<PyTerm> {
    with_store(py, |store| {
        let terms = &mut store.terms;
        let sort = |arg: &Arg| match arg {
            Arg::Term(term) => Some(terms.sort(*term)),
            _ => None,
        };
        // The condition of a choice and the parts of a longer number say nothing about the
        // other arguments.
        let mut sorts = args.iter().skip(usize::from(op == Op::Ite)).filter_map(sort);
        let shared = match op {
            Op::Div => Some(Sort::REAL),
            Op::Concat => None,
            _ => sorts.clone().find(|&sort| sort == Sort::REAL).or_else(|| sorts.next()),
        };
        let mut args = fit(terms, args, &vec![shared; args.len()])?;
        // Arrays can have a place of one sort and an element of the other.
        if shared == Some(Sort::REAL) && !matches!(op, Op::Select | Op::Store) {
            number::make_real(terms, &mut args);
        }
        terms.add(op, params, &args).map(PyTerm).map_err(PyTypeError::new_err)
    })
}

/// A formula, a number or an element whose value isn't known yet.
///
/// The operators `+ - * & | ^ ~ << == !=` build new terms, and for integers and real numbers
/// also `/ < <= > >=`. An operator that would have to guess whether bits have a sign is
/// refused, and the error says what to use instead.
#[pyclass(frozen, name = "Term", module = "zorn")]
#[derive(Clone, Copy)]
pub(crate) struct PyTerm(pub(crate) Term);

impl PyTerm {
    fn is_bool(self, py: Python<'_>) -> bool {
        with_store(py, |store| store.terms.is_bool(self.0))
    }

    fn before(self, py: Python<'_>, op: Op, other: Arg) -> PyResult<PyTerm> {
        build(py, op, &[], &[Arg::Term(self.0), other])
    }

    fn after(self, py: Python<'_>, op: Op, other: Arg) -> PyResult<PyTerm> {
        build(py, op, &[], &[other, Arg::Term(self.0)])
    }

    fn indexed(self, py: Python<'_>, op: Op, params: &[u32]) -> PyResult<PyTerm> {
        build(py, op, params, &[Arg::Term(self.0)])
    }

    fn is_number(self, py: Python<'_>) -> bool {
        with_store(py, |store| matches!(store.terms.sort(self.0), Sort::INT | Sort::REAL))
    }

    /// One operator for bits, and another one for integers and real numbers.
    fn choose(self, py: Python<'_>, bits: Op, number: Op) -> Op {
        if self.is_number(py) { number } else { bits }
    }

    /// A comparison of numbers. Bits would need to say whether they have a sign.
    fn compare(self, py: Python<'_>, op: Op, other: Arg, instead: &str) -> PyResult<PyTerm> {
        match self.is_number(py) {
            true => self.before(py, op, other),
            false => unclear(op.name(), instead),
        }
    }

    /// `//` or `%`, where Python and SMT-LIB agree.
    fn divide(self, py: Python<'_>, op: Op, sign: &str, other: Arg) -> PyResult<PyTerm> {
        if !self.is_number(py) {
            return unclear(sign, "x.udiv(y), x.sdiv(y), x.urem(y), x.srem(y) or x.smod(y)");
        }
        match &other {
            Arg::Number(number) if number.is_positive() => self.before(py, op, other),
            _ => Err(PyTypeError::new_err(format!(
                "{sign} is only clear for a positive number on the right, because Python rounds \
                 down and SMT-LIB lets no remainder be negative. Use x.div(y) or x.mod(y) for the \
                 rules of SMT-LIB"
            ))),
        }
    }

    /// One operator for truth values, and another one for the bits of a number.
    fn bitwise(self, py: Python<'_>, formula: Op, number: Op, other: Arg) -> PyResult<PyTerm> {
        self.before(py, if self.is_bool(py) { formula } else { number }, other)
    }
}

/// An error about an operator that doesn't say enough.
fn unclear<T>(op: &str, instead: &str) -> PyResult<T> {
    let message = format!("{op} doesn't say whether bit-vectors have a sign. Use {instead}");
    Err(PyTypeError::new_err(message))
}

/// A formula's truth value, if one look is enough: whether a term is equal to itself, or
/// one value to another. That makes terms usable in sets and as keys.
fn obvious_value(terms: &Terms, formula: Term) -> Option<bool> {
    let is_value =
        |&term: &Term| matches!(terms.op(term), Op::True | Op::False | Op::BvValue | Op::NumValue);
    match (terms.op(formula), terms.args(formula)) {
        (Op::True, _) => Some(true),
        (Op::False, _) => Some(false),
        (Op::Not, &[inner]) => obvious_value(terms, inner).map(|value| !value),
        (Op::Eq, [a, b]) if a == b => Some(true),
        (Op::Eq, args) if args.iter().all(is_value) => Some(false),
        _ => None,
    }
}

/// How much of a term `repr` shows.
const MAX_REPR: usize = 1000;

#[pymethods]
impl PyTerm {
    /// The sort of the term.
    #[getter]
    fn sort(&self, py: Python<'_>) -> PySort {
        PySort(with_store(py, |store| store.terms.sort(self.0)))
    }

    /// The name of the operator in SMT-LIB. It is `value` for a number, and `apply` for a
    /// declared function or constant.
    #[getter]
    fn op(&self, py: Python<'_>) -> &'static str {
        match with_store(py, |store| store.terms.op(self.0)) {
            Op::BvValue | Op::NumValue => "value",
            Op::Apply => "apply",
            op => op.name(),
        }
    }

    /// The arguments of the operator.
    #[getter]
    fn args<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        let args = with_store(py, |store| store.terms.args(self.0).to_vec());
        PyTuple::new(py, args.into_iter().map(PyTerm))
    }

    /// The numbers that belong to the operator, such as the two places of `extract`.
    #[getter]
    fn params<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        let params: Vec<u32> = with_store(py, |store| match store.terms.op(self.0) {
            Op::BvValue | Op::NumValue | Op::Apply => Vec::new(),
            _ => store.terms.params(self.0).collect(),
        });
        PyTuple::new(py, params)
    }

    /// The function that the term applies, if it does. A constant is a function without
    /// arguments.
    #[getter]
    fn function(&self, py: Python<'_>) -> Option<PyFunction> {
        with_store(py, |store| store.terms.function(self.0)).map(PyFunction)
    }

    /// The number or truth value, if the term is one.
    #[getter]
    fn value<'py>(&self, py: Python<'py>) -> PyResult<Option<Bound<'py, PyAny>>> {
        let term = self.0;
        let (op, bits, number) = with_store(py, |store| {
            (store.terms.op(term), store.terms.bits_of(term), store.terms.number_of(term))
        });
        Ok(match (op, bits, number) {
            (Op::True | Op::False, ..) => {
                Some(PyBool::new(py, op == Op::True).to_owned().into_any())
            }
            (_, Some(bits), _) => Some(bits.to_biguint().into_pyobject(py)?.into_any()),
            (_, _, Some(number)) => Some(number::write(py, self.sort(py).0, &number)?),
            _ => None,
        })
    }

    /// Whether both are the same term. Terms that look different aren't, even if they are
    /// always equal.
    fn same(&self, other: &PyTerm) -> bool {
        self.0 == other.0
    }

    fn __str__(&self, py: Python<'_>) -> String {
        with_store(py, |store| show_term(&store.terms, self.0))
    }

    fn __repr__(&self, py: Python<'_>) -> String {
        let text = self.__str__(py);
        match text.char_indices().nth(MAX_REPR) {
            Some((end, _)) => format!("{}…", &text[..end]),
            None => text,
        }
    }

    /// Two terms never have the same hash, and small numbers have other ones. So a set or a
    /// dictionary only compares a term with itself.
    fn __hash__(&self) -> u64 {
        (self.0.index() as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)
    }

    fn __bool__(&self, py: Python<'_>) -> PyResult<bool> {
        with_store(py, |store| obvious_value(&store.terms, self.0)).ok_or_else(|| {
            PyTypeError::new_err(
                "a formula is neither true nor false before a solver has looked at it. Add it \
                 to a Solver and call check(). To see whether two terms are the same one, use \
                 same()",
            )
        })
    }

    /// The other side is read here, because Python would answer `False` for a type that
    /// doesn't fit.
    fn __richcmp__(&self, other: &Bound<'_, PyAny>, op: CompareOp) -> PyResult<PyTerm> {
        let py = other.py();
        match op {
            CompareOp::Eq => self.before(py, Op::Eq, other.extract()?),
            CompareOp::Ne => {
                let equal = self.before(py, Op::Eq, other.extract()?)?;
                build(py, Op::Not, &[], &[Arg::Term(equal.0)])
            }
            CompareOp::Lt => self.compare(py, Op::Lt, other.extract()?, "x.ult(y) or x.slt(y)"),
            CompareOp::Le => self.compare(py, Op::Le, other.extract()?, "x.ule(y) or x.sle(y)"),
            CompareOp::Gt => self.compare(py, Op::Gt, other.extract()?, "x.ugt(y) or x.sgt(y)"),
            CompareOp::Ge => self.compare(py, Op::Ge, other.extract()?, "x.uge(y) or x.sge(y)"),
        }
    }

    fn __add__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, self.choose(py, Op::BvAdd, Op::Add), other)
    }

    fn __radd__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.after(py, self.choose(py, Op::BvAdd, Op::Add), other)
    }

    fn __sub__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, self.choose(py, Op::BvSub, Op::Sub), other)
    }

    fn __rsub__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.after(py, self.choose(py, Op::BvSub, Op::Sub), other)
    }

    fn __mul__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, self.choose(py, Op::BvMul, Op::Mul), other)
    }

    fn __rmul__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.after(py, self.choose(py, Op::BvMul, Op::Mul), other)
    }

    fn __neg__(&self, py: Python<'_>) -> PyResult<PyTerm> {
        self.indexed(py, self.choose(py, Op::BvNeg, Op::Sub), &[])
    }

    fn __invert__(&self, py: Python<'_>) -> PyResult<PyTerm> {
        self.indexed(py, if self.is_bool(py) { Op::Not } else { Op::BvNot }, &[])
    }

    fn __and__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.bitwise(py, Op::And, Op::BvAnd, other)
    }

    fn __rand__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.bitwise(py, Op::And, Op::BvAnd, other)
    }

    fn __or__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.bitwise(py, Op::Or, Op::BvOr, other)
    }

    fn __ror__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.bitwise(py, Op::Or, Op::BvOr, other)
    }

    fn __xor__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.bitwise(py, Op::Xor, Op::BvXor, other)
    }

    fn __rxor__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.bitwise(py, Op::Xor, Op::BvXor, other)
    }

    fn __lshift__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::BvShl, other)
    }

    fn __rlshift__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.after(py, Op::BvShl, other)
    }

    fn __rshift__(&self, _other: Arg) -> PyResult<PyTerm> {
        unclear(">>", "x.lshr(n) or x.ashr(n)")
    }

    fn __truediv__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.compare(py, Op::Div, other, "x.udiv(y) or x.sdiv(y)")
    }

    fn __rtruediv__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        match self.is_number(py) {
            true => self.after(py, Op::Div, other),
            false => unclear("/", "x.udiv(y) or x.sdiv(y)"),
        }
    }

    fn __floordiv__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.divide(py, Op::IntDiv, "//", other)
    }

    fn __mod__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.divide(py, Op::Mod, "%", other)
    }

    /// The quotient of integers for which the remainder isn't negative.
    fn div(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::IntDiv, other)
    }

    /// The remainder of integers, which is never negative.
    #[pyo3(name = "mod")]
    fn modulo(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::Mod, other)
    }

    fn __abs__(&self, py: Python<'_>) -> PyResult<PyTerm> {
        let is_negative = self.compare(py, Op::Lt, Arg::Number(Rational::ZERO), "x.slt(0)")?;
        let opposite = self.__neg__(py)?;
        build(py, Op::Ite, &[], &[is_negative, opposite, *self].map(|term| Arg::Term(term.0)))
    }

    /// An integer as a real number.
    #[pyo3(name = "to_real")]
    fn real(&self, py: Python<'_>) -> PyResult<PyTerm> {
        self.indexed(py, Op::ToReal, &[])
    }

    /// The largest integer that isn't greater than this real number.
    fn floor(&self, py: Python<'_>) -> PyResult<PyTerm> {
        self.indexed(py, Op::ToInt, &[])
    }

    /// Whether this real number is an integer.
    fn is_int(&self, py: Python<'_>) -> PyResult<PyTerm> {
        self.indexed(py, Op::IsInt, &[])
    }

    /// The element of an array at an index.
    fn __getitem__(&self, py: Python<'_>, index: Arg) -> PyResult<PyTerm> {
        with_store(py, |store| {
            let terms = &mut store.terms;
            let SortKind::Array { index: place, .. } = *terms.sort_kind(terms.sort(self.0)) else {
                let sort = terms.show_sort(terms.sort(self.0));
                return Err(PyTypeError::new_err(format!(
                    "only arrays have an element at an index, not terms of sort {sort}. For the \
                     bits of a number, use x.extract(high, low)"
                )));
            };
            let index = fit(terms, &[index], &[Some(place)])?[0];
            terms.add(Op::Select, &[], &[self.0, index]).map(PyTerm).map_err(PyTypeError::new_err)
        })
    }

    /// Python would ask for one element after the other here, without an end.
    fn __iter__(&self) -> PyResult<PyTerm> {
        Err(PyTypeError::new_err("a term has no parts to go through. Its arguments are in args"))
    }

    /// The same array with another element at one index.
    fn store(&self, py: Python<'_>, index: Arg, element: Arg) -> PyResult<PyTerm> {
        with_store(py, |store| {
            let terms = &mut store.terms;
            let sorts = match *terms.sort_kind(terms.sort(self.0)) {
                SortKind::Array { index, element } => [Some(index), Some(element)],
                _ => [None, None],
            };
            let args = fit(terms, &[index, element], &sorts)?;
            let args = [self.0, args[0], args[1]];
            terms.add(Op::Store, &[], &args).map(PyTerm).map_err(PyTypeError::new_err)
        })
    }

    /// `x < y` for numbers without a sign.
    fn ult(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::BvUlt, other)
    }

    /// `x <= y` for numbers without a sign.
    fn ule(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::BvUle, other)
    }

    /// `x > y` for numbers without a sign.
    fn ugt(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::BvUgt, other)
    }

    /// `x >= y` for numbers without a sign.
    fn uge(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::BvUge, other)
    }

    /// `x < y` for numbers with a sign.
    fn slt(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::BvSlt, other)
    }

    /// `x <= y` for numbers with a sign.
    fn sle(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::BvSle, other)
    }

    /// `x > y` for numbers with a sign.
    fn sgt(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::BvSgt, other)
    }

    /// `x >= y` for numbers with a sign.
    fn sge(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::BvSge, other)
    }

    /// The quotient without a sign. Dividing by zero gives the largest number.
    fn udiv(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::BvUdiv, other)
    }

    /// The remainder without a sign. Dividing by zero gives the first number.
    fn urem(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::BvUrem, other)
    }

    /// The quotient with a sign, rounded towards zero.
    fn sdiv(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::BvSdiv, other)
    }

    /// The remainder with the sign of the first number.
    fn srem(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::BvSrem, other)
    }

    /// The remainder with the sign of the second number.
    fn smod(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::BvSmod, other)
    }

    /// Shift to the right, and bring in zeros.
    fn lshr(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::BvLshr, other)
    }

    /// Shift to the right, and bring in copies of the sign.
    fn ashr(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::BvAshr, other)
    }

    /// The bits from `high` down to `low`. Both are included.
    fn extract(&self, py: Python<'_>, high: u32, low: u32) -> PyResult<PyTerm> {
        self.indexed(py, Op::Extract, &[high, low])
    }

    /// The same number with this many more bits, without a sign.
    fn zero_extend(&self, py: Python<'_>, extra: u32) -> PyResult<PyTerm> {
        self.indexed(py, Op::ZeroExtend, &[extra])
    }

    /// The same number with this many more bits, with a sign.
    fn sign_extend(&self, py: Python<'_>, extra: u32) -> PyResult<PyTerm> {
        self.indexed(py, Op::SignExtend, &[extra])
    }

    /// Move the bits up, and those that fall out come in below.
    fn rotate_left(&self, py: Python<'_>, count: u32) -> PyResult<PyTerm> {
        self.indexed(py, Op::RotateLeft, &[count])
    }

    /// Move the bits down, and those that fall out come in above.
    fn rotate_right(&self, py: Python<'_>, count: u32) -> PyResult<PyTerm> {
        self.indexed(py, Op::RotateRight, &[count])
    }
}
