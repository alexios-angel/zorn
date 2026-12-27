//! Terms, sorts and functions, as handles.

use pyo3::basic::CompareOp;
use pyo3::exceptions::PyTypeError;
use pyo3::prelude::*;
use pyo3::types::{PyBool, PyTuple};
use zorn_smtlib::show_term;
use zorn_term::{Constructor, Function, Op, Rational, Role, Rounding, Sort, SortKind, Term, Terms};

use crate::float::{self, FormatArg};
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

    /// The name of a declared sort or a datatype. Other sorts have none.
    #[getter]
    fn name(&self, py: Python<'_>) -> Option<String> {
        with_store(py, |store| {
            let has_name = store.terms.has_classes(self.0);
            has_name.then(|| store.terms.show_sort(self.0).to_string())
        })
    }

    /// The constructors of a datatype, each with the functions for its fields and the one that
    /// tells whether a value was built by it. Other sorts have none.
    #[getter]
    fn constructors(&self, py: Python<'_>) -> Vec<(PyFunction, Vec<PyFunction>, PyFunction)> {
        with_store(py, |store| {
            let functions = |one: &Constructor| {
                let fields = one.fields.iter().copied().map(PyFunction).collect();
                (PyFunction(one.function), fields, PyFunction(one.tester))
            };
            store.terms.constructors(self.0).iter().map(functions).collect()
        })
    }

    /// How many bits a floating-point number of this sort has for its exponent and its digits.
    #[getter]
    fn format(&self, py: Python<'_>) -> Option<(u32, u32)> {
        with_store(py, |store| match store.terms.sort_kind(self.0) {
            SortKind::Float(format) => Some((format.exponent, format.digits)),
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

    /// What the function is for a datatype: "constructor", "field" or "tester". Others have none.
    #[getter]
    fn role(&self, py: Python<'_>) -> Option<&'static str> {
        with_store(py, |store| store.terms.role(self.0)).map(|role| match role {
            Role::Constructor(_) => "constructor",
            Role::Field(..) => "field",
            Role::Tester(_) => "tester",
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
    Float(f64),
}

impl FromPyObject<'_, '_> for Arg {
    type Error = PyErr;

    fn extract(object: Borrowed<'_, '_, PyAny>) -> PyResult<Arg> {
        if let Ok(term) = object.cast::<PyTerm>() {
            Ok(Arg::Term(term.get().0))
        } else if let Ok(value) = object.cast::<PyBool>() {
            Ok(Arg::Bool(value.is_true()))
        } else if let Some(number) = float::read(object) {
            Ok(number)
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
        Arg::Number(_) | Arg::Float(_) => number_term(terms, arg, sort),
    });
    fitting.collect()
}

/// The term that a number stands for.
fn number_term(terms: &mut Terms, number: &Arg, sort: Option<Sort>) -> PyResult<Term> {
    if let Some(&SortKind::Float(format)) = sort.map(|sort| terms.sort_kind(sort)) {
        return float::exact_term(terms, number, format);
    }
    match number {
        Arg::Float(value) => Err(float::not_exact(*value)),
        Arg::Number(number) => number::term(terms, number, sort),
        _ => unreachable!("only numbers get here"),
    }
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
            Op::Div | Op::ToFp => Some(Sort::REAL),
            Op::Concat => None,
            _ if op.is_about_floats() => float::shared_format(terms, sorts),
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
/// The operators `+ - * & | ^ ~ << == !=` build new terms, and for all numbers that aren't
/// bit-vectors also `/ < <= > >=`. An operator that would have to guess whether bits have a
/// sign is refused, and the error says what to use instead.
///
/// Floating-point numbers are rounded to the nearest one, as in Python. `==` asks if two
/// terms have the same value: it is true for NaN and itself, and false for the two zeros. For
/// the `==` of a machine there is `same_number`.
#[pyclass(frozen, name = "Term", module = "zorn")]
#[derive(Clone, Copy)]
pub(crate) struct PyTerm(pub(crate) Term);

impl PyTerm {
    fn is_bool(self, py: Python<'_>) -> bool {
        with_store(py, |store| store.terms.is_bool(self.0))
    }

    fn before(self, py: Python<'_>, op: Op, other: Arg) -> PyResult<PyTerm> {
        rounded(py, op, None, vec![Arg::Term(self.0), other])
    }

    fn after(self, py: Python<'_>, op: Op, other: Arg) -> PyResult<PyTerm> {
        rounded(py, op, None, vec![other, Arg::Term(self.0)])
    }

    fn indexed(self, py: Python<'_>, op: Op, params: &[u32]) -> PyResult<PyTerm> {
        build(py, op, params, &[Arg::Term(self.0)])
    }

    fn is_number(self, py: Python<'_>) -> bool {
        with_store(py, |store| matches!(store.terms.sort(self.0), Sort::INT | Sort::REAL))
    }

    fn is_float(self, py: Python<'_>) -> bool {
        with_store(py, |store| {
            matches!(store.terms.sort_kind(store.terms.sort(self.0)), SortKind::Float(_))
        })
    }

    /// The operator for bits, the one for integers and real numbers, or the one for
    /// floating-point numbers.
    fn choose(self, py: Python<'_>, [bits, number, float]: [Op; 3]) -> Op {
        if self.is_float(py) {
            float
        } else if self.is_number(py) {
            number
        } else {
            bits
        }
    }

    /// A comparison of numbers. Bits would need to say whether they have a sign.
    fn compare(
        self,
        py: Python<'_>,
        [number, float]: [Op; 2],
        other: Arg,
        instead: &str,
    ) -> PyResult<PyTerm> {
        match self.choose(py, [Op::BvUlt, number, float]) {
            Op::BvUlt => unclear(number.name(), instead),
            op => self.before(py, op, other),
        }
    }

    /// `//` or `%`, where Python and SMT-LIB agree.
    fn divide(self, py: Python<'_>, op: Op, sign: &str, other: Arg) -> PyResult<PyTerm> {
        if self.is_float(py) {
            let message = format!(
                "{sign} isn't defined here. apply(\"fp.rem\", x, y) is what is left \
                of x after taking away the nearest multiple of y"
            );
            return Err(PyTypeError::new_err(message));
        }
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

    fn converted(
        self,
        py: Python<'_>,
        op: Op,
        format: FormatArg,
        rounding: Option<PyRef<'_, PyTerm>>,
    ) -> PyResult<PyTerm> {
        let format = float::format(py, &format)?;
        let mut args = with_rounding(py, rounding, vec![Arg::Term(self.0)]);
        if with_store(py, |store| store.terms.sort(self.0)) == Sort::INT {
            args[1] = Arg::Term(self.indexed(py, Op::ToReal, &[])?.0);
        }
        build(py, op, &[format.exponent, format.digits], &args)
    }

    /// One operator for truth values, and another one for the bits of a number.
    fn bitwise(self, py: Python<'_>, formula: Op, number: Op, other: Arg) -> PyResult<PyTerm> {
        self.before(py, if self.is_bool(py) { formula } else { number }, other)
    }
}

/// Build a term. Operators that round get the given way to do it, or the nearest number.
fn rounded(
    py: Python<'_>,
    op: Op,
    rounding: Option<PyRef<'_, PyTerm>>,
    mut args: Vec<Arg>,
) -> PyResult<PyTerm> {
    if float::is_rounded(op) {
        args = with_rounding(py, rounding, args);
    }
    build(py, op, &[], &args)
}

fn with_rounding(
    py: Python<'_>,
    rounding: Option<PyRef<'_, PyTerm>>,
    mut args: Vec<Arg>,
) -> Vec<Arg> {
    let nearest = || with_store(py, |store| store.terms.rounding(Rounding::NearestEven));
    args.insert(0, Arg::Term(rounding.map_or_else(nearest, |term| term.0)));
    args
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
            Op::Fp if with_store(py, |store| store.terms.float_of(self.0)).is_some() => "value",
            Op::Apply => "apply",
            op => op.name(),
        }
    }

    /// The arguments of the operator. A number has none, although a floating-point one is kept
    /// as its three parts.
    #[getter]
    fn args<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        let args = with_store(py, |store| match store.terms.float_of(self.0) {
            Some(_) => Vec::new(),
            None => store.terms.args(self.0).to_vec(),
        });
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
        if let Some(float) = with_store(py, |store| store.terms.float_of(term)) {
            return float::write(py, &float).map(Some);
        }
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
            CompareOp::Lt => {
                self.compare(py, [Op::Lt, Op::FpLt], other.extract()?, "x.ult(y) or x.slt(y)")
            }
            CompareOp::Le => {
                self.compare(py, [Op::Le, Op::FpLe], other.extract()?, "x.ule(y) or x.sle(y)")
            }
            CompareOp::Gt => {
                self.compare(py, [Op::Gt, Op::FpGt], other.extract()?, "x.ugt(y) or x.sgt(y)")
            }
            CompareOp::Ge => {
                self.compare(py, [Op::Ge, Op::FpGe], other.extract()?, "x.uge(y) or x.sge(y)")
            }
        }
    }

    fn __add__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, self.choose(py, [Op::BvAdd, Op::Add, Op::FpAdd]), other)
    }

    fn __radd__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.after(py, self.choose(py, [Op::BvAdd, Op::Add, Op::FpAdd]), other)
    }

    fn __sub__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, self.choose(py, [Op::BvSub, Op::Sub, Op::FpSub]), other)
    }

    fn __rsub__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.after(py, self.choose(py, [Op::BvSub, Op::Sub, Op::FpSub]), other)
    }

    fn __mul__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, self.choose(py, [Op::BvMul, Op::Mul, Op::FpMul]), other)
    }

    fn __rmul__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.after(py, self.choose(py, [Op::BvMul, Op::Mul, Op::FpMul]), other)
    }

    fn __neg__(&self, py: Python<'_>) -> PyResult<PyTerm> {
        self.indexed(py, self.choose(py, [Op::BvNeg, Op::Sub, Op::FpNeg]), &[])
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
        self.compare(py, [Op::Div, Op::FpDiv], other, "x.udiv(y) or x.sdiv(y)")
    }

    fn __rtruediv__(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        match self.choose(py, [Op::BvUdiv, Op::Div, Op::FpDiv]) {
            Op::BvUdiv => unclear("/", "x.udiv(y) or x.sdiv(y)"),
            op => self.after(py, op, other),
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
        if self.is_float(py) {
            return self.indexed(py, Op::FpAbs, &[]);
        }
        let is_negative = self.compare(py, [Op::Lt, Op::FpLt], float::ZERO, "x.slt(0)")?;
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

    /// Whether this floating-point number is NaN.
    fn is_nan(&self, py: Python<'_>) -> PyResult<PyTerm> {
        self.indexed(py, Op::FpIsNan, &[])
    }

    /// Whether this floating-point number is one of the two infinite ones.
    fn is_infinite(&self, py: Python<'_>) -> PyResult<PyTerm> {
        self.indexed(py, Op::FpIsInfinite, &[])
    }

    /// `x == y` as a machine compares floating-point numbers: both zeros are the same, and NaN
    /// isn't equal to anything.
    fn same_number(&self, py: Python<'_>, other: Arg) -> PyResult<PyTerm> {
        self.before(py, Op::FpEq, other)
    }

    /// The square root of a floating-point number.
    #[pyo3(signature = (rounding = None))]
    fn sqrt(&self, py: Python<'_>, rounding: Option<PyRef<'_, PyTerm>>) -> PyResult<PyTerm> {
        rounded(py, Op::FpSqrt, rounding, vec![Arg::Term(self.0)])
    }

    /// The whole number next to a floating-point one, in the same format.
    #[pyo3(signature = (rounding = None))]
    fn round(&self, py: Python<'_>, rounding: Option<PyRef<'_, PyTerm>>) -> PyResult<PyTerm> {
        rounded(py, Op::FpRound, rounding, vec![Arg::Term(self.0)])
    }

    /// The floating-point number next to this number. A bit-vector needs `signed`.
    #[pyo3(name = "to_float", signature = (format, rounding = None, *, signed = None))]
    fn nearest_float(
        &self,
        py: Python<'_>,
        format: FormatArg,
        rounding: Option<PyRef<'_, PyTerm>>,
        signed: Option<bool>,
    ) -> PyResult<PyTerm> {
        let is_known = signed.is_some() || self.is_number(py) || self.is_float(py);
        let op = if signed == Some(false) { Op::ToFpUnsigned } else { Op::ToFp };
        if !is_known {
            return unclear("to_float", "signed=True or signed=False");
        }
        self.converted(py, op, format, rounding)
    }

    /// The floating-point number that is stored as these bits.
    fn bits_to_float(&self, py: Python<'_>, format: FormatArg) -> PyResult<PyTerm> {
        let format = float::format(py, &format)?;
        self.indexed(py, Op::ToFp, &[format.exponent, format.digits])
    }

    /// The bits that a floating-point number is stored as. All NaNs have the same ones here.
    #[pyo3(name = "to_bits")]
    fn float_bits(&self, py: Python<'_>) -> PyResult<PyTerm> {
        self.indexed(py, Op::FpToBits, &[])
    }

    /// The whole number next to a floating-point one as a bit-vector. It can be anything if
    /// the number doesn't fit.
    #[pyo3(name = "to_bit_vec", signature = (width, rounding = None, *, signed))]
    fn nearest_bits(
        &self,
        py: Python<'_>,
        width: u32,
        rounding: Option<PyRef<'_, PyTerm>>,
        signed: bool,
    ) -> PyResult<PyTerm> {
        let op = if signed { Op::FpToSbv } else { Op::FpToUbv };
        let args = with_rounding(py, rounding, vec![Arg::Term(self.0)]);
        build(py, op, &[width], &args)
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
