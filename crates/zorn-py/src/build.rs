//! The functions that build sorts and terms.

use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use rustc_hash::FxHashMap;
use zorn_smtlib::{Command, Reader, Script};
use zorn_term::{Op, Rational, Sort, SortKind, Term, Terms};

use crate::store::{Store, with_store, with_store_detached};
use crate::term::{Arg, PySort, PyTerm, build, fit};

/// The sort of formulas.
#[pyfunction(name = "BoolSort")]
pub(crate) fn bool_sort() -> PySort {
    PySort(Sort::BOOL)
}

/// The sort of integers of any size.
#[pyfunction(name = "IntSort")]
pub(crate) fn int_sort() -> PySort {
    PySort(Sort::INT)
}

/// The sort of real numbers.
#[pyfunction(name = "RealSort")]
pub(crate) fn real_sort() -> PySort {
    PySort(Sort::REAL)
}

/// The sort of numbers with this many bits.
#[pyfunction(name = "BitVecSort")]
pub(crate) fn bit_vec_sort(py: Python<'_>, width: u32) -> PyResult<PySort> {
    if !(1..=Terms::MAX_WIDTH).contains(&width) {
        let message = format!("a bit-vector has from 1 to {} bits, not {width}", Terms::MAX_WIDTH);
        return Err(PyValueError::new_err(message));
    }
    Ok(PySort(with_store(py, |store| store.terms.bit_vec_sort(width))))
}

/// The sort of arrays that hold an element at each index.
#[pyfunction(name = "ArraySort")]
pub(crate) fn array_sort(py: Python<'_>, index: &PySort, element: &PySort) -> PySort {
    PySort(with_store(py, |store| store.terms.array_sort(index.0, element.0)))
}

/// A sort of which nothing is known but its name.
#[pyfunction(name = "DeclareSort")]
pub(crate) fn declare_sort(py: Python<'_>, name: &str) -> PySort {
    PySort(with_store(py, |store| store.terms.uninterpreted_sort(name, &[])))
}

/// A constant of any sort. The same name and sort give the same constant.
/// The sort of a field, or the name of a datatype that is declared together with it.
#[derive(FromPyObject)]
pub(crate) enum FieldSort<'py> {
    Sort(PyRef<'py, PySort>),
    Name(String),
}

/// The name of a datatype, and its constructors with the names and the sorts of their fields.
type NewDatatype<'py> = (String, Vec<(String, Vec<(String, FieldSort<'py>)>)>);

/// Declare datatypes that can be about each other. Each call gives new sorts.
#[pyfunction]
pub(crate) fn declare_datatypes(
    py: Python<'_>,
    datatypes: Vec<NewDatatype<'_>>,
) -> PyResult<Vec<PySort>> {
    if let Some((name, _)) = datatypes.iter().find(|(_, constructors)| constructors.is_empty()) {
        let message = format!("the datatype {name} needs a constructor, or it has no values");
        return Err(PyValueError::new_err(message));
    }
    with_store(py, |store| {
        let terms = &mut store.terms;
        let new = datatypes.iter().map(|(name, _)| terms.new_datatype(name, &[]));
        let sorts: Vec<Sort> = new.collect();
        let names = datatypes.iter().map(|(name, _)| name.as_str()).zip(sorts.iter().copied());
        let names: FxHashMap<&str, Sort> = names.collect();
        let finished = set_constructors(terms, &datatypes, &names);
        finished.and_then(|()| terms.finish_datatypes()).map_err(|error| {
            terms.forget_unfinished_datatypes();
            PyValueError::new_err(error)
        })?;
        Ok(sorts.into_iter().map(PySort).collect())
    })
}

fn set_constructors(
    terms: &mut Terms,
    datatypes: &[NewDatatype<'_>],
    names: &FxHashMap<&str, Sort>,
) -> Result<(), String> {
    let sort_of = |sort: &FieldSort<'_>| match sort {
        FieldSort::Sort(sort) => Ok(sort.0),
        FieldSort::Name(name) => names.get(name.as_str()).copied().ok_or_else(|| {
            format!("no datatype {name} is declared here. Give the sort itself, such as IntSort()")
        }),
    };
    for (name, constructors) in datatypes {
        let mut new = Vec::new();
        for (constructor, fields) in constructors {
            let field = |(name, sort): &(String, _)| Ok((name.clone(), sort_of(sort)?));
            let fields = fields.iter().map(field).collect::<Result<_, String>>()?;
            new.push((constructor.clone(), fields));
        }
        terms.set_constructors(names[name.as_str()], &new);
    }
    Ok(())
}

/// A constant of any sort.
#[pyfunction(name = "Const")]
pub(crate) fn constant(py: Python<'_>, name: &str, sort: &PySort) -> PyTerm {
    PyTerm(with_store(py, |store| store.terms.constant(name, sort.0)))
}

/// A constant that is true or false.
#[pyfunction(name = "Bool")]
pub(crate) fn bool_constant(py: Python<'_>, name: &str) -> PyTerm {
    constant(py, name, &bool_sort())
}

/// An integer of any size.
#[pyfunction(name = "Int")]
pub(crate) fn int(py: Python<'_>, name: &str) -> PyTerm {
    constant(py, name, &int_sort())
}

/// A real number.
#[pyfunction(name = "Real")]
pub(crate) fn real(py: Python<'_>, name: &str) -> PyTerm {
    constant(py, name, &real_sort())
}

/// A constant with this many bits.
#[pyfunction(name = "BitVec")]
pub(crate) fn bit_vec(py: Python<'_>, name: &str, width: u32) -> PyResult<PyTerm> {
    Ok(constant(py, name, &bit_vec_sort(py, width)?))
}

/// An array, such as the memory of a machine. `a[i]` is its element at an index, and
/// `a.store(i, value)` is the same array with another element there.
#[pyfunction(name = "Array")]
pub(crate) fn array(py: Python<'_>, name: &str, index: &PySort, element: &PySort) -> PyTerm {
    constant(py, name, &array_sort(py, index, element))
}

/// The array of this sort that has the same element everywhere.
#[pyfunction(name = "ConstArray")]
pub(crate) fn const_array(py: Python<'_>, sort: &PySort, element: Arg) -> PyResult<PyTerm> {
    with_store(py, |store| {
        let terms = &mut store.terms;
        let SortKind::Array { element: held, .. } = *terms.sort_kind(sort.0) else {
            let message = format!("{} isn't a sort of arrays", terms.show_sort(sort.0));
            return Err(PyTypeError::new_err(message));
        };
        let element = fit(terms, &[element], &[Some(held)])?;
        let array = terms.add(Op::ConstArray, &[sort.0.index()], &element);
        array.map(PyTerm).map_err(PyTypeError::new_err)
    })
}

/// `True` or `False` as a term.
#[pyfunction(name = "BoolVal")]
pub(crate) fn bool_value(py: Python<'_>, value: bool) -> PyTerm {
    PyTerm(with_store(py, |store| store.terms.bool(value)))
}

/// A number as a term with this many bits.
#[pyfunction(name = "BitVecVal")]
pub(crate) fn bit_vec_value(py: Python<'_>, value: Arg, width: u32) -> PyResult<PyTerm> {
    number(py, value, bit_vec_sort(py, width)?)
}

/// An integer as a term.
#[pyfunction(name = "IntVal")]
pub(crate) fn int_value(py: Python<'_>, value: Arg) -> PyResult<PyTerm> {
    number(py, value, int_sort())
}

/// An `int` or a `Fraction` as a real number.
#[pyfunction(name = "RealVal")]
pub(crate) fn real_value(py: Python<'_>, value: Arg) -> PyResult<PyTerm> {
    number(py, value, real_sort())
}

fn number(py: Python<'_>, value: Arg, sort: PySort) -> PyResult<PyTerm> {
    let value = match value {
        // Python takes truth values for numbers.
        Arg::Bool(value) => Arg::Number(Rational::from(i64::from(value))),
        Arg::Term(_) => return Err(PyTypeError::new_err("this is a term already")),
        value => value,
    };
    let fitted = with_store(py, |store| fit(&mut store.terms, &[value], &[Some(sort.0)]))?;
    Ok(PyTerm(fitted[0]))
}

/// Whether all of these are true.
#[pyfunction(name = "And", signature = (*formulas))]
pub(crate) fn and(py: Python<'_>, formulas: Vec<Arg>) -> PyResult<PyTerm> {
    join(py, Op::And, &formulas)
}

/// Whether at least one of these is true.
#[pyfunction(name = "Or", signature = (*formulas))]
pub(crate) fn or(py: Python<'_>, formulas: Vec<Arg>) -> PyResult<PyTerm> {
    join(py, Op::Or, &formulas)
}

/// None of the formulas and a single one have a meaning too.
fn join(py: Python<'_>, op: Op, formulas: &[Arg]) -> PyResult<PyTerm> {
    if formulas.is_empty() {
        return Ok(bool_value(py, op == Op::And));
    }
    let joined = build(py, op, &[], formulas)?;
    Ok(with_store(py, |store| match *store.terms.args(joined.0) {
        [only] => PyTerm(only),
        _ => joined,
    }))
}

/// The opposite of a formula, like `~formula`.
#[pyfunction(name = "Not")]
pub(crate) fn not(py: Python<'_>, formula: Arg) -> PyResult<PyTerm> {
    build(py, Op::Not, &[], &[formula])
}

/// Whether exactly one of the two is true, like `a ^ b`.
#[pyfunction(name = "Xor")]
pub(crate) fn xor(py: Python<'_>, a: Arg, b: Arg) -> PyResult<PyTerm> {
    build(py, Op::Xor, &[], &[a, b])
}

/// Whether `b` is true wherever `a` is.
#[pyfunction(name = "Implies")]
pub(crate) fn implies(py: Python<'_>, a: Arg, b: Arg) -> PyResult<PyTerm> {
    build(py, Op::Implies, &[], &[a, b])
}

/// `then` if the condition is true, and `other` if not.
#[pyfunction(name = "If")]
pub(crate) fn ite(py: Python<'_>, condition: Arg, then: Arg, other: Arg) -> PyResult<PyTerm> {
    build(py, Op::Ite, &[], &[condition, then, other])
}

/// Whether no two of these are equal.
#[pyfunction(name = "Distinct", signature = (*terms))]
pub(crate) fn distinct(py: Python<'_>, terms: Vec<Arg>) -> PyResult<PyTerm> {
    if terms.len() < 2 { Ok(bool_value(py, true)) } else { build(py, Op::Distinct, &[], &terms) }
}

/// The bits of these numbers side by side. The first one has the highest bits.
#[pyfunction(name = "Concat", signature = (*terms))]
pub(crate) fn concat(py: Python<'_>, terms: Vec<Arg>) -> PyResult<PyTerm> {
    build(py, Op::Concat, &[], &terms)
}

/// One term or several.
#[derive(FromPyObject)]
pub(crate) enum OneOrMore<'py> {
    #[pyo3(transparent)]
    One(PyRef<'py, PyTerm>),
    #[pyo3(transparent)]
    Several(Vec<PyRef<'py, PyTerm>>),
}

impl OneOrMore<'_> {
    fn list(&self) -> Vec<Term> {
        match self {
            OneOrMore::One(term) => vec![term.0],
            OneOrMore::Several(terms) => terms.iter().map(|term| term.0).collect(),
        }
    }
}

/// Whether a formula is true for all values of these constants, as in
/// `ForAll([x, y], f(x) + y > x)`. The solver tries the values that it needs. `patterns` tell it
/// which: `patterns=[f(x)]` stands for every `x` that `f` is applied to. A pattern can also be a
/// list of terms that all have to be there.
#[pyfunction(name = "ForAll", signature = (variables, body, *, patterns = Vec::new()))]
pub(crate) fn for_all(
    py: Python<'_>,
    variables: OneOrMore<'_>,
    body: Arg,
    patterns: Vec<OneOrMore<'_>>,
) -> PyResult<PyTerm> {
    quantify(py, Op::Forall, &variables, body, &patterns)
}

/// Whether there are values for these constants that make a formula true. See `ForAll`.
#[pyfunction(name = "Exists", signature = (variables, body, *, patterns = Vec::new()))]
pub(crate) fn exists(
    py: Python<'_>,
    variables: OneOrMore<'_>,
    body: Arg,
    patterns: Vec<OneOrMore<'_>>,
) -> PyResult<PyTerm> {
    quantify(py, Op::Exists, &variables, body, &patterns)
}

fn quantify(
    py: Python<'_>,
    op: Op,
    variables: &OneOrMore<'_>,
    body: Arg,
    patterns: &[OneOrMore<'_>],
) -> PyResult<PyTerm> {
    with_store(py, |store| {
        let terms = &mut store.terms;
        let body = fit(terms, &[body], &[Some(Sort::BOOL)])?[0];
        let patterns = patterns.iter().map(|pattern| terms.add(Op::Pattern, &[], &pattern.list()));
        let patterns = patterns.collect::<Result<Vec<Term>, String>>();
        let patterns = patterns.map_err(PyTypeError::new_err)?;
        terms
            .quantify(op, &variables.list(), body, &patterns)
            .map(PyTerm)
            .map_err(PyTypeError::new_err)
    })
}

/// Apply any operator by its name in SMT-LIB, such as `apply("bvuaddo", x, y)`. The numbers
/// that belong to the operator are `params`, as in `apply("repeat", x, params=[2])`.
#[pyfunction(signature = (name, *args, params = Vec::new()))]
pub(crate) fn apply(
    py: Python<'_>,
    name: &str,
    args: Vec<Arg>,
    params: Vec<u32>,
) -> PyResult<PyTerm> {
    // A `#` is in front of names that SMT-LIB doesn't have.
    let is_known = |op: &Op| *op == Op::Pattern || !name.starts_with('#') && !op.is_for_proofs();
    match Op::from_name(name).filter(is_known) {
        Some(op) => build(py, op, &params, &args),
        None => Err(PyValueError::new_err(format!(
            "SMT-LIB has no operator {name:?} that is supported"
        ))),
    }
}

/// Read the formulas that an SMT-LIB text asserts. That builds a large formula in one call.
/// A name in the text means the same constant as in Python, if the sort is the same.
#[pyfunction]
pub(crate) fn parse(py: Python<'_>, text: &str) -> PyResult<Vec<PyTerm>> {
    let formulas = py.detach(|| with_store_detached(|store| read(&mut store.terms, text)));
    Ok(formulas?.into_iter().map(PyTerm).collect())
}

fn read(terms: &mut Terms, text: &str) -> PyResult<Vec<Term>> {
    let (mut reader, mut script) = (Reader::new(text.as_bytes()), Script::new());
    let mut formulas = Vec::new();
    while let Some(chunk) = reader.next_chunk()? {
        let command = script.command(terms, &chunk);
        match command.map_err(|error| PyValueError::new_err(error.to_string()))? {
            Command::Assert { formula, .. } => formulas.push(formula),
            Command::Declare(_) | Command::Done | Command::SetLogic(_) => {}
            _ => {
                let error = chunk.error(
                    "only declarations, definitions and assertions can be \
                    read here. Ask questions with a Solver"
                        .into(),
                );
                return Err(PyValueError::new_err(error.to_string()));
            }
        }
    }
    Ok(formulas)
}

/// The simplest form of a term that the rewrite rules find. Both are equal in every model.
#[pyfunction]
pub(crate) fn simplify(py: Python<'_>, term: &PyTerm) -> PyTerm {
    let root = term.0;
    let rewrite = |Store { terms, rewriter }: &mut Store| rewriter.rewrite(terms, root);
    PyTerm(py.detach(|| with_store_detached(rewrite)))
}

/// Replace terms by others of the same sort, wherever they occur.
#[pyfunction]
pub(crate) fn substitute(
    py: Python<'_>,
    term: &PyTerm,
    replaced: Vec<(PyRef<'_, PyTerm>, Arg)>,
) -> PyResult<PyTerm> {
    let (old, new): (Vec<Term>, Vec<Arg>) =
        replaced.into_iter().map(|(old, new)| (old.0, new)).unzip();
    with_store(py, |store| {
        let terms = &mut store.terms;
        let sorts: Vec<Option<Sort>> = old.iter().map(|&term| Some(terms.sort(term))).collect();
        let new = fit(terms, &new, &sorts)?;
        if let Some((old, new)) =
            old.iter().zip(&new).find(|(a, b)| terms.sort(**a) != terms.sort(**b))
        {
            let [old, new] = [old, new].map(|&term| terms.show_sort(terms.sort(term)));
            let message = format!("a term of sort {new} can't replace one of sort {old}");
            return Err(PyTypeError::new_err(message));
        }
        let replaced: FxHashMap<Term, Term> = old.into_iter().zip(new).collect();
        Ok(PyTerm(terms.substitute(term.0, &replaced)))
    })
}
