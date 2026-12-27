//! Answers and models.

use std::sync::Arc;

use num_bigint::BigInt;
use pyo3::exceptions::{PyRuntimeError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyBool, PyDict, PyString, PyTuple};
use rustc_hash::FxHashSet;
use zorn_opt::Optimum;
use zorn_smtlib::{show_model, show_rounding};
use zorn_term::{
    ArrayValue, Constructor, Evaluator, Float, Function, FunctionValue, Model, Rational, Signature,
    Sort, SortKind, Term, Terms, Value,
};

use crate::solver::PySolver;
use crate::store::with_store;
use crate::term::{PyFunction, PySort, PyTerm};
use crate::{float, number};

/// What a question led to.
pub(crate) enum Outcome {
    /// A model, and how good it is at each goal. The sort says how to write a number.
    Sat(Arc<Model>, Vec<(Optimum, Sort)>),
    /// Horn clauses that are true if their predicates mean the right things.
    Invariants,
    /// The formulas and assumptions that contradict each other.
    Unsat(Vec<Term>),
    /// Instances of Horn clauses that contradict each other.
    Refuted(Vec<Term>),
    /// The reason.
    Unknown(String),
}

/// The answer to a question: one of `sat`, `unsat` and `unknown` is true.
#[pyclass(frozen, name = "Answer", module = "zorn")]
pub(crate) struct PyAnswer {
    pub(crate) solver: Py<PySolver>,
    pub(crate) assumptions: Vec<Term>,
    pub(crate) moment: u64,
    pub(crate) outcome: Outcome,
}

impl PyAnswer {
    fn has_no<T>(&self, what: &str) -> PyResult<T> {
        let instead = match self.outcome {
            Outcome::Invariants => ". For Horn clauses there is invariants()",
            Outcome::Refuted(_) => ". For Horn clauses there are instances and proof()",
            _ => "",
        };
        Err(PyRuntimeError::new_err(format!(
            "there is no {what}: the answer is {}{instead}",
            self.__str__()
        )))
    }
}

#[pymethods]
impl PyAnswer {
    /// There is a model, and every formula was worked out in it.
    #[getter]
    fn sat(&self) -> bool {
        matches!(self.outcome, Outcome::Sat(..) | Outcome::Invariants)
    }

    /// There is no model.
    #[getter]
    fn unsat(&self) -> bool {
        matches!(self.outcome, Outcome::Unsat(_) | Outcome::Refuted(_))
    }

    /// Nobody knows, for the reason in `reason`.
    #[getter]
    fn unknown(&self) -> bool {
        matches!(self.outcome, Outcome::Unknown(_))
    }

    /// Why the answer is unknown.
    #[getter]
    fn reason(&self) -> PyResult<&str> {
        match &self.outcome {
            Outcome::Unknown(reason) => Ok(reason),
            _ => self.has_no("reason"),
        }
    }

    /// Values that make all formulas true. It stays as it is when the solver goes on.
    #[getter]
    fn model(&self) -> PyResult<PyModel> {
        match &self.outcome {
            Outcome::Sat(model, _) => Ok(PyModel(Arc::clone(model))),
            _ => self.has_no("model"),
        }
    }

    /// The best that is possible for each goal, in the order in which the goals were added.
    #[getter]
    fn optima(&self) -> PyResult<Vec<PyOptimum>> {
        match &self.outcome {
            Outcome::Sat(_, optima) => Ok(optima.iter().cloned().map(PyOptimum).collect()),
            _ => self.has_no("optimum"),
        }
    }

    /// Assumptions that contradict the formulas and each other. If the solver has `cores`,
    /// the formulas that take part are in it too.
    #[getter]
    fn core(&self) -> PyResult<Vec<PyTerm>> {
        match &self.outcome {
            Outcome::Unsat(core) => Ok(core.iter().copied().map(PyTerm).collect()),
            _ => self.has_no("core"),
        }
    }

    /// What the unknown predicates of Horn clauses mean: a `Definition` for each. All clauses
    /// were tried with these. They have to be asked for before the solver changes.
    fn invariants<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyDict>> {
        let Outcome::Invariants = self.outcome else {
            return self.has_no("invariant without horn=True");
        };
        let solver = self.solver.get();
        let definitions = solver.detached(py, || solver.definitions(self.moment))?;
        let (class, found) = (py.import("zorn")?.getattr("Definition")?, PyDict::new(py));
        for (function, params, body) in definitions {
            let params = PyTuple::new(py, params.into_iter().map(PyTerm))?;
            found.set_item(PyFunction(function), class.call1((params, PyTerm(body)))?)?;
        }
        Ok(found)
    }

    /// Instances of Horn clauses that contradict each other. Each one needs only those before it.
    #[getter]
    fn instances(&self) -> PyResult<Vec<PyTerm>> {
        match &self.outcome {
            Outcome::Refuted(instances) => Ok(instances.iter().copied().map(PyTerm).collect()),
            _ => self.has_no("instance without horn=True"),
        }
    }

    /// A proof that there is no model, in the Alethe format. It has to be asked for before
    /// the solver changes, and solves the question again in a slower way.
    fn proof(&self, py: Python<'_>) -> PyResult<String> {
        if !self.unsat() {
            return self.has_no("proof");
        }
        let solver = self.solver.get();
        solver.detached(py, || solver.prove(&self.assumptions, self.moment))
    }

    fn __str__(&self) -> String {
        match &self.outcome {
            Outcome::Sat(..) | Outcome::Invariants => "sat".into(),
            Outcome::Unsat(_) | Outcome::Refuted(_) => "unsat".into(),
            Outcome::Unknown(reason) => format!("unknown ({reason})"),
        }
    }

    fn __repr__(&self) -> String {
        self.__str__()
    }

    fn __bool__(&self) -> PyResult<bool> {
        Err(PyTypeError::new_err(
            "an answer can be sat, unsat or unknown, so it isn't true or false. Use answer.sat \
             or answer.unsat",
        ))
    }
}

/// The best that is possible for a goal.
///
/// `value` is a number, or `inf` or `-inf` if there is no end. If `reached` is false, models can
/// come as close to it as you like, but none has the value itself.
#[pyclass(frozen, name = "Optimum", module = "zorn")]
pub(crate) struct PyOptimum((Optimum, Sort));

#[pymethods]
impl PyOptimum {
    #[getter]
    fn value<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyAny>> {
        let (optimum, sort) = &self.0;
        match optimum {
            Optimum::Number(value) | Optimum::Below(value) | Optimum::Above(value) => {
                number::write(py, *sort, value)
            }
            Optimum::Bits(bits) => Ok(bits.to_biguint().into_pyobject(py)?.into_any()),
            Optimum::Infinity => Ok(f64::INFINITY.into_pyobject(py)?.into_any()),
            Optimum::MinusInfinity => Ok(f64::NEG_INFINITY.into_pyobject(py)?.into_any()),
        }
    }

    #[getter]
    fn reached(&self) -> bool {
        matches!(self.0.0, Optimum::Number(_) | Optimum::Bits(_))
    }

    fn __repr__(&self, py: Python<'_>) -> PyResult<String> {
        let value = self.value(py)?;
        Ok(format!("Optimum(value={}, reached={})", value.repr()?, value_name(self.reached())))
    }
}

fn value_name(value: bool) -> &'static str {
    if value { "True" } else { "False" }
}

/// A value for every constant, and a meaning for every function.
///
/// `model[x]` is the value of any term, and `model[f]` is a `Table` for a function. The
/// value of an array is a `Table` too. What the formulas don't mention is zero or false.
#[pyclass(frozen, name = "Model", module = "zorn")]
pub(crate) struct PyModel(Arc<Model>);

#[pymethods]
impl PyModel {
    fn __getitem__<'py>(&self, key: &Bound<'py, PyAny>) -> PyResult<Bound<'py, PyAny>> {
        let py = key.py();
        let plain = if let Ok(function) = key.cast::<PyFunction>() {
            let function = function.get().0;
            with_store(py, |store| {
                let terms = &store.terms;
                let default = || FunctionValue {
                    entries: Default::default(),
                    default: zorn_term::default_value(terms, terms.signature(function).result),
                };
                let table = self.0.function(function).cloned().unwrap_or_else(default);
                Plain::table(
                    terms,
                    &terms.signature(function).params,
                    terms.signature(function).result,
                    &table,
                )
            })
        } else if let Ok(term) = key.cast::<PyTerm>() {
            let term = term.get().0;
            refuse_quantifiers(py, term)?;
            with_store(py, |store| {
                let value = Evaluator::new(&store.terms, &self.0).value(term);
                Plain::new(&store.terms, store.terms.sort(term), &value)
            })
        } else {
            let name = key.get_type().name()?;
            let message = format!("a model has values for terms and functions, not for {name}");
            return Err(PyTypeError::new_err(message));
        };
        plain.into_python(py)
    }

    /// The functions and constants that have a meaning here, in the order of their declaration.
    #[getter]
    fn functions(&self) -> Vec<PyFunction> {
        self.0.functions().map(PyFunction).collect()
    }

    /// How many elements a declared sort has. They matter for quantified formulas.
    fn size(&self, sort: &PySort) -> u32 {
        self.0.size(sort.0)
    }

    /// The functions and constants in a term that have no meaning here, because nothing
    /// depends on them.
    fn missing(&self, py: Python<'_>, term: &PyTerm) -> Vec<PyFunction> {
        with_store(py, |store| {
            let terms = &store.terms;
            let (mut open, mut seen) = (vec![term.0], FxHashSet::from_iter([term.0]));
            let is_missing = |&function: &Function| {
                self.0.function(function).is_none() && !terms.is_defined(function)
            };
            let mut missing = Vec::new();
            while let Some(term) = open.pop() {
                missing.extend(terms.function(term).filter(is_missing));
                open.extend(terms.args(term).iter().filter(|&&arg| seen.insert(arg)));
            }
            missing.into_iter().map(PyFunction).collect()
        })
    }

    /// The same model, in which these constants are the elements with these numbers. That
    /// lets a term speak of an element that a model has made up, such as number 2 of `@A_2`.
    fn naming(
        &self,
        py: Python<'_>,
        names: Vec<(PyRef<'_, PyFunction>, u32)>,
    ) -> PyResult<PyModel> {
        let is_name = |terms: &Terms, function: Function| {
            let signature = terms.signature(function);
            let kind = terms.sort_kind(signature.result);
            signature.params.is_empty() && matches!(kind, SortKind::Uninterpreted { .. })
        };
        let mut model = Model::clone(&self.0);
        for (function, number) in names.iter().map(|(name, number)| (name.0, *number)) {
            if !with_store(py, |store| is_name(&store.terms, function)) {
                let name = PyFunction(function).name(py);
                let message = format!("{name} isn't a constant of a declared sort");
                return Err(PyTypeError::new_err(message));
            }
            let default = Value::Element(number);
            model.set_function(function, FunctionValue { entries: Default::default(), default });
        }
        Ok(PyModel(Arc::new(model)))
    }

    /// The definitions of all functions and constants, as SMT-LIB writes them.
    fn __str__(&self, py: Python<'_>) -> String {
        with_store(py, |store| show_model(&store.terms, &self.0, self.0.functions()))
    }

    fn __repr__(&self, py: Python<'_>) -> String {
        self.__str__(py)
    }
}

/// Whether a formula about all values is true can take a search of its own.
fn refuse_quantifiers(py: Python<'_>, term: Term) -> PyResult<()> {
    let has_quantifiers = with_store(py, |store| {
        let (mut seen, mut found) = (FxHashSet::default(), false);
        let terms = &store.terms;
        terms.visit(&[term], |term| seen.insert(term), |term| found |= terms.is_quantifier(term));
        found
    });
    match has_quantifiers {
        true => Err(PyValueError::new_err(
            "a model has no value for a formula with ForAll or Exists. Add the formula or its \
             opposite to the solver and ask again",
        )),
        false => Ok(()),
    }
}

/// A value that knows all that Python shows of it, so that it doesn't need the store.
enum Plain {
    Bool(bool),
    /// The sort says which kind of number Python gets.
    Number(Rational, Sort),
    Float(Float),
    /// The name of a way to round.
    Rounding(&'static str),
    /// An element of a sort of which nothing is known. Different names are different ones.
    Element(String),
    /// The name of a constructor, and its fields with their names.
    Data(String, Vec<(String, Plain)>),
    /// Arguments with their results, and the result for all others.
    Table(Vec<(Vec<Plain>, Plain)>, Box<Plain>),
}

impl Plain {
    fn new(terms: &Terms, sort: Sort, value: &Value) -> Plain {
        match (value, terms.sort_kind(sort)) {
            (Value::Bool(value), _) => Plain::Bool(*value),
            (Value::Bits(bits), _) => Plain::Number(BigInt::from(bits.to_biguint()).into(), sort),
            (Value::Number(number), _) => Plain::Number(number.clone(), sort),
            (Value::Float(float), _) => Plain::Float(float.clone()),
            (Value::Rounding(rounding), _) => Plain::Rounding(show_rounding(*rounding)),
            (Value::Element(number), SortKind::Uninterpreted { name, .. }) => {
                Plain::Element(format!("@{name}_{number}"))
            }
            (Value::Array(array), &SortKind::Array { index: place, element }) => {
                Plain::array(terms, [place, element], array)
            }
            (Value::Data(place, args), SortKind::Datatype { .. }) => {
                Plain::data(terms, &terms.constructors(sort)[*place as usize], args)
            }
            (value, kind) => unreachable!("{value:?} isn't a value of {kind:?}"),
        }
    }

    fn data(terms: &Terms, constructor: &Constructor, args: &[Value]) -> Plain {
        let field = |(&field, arg): (&Function, &Value)| {
            let Signature { name, result, .. } = terms.signature(field);
            (name.to_string(), Plain::new(terms, *result, arg))
        };
        let name = terms.signature(constructor.function).name.to_string();
        Plain::Data(name, constructor.fields.iter().zip(args).map(field).collect())
    }

    fn array(terms: &Terms, [index, element]: [Sort; 2], array: &ArrayValue) -> Plain {
        let entry = |(place, held): (&Value, &Value)| {
            (vec![Plain::new(terms, index, place)], Plain::new(terms, element, held))
        };
        let default = Plain::new(terms, element, &array.default);
        Plain::Table(array.entries.iter().map(entry).collect(), Box::new(default))
    }

    fn table(terms: &Terms, params: &[Sort], result: Sort, value: &FunctionValue) -> Plain {
        let entry = |(args, result_value): (&Vec<Value>, &Value)| {
            let args = params.iter().zip(args).map(|(&sort, arg)| Plain::new(terms, sort, arg));
            (args.collect(), Plain::new(terms, result, result_value))
        };
        let entries = value.entries.iter().map(entry).collect();
        Plain::Table(entries, Box::new(Plain::new(terms, result, &value.default)))
    }

    fn into_python(self, py: Python<'_>) -> PyResult<Bound<'_, PyAny>> {
        match self {
            Plain::Bool(value) => Ok(PyBool::new(py, value).to_owned().into_any()),
            Plain::Number(value, sort) => number::write(py, sort, &value),
            Plain::Float(float) => float::write(py, &float),
            Plain::Rounding(name) => Ok(PyString::new(py, name).into_any()),
            Plain::Element(name) => Ok(PyString::new(py, &name).into_any()),
            Plain::Data(name, args) => {
                let fields = PyDict::new(py);
                for (name, value) in args {
                    fields.set_item(name, value.into_python(py)?)?;
                }
                py.import("zorn")?.getattr("Data")?.call1((name, fields))
            }
            Plain::Table(entries, default) => {
                let known = PyDict::new(py);
                for (args, result) in entries {
                    known.set_item(Plain::key(py, args)?, result.into_python(py)?)?;
                }
                py.import("zorn")?.getattr("Table")?.call1((known, default.into_python(py)?))
            }
        }
    }

    /// A single argument stands for itself, and several ones are a tuple.
    fn key(py: Python<'_>, args: Vec<Plain>) -> PyResult<Bound<'_, PyAny>> {
        let args = args.into_iter().map(|arg| arg.into_python(py));
        let args = args.collect::<PyResult<Vec<_>>>()?;
        match &args[..] {
            [arg] => Ok(arg.clone()),
            _ => Ok(PyTuple::new(py, args)?.into_any()),
        }
    }
}
