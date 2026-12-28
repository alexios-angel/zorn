//! Solvers, and questions that let other threads run.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use pyo3::exceptions::{PyRuntimeError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::PyTuple;
use rustc_hash::FxHashMap;
use zorn_horn::{Definition, Instance, Outcome as HornOutcome};
use zorn_opt::{Goal, Optimizer, Optimum, Priority};
use zorn_solver::{Answer, Limits, Reason, Solver};
use zorn_term::{Copies, Function, FunctionValue, Model, Rational, Sort, Term, default_value};

use crate::answer::{Outcome, PyAnswer};
use crate::number;
use crate::store::{with_store, with_store_detached};
use crate::term::{Arg, PyTerm, fit};

/// Formulas that have to be true together, and questions about them.
///
/// The limits hold for each question. If one takes long, so many `threads` work on it together.
/// The same number always leads to the same answer.
///
/// `cores` makes the answer `unsat` tell which formulas
/// contradict each other, which costs some speed.
///
/// With goals, the model is the best one. If there are many, `priority` says what counts:
/// "lex" makes an earlier goal worth more than all later ones, "box" finds the optimum of each
/// one alone, and with "pareto" each question gives another good compromise until the answer is
/// `unsat`.
///
/// With `horn`, the formulas are Horn clauses about unknown predicates, which describe loops and
/// recursive functions. The answer is `sat` if the predicates can have a meaning that makes all
/// clauses true.
#[pyclass(frozen, name = "Solver", module = "zorn")]
pub(crate) struct PySolver {
    session: Mutex<Session>,
    signals: Arc<Signals>,
    limits: Mutex<Limits>,
    has_cores: bool,
    is_horn: bool,
}

/// What a predicate means, with Python's terms.
type Meaning = (Function, Vec<Term>, Term);

/// The solver, and its formulas as Python knows them.
struct Session {
    solver: Solver,
    optimizer: Optimizer,
    /// The terms of the solver for those of Python.
    copies: Copies,
    /// What the last question about Horn clauses found.
    found: Option<HornOutcome>,
    formulas: Vec<Term>,
    /// How many formulas there were when each level was opened.
    levels: Vec<usize>,
    /// Counts the changes and questions, so that an answer knows if it is the last one.
    moment: u64,
}

/// What stops a question from outside.
#[derive(Default)]
struct Signals {
    is_cancelled: AtomicBool,
    /// What a signal raised, such as `KeyboardInterrupt`.
    raised: Mutex<Option<PyErr>>,
    last_look: Mutex<Option<Instant>>,
}

/// Python handles signals only when it is asked to. More often than this isn't needed.
const BETWEEN_LOOKS: Duration = Duration::from_millis(50);

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Signals {
    fn is_over(&self) -> bool {
        if self.is_cancelled.load(Ordering::Relaxed) {
            return true;
        }
        let now = Instant::now();
        let last = lock(&self.last_look).get_or_insert(now).to_owned();
        if now - last < BETWEEN_LOOKS {
            return false;
        }
        *lock(&self.last_look) = Some(now);
        let raised = Python::attach(|py| py.check_signals()).err();
        let is_over = raised.is_some();
        *lock(&self.raised) = raised;
        is_over
    }

    /// Do something that these signals can stop.
    fn listen<R>(&self, work: impl FnOnce() -> R) -> R {
        *lock(&self.last_look) = None;
        self.is_cancelled.store(false, Ordering::Relaxed);
        work()
    }

    /// The exception of a signal, if there was one.
    fn result(&self) -> PyResult<()> {
        lock(&self.raised).take().map_or(Ok(()), Err)
    }
}

impl Session {
    /// The solver's terms for some of Python's.
    fn copy(&mut self, terms: &[Term]) -> Vec<Term> {
        let to = self.solver.terms_mut();
        with_store_detached(|store| {
            terms.iter().map(|&term| self.copies.term(&store.terms, to, term)).collect()
        })
    }

    fn add(&mut self, formulas: Vec<Term>, has_cores: bool) {
        for (copy, formula) in self.copy(&formulas).into_iter().zip(formulas) {
            if has_cores {
                self.solver.assert_tracked(copy);
            } else {
                self.solver.assert(copy);
            }
            self.formulas.push(formula);
        }
    }

    /// The solver's model, for Python's functions. It names each function that the solver has
    /// seen, so that a missing one is one that no formula mentions.
    fn model(&self) -> Model {
        let found = match self.optimizer.goals() {
            [] => self.solver.model(),
            _ => self.optimizer.model(),
        };
        let found = found.expect("the answer is sat");
        let terms = self.solver.terms();
        let mut model = Model::default();
        let open = self.copies.functions().filter(|&(_, copy)| !terms.is_defined(copy));
        for (function, copy) in open {
            let default = || FunctionValue {
                entries: Default::default(),
                default: default_value(terms, terms.signature(copy).result),
            };
            model.set_function(function, found.function(copy).cloned().unwrap_or_else(default));
        }
        let sizes: FxHashMap<Sort, u32> = found.sizes().collect();
        for (sort, copy) in self.copies.sorts() {
            if let Some(&size) = sizes.get(&copy) {
                model.set_size(sort, size);
            }
        }
        model
    }

    /// The optima, each with the sort that says how to write it.
    fn optima(&self) -> Vec<(Optimum, Sort)> {
        let pairs = self.optimizer.goals().iter().zip(self.optimizer.optima());
        let with_sort = |(goal, optimum): (&Goal, &Optimum)| {
            let sort = match (goal, optimum) {
                (Goal::Maximize(term) | Goal::Minimize(term), _) => self.solver.terms().sort(*term),
                (Goal::Soft(_), Optimum::Number(cost)) if cost.is_integer() => Sort::INT,
                (Goal::Soft(_), _) => Sort::REAL,
            };
            (optimum.clone(), sort)
        };
        pairs.map(with_sort).collect()
    }

    fn solve(&mut self, assumptions: &[Term], limits: &Limits) -> Answer {
        match self.optimizer.goals() {
            [] => self.solver.check(assumptions, limits),
            _ => self.optimizer.check(&mut self.solver, assumptions, limits),
        }
    }

    /// Look for a meaning of the unknown predicates.
    fn solve_clauses(&mut self, assumptions: &[Term], limits: &Limits) -> Outcome {
        if !assumptions.is_empty() || !self.optimizer.goals().is_empty() {
            let what = "a question about Horn clauses with assumptions or goals";
            return Outcome::Unknown(Reason::Unsupported(what.into()).to_string());
        }
        let found = match zorn_horn::solve(&mut self.solver, limits) {
            Ok(found) => self.found.insert(found),
            Err(reason) => return Outcome::Unknown(reason.to_string()),
        };
        let HornOutcome::Unsat(instances) = found else { return Outcome::Invariants };
        let (from, mut copies) = (self.solver.terms(), self.copies.reversed());
        Outcome::Refuted(with_store_detached(|store| {
            let copy = |one: &Instance| copies.term(from, &mut store.terms, one.formula);
            instances.iter().map(copy).collect()
        }))
    }

    /// What the unknown predicates mean, after they were found.
    fn definitions(&mut self, limits: &Limits) -> Result<Vec<Meaning>, Reason> {
        let Some(HornOutcome::Sat(invariants)) = &self.found else {
            unreachable!("the last answer had invariants")
        };
        let definitions = invariants.definitions(&mut self.solver, limits)?;
        let (from, mut copies) = (self.solver.terms(), self.copies.reversed());
        Ok(with_store_detached(|store| {
            let to = &mut store.terms;
            let copy = |Definition { function, params, body }: Definition| {
                let params = params.iter().map(|&param| copies.term(from, to, param)).collect();
                (copies.function(from, to, function), params, copies.term(from, to, body))
            };
            definitions.into_iter().map(copy).collect()
        }))
    }

    /// The formulas and assumptions that contradict each other.
    fn core(&self, assumptions: &[Term]) -> Vec<Term> {
        let core = self.solver.core();
        let formulas = core.assertions.iter().map(|&number| self.formulas[number]);
        formulas.chain(core.assumptions.iter().map(|&place| assumptions[place])).collect()
    }
}

/// The limits that Python's numbers stand for.
fn limits(
    seconds: Option<f64>,
    steps: Option<u64>,
    megabytes: Option<usize>,
    threads: Option<usize>,
) -> PyResult<Limits> {
    if threads == Some(0) {
        return Err(PyValueError::new_err("at least one of the threads is needed, not 0"));
    }
    let time = seconds.map(Duration::try_from_secs_f64).transpose();
    let time = time.map_err(|error| PyValueError::new_err(format!("seconds: {error}")))?;
    Ok(Limits { steps, time, bytes: megabytes.map(|megabytes| megabytes << 20), threads })
}

impl PySolver {
    /// The session, unless another thread is using it.
    fn session(&self) -> PyResult<MutexGuard<'_, Session>> {
        self.session.try_lock().map_err(|_| {
            PyRuntimeError::new_err(
                "this solver is busy with a question in another thread. Wait for the answer, \
                 call cancel(), or use one solver for each thread",
            )
        })
    }

    fn add_goal(&self, term: &PyTerm, goal: fn(Term) -> Goal) -> PyResult<()> {
        self.change(|session| {
            let copy = session.copy(&[term.0])[0];
            session.optimizer.add(session.solver.terms(), goal(copy)).map_err(PyTypeError::new_err)
        })
    }

    fn change<R>(&self, change: impl FnOnce(&mut Session) -> PyResult<R>) -> PyResult<R> {
        let mut session = self.session()?;
        session.moment += 1;
        change(&mut session)
    }

    fn solve(&self, assumptions: &[Term]) -> PyResult<(u64, Outcome)> {
        let mut session = self.session()?;
        let session = &mut *session;
        session.moment += 1;
        let copies = session.copy(assumptions);
        let limits = *lock(&self.limits);
        if self.is_horn {
            let outcome = self.signals.listen(|| session.solve_clauses(&copies, &limits));
            return Ok((session.moment, outcome));
        }
        let answer = self.signals.listen(|| session.solve(&copies, &limits));
        let outcome = match answer {
            Answer::Sat => Outcome::Sat(Arc::new(session.model()), session.optima()),
            Answer::Unsat => Outcome::Unsat(session.core(assumptions)),
            Answer::Unknown(reason) => Outcome::Unknown(reason.to_string()),
        };
        Ok((session.moment, outcome))
    }

    /// The session, as long as it is as it was when it gave an answer.
    fn session_at(&self, moment: u64, wanted: &str) -> PyResult<MutexGuard<'_, Session>> {
        let session = self.session()?;
        if session.moment != moment {
            let message = format!(
                "the solver has changed since this answer. Ask for the {wanted} before anything else"
            );
            return Err(PyRuntimeError::new_err(message));
        }
        Ok(session)
    }

    /// What the predicates mean for an answer. The solver has to be as it was at that moment.
    pub(crate) fn definitions(&self, moment: u64) -> PyResult<Vec<Meaning>> {
        let mut session = self.session_at(moment, "invariants")?;
        let limits = *lock(&self.limits);
        let definitions = self.signals.listen(|| session.definitions(&limits));
        definitions
            .map_err(|reason| PyRuntimeError::new_err(format!("there are no invariants: {reason}")))
    }

    /// The proof for an answer. The solver has to be as it was at that moment.
    pub(crate) fn prove(&self, assumptions: &[Term], moment: u64) -> PyResult<String> {
        let mut session = self.session_at(moment, "proof")?;
        let session = &mut *session;
        if session.optimizer.has_given_all() {
            let message = "there is no proof: there are models, but the solver has given all that \
                 no other one is better than";
            return Err(PyRuntimeError::new_err(message));
        }
        let copies = session.copy(assumptions);
        let limits = *lock(&self.limits);
        let proof = self.signals.listen(|| match &session.found {
            Some(HornOutcome::Unsat(instances)) => {
                zorn_horn::prove(&mut session.solver, instances, &limits)
            }
            _ => session.solver.prove(&copies, &limits),
        });
        let proof = proof
            .map_err(|reason| PyRuntimeError::new_err(format!("there is no proof: {reason}")))?;
        Ok(proof.show(session.solver.terms()).to_string())
    }

    /// Let other threads run while this one works, and raise what a signal raised.
    pub(crate) fn detached<R: Send>(
        &self,
        py: Python<'_>,
        work: impl FnOnce() -> PyResult<R> + Send,
    ) -> PyResult<R> {
        let result = py.detach(work);
        self.signals.result().and(result)
    }
}

fn read_priority(name: &str) -> PyResult<Priority> {
    match name {
        "lex" => Ok(Priority::Lexicographic),
        "box" => Ok(Priority::Box),
        "pareto" => Ok(Priority::Pareto),
        _ => {
            let message = format!("the priority is \"lex\", \"box\" or \"pareto\", not {name:?}");
            Err(PyValueError::new_err(message))
        }
    }
}

/// The formulas that arguments stand for.
fn formulas(py: Python<'_>, args: &[Arg]) -> PyResult<Vec<Term>> {
    with_store(py, |store| {
        let terms = &mut store.terms;
        let formulas = fit(terms, args, &[])?;
        match formulas.iter().find(|&&term| !terms.is_bool(term)) {
            Some(&other) => {
                let sort = terms.show_sort(terms.sort(other));
                let message = format!("only a formula can be true, not a term of sort {sort}");
                Err(PyTypeError::new_err(message))
            }
            None => Ok(formulas),
        }
    })
}

#[pymethods]
impl PySolver {
    #[new]
    #[pyo3(signature = (*, seconds = None, steps = None, megabytes = None, threads = None, cores = false, priority = "lex", horn = false))]
    #[allow(clippy::too_many_arguments, reason = "Python passes them by name")]
    fn new(
        seconds: Option<f64>,
        steps: Option<u64>,
        megabytes: Option<usize>,
        threads: Option<usize>,
        cores: bool,
        priority: &str,
        horn: bool,
    ) -> PyResult<PySolver> {
        let mut optimizer = Optimizer::default();
        optimizer.set_priority(read_priority(priority)?);
        let limits = Mutex::new(limits(seconds, steps, megabytes, threads)?);
        let signals = Arc::<Signals>::default();
        let mut solver = Solver::new();
        solver.set_interrupt({
            let signals = Arc::clone(&signals);
            move || signals.is_over()
        });
        let session = Session {
            solver,
            optimizer,
            copies: Copies::default(),
            found: None,
            formulas: Vec::new(),
            levels: Vec::new(),
            moment: 0,
        };
        let session = Mutex::new(session);
        Ok(PySolver { session, signals, limits, has_cores: cores, is_horn: horn })
    }

    /// Change the limits for the questions from now on. One that isn't named is gone.
    #[pyo3(signature = (*, seconds = None, steps = None, megabytes = None, threads = None))]
    fn limit(
        &self,
        seconds: Option<f64>,
        steps: Option<u64>,
        megabytes: Option<usize>,
        threads: Option<usize>,
    ) -> PyResult<()> {
        *lock(&self.limits) = limits(seconds, steps, megabytes, threads)?;
        Ok(())
    }

    /// Change what counts if there are many goals.
    fn set_priority(&self, priority: &str) -> PyResult<()> {
        let priority = read_priority(priority)?;
        self.change(|session| {
            session.optimizer.set_priority(priority);
            Ok(())
        })
    }

    /// Say that these formulas are true.
    #[pyo3(name = "add", signature = (*formulas))]
    fn add(&self, py: Python<'_>, formulas: Vec<Arg>) -> PyResult<()> {
        let new = self::formulas(py, &formulas)?;
        self.detached(py, || {
            self.change(|session| {
                session.optimizer.changed();
                session.add(new, self.has_cores);
                Ok(())
            })
        })
    }

    /// Look for a model in which a number or a bit-vector is as large as possible. A
    /// bit-vector counts as unsigned.
    fn maximize(&self, term: &PyTerm) -> PyResult<()> {
        self.add_goal(term, Goal::Maximize)
    }

    /// Look for a model in which a number or a bit-vector is as small as possible.
    fn minimize(&self, term: &PyTerm) -> PyResult<()> {
        self.add_goal(term, Goal::Minimize)
    }

    /// Look for a model in which a formula is true, if possible. The weights of those that are
    /// false add up to a cost, which gets as small as possible. Formulas with the same `group`
    /// are one goal.
    #[pyo3(signature = (formula, *, weight = None, group = ""))]
    fn prefer(
        &self,
        py: Python<'_>,
        formula: Arg,
        weight: Option<Bound<'_, PyAny>>,
        group: &str,
    ) -> PyResult<()> {
        let formula = formulas(py, &[formula])?[0];
        let weight = weight.map_or(Ok(Rational::ONE), |weight| {
            number::read(weight.as_borrowed()).ok_or_else(|| {
                PyTypeError::new_err("a weight is an int or a Fraction, such as Fraction(\"0.5\")")
            })
        })?;
        self.change(|session| {
            let copy = session.copy(&[formula])[0];
            let added = session.optimizer.add_soft(session.solver.terms(), copy, weight, group);
            added.map_err(PyValueError::new_err)
        })
    }

    /// Is there a model in which all formulas and these assumptions are true? The
    /// assumptions are for this question only.
    #[pyo3(signature = (*assumptions))]
    fn check(slf: &Bound<'_, Self>, assumptions: Vec<Arg>) -> PyResult<PyAnswer> {
        let (py, this) = (slf.py(), slf.get());
        let assumptions = formulas(py, &assumptions)?;
        let (moment, outcome) = this.detached(py, || this.solve(&assumptions))?;
        Ok(PyAnswer { solver: slf.clone().unbind(), assumptions, moment, outcome })
    }

    /// Open a level. The formulas that are added from now on go when it closes.
    fn push(&self) -> PyResult<()> {
        self.change(|session| {
            session.levels.push(session.formulas.len());
            session.solver.push();
            session.optimizer.push();
            Ok(())
        })
    }

    /// Close this many levels.
    #[pyo3(signature = (count = 1))]
    fn pop(&self, count: usize) -> PyResult<()> {
        self.change(|session| {
            let open = session.levels.len();
            let Some(first) = open.checked_sub(count) else {
                let message = format!("{count} levels can't be closed, because {open} are open");
                return Err(PyValueError::new_err(message));
            };
            if let Some(&formulas) = session.levels.get(first) {
                session.formulas.truncate(formulas);
            }
            session.levels.truncate(first);
            session.solver.pop(count);
            session.optimizer.pop(count);
            Ok(())
        })
    }

    /// A level for a `with` block.
    fn scope(slf: Bound<'_, Self>) -> PyScope {
        PyScope(slf.unbind())
    }

    /// Stop the question that another thread asks at this moment. Its answer is unknown.
    fn cancel(&self) {
        // The next question clears this when it starts.
        self.signals.is_cancelled.store(true, Ordering::Relaxed);
    }

    /// The formulas that were added and not taken back.
    #[getter]
    fn formulas(&self) -> PyResult<Vec<PyTerm>> {
        Ok(self.session()?.formulas.iter().copied().map(PyTerm).collect())
    }

    /// How much work the solver has done.
    #[getter]
    fn statistics(&self) -> PyResult<std::collections::BTreeMap<&'static str, u64>> {
        Ok(self.session()?.solver.statistics().into_iter().collect())
    }
}

/// Opens a level at the start of a `with` block, and closes it at the end.
#[pyclass(frozen, name = "Scope", module = "zorn")]
pub(crate) struct PyScope(Py<PySolver>);

#[pymethods]
impl PyScope {
    fn __enter__(&self) -> PyResult<()> {
        self.0.get().push()
    }

    #[pyo3(signature = (*_exception))]
    fn __exit__(&self, _exception: &Bound<'_, PyTuple>) -> PyResult<()> {
        self.0.get().pop(1)
    }
}
