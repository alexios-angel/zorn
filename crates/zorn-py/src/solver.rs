//! Solvers, and questions that let other threads run.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use pyo3::exceptions::{PyRuntimeError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::PyTuple;
use rustc_hash::FxHashMap;
use zorn_solver::{Answer, Limits, Solver};
use zorn_term::{Copies, FunctionValue, Model, Sort, Term, default_value};

use crate::answer::{Outcome, PyAnswer};
use crate::store::{with_store, with_store_detached};
use crate::term::{Arg, PyTerm, fit};

/// Formulas that have to be true together, and questions about them.
///
/// The limits hold for each question. `cores` makes the answer `unsat` tell which formulas
/// contradict each other, which costs some speed.
#[pyclass(frozen, name = "Solver", module = "zorn")]
pub(crate) struct PySolver {
    session: Mutex<Session>,
    signals: Arc<Signals>,
    limits: Mutex<Limits>,
    has_cores: bool,
}

/// The solver, and its formulas as Python knows them.
struct Session {
    solver: Solver,
    /// The terms of the solver for those of Python.
    copies: Copies,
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
        let found = self.solver.model().expect("the answer is sat");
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

    /// The formulas and assumptions that contradict each other.
    fn core(&self, assumptions: &[Term]) -> Vec<Term> {
        let core = self.solver.core();
        let formulas = core.assertions.iter().map(|&number| self.formulas[number]);
        formulas.chain(core.assumptions.iter().map(|&place| assumptions[place])).collect()
    }
}

/// The limits that Python's numbers stand for.
fn limits(seconds: Option<f64>, steps: Option<u64>, megabytes: Option<usize>) -> PyResult<Limits> {
    let time = seconds.map(Duration::try_from_secs_f64).transpose();
    let time = time.map_err(|error| PyValueError::new_err(format!("seconds: {error}")))?;
    Ok(Limits { steps, time, bytes: megabytes.map(|megabytes| megabytes << 20) })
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
        let answer = self.signals.listen(|| session.solver.check(&copies, &limits));
        let outcome = match answer {
            Answer::Sat => Outcome::Sat(Arc::new(session.model())),
            Answer::Unsat => Outcome::Unsat(session.core(assumptions)),
            Answer::Unknown(reason) => Outcome::Unknown(reason.to_string()),
        };
        Ok((session.moment, outcome))
    }

    /// The proof for an answer. The solver has to be as it was at that moment.
    pub(crate) fn prove(&self, assumptions: &[Term], moment: u64) -> PyResult<String> {
        let mut session = self.session()?;
        if session.moment != moment {
            let message = "the solver has changed since this answer. Ask for the proof before \
                 anything else";
            return Err(PyRuntimeError::new_err(message));
        }
        let copies = session.copy(assumptions);
        let limits = *lock(&self.limits);
        let proof = self.signals.listen(|| session.solver.prove(&copies, &limits));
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
    #[pyo3(signature = (*, seconds = None, steps = None, megabytes = None, cores = false))]
    fn new(
        seconds: Option<f64>,
        steps: Option<u64>,
        megabytes: Option<usize>,
        cores: bool,
    ) -> PyResult<PySolver> {
        let limits = Mutex::new(limits(seconds, steps, megabytes)?);
        let signals = Arc::<Signals>::default();
        let mut solver = Solver::new();
        solver.set_interrupt({
            let signals = Arc::clone(&signals);
            move || signals.is_over()
        });
        let session = Session {
            solver,
            copies: Copies::default(),
            formulas: Vec::new(),
            levels: Vec::new(),
            moment: 0,
        };
        Ok(PySolver { session: Mutex::new(session), signals, limits, has_cores: cores })
    }

    /// Change the limits for the questions from now on. One that isn't named is gone.
    #[pyo3(signature = (*, seconds = None, steps = None, megabytes = None))]
    fn limit(
        &self,
        seconds: Option<f64>,
        steps: Option<u64>,
        megabytes: Option<usize>,
    ) -> PyResult<()> {
        *lock(&self.limits) = limits(seconds, steps, megabytes)?;
        Ok(())
    }

    /// Say that these formulas are true.
    #[pyo3(name = "add", signature = (*formulas))]
    fn add(&self, py: Python<'_>, formulas: Vec<Arg>) -> PyResult<()> {
        let new = self::formulas(py, &formulas)?;
        self.detached(py, || {
            self.change(|session| {
                session.add(new, self.has_cores);
                Ok(())
            })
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
