//! The terms of all Python code.

use std::sync::{LazyLock, Mutex, PoisonError};

use pyo3::Python;
use pyo3::sync::MutexExt;
use zorn_rewrite::Rewriter;
use zorn_term::Terms;

/// The terms, and what is known about simplifying them.
#[derive(Default)]
pub(crate) struct Store {
    pub(crate) terms: Terms,
    pub(crate) rewriter: Rewriter,
}

static STORE: LazyLock<Mutex<Store>> = LazyLock::new(Mutex::default);

/// Work with the store. No Python code may run meanwhile, not even by creating an object,
/// because it could wait for the store as well.
pub(crate) fn with_store<R>(py: Python<'_>, work: impl FnOnce(&mut Store) -> R) -> R {
    work(&mut STORE.lock_py_attached(py).unwrap_or_else(PoisonError::into_inner))
}

/// The same for work that lets other Python threads run.
pub(crate) fn with_store_detached<R>(work: impl FnOnce(&mut Store) -> R) -> R {
    work(&mut STORE.lock().unwrap_or_else(PoisonError::into_inner))
}
