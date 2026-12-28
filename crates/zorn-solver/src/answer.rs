//! Questions' limits and answers.

use std::fmt;
use std::time::{Duration, Instant};

use zorn_sat::{Budget, Stop};

/// How much one question may use. Without a value, there is no limit.
#[derive(Clone, Copy, Default, Debug)]
pub struct Limits {
    /// Steps are counted, not timed: the same limit always stops at the same place.
    pub steps: Option<u64>,
    /// Time on the clock.
    pub time: Option<Duration>,
    /// Memory for the solver's tables. That is most of what the process uses.
    pub bytes: Option<usize>,
    /// How many threads may work on one question, if it takes long. Without a value, that is
    /// one. The same number always leads to the same answer.
    pub threads: Option<usize>,
}

impl Limits {
    /// The limits for work that starts now.
    pub fn budget(&self) -> Budget {
        let mut budget = Budget::unlimited().with_threads(self.threads.unwrap_or(1));
        if let Some(steps) = self.steps {
            budget = budget.with_steps(steps);
        }
        if let Some(deadline) = self.time.and_then(|time| Instant::now().checked_add(time)) {
            budget = budget.with_deadline(deadline);
        }
        if let Some(bytes) = self.bytes {
            budget = budget.with_bytes(bytes);
        }
        budget
    }
}

/// The answer to a question.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Answer {
    /// There is a model, and it was checked.
    Sat,
    /// There is no model.
    Unsat,
    /// There is no answer, for this reason.
    Unknown(Reason),
}

/// Why a question has no answer.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Reason {
    /// A limit was reached, or the question was cancelled.
    Stopped(Stop),
    /// The formula uses something that isn't supported.
    Unsupported(String),
    /// The assertion with this number is false in the model that was found. That is
    /// a fault in the solver, and this keeps it from giving a wrong answer.
    WrongModel(usize),
    /// A model makes an instance of a quantifier false that it has to make true. That is a
    /// fault in the solver too.
    WrongInstance,
    /// There is no proof, because there is a model. The answer that said otherwise was
    /// wrong, which is a fault in the solver.
    WrongUnsat,
}

impl From<Stop> for Reason {
    fn from(stop: Stop) -> Reason {
        Reason::Stopped(stop)
    }
}

impl fmt::Display for Reason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Reason::Stopped(Stop::Steps) => write!(f, "the step limit was reached"),
            Reason::Stopped(Stop::Time) => write!(f, "timeout"),
            Reason::Stopped(Stop::Memory) => write!(f, "the memory limit was reached"),
            Reason::Stopped(Stop::Cancelled) => write!(f, "cancelled"),
            Reason::Stopped(Stop::Pause) => write!(f, "a pause"),
            Reason::Unsupported(what) => write!(f, "{what} isn't supported"),
            Reason::WrongModel(number) => {
                write!(f, "a fault in Zorn: assertion {number} is false in the model it found")
            }
            Reason::WrongInstance => {
                write!(
                    f,
                    "a fault in Zorn: an instance of a quantifier is false in the model it found"
                )
            }
            Reason::WrongUnsat => {
                write!(f, "a fault in Zorn: there is a model, so the answer unsat was wrong")
            }
        }
    }
}
