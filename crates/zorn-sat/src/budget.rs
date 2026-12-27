//! Limits on a question: steps, time, memory, and a way to stop it from outside.

use std::sync::Arc;
use std::time::Instant;

/// Why work stopped before there was an answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stop {
    /// The step limit was reached.
    Steps,
    /// The time limit was reached.
    Time,
    /// The memory limit was reached.
    Memory,
    /// The [`Interrupt`] said so.
    Cancelled,
}

/// Tells whether to stop, for a reason that has nothing to do with the work, such as a flag
/// that another thread has set.
pub type Interrupt = Arc<dyn Fn() -> bool + Send + Sync>;

/// The clock is only read once in this many steps, because reading it is slow.
const STEPS_BETWEEN_CHECKS: u64 = 20_000;

/// What a question may still use.
///
/// A step is roughly one access to main memory. Steps are counted and never
/// timed, so the same limit stops the same question at the same place.
#[derive(Clone, Default)]
pub struct Budget {
    steps: u64,
    max_steps: Option<u64>,
    deadline: Option<Instant>,
    max_bytes: Option<usize>,
    bytes_elsewhere: usize,
    interrupt: Option<Interrupt>,
    next_check: u64,
}

impl Budget {
    /// No limits.
    pub fn unlimited() -> Budget {
        Budget::default()
    }

    /// Stop after this many steps.
    pub fn with_steps(mut self, steps: u64) -> Budget {
        self.max_steps = Some(steps);
        self
    }

    /// Stop at this moment.
    pub fn with_deadline(mut self, deadline: Instant) -> Budget {
        self.deadline = Some(deadline);
        self
    }

    /// Stop when all tables together take this many bytes.
    pub fn with_bytes(mut self, bytes: usize) -> Budget {
        self.max_bytes = Some(bytes);
        self
    }

    /// Ask this function now and then, and stop if the answer is yes. The work waits for it.
    pub fn with_interrupt(mut self, interrupt: Interrupt) -> Budget {
        self.interrupt = Some(interrupt);
        self
    }

    /// How many bytes are taken by tables that the next steps don't count.
    pub fn set_bytes_elsewhere(&mut self, bytes: usize) {
        self.bytes_elsewhere = bytes;
    }

    /// The steps used so far.
    pub fn steps(&self) -> u64 {
        self.steps
    }

    /// Count steps, and say whether a limit was reached. `bytes` is only called
    /// now and then.
    pub fn spend(&mut self, steps: u64, bytes: impl FnOnce() -> usize) -> Result<(), Stop> {
        self.steps += steps;
        if self.max_steps.is_some_and(|max| self.steps > max) {
            return Err(Stop::Steps);
        }
        if self.steps < self.next_check {
            return Ok(());
        }
        self.next_check = self.steps + STEPS_BETWEEN_CHECKS;
        if self.interrupt.as_ref().is_some_and(|interrupt| interrupt()) {
            Err(Stop::Cancelled)
        } else if self.deadline.is_some_and(|deadline| Instant::now() >= deadline) {
            Err(Stop::Time)
        } else if self.max_bytes.is_some_and(|max| self.bytes_elsewhere + bytes() > max) {
            Err(Stop::Memory)
        } else {
            Ok(())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    #[test]
    fn each_limit_stops_with_its_own_reason() {
        let mut steps = Budget::unlimited().with_steps(10);
        assert_eq!(steps.spend(10, || 0), Ok(()));
        assert_eq!(steps.spend(1, || 0), Err(Stop::Steps));

        let past = Instant::now() - Duration::from_millis(1);
        assert_eq!(Budget::unlimited().with_deadline(past).spend(1, || 0), Err(Stop::Time));
        let mut bytes = Budget::unlimited().with_bytes(5);
        bytes.set_bytes_elsewhere(4);
        assert_eq!(bytes.spend(1, || 2), Err(Stop::Memory));

        let mut interrupted = Budget::unlimited().with_interrupt(Arc::new(|| true));
        assert_eq!(interrupted.spend(1, || 0), Err(Stop::Cancelled));
    }
}
