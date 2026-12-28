//! Limits on a question: steps, time, memory, threads, and a way to stop it from outside.

use std::mem;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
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
    /// It was time for a pause. The same question goes on from here.
    Pause,
}

/// Tells whether to stop, for a reason that has nothing to do with the work, such as a flag
/// that another thread has set.
pub type Interrupt = Arc<dyn Fn() -> bool + Send + Sync>;

/// The clock is only read once in this many steps, because reading it is slow.
const STEPS_BETWEEN_CHECKS: u64 = 20_000;

/// Without a limit on the memory, copies of the work may take this many bytes together when
/// they start.
const MAX_BYTES_OF_COPIES: usize = 2 << 30;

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
    threads: usize,
    /// The number of steps at which the search takes a pause.
    pause: Option<u64>,
    /// Among several copies of the work, the fewest steps after which one was done.
    fewest: Option<Arc<AtomicU64>>,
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

    /// Use so many threads for a question that takes long.
    pub fn with_threads(mut self, threads: usize) -> Budget {
        self.threads = threads;
        self
    }

    /// How many threads a question may use.
    pub fn threads(&self) -> usize {
        self.threads.max(1)
    }

    /// Let the search stop with [`Stop::Pause`] once so many steps are used, or don't. Returns
    /// what it was told before.
    pub fn set_pause(&mut self, steps: Option<u64>) -> Option<u64> {
        mem::replace(&mut self.pause, steps)
    }

    /// Whether it is time for the pause that [`Budget::set_pause`] asked for.
    pub fn is_pause_due(&self) -> bool {
        self.pause.is_some_and(|pause| self.steps >= pause)
    }

    /// A budget for a part of the work that may use so many steps at most.
    pub fn part(&self, steps: u64) -> Budget {
        let most = self.steps + steps;
        let max_steps = Some(self.max_steps.map_or(most, |max| max.min(most)));
        Budget { max_steps, ..self.clone() }
    }

    /// Budgets for copies of the work, one for each thread, if one copy takes this many bytes
    /// so far. They share the memory, so there can be fewer. Once a copy is [`Budget::done`],
    /// those that used more steps stop.
    pub fn split(&self, bytes: usize) -> Vec<Budget> {
        // A copy needs room to grow.
        let room = self.max_bytes.unwrap_or(MAX_BYTES_OF_COPIES) / (2 * bytes.max(1));
        let count = self.threads().min(room).max(1);
        let (is_over, fewest) = (Arc::new(AtomicBool::new(false)), Arc::new(u64::MAX.into()));
        let copy = |number| Budget {
            threads: 1,
            max_bytes: self.max_bytes.map(|bytes| bytes / count),
            interrupt: Some(self.shared_interrupt(number, Arc::clone(&is_over))),
            fewest: Some(Arc::clone(&fewest)),
            ..self.clone()
        };
        (0..count).map(copy).collect()
    }

    /// Only the first copy asks the interrupt, and tells the others. It stays on the thread of
    /// the question, which can be the only one that hears of a signal.
    fn shared_interrupt(&self, number: usize, is_over: Arc<AtomicBool>) -> Interrupt {
        match self.interrupt.clone().filter(|_| number == 0) {
            Some(interrupt) => Arc::new(move || {
                is_over.fetch_or(interrupt(), Ordering::Relaxed);
                is_over.load(Ordering::Relaxed)
            }),
            None => Arc::new(move || is_over.load(Ordering::Relaxed)),
        }
    }

    /// This copy of the work is done, after the steps that it used.
    pub fn done(&self) {
        if let Some(fewest) = &self.fewest {
            fewest.fetch_min(self.steps, Ordering::Relaxed);
        }
    }

    /// Count the steps that a copy or a part used.
    pub fn use_steps_of(&mut self, copy: &Budget) {
        self.steps = copy.steps;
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
        let is_late = |fewest: &Arc<AtomicU64>| fewest.load(Ordering::Relaxed) < self.steps;
        if self.interrupt.as_ref().is_some_and(|interrupt| interrupt())
            || self.fewest.as_ref().is_some_and(is_late)
        {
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

    #[test]
    fn a_pause_comes_when_enough_steps_are_used() {
        let mut budget = Budget::unlimited();
        assert_eq!(budget.set_pause(Some(15)), None);
        budget.spend(14, || 0).unwrap();
        assert!(!budget.is_pause_due());
        budget.spend(1, || 0).unwrap();
        assert!(budget.is_pause_due());
        assert_eq!(budget.set_pause(None), Some(15));
        assert!(!budget.is_pause_due());
    }

    #[test]
    fn copies_share_the_memory_and_stop_together() {
        let whole = Budget::unlimited().with_threads(4).with_bytes(100);
        assert_eq!(whole.split(1).len(), 4);
        assert_eq!(whole.split(20).len(), 2, "twenty more for each");
        assert_eq!(whole.split(1000).len(), 1);
        let mut copies = whole.split(10);
        assert_eq!(copies[1].spend(1, || 25), Ok(()));
        assert_eq!(copies[2].spend(1, || 26), Err(Stop::Memory));

        // Who is done first is a matter of steps, and not of time.
        let mut copies = whole.split(10);
        copies[0].spend(50_000, || 0).unwrap();
        copies[0].done();
        assert_eq!(copies[1].spend(50_000, || 0), Ok(()));
        copies[1].done();
        assert_eq!(copies[2].spend(50_001, || 0), Err(Stop::Cancelled));

        let mut copies = whole.with_interrupt(Arc::new(|| true)).split(10);
        assert_eq!(copies[1].spend(1, || 0), Ok(()), "the first one hasn't asked yet");
        assert_eq!(copies[0].spend(1, || 0), Err(Stop::Cancelled));
        assert_eq!(copies[2].spend(1, || 0), Err(Stop::Cancelled));
    }
}
