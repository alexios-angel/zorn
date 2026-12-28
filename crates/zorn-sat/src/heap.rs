//! Variables ordered by a score that grows when conflicts use them.
//!
//! This is the EVSIDS heuristic of MiniSat (Eén and Sörensson, "An Extensible
//! SAT-solver", SAT 2003). It changes slowly, which suits phases with few
//! restarts, where the aim is to complete an assignment.

use crate::lit::Var;

const ABSENT: u32 = u32::MAX;
/// Scores are scaled down before they leave the range of an `f64`.
const TOO_LARGE: f64 = 1e150;
/// A bump counts this much more than one at the previous conflict.
const GROWTH: f64 = 1.0 / 0.95;

/// A binary heap that also finds the place of each variable.
#[derive(Clone)]
pub(crate) struct Heap {
    order: Vec<u32>,
    place: Vec<u32>,
    score: Vec<f64>,
    increment: f64,
}

impl Default for Heap {
    fn default() -> Heap {
        Heap { order: Vec::new(), place: Vec::new(), score: Vec::new(), increment: 1.0 }
    }
}

impl Heap {
    /// Make room for the next variable. It isn't in the heap yet.
    pub(crate) fn add_variable(&mut self) {
        self.place.push(ABSENT);
        self.score.push(0.0);
    }

    pub(crate) fn score(&self, var: Var) -> f64 {
        self.score[var.index()]
    }

    pub(crate) fn insert(&mut self, var: Var) {
        if self.place[var.index()] == ABSENT {
            self.order.push(var.index() as u32);
            self.up(self.order.len() - 1);
        }
    }

    /// A conflict used this variable.
    pub(crate) fn bump(&mut self, var: Var) {
        self.score[var.index()] += self.increment;
        if self.score[var.index()] > TOO_LARGE {
            self.rescale();
        }
        if self.place[var.index()] != ABSENT {
            self.up(self.place[var.index()] as usize);
        }
    }

    /// Make later bumps count more than earlier ones.
    pub(crate) fn next_conflict(&mut self) {
        self.increment *= GROWTH;
        if self.increment > TOO_LARGE {
            self.rescale();
        }
    }

    /// The variable with the highest score for which `free` holds. The ones
    /// before it leave the heap, and come back through [`Heap::insert`].
    pub(crate) fn highest(&mut self, free: impl Fn(Var) -> bool) -> Option<Var> {
        while let Some(&top) = self.order.first() {
            let var = Var::new(top as usize);
            if free(var) {
                return Some(var);
            }
            self.remove_top();
        }
        None
    }

    fn rescale(&mut self) {
        let largest = self.score.iter().copied().fold(self.increment, f64::max);
        self.score.iter_mut().for_each(|score| *score /= largest);
        self.increment /= largest;
    }

    fn remove_top(&mut self) {
        let top = self.order.swap_remove(0);
        self.place[top as usize] = ABSENT;
        if !self.order.is_empty() {
            self.down(0);
        }
    }

    /// Ties go to the variable with the lower number, so that the order never
    /// depends on how the heap came about.
    fn before(&self, a: u32, b: u32) -> bool {
        let (score_a, score_b) = (self.score[a as usize], self.score[b as usize]);
        score_a > score_b || (score_a == score_b && a < b)
    }

    fn up(&mut self, mut at: usize) {
        let moving = self.order[at];
        while at > 0 {
            let parent = (at - 1) / 2;
            if !self.before(moving, self.order[parent]) {
                break;
            }
            self.put(at, self.order[parent]);
            at = parent;
        }
        self.put(at, moving);
    }

    fn down(&mut self, mut at: usize) {
        let moving = self.order[at];
        loop {
            let mut child = 2 * at + 1;
            if child >= self.order.len() {
                break;
            }
            if child + 1 < self.order.len() && self.before(self.order[child + 1], self.order[child])
            {
                child += 1;
            }
            if !self.before(self.order[child], moving) {
                break;
            }
            self.put(at, self.order[child]);
            at = child;
        }
        self.put(at, moving);
    }

    fn put(&mut self, at: usize, index: u32) {
        self.order[at] = index;
        self.place[index as usize] = at as u32;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_highest_score_comes_first() {
        let mut heap = Heap::default();
        for index in 0..6 {
            heap.add_variable();
            heap.insert(Var::new(index));
        }
        heap.bump(Var::new(4));
        heap.next_conflict();
        heap.bump(Var::new(2));
        assert_eq!(heap.highest(|_| true), Some(Var::new(2)));
        assert_eq!(heap.highest(|var| var.index() != 2), Some(Var::new(4)));
        assert_eq!(heap.highest(|var| var.index() != 4), Some(Var::new(0)));
        heap.insert(Var::new(2));
        assert_eq!(heap.highest(|_| true), Some(Var::new(2)));
    }

    #[test]
    fn scores_stay_in_range() {
        let mut heap = Heap::default();
        heap.add_variable();
        heap.add_variable();
        heap.bump(Var::new(1));
        for _ in 0..20_000 {
            heap.next_conflict();
            heap.bump(Var::new(0));
        }
        assert!(heap.score(Var::new(0)).is_finite() && heap.score(Var::new(0)) > 0.0);
    }
}
