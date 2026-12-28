//! Variables in the order in which conflicts last used them.
//!
//! This is the "variable move to front" heuristic. It reacts fast, which suits
//! phases with many restarts (Biere and Fröhlich, "Evaluating CDCL Variable
//! Scoring Schemes", SAT 2015).

use crate::lit::Var;

const NONE: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct Link {
    older: u32,
    newer: u32,
    /// When the variable was last moved to the front.
    stamp: u64,
}

/// A linked list of variables, the most recently used one last.
#[derive(Clone)]
pub(crate) struct Queue {
    links: Vec<Link>,
    oldest: u32,
    newest: u32,
    /// No unassigned variable is newer than this one.
    search_from: u32,
    clock: u64,
}

impl Default for Queue {
    fn default() -> Queue {
        Queue { links: Vec::new(), oldest: NONE, newest: NONE, search_from: NONE, clock: 0 }
    }
}

impl Queue {
    /// Add the next variable, as the newest one.
    pub(crate) fn add_variable(&mut self) {
        let index = self.links.len() as u32;
        self.links.push(Link { older: NONE, newer: NONE, stamp: 0 });
        self.append(index);
        self.search_from = index;
    }

    /// Move a variable to the front.
    pub(crate) fn bump(&mut self, var: Var, unassigned: bool) {
        let index = var.index() as u32;
        if self.links[var.index()].newer != NONE {
            if self.search_from == index {
                self.search_from = self.links[var.index()].older;
            }
            self.remove(index);
            self.append(index);
        }
        if unassigned {
            self.search_from = index;
        }
    }

    pub(crate) fn stamp(&self, var: Var) -> u64 {
        self.links[var.index()].stamp
    }

    /// A variable lost its value, so the next search has to see it again.
    pub(crate) fn unassigned(&mut self, var: Var) {
        let known = self.search_from;
        if known == NONE || self.links[known as usize].stamp < self.stamp(var) {
            self.search_from = var.index() as u32;
        }
    }

    /// The newest variable for which `free` holds.
    pub(crate) fn newest(&mut self, free: impl Fn(Var) -> bool) -> Option<Var> {
        while self.search_from != NONE {
            let var = Var::new(self.search_from as usize);
            if free(var) {
                return Some(var);
            }
            self.search_from = self.links[self.search_from as usize].older;
        }
        None
    }

    fn append(&mut self, index: u32) {
        self.clock += 1;
        self.links[index as usize] = Link { older: self.newest, newer: NONE, stamp: self.clock };
        match self.newest {
            NONE => self.oldest = index,
            newest => self.links[newest as usize].newer = index,
        }
        self.newest = index;
    }

    fn remove(&mut self, index: u32) {
        let Link { older, newer, .. } = self.links[index as usize];
        match older {
            NONE => self.oldest = newer,
            older => self.links[older as usize].newer = newer,
        }
        match newer {
            NONE => self.newest = older,
            newer => self.links[newer as usize].older = older,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_newest_free_variable_comes_first() {
        let mut queue = Queue::default();
        (0..4).for_each(|_| queue.add_variable());
        queue.bump(Var::new(1), true);
        assert_eq!(queue.newest(|_| true), Some(Var::new(1)));
        assert_eq!(queue.newest(|var| var.index() != 1), Some(Var::new(3)));
        queue.unassigned(Var::new(1));
        assert_eq!(queue.newest(|_| true), Some(Var::new(1)));
        queue.bump(Var::new(0), false);
        queue.bump(Var::new(2), true);
        assert_eq!(queue.newest(|var| var.index() != 2), Some(Var::new(0)));
        assert_eq!(queue.newest(|_| false), None);
    }
}
