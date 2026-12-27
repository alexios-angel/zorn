//! Throwing away learned clauses that aren't useful, and freeing their memory.

use std::cmp::Reverse;

use crate::clause::ClauseRef;
use crate::lit::Lit;
use crate::solver::Solver;

/// A clause gets this mark when a conflict uses it. Each reduction lowers it.
pub(crate) const MAX_USED: u32 = 31;

impl Solver {
    /// Drop three quarters of the learned clauses that have a high glue and that
    /// weren't used lately.
    pub(crate) fn reduce(&mut self) {
        self.backtrack(0);
        self.statistics.reductions += 1;
        let (first, second) = (self.schedule.tiers[0].first, self.schedule.tiers[0].second);
        let mut candidates = Vec::new();
        let mut irredundant = 0;
        for index in 0..self.refs.len() {
            let clause = self.refs[index];
            if self.clauses.is_garbage(clause) {
                continue;
            }
            if !self.clauses.is_learned(clause) {
                irredundant += 1;
                continue;
            }
            let used = self.clauses.used(clause);
            self.clauses.set_used(clause, used.saturating_sub(1));
            let glue = self.clauses.glue(clause);
            if (glue <= first && used > 0) || (glue <= second && used >= MAX_USED - 1) {
                continue;
            }
            candidates.push(clause);
        }
        // The sort keeps the order of equals, so older clauses go first.
        candidates
            .sort_by_key(|&clause| Reverse((self.clauses.glue(clause), self.clauses.len(clause))));
        for &clause in &candidates[..candidates.len() * 3 / 4] {
            self.clauses.mark_garbage(clause);
        }
        self.collect_garbage();
        self.schedule.reduced(self.statistics.conflicts, irredundant);
    }

    /// Simplify all clauses by what is always true, and free the memory of those
    /// that are marked as garbage. Only possible on level 0.
    pub(crate) fn collect_garbage(&mut self) {
        debug_assert_eq!(self.level(), 0);
        for index in 0..self.refs.len() {
            let clause = self.refs[index];
            if !self.clauses.is_garbage(clause) {
                self.simplify_by_units(clause);
            }
        }
        self.refs.retain(|&clause| !self.clauses.is_garbage(clause));
        self.clauses.compact(&mut self.refs);
        self.rebuild_watches();
    }

    /// Drop a clause that is always true, and the literals that are always false.
    fn simplify_by_units(&mut self, clause: ClauseRef) {
        let lits = self.clauses.lits(clause);
        if lits.iter().any(|&lit| self.values[lit.index()] > 0) {
            self.clauses.mark_garbage(clause);
        } else if lits.iter().any(|&lit| self.values[lit.index()] < 0) {
            let (mut kept, mut hints) = (Vec::new(), Vec::new());
            for &lit in lits {
                match self.values[lit.index()] {
                    0 => kept.push(lit),
                    _ => hints.push(self.unit_ids[lit.var().index()]),
                }
            }
            hints.push(self.clauses.id(clause));
            if kept.len() > 1 {
                return self.replace_lits(clause, &kept, &hints);
            }
            // A theory can explain a literal by others that were false long before, and then
            // nobody notices when only this one is left.
            let id = self.derive(&kept, &hints);
            self.install(&kept, false, 0, id);
            self.clauses.mark_garbage(clause);
        }
    }

    /// Replace a clause by one with fewer literals. The caller takes care of the
    /// watches.
    pub(crate) fn replace_lits(&mut self, clause: ClauseRef, lits: &[Lit], hints: &[u32]) {
        let id = self.derive(lits, hints);
        self.clauses.lits_mut(clause)[..lits.len()].copy_from_slice(lits);
        self.clauses.shrink(clause, lits.len());
        self.clauses.set_id(clause, id);
    }

    /// Fill the watch lists again. Clauses with two literals come first in each
    /// list, because they are the fastest to look at.
    pub(crate) fn rebuild_watches(&mut self) {
        self.watches.iter_mut().for_each(Vec::clear);
        for binary in [true, false] {
            for index in 0..self.refs.len() {
                let clause = self.refs[index];
                if (self.clauses.len(clause) == 2) == binary {
                    self.watch(clause);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_late_explanation_can_leave_one_literal_or_none() {
        for (units, is_contradictory) in [(1, false), (2, true)] {
            let mut solver = Solver::new();
            let [a, b, c] = [0; 3].map(|_| solver.new_var().positive());
            solver.add_theory_clause(&[a, b]);
            for lit in &[!a, !b][..units] {
                solver.add_clause(&[*lit]);
            }
            solver.add_theory_clause(&[c, a]);
            solver.collect_garbage();
            assert_eq!(solver.contradictory, is_contradictory);
            assert!(solver.refs.is_empty() && solver.fixed(c) > 0);
        }
    }
}
