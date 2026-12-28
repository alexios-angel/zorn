//! The record of where every clause came from.
//!
//! Each derived clause names the clauses that it follows from, in the order in
//! which unit propagation uses them. That is the LRAT format, and it makes
//! checking a proof much easier than finding it (Cruz-Filipe, Heule, Hunt,
//! Kaufmann and Schneider-Kamp, "Efficient Certified RAT Verification", CADE
//! 2017).

use std::io::{self, Write};

use crate::lit::Lit;

/// Where a clause came from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Origin {
    /// It was given to [`Solver::add_clause`](crate::Solver::add_clause).
    Input,
    /// The theory gave it, as a conflict or as a reason.
    Theory,
    /// It follows from the clauses in its hints.
    Derived,
}

/// One clause of a proof.
#[derive(Clone, Copy, Debug)]
pub struct Step<'a> {
    /// The clause's number. Numbers grow from 1.
    pub id: u32,
    /// Where the clause came from.
    pub origin: Origin,
    /// The clause itself.
    pub lits: &'a [Lit],
    /// The clauses that it follows from. Assume that all of its literals are
    /// false: then each hint in turn has one literal left, and the last has none.
    pub hints: &'a [u32],
}

#[derive(Clone)]
struct Entry {
    origin: Origin,
    lits_end: usize,
    hints_end: usize,
}

/// All clauses that a solver was given or found, in order. The first has the
/// number 1.
#[derive(Clone, Default)]
pub struct Proof {
    entries: Vec<Entry>,
    lits: Vec<Lit>,
    hints: Vec<u32>,
}

impl Proof {
    pub(crate) fn add(&mut self, id: u32, origin: Origin, lits: &[Lit], hints: &[u32]) {
        self.lits.extend_from_slice(lits);
        self.hints.extend_from_slice(hints);
        let (lits_end, hints_end) = (self.lits.len(), self.hints.len());
        self.entries.push(Entry { origin, lits_end, hints_end });
        assert_eq!(self.entries.len(), id as usize, "every clause has to be recorded");
    }

    /// The step that gave the clause with this number.
    pub fn step(&self, id: u32) -> Step<'_> {
        let index = id as usize - 1;
        let entry = &self.entries[index];
        let (lits_start, hints_start) = match index.checked_sub(1) {
            Some(before) => (self.entries[before].lits_end, self.entries[before].hints_end),
            None => (0, 0),
        };
        Step {
            id,
            origin: entry.origin,
            lits: &self.lits[lits_start..entry.lits_end],
            hints: &self.hints[hints_start..entry.hints_end],
        }
    }

    /// The steps that this clause depends on and its own step, in order.
    pub fn needed_for(&self, id: u32) -> Vec<Step<'_>> {
        let mut needed = vec![false; id as usize + 1];
        needed[id as usize] = true;
        for id in (1..=id).rev().filter(|&id| self.step(id).origin == Origin::Derived) {
            if needed[id as usize] {
                self.step(id).hints.iter().for_each(|&hint| needed[hint as usize] = true);
            }
        }
        (1..=id).filter(|&id| needed[id as usize]).map(|id| self.step(id)).collect()
    }

    /// Write the derivation of this clause in the LRAT format, which numbers the
    /// clauses of the input first.
    pub fn write_lrat(&self, id: u32, out: &mut impl Write) -> io::Result<()> {
        let is_input = |entry: &&Entry| entry.origin == Origin::Input;
        let mut inputs = 0;
        let mut derived = self.entries.iter().filter(is_input).count();
        let numbers: Vec<usize> = (self.entries.iter())
            .map(|entry| {
                let counter = if is_input(&entry) { &mut inputs } else { &mut derived };
                *counter += 1;
                *counter
            })
            .collect();
        let number = |id: u32| numbers[id as usize - 1];
        for step in self.needed_for(id).iter().filter(|step| step.origin != Origin::Input) {
            write!(out, "{}", number(step.id))?;
            step.lits.iter().try_for_each(|lit| write!(out, " {}", lit.to_dimacs()))?;
            write!(out, " 0")?;
            step.hints.iter().try_for_each(|&hint| write!(out, " {}", number(hint)))?;
            writeln!(out, " 0")?;
        }
        Ok(())
    }

    pub(crate) fn bytes(&self) -> usize {
        self.entries.capacity() * size_of::<Entry>()
            + self.lits.capacity() * size_of::<Lit>()
            + self.hints.capacity() * size_of::<u32>()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lit::Var;
    use crate::solver::Solver;

    #[test]
    fn only_needed_steps_are_written_and_inputs_come_first() {
        let (a, b) = (Var::new(0).positive(), Var::new(1).positive());
        let mut proof = Proof::default();
        proof.add(1, Origin::Input, &[a, b], &[]);
        proof.add(2, Origin::Derived, &[a, b, a], &[1]);
        proof.add(3, Origin::Input, &[!a, b], &[]);
        proof.add(4, Origin::Derived, &[b], &[1, 3]);
        assert_eq!((proof.step(4).lits, proof.step(4).hints), (&[b][..], &[1, 3][..]));
        let mut text = Vec::new();
        proof.write_lrat(4, &mut text).unwrap();
        assert_eq!(String::from_utf8(text).unwrap(), "4 2 0 1 2 0\n");
    }

    #[test]
    fn a_theory_clause_has_each_literal_once() {
        let mut solver = Solver::new();
        solver.record_proof();
        let [a, b] = [0, 1].map(|_| solver.new_var().positive());
        solver.add_theory_clause(&[b, !a, b]);
        assert_eq!(solver.proof().unwrap().step(1).lits, [!a, b]);
    }
}
