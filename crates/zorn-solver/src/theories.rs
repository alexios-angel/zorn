//! The theories that take part in the search, seen as one.

use zorn_arith::Numbers;
use zorn_euf::Congruence;
use zorn_sat::{Budget, Halt, Lit, Theory, Var};

/// Equality and arithmetic. Neither knows about the other: they only share literals.
#[derive(Clone, Default)]
pub(crate) struct Theories {
    pub(crate) classes: Congruence,
    pub(crate) numbers: Numbers,
    /// For each variable, whether it was arithmetic that implied its value last.
    is_by_numbers: Vec<bool>,
}

impl Theories {
    pub(crate) fn bytes(&self) -> usize {
        self.classes.bytes() + self.numbers.bytes() + self.is_by_numbers.capacity()
    }

    fn note_owner(&mut self, implied: &[Lit], is_by_numbers: bool) {
        for lit in implied {
            let var = lit.var().index();
            if self.is_by_numbers.len() <= var {
                self.is_by_numbers.resize(var + 1, false);
            }
            self.is_by_numbers[var] = is_by_numbers;
        }
    }
}

impl Theory for Theories {
    fn assign(&mut self, lit: Lit, level: u32) {
        self.classes.assign(lit, level);
        self.numbers.assign(lit, level);
    }

    fn backtrack(&mut self, level: u32) {
        self.classes.backtrack(level);
        self.numbers.backtrack(level);
    }

    fn propagate(&mut self, implied: &mut Vec<Lit>, budget: &mut Budget) -> Result<(), Halt> {
        self.classes.propagate(implied, budget)?;
        self.note_owner(implied, false);
        // The search asks again after it used these, so that no literal is implied twice.
        if implied.is_empty() {
            self.numbers.propagate(implied, budget)?;
            self.note_owner(implied, true);
        }
        Ok(())
    }

    fn explain(&mut self, lit: Lit) -> Vec<Lit> {
        if self.is_by_numbers[lit.var().index()] {
            self.numbers.explain(lit)
        } else {
            self.classes.explain(lit)
        }
    }

    fn guess(&self, var: Var) -> Option<bool> {
        self.numbers.guess(var)
    }
}
