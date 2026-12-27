//! What each name means, and until when.

use std::rc::Rc;

use rustc_hash::FxHashMap;
use zorn_term::{Function, Sort, Term};

use crate::datatypes::{Family, Generic};

/// What a name stands for inside a term.
#[derive(Clone)]
pub(crate) enum Meaning {
    /// A declared function or constant.
    Function(Function),
    /// A term: from `let`, from `:named`, or from a definition without parameters.
    Term(Term),
    /// A definition with parameters.
    Macro(Rc<Macro>),
    /// What belongs to a datatype with parameters.
    Generic(Generic),
}

/// `(define-fun name (parameters) sort body)`
pub(crate) struct Macro {
    /// The constants that stand for the parameters in the body.
    pub(crate) params: Vec<Term>,
    pub(crate) body: Term,
}

/// What a name stands for inside a sort.
#[derive(Clone)]
pub(crate) enum SortMeaning {
    /// From `declare-sort`, with the number of sorts that it takes.
    Declared(usize),
    /// From `define-sort`.
    Defined(Rc<SortMacro>),
    /// One of the datatypes that were declared together.
    Datatype(Rc<Family>, usize),
    /// A parameter of `define-sort`.
    Given(Sort),
}

/// `(define-sort name (parameters) sort)`
pub(crate) struct SortMacro {
    pub(crate) params: Vec<String>,
    /// The definition as it was written.
    pub(crate) text: String,
}

/// Names with their meanings. A new meaning hides the one before it, until it is
/// forgotten.
#[derive(Clone)]
pub(crate) struct Names<M> {
    numbers: FxHashMap<Box<str>, u32>,
    /// The meaning of each name, by its number.
    meanings: Vec<Option<M>>,
    /// The names that got a new meaning, with the old one; oldest first.
    changes: Vec<(u32, Option<M>)>,
}

impl<M> Default for Names<M> {
    fn default() -> Names<M> {
        Names { numbers: FxHashMap::default(), meanings: Vec::new(), changes: Vec::new() }
    }
}

impl<M> Names<M> {
    pub(crate) fn get(&self, name: &str) -> Option<&M> {
        self.meanings[*self.numbers.get(name)? as usize].as_ref()
    }

    pub(crate) fn add(&mut self, name: &str, meaning: M) {
        let number = match self.numbers.get(name) {
            Some(&number) => number,
            None => {
                let number = self.meanings.len() as u32;
                self.numbers.insert(name.into(), number);
                self.meanings.push(None);
                number
            }
        };
        let before = self.meanings[number as usize].replace(meaning);
        self.changes.push((number, before));
    }

    /// How many changes were made. [`Names::forget`] goes back to this point.
    pub(crate) fn len(&self) -> usize {
        self.changes.len()
    }

    /// Take back all changes after the first `len`.
    pub(crate) fn forget(&mut self, len: usize) {
        for (number, before) in self.changes.drain(len..).rev() {
            self.meanings[number as usize] = before;
        }
    }

    /// The meanings that are visible, in the order in which they were added.
    pub(crate) fn iter(&self) -> impl Iterator<Item = &M> {
        self.changes.iter().filter_map(|&(number, _)| self.meanings[number as usize].as_ref())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn old_meanings_come_back() {
        let mut names = Names::default();
        names.add("x", 1);
        let before = names.len();
        names.add("x", 2);
        names.add("y", 3);
        names.add("x", 4);
        assert_eq!((names.get("x"), names.get("y")), (Some(&4), Some(&3)));
        names.forget(before);
        assert_eq!((names.get("x"), names.get("y")), (Some(&1), None));
        assert_eq!(names.iter().collect::<Vec<_>>(), [&1]);
    }
}
