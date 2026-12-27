//! Leaving out arguments that make no difference.
//!
//! A program's state has parts that a check doesn't depend on. There are two reasons why one can
//! be left out:
//!
//! - It's unused: the clauses pass it on, and nothing ever looks at it. That is the slicing of
//!   Weiser, "Program Slicing", ICSE 1981.
//! - It's free: the predicate holds for any value, if it holds for one, because each clause that
//!   gives it has a variable there and doesn't say anything about that.

use rustc_hash::FxHashSet;
use zorn_term::{Term, Terms};

use crate::clauses::{Atom, Clause, System};
use crate::project::{constants, is_constant};

/// The number of a predicate, and which of its arguments.
pub(crate) type Place = (usize, usize);

impl System {
    /// Leave out all arguments that make no difference.
    pub(crate) fn slice(&mut self, terms: &Terms) {
        let inside: Vec<FxHashSet<Term>> =
            self.clauses.iter().map(|clause| constants(terms, &clause.constraint)).collect();
        self.free = self.free_places(terms, &inside);
        let free = std::mem::take(&mut self.free);
        self.keep_places(|place| !free.contains(place));
        self.free = free;
        self.keep_used(terms, &inside);
    }

    /// Of the arguments that are left, keep those that a clause uses.
    fn keep_used(&mut self, terms: &Terms, inside: &[FxHashSet<Term>]) {
        let mut used = FxHashSet::default();
        loop {
            let before = used.len();
            for (clause, inside) in self.clauses.iter().zip(inside) {
                clause.add_used(terms, inside.clone(), &mut used);
            }
            if used.len() == before {
                break;
            }
        }
        self.keep_places(|place| used.contains(place));
    }

    fn keep_places(&mut self, is_kept: impl Fn(&Place) -> bool) {
        let keep = |list: &mut Vec<Term>, predicate: usize| {
            let mut places = 0..;
            list.retain(|_| places.next().is_some_and(|place| is_kept(&(predicate, place))));
        };
        for (number, predicate) in self.predicates.iter_mut().enumerate() {
            keep(&mut predicate.places, number);
        }
        for clause in &mut self.clauses {
            for atom in clause.body.iter_mut().chain([&mut clause.head]) {
                keep(&mut atom.args, atom.predicate);
            }
        }
    }

    fn free_places(&self, terms: &Terms, inside: &[FxHashSet<Term>]) -> FxHashSet<Place> {
        let all = self.predicates.iter().enumerate();
        let mut free: FxHashSet<Place> = all
            .flat_map(|(number, one)| (0..one.places.len()).map(move |place| (number, place)))
            .collect();
        loop {
            let before = free.len();
            for (clause, inside) in self.clauses.iter().zip(inside) {
                clause.remove_bound(terms, inside.clone(), &mut free);
            }
            if free.len() == before {
                return free;
            }
        }
    }
}

impl Clause {
    /// Add the arguments of the body that make a difference for this clause: those that aren't
    /// just a variable, and the variables that occur anywhere else, apart from arguments of the
    /// head that make no difference.
    fn add_used(&self, terms: &Terms, mut needed: FxHashSet<Term>, used: &mut FxHashSet<Place>) {
        let body: Vec<(Place, Term)> = self.body.iter().flat_map(places).collect();
        let head = places(&self.head).filter(|(place, _)| used.contains(place));
        let others = body.iter().copied().filter(|&(_, arg)| !is_constant(terms, arg));
        let roots: Vec<Term> = head.chain(others).map(|(_, arg)| arg).collect();
        needed.extend(constants(terms, &roots));
        needed.extend(repeated(body.iter().map(|&(_, arg)| arg)));
        let is_used = |arg| !is_constant(terms, arg) || needed.contains(&arg);
        used.extend(body.into_iter().filter(|&(_, arg)| is_used(arg)).map(|(place, _)| place));
    }

    /// Remove the arguments of the head that this clause says something about.
    fn remove_bound(&self, terms: &Terms, mut bound: FxHashSet<Term>, free: &mut FxHashSet<Place>) {
        let body = self.body.iter().flat_map(places).filter(|(place, _)| !free.contains(place));
        let head: Vec<(Place, Term)> = places(&self.head).collect();
        let others = head.iter().copied().filter(|&(_, arg)| !is_constant(terms, arg));
        let roots: Vec<Term> = body.chain(others).map(|(_, arg)| arg).collect();
        bound.extend(constants(terms, &roots));
        bound.extend(repeated(head.iter().map(|&(_, arg)| arg)));
        let is_bound = |arg| !is_constant(terms, arg) || bound.contains(&arg);
        head.iter()
            .filter(|&&(_, arg)| is_bound(arg))
            .for_each(|(place, _)| _ = free.remove(place));
    }
}

/// The arguments of an atom with their places.
fn places(atom: &Atom) -> impl Iterator<Item = (Place, Term)> + '_ {
    atom.args.iter().enumerate().map(|(place, &arg)| ((atom.predicate, place), arg))
}

/// The terms that occur more than once.
fn repeated(args: impl Iterator<Item = Term>) -> Vec<Term> {
    let mut seen = FxHashSet::default();
    args.filter(|&arg| !seen.insert(arg)).collect()
}
