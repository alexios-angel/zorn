//! Checking lemmas about what is read from arrays.

use std::collections::{HashMap, HashSet};

use zorn_term::{Op, Term, Terms};

/// Something that is known about an array. Without a place, it is true everywhere.
type Access = (Term, Option<Term>);

/// Whether these truth values contradict what arrays are: two elements are different, but
/// arrays that must agree at one place have them there.
pub(crate) fn is_read(terms: &Terms, values: &HashMap<Term, bool>) -> bool {
    let formulas: Vec<Term> = values.keys().copied().collect();
    let mut seen = HashSet::new();
    let mut inside = Vec::new();
    terms.visit(&formulas, |term| seen.insert(term), |term| inside.push(term));
    let facts = Facts { terms, values, inside };
    let mut different = facts.equations(false);
    different.any(|[a, b]| {
        let others = facts.accesses(b);
        facts.accesses(a).iter().any(|&a| others.iter().any(|&b| facts.agree(a, b)))
    })
}

struct Facts<'a> {
    terms: &'a Terms,
    values: &'a HashMap<Term, bool>,
    /// All terms in the formulas.
    inside: Vec<Term>,
}

impl Facts<'_> {
    /// The two sides of each equation with this truth value.
    fn equations(&self, is_true: bool) -> impl Iterator<Item = [Term; 2]> {
        let with_value = self.values.iter().filter(move |&(_, &value)| value == is_true);
        with_value
            .filter(|&(&formula, _)| self.terms.op(formula) == Op::Eq)
            .filter_map(|(&formula, _)| self.terms.args(formula).try_into().ok())
    }

    fn has(&self, is_true: bool, a: Term, b: Term) -> bool {
        self.equations(is_true).any(|sides| sides == [a, b] || sides == [b, a])
    }

    /// The arrays that have this element, with its place.
    fn accesses(&self, element: Term) -> Vec<Access> {
        let mut accesses = Vec::new();
        if let (Op::Select, &[array, place]) = (self.terms.op(element), self.terms.args(element)) {
            accesses.push((array, Some(place)));
        }
        for &term in &self.inside {
            match (self.terms.op(term), self.terms.args(term)) {
                (Op::Store, &[_, place, stored]) if stored == element => {
                    accesses.push((term, Some(place)));
                }
                (Op::ConstArray, &[everywhere]) if everywhere == element => {
                    accesses.push((term, None));
                }
                _ => {}
            }
        }
        accesses
    }

    /// Whether two arrays have the same element at places that are the same.
    fn agree(&self, (a, a_place): Access, (b, b_place): Access) -> bool {
        let mut places: Vec<Term> = [a_place, b_place].into_iter().flatten().collect();
        match places[..] {
            [first, second] if first != second && !self.has(true, first, second) => false,
            // Two arrays with one element everywhere can be compared at any place.
            [] => {
                let any = self.equations(false).flatten().map(|place| vec![place]);
                any.chain([Vec::new()]).any(|places| self.is_linked(a, b, &places))
            }
            // An equation gives a place another name.
            _ => {
                let is_named = |[a, b]: &[Term; 2]| places.contains(a) || places.contains(b);
                let names: Vec<Term> = self.equations(true).filter(is_named).flatten().collect();
                places.extend(names);
                self.is_linked(a, b, &places)
            }
        }
    }

    /// Whether arrays that agree at this place, which can have two names, lead from one
    /// array to the other.
    fn is_linked(&self, from: Term, to: Term, places: &[Term]) -> bool {
        let mut links: Vec<[Term; 2]> = self.equations(true).collect();
        let inner = |&term: &Term| self.inner(term, places).map(|inner| [term, inner]);
        links.extend(self.inside.iter().filter_map(inner));
        let mut reached = HashSet::from([from]);
        let mut open = vec![from];
        while let Some(array) = open.pop() {
            let touching = links.iter().filter(|sides| sides.contains(&array));
            open.extend(touching.flatten().filter(|&&next| reached.insert(next)));
        }
        reached.contains(&to)
    }

    /// The array that a write or a choice has its element at this place from.
    fn inner(&self, array: Term, places: &[Term]) -> Option<Term> {
        match (self.terms.op(array), self.terms.args(array)) {
            (Op::Store, &[inner, written, _]) => {
                places.iter().any(|&place| self.has(false, place, written)).then_some(inner)
            }
            (Op::Ite, &[condition, then, other]) => {
                Some(if self.value(condition)? { then } else { other })
            }
            _ => None,
        }
    }

    /// The truth value of a formula, which can be a negation.
    fn value(&self, formula: Term) -> Option<bool> {
        if self.terms.op(formula) == Op::Not {
            return self.value(self.terms.args(formula)[0]).map(|value| !value);
        }
        self.values.get(&formula).copied()
    }
}
