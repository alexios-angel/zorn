//! What is equal in every case of a disjunction.
//!
//! In `(or (and (= a b) (= b c)) (and (= a d) (= d c)))`, both cases make `a` equal to `c`.
//! The search would only learn that by trying both, and a chain of such formulas has twice
//! as many cases with each link. The idea is that of the static learning in cvc5
//! (`ppStaticLearn` in its theory of uninterpreted functions).

use std::collections::BTreeMap;

use zorn_term::{Op, SortKind, Term, Terms};

/// How many parts of a formula are looked at. More could only find more equations.
const MAX_PARTS: usize = 1000;

/// Equations that follow from a formula because each of its cases has them.
pub fn shared_equations(terms: &mut Terms, formula: Term) -> Vec<Term> {
    if terms.op(formula) != Op::Not || terms.op(terms.args(formula)[0]) != Op::And {
        return Vec::new();
    }
    let classes = Classes::of(terms, formula, true, &mut { MAX_PARTS });
    let is_new = |(&term, &first): (&Term, &Term)| (term != first).then_some([term, first]);
    let pairs: Vec<[Term; 2]> = classes.0.iter().filter_map(is_new).collect();
    pairs.iter().map(|pair| terms.make(Op::Eq, pair)).collect()
}

/// Classes of equal terms, as the first term in the class of each one.
#[derive(Default)]
struct Classes(BTreeMap<Term, Term>);

impl Classes {
    /// What is certainly equal if a formula has this truth value.
    fn of(terms: &Terms, formula: Term, is_true: bool, parts: &mut usize) -> Classes {
        let Some(rest) = parts.checked_sub(1) else { return Classes::default() };
        *parts = rest;
        let args = terms.args(formula);
        let mut inner = |part: &Term, is_true| Classes::of(terms, *part, is_true, parts);
        match terms.op(formula) {
            Op::Not => inner(&args[0], !is_true),
            Op::And if is_true => {
                let mut all = Classes::default();
                for part in args {
                    let classes = inner(part, true).0;
                    classes.into_iter().for_each(|(term, first)| all.join(term, first));
                }
                all
            }
            Op::And => {
                let cases = args.iter().map(|part| inner(part, false));
                cases.reduce(Classes::shared).unwrap_or_default()
            }
            Op::Eq if is_true && is_uninterpreted(terms, args[0]) => {
                let mut pair = Classes::default();
                pair.join(args[0], args[1]);
                pair
            }
            _ => Classes::default(),
        }
    }

    fn join(&mut self, a: Term, b: Term) {
        let [a, b] = [a, b].map(|term| *self.0.entry(term).or_insert(term));
        self.0.values_mut().filter(|first| **first == b).for_each(|first| *first = a);
    }

    /// The classes of terms that are together in both of these.
    fn shared(self, other: Classes) -> Classes {
        let mut firsts = BTreeMap::new();
        let class = |(&term, &first): (&Term, &Term)| {
            let other_first = *other.0.get(&term)?;
            Some((term, *firsts.entry((first, other_first)).or_insert(term)))
        };
        Classes(self.0.iter().filter_map(class).collect())
    }
}

fn is_uninterpreted(terms: &Terms, term: Term) -> bool {
    matches!(terms.sort_kind(terms.sort(term)), SortKind::Uninterpreted { .. })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The two sides of the equation that is in both of the cases, if there is one. Each
    /// case is two equations.
    fn shared(terms: &mut Terms, cases: &[[[Term; 2]; 2]]) -> Option<Vec<Term>> {
        let not = cases.iter().map(|pairs| {
            let equations = pairs.map(|pair| terms.make(Op::Eq, &pair));
            let all = terms.make(Op::And, &equations);
            terms.make(Op::Not, &[all])
        });
        let not: Vec<Term> = not.collect();
        let none = terms.make(Op::And, &not);
        let any = terms.make(Op::Not, &[none]);
        let equations = shared_equations(terms, any);
        assert!(equations.len() < 2);
        equations.first().map(|&one| terms.args(one).to_vec())
    }

    #[test]
    fn an_equation_needs_every_case() {
        let terms = &mut Terms::new();
        let sort = terms.uninterpreted_sort("U", &[]);
        let [a, b, c, d, e] = ["a", "b", "c", "d", "e"].map(|name| terms.constant(name, sort));
        let cases = [[[a, b], [c, b]], [[a, d], [d, c]], [[a, d], [d, e]]];
        assert_eq!(shared(terms, &cases[..2]), Some(vec![c, a]));
        assert_eq!(shared(terms, &[cases[0], cases[1], cases[0]]), Some(vec![c, a]));
        assert_eq!(shared(terms, &cases), None);
        assert_eq!(shared(terms, &cases[1..]), Some(vec![d, a]));
    }
}
