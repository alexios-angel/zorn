//! Equal arguments give equal results.

use std::collections::hash_map::Entry;

use rustc_hash::FxHashMap;
use zorn_term::{Evaluator, Op, Term, Terms};

use crate::Lemma;

/// Compare function applications in a model that has a value of its own for each of
/// them. Returns the pairs that have equal arguments but different results.
pub fn wrong_applications(
    terms: &Terms,
    applications: &[Term],
    values: &mut Evaluator<'_>,
) -> Vec<(Term, Term)> {
    let mut results = FxHashMap::default();
    let mut wrong = Vec::new();
    for &application in applications {
        let function = terms.function(application).expect("a function application");
        let args: Vec<_> = terms.args(application).iter().map(|&arg| values.value(arg)).collect();
        let result = values.value(application);
        match results.entry((function, args)) {
            Entry::Vacant(entry) => _ = entry.insert((application, result)),
            Entry::Occupied(entry) if entry.get().1 != result => {
                wrong.push((entry.get().0, application));
            }
            Entry::Occupied(_) => {}
        }
    }
    wrong
}

/// If the arguments of both applications are equal, then so are the results.
pub fn congruence(terms: &mut Terms, a: Term, b: Term) -> Lemma {
    let args = terms.args(a).iter().copied().zip(terms.args(b).iter().copied());
    let pairs: Vec<(Term, Term)> = args.filter(|(a, b)| a != b).collect();
    let mut lemma = Vec::new();
    for (a, b) in pairs {
        let equal = terms.make(Op::Eq, &[a, b]);
        lemma.push(terms.make(Op::Not, &[equal]));
    }
    lemma.push(terms.make(Op::Eq, &[a, b]));
    lemma
}

#[cfg(test)]
mod tests {
    use super::*;
    use zorn_term::{Bits, Model, Value};

    #[test]
    fn only_contradicting_results_give_a_lemma() {
        let mut terms = Terms::new();
        let byte = terms.bit_vec_sort(8);
        let f = terms.declare("f", &[byte, byte], byte);
        let [x, y, z] = ["x", "y", "z"].map(|name| terms.constant(name, byte));
        let [fx, fy, fz] = [x, y, z].map(|arg| terms.apply(f, &[arg, z]).unwrap());
        // `x` equals `y`, but the results don't. The result for `z` may be anything.
        let model = Model::default();
        let mut values = Evaluator::new(&terms, &model);
        for (term, number) in [(x, 1), (y, 1), (z, 2), (fx, 3), (fy, 4), (fz, 5)] {
            values.set(term, Value::Bits(Bits::new(8, number)));
        }
        let wrong = wrong_applications(&terms, &[fx, fy, fz], &mut values);
        assert_eq!(wrong, [(fx, fy)]);

        // The argument that both share isn't mentioned.
        let same_args = terms.make(Op::Eq, &[x, y]);
        let not_same = terms.make(Op::Not, &[same_args]);
        let same_results = terms.make(Op::Eq, &[fx, fy]);
        assert_eq!(congruence(&mut terms, fx, fy), [not_same, same_results]);
    }
}
