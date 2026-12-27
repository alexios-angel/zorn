//! Choosing the terms of a quantified formula that say when it is needed.

use std::collections::BTreeSet;

use rustc_hash::{FxHashMap, FxHashSet};
use zorn_term::{Op, Term, Terms};

/// Which variables a term has, and which of them a match gives a value to.
#[derive(Clone, Default)]
struct Vars {
    all: BTreeSet<Term>,
    found: BTreeSet<Term>,
}

/// The triggers of a `forall`. Each is a list of terms that have to match together, and they
/// give a value to each variable. There may be none.
pub fn triggers(terms: &Terms, quantifier: Term) -> Vec<Vec<Term>> {
    let (vars, body, patterns) = terms.quantifier(quantifier);
    let vars: BTreeSet<Term> = vars.iter().copied().collect();
    let written = patterns.iter().map(|&pattern| terms.args(pattern).to_vec());
    let written: Vec<Vec<Term>> = written.filter(|parts| fits(terms, parts, &vars)).collect();
    if !written.is_empty() {
        return written;
    }
    let (order, known) = variables(terms, &[body], &vars);
    let is_useful = |term: &Term| can_match(terms, *term) && is_found(&known[term]);
    let candidates: Vec<Term> = order.into_iter().filter(is_useful).collect();
    let full = candidates.iter().copied().filter(|term| known[term].found == vars);
    let smallest = smallest(terms, full.collect());
    if !smallest.is_empty() {
        return smallest.into_iter().map(|term| vec![term]).collect();
    }
    several(&candidates, &known, &vars).into_iter().collect()
}

/// Whether there is something to look up for a term.
pub(crate) fn can_match(terms: &Terms, term: Term) -> bool {
    match terms.op(term) {
        Op::Apply => !terms.args(term).is_empty(),
        op => op == Op::Select,
    }
}

/// Whether a match says what all variables of a term are.
fn is_found(vars: &Vars) -> bool {
    !vars.found.is_empty() && vars.found == vars.all
}

/// Whether these terms can be a trigger for the variables.
fn fits(terms: &Terms, parts: &[Term], vars: &BTreeSet<Term>) -> bool {
    let (_, known) = variables(terms, parts, vars);
    let found: BTreeSet<Term> = parts.iter().flat_map(|part| known[part].found.clone()).collect();
    parts.iter().all(|&part| can_match(terms, part)) && found == *vars
}

/// The variables in each part of some terms, and the parts themselves, arguments first.
fn variables(
    terms: &Terms,
    roots: &[Term],
    vars: &BTreeSet<Term>,
) -> (Vec<Term>, FxHashMap<Term, Vars>) {
    let (mut order, mut known) = (Vec::new(), FxHashMap::<Term, Vars>::default());
    let mut seen = FxHashSet::default();
    terms.visit(roots, |term| seen.insert(term), |term| order.push(term));
    for &term in &order {
        let args = || terms.args(term).iter().map(|arg| &known[arg]);
        // Many numbers have the same sum, so a match has to say more than that.
        let found = args().filter(|_| can_match(terms, term)).flat_map(|arg| &arg.found);
        let here = match () {
            // What is inside may depend on variables that nobody can give a value to.
            () if terms.is_quantifier(term) => {
                Vars { all: terms.args(term).iter().copied().collect(), found: BTreeSet::new() }
            }
            () if vars.contains(&term) => Vars { all: [term].into(), found: [term].into() },
            () => Vars {
                all: args().flat_map(|arg| &arg.all).copied().collect(),
                found: found.copied().collect(),
            },
        };
        known.insert(term, here);
    }
    (order, known)
}

/// Those terms that have no other one inside of them. They match most often.
fn smallest(terms: &Terms, from: Vec<Term>) -> Vec<Term> {
    let has_other = |term: Term| {
        let (mut seen, mut found) = (FxHashSet::default(), false);
        let is_new = |inner| seen.insert(inner);
        terms.visit(terms.args(term), is_new, |inner| found |= from.contains(&inner));
        found
    };
    from.iter().copied().filter(|&term| !has_other(term)).collect()
}

/// Some terms that have all variables together.
fn several(
    candidates: &[Term],
    known: &FxHashMap<Term, Vars>,
    vars: &BTreeSet<Term>,
) -> Option<Vec<Term>> {
    let (mut chosen, mut missing) = (Vec::new(), vars.clone());
    while !missing.is_empty() {
        let new = |term: &Term| known[term].found.intersection(&missing).count();
        // The first of the best ones is the smallest.
        let best = candidates.iter().copied().rev().max_by_key(new)?;
        if new(&best) == 0 {
            return None;
        }
        missing.retain(|var| !known[&best].found.contains(var));
        chosen.push(best);
    }
    Some(chosen)
}

#[cfg(test)]
mod tests {
    use super::*;
    use zorn_term::Sort;

    /// Two numbers, and functions `f` of one and `g` of two numbers.
    struct World {
        terms: Terms,
        vars: [Term; 2],
    }

    impl World {
        fn new() -> World {
            let mut terms = Terms::new();
            let vars = ["x", "y"].map(|name| terms.constant(name, Sort::INT));
            World { terms, vars }
        }

        fn apply(&mut self, name: &str, args: &[Term]) -> Term {
            let sorts = vec![Sort::INT; args.len()];
            let function = self.terms.declare(name, &sorts, Sort::INT);
            self.terms.apply(function, args).unwrap()
        }

        /// The triggers of `forall x y. a < b`, and those that were expected.
        fn compare(&mut self, sides: [Term; 2], patterns: &[Term], expected: &[&[Term]]) {
            let body = self.terms.make(Op::Lt, &sides);
            // The expected terms become patterns, so that their variables get bound too.
            let expected: Vec<Term> =
                expected.iter().map(|parts| self.terms.make(Op::Pattern, parts)).collect();
            let all = [patterns, &expected].concat();
            let forall = Op::Forall;
            let bound = self.terms.quantify(forall, &self.vars, body, &all).unwrap();
            let (vars, body, bound) = self.terms.quantifier(bound);
            let (own, expected) = bound.split_at(patterns.len());
            let expected: Vec<Vec<Term>> =
                expected.iter().map(|&pattern| self.terms.args(pattern).to_vec()).collect();
            let args = [vars, &[body], own].concat();
            let quantifier = self.terms.make_indexed(forall, &[2], &args);
            assert_eq!(triggers(&self.terms, quantifier), expected);
        }
    }

    #[test]
    fn the_smallest_terms_with_all_variables_are_chosen() {
        let mut world = World::new();
        let [x, y] = world.vars;
        let inner = world.apply("g", &[x, y]);
        let outer = world.apply("f", &[inner]);
        let other = world.apply("g", &[y, x]);
        world.compare([outer, other], &[], &[&[inner], &[other]]);
    }

    #[test]
    fn terms_can_share_the_variables() {
        let mut world = World::new();
        let [fx, fy] = world.vars.map(|var| world.apply("f", &[var]));
        world.compare([fx, fy], &[], &[&[fx, fy]]);
        // Nothing says what `y` is if only a sum has it.
        let sum = world.terms.make(Op::Add, &world.vars);
        let of_sum = world.apply("f", &[sum]);
        world.compare([fx, of_sum], &[], &[]);
    }

    #[test]
    fn written_patterns_come_first() {
        let mut world = World::new();
        let [x, y] = world.vars;
        let both = world.apply("g", &[x, y]);
        let [fx, fy] = world.vars.map(|var| world.apply("f", &[var]));
        let pattern = world.terms.make(Op::Pattern, &[fx, fy]);
        world.compare([both, x], &[pattern], &[&[fx, fy]]);
        // This one doesn't say what `y` is.
        let pattern = world.terms.make(Op::Pattern, &[fx]);
        world.compare([both, x], &[pattern], &[&[both]]);
    }
}
