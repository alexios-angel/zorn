//! The same question with fewer predicates.
//!
//! A program has a predicate for each of its places, but only one on each loop needs a meaning
//! that is hard to find. Most others can go: the clauses that give such a predicate are put
//! into those that use it, as in Tamaki and Sato, "Unfold/Fold Transformation of Logic
//! Programs", ICLP 1984. All clauses between the same predicates become one with a choice, so
//! that branches don't multiply: Beyer et al., "Software Model Checking via Large-Block
//! Encoding", FMCAD 2009.

use std::collections::BTreeMap;

use rustc_hash::FxHashSet;
use zorn_term::{Op, Term, Terms};

use crate::clauses::{Atom, Clause, FALSE, System, VARIABLE};
use crate::search::conjunction;

/// How many terms unfolding may copy for one predicate that is used in several places.
const MAX_COPIED: usize = 3000;

/// Clauses with more atoms than this in their body aren't made.
const MAX_ATOMS: usize = 6;

impl System {
    /// The same question without the predicates that no loop needs. The others keep their
    /// numbers.
    pub(crate) fn unfolded(&self, terms: &mut Terms) -> System {
        let mut system = self.clone();
        for (number, clause) in system.clauses.iter_mut().enumerate() {
            clause.steps = vec![(number, clause.variables(terms))];
            clause.opened.clear();
        }
        system.keep_useful();
        system.slice(terms);
        system.join(terms);
        while let Some(predicate) = system.cheapest(terms) {
            system.unfold(terms, predicate);
            system.join(terms);
        }
        system.clauses.iter_mut().for_each(|clause| clause.tidy(terms));
        system
    }

    /// Keep only the clauses that can have a part in a contradiction.
    fn keep_useful(&mut self) {
        let mut given = FxHashSet::default();
        self.grow(&mut given, |clause, given| {
            let is_given = clause.body.iter().all(|atom| given.contains(&atom.predicate));
            is_given.then_some(clause.head.predicate).into_iter().collect()
        });
        let is_given = |atom: &Atom| given.contains(&atom.predicate);
        self.clauses.retain(|clause| clause.body.iter().all(is_given));
        let mut needed = FxHashSet::from_iter([FALSE]);
        self.grow(&mut needed, |clause, needed| {
            let is_needed = needed.contains(&clause.head.predicate);
            clause.body.iter().filter(|_| is_needed).map(|atom| atom.predicate).collect()
        });
        self.clauses.retain(|clause| needed.contains(&clause.head.predicate));
    }

    /// Add what the clauses say to a set of predicates, until nothing is new.
    fn grow(
        &self,
        set: &mut FxHashSet<usize>,
        more: impl Fn(&Clause, &FxHashSet<usize>) -> Vec<usize>,
    ) {
        loop {
            let before = set.len();
            for clause in &self.clauses {
                set.extend(more(clause, set));
            }
            if set.len() == before {
                return;
            }
        }
    }

    /// Make one clause of all that are between the same predicates.
    fn join(&mut self, terms: &mut Terms) {
        let mut groups: BTreeMap<Vec<usize>, Vec<Clause>> = BTreeMap::new();
        for mut clause in std::mem::take(&mut self.clauses) {
            clause.body.sort_by_key(|atom| atom.predicate);
            let atoms = [&clause.head].into_iter().chain(&clause.body);
            let key = atoms.map(|atom| atom.predicate).collect();
            groups.entry(key).or_default().push(clause);
        }
        self.clauses = groups.into_values().map(|group| joined(terms, group)).collect();
    }

    /// The predicate that can go with the least work, unless even that is too much.
    fn cheapest(&self, terms: &Terms) -> Option<usize> {
        let all = FALSE + 1..self.predicates.len();
        let costs = all.filter_map(|predicate| Some((self.cost(terms, predicate)?, predicate)));
        let (cost, predicate) = costs.min()?;
        (cost <= MAX_COPIED).then_some(predicate)
    }

    /// How many terms have to be copied to unfold a predicate. One that is used to give itself
    /// can't go, and neither can one that would lead to many clauses, or to long ones.
    fn cost(&self, terms: &Terms, predicate: usize) -> Option<usize> {
        let uses =
            |clause: &Clause| clause.body.iter().filter(|atom| atom.predicate == predicate).count();
        let (givers, others): (Vec<&Clause>, Vec<&Clause>) =
            self.clauses.iter().partition(|clause| clause.head.predicate == predicate);
        let longest = givers.iter().map(|clause| clause.body.len()).max()?;
        let users: Vec<usize> =
            others.iter().map(|clause| uses(clause)).filter(|&uses| uses > 0).collect();
        let is_long = |clause: &&Clause| {
            uses(clause) > 0
                && clause.body.len() + uses(clause) * longest > MAX_ATOMS + uses(clause)
        };
        let new: usize = users.iter().map(|&uses| givers.len().saturating_pow(uses as u32)).sum();
        let are_many = new > 2 * (users.len() + givers.len());
        if are_many || givers.iter().any(|one| uses(one) > 0) || others.iter().any(is_long) {
            return None;
        }
        let copies = users.iter().sum::<usize>().saturating_sub(1);
        Some(size(terms, &givers) * copies)
    }

    /// Put the clauses that give a predicate into those that use it.
    fn unfold(&mut self, terms: &mut Terms, predicate: usize) {
        let (givers, mut open): (Vec<Clause>, Vec<Clause>) = std::mem::take(&mut self.clauses)
            .into_iter()
            .partition(|clause| clause.head.predicate == predicate);
        while let Some(mut user) = open.pop() {
            match user.body.iter().position(|atom| atom.predicate == predicate) {
                Some(place) => {
                    let atom = user.body.remove(place);
                    open.extend(givers.iter().map(|giver| user.with(terms, &atom, giver)));
                }
                None => self.clauses.push(user),
            }
        }
    }
}

impl Clause {
    /// This clause with what gives an atom instead of the atom, which isn't in its body any more.
    fn with(&self, terms: &mut Terms, atom: &Atom, giver: &Clause) -> Clause {
        let fresh = giver.variables(terms).into_iter();
        let fresh = fresh.map(|variable| (variable, renewed(terms, variable))).collect();
        let giver = giver.clone().replaced(terms, &fresh);
        let mut clause = self.clone();
        clause.constraint.extend(equations(terms, atom, &giver.head));
        clause.constraint.extend(giver.constraint);
        clause.body.extend(giver.body);
        clause.steps.extend(giver.steps);
        clause.tidy(terms);
        clause
    }
}

fn renewed(terms: &mut Terms, variable: Term) -> Term {
    let sort = terms.sort(variable);
    terms.fresh(VARIABLE, sort)
}

/// Says that two atoms have the same arguments.
fn equations(terms: &mut Terms, one: &Atom, other: &Atom) -> Vec<Term> {
    let pairs = one.args.iter().zip(&other.args).filter(|(a, b)| a != b);
    pairs.map(|(&a, &b)| terms.make(Op::Eq, &[a, b])).collect()
}

/// How many terms the constraints of some clauses have.
fn size(terms: &Terms, clauses: &[&Clause]) -> usize {
    let roots: Vec<Term> =
        clauses.iter().flat_map(|clause| clause.constraint.iter().copied()).collect();
    let (mut seen, mut size) = (FxHashSet::default(), 0);
    terms.visit(&roots, |term| seen.insert(term), |_| size += 1);
    size
}

/// One clause that says what several between the same predicates say.
fn joined(terms: &mut Terms, mut group: Vec<Clause>) -> Clause {
    if group.len() == 1 {
        return group.remove(0);
    }
    let mut renew = |atom: &Atom| {
        let args = atom.args.iter().map(|&arg| renewed(terms, arg)).collect();
        Atom { predicate: atom.predicate, args }
    };
    let (body, head) = (group[0].body.iter().map(&mut renew).collect(), renew(&group[0].head));
    let mut result =
        Clause { body, constraint: Vec::new(), head, opened: Vec::new(), steps: Vec::new() };
    let cases: Vec<Term> = group.iter().map(|clause| case(terms, &result, clause)).collect();
    result.constraint.push(terms.make(Op::Or, &cases));
    result.steps = group.into_iter().flat_map(|clause| clause.steps).collect();
    result
}

/// What a clause says, about the arguments of another one between the same predicates.
fn case(terms: &mut Terms, joined: &Clause, clause: &Clause) -> Term {
    let mut parts = clause.constraint.clone();
    let atoms = joined.body.iter().chain([&joined.head]);
    for (new, old) in atoms.zip(clause.body.iter().chain([&clause.head])) {
        parts.extend(equations(terms, new, old));
    }
    conjunction(terms, &parts)
}

#[cfg(test)]
mod tests {
    use super::*;

    const PREDICATES: &str = "(declare-fun p (Int Int) Bool) (declare-fun q (Int) Bool)
        (declare-fun r (Int) Bool) (declare-fun s (Int) Bool)";

    /// The clauses that are left of a question: the predicate of the head and those of the body,
    /// each with the number of its arguments.
    fn left(clauses: &str) -> Vec<String> {
        let (mut solver, _) = crate::read(&format!("{PREDICATES} {clauses}"));
        let formulas: Vec<Term> = solver.assertions().collect();
        let terms = solver.terms_mut();
        let system = System::read(terms, &formulas).unwrap().unfolded(terms);
        let name = |atom: &Atom| {
            let function = system.predicates[atom.predicate].function;
            format!("{}/{}", terms.signature(function).name, atom.args.len())
        };
        let shown = |clause: &Clause| {
            let body: Vec<String> = clause.body.iter().map(name).collect();
            format!("{} <- {}", name(&clause.head), body.join(" "))
        };
        system.clauses.iter().map(shown).collect()
    }

    #[test]
    fn predicates_without_a_loop_go() {
        let question = "(assert (p 0 1)) (assert (forall ((x Int)) (=> (p x 1) (q x))))
            (assert (forall ((x Int)) (=> (q x) (r (+ x 1))))) (assert (not (r 5)))";
        assert_eq!(left(question), ["false/0 <- "]);
    }

    #[test]
    fn only_what_a_contradiction_needs_is_left() {
        // `p` counts in its second argument for nobody. The two steps of `q` are one with a
        // choice. Nothing asks for `r`, and nothing gives `s`.
        let question = "(assert (p 0 0)) (assert (q 1)) (assert (not (q 7))) (assert (r 0))
            (assert (forall ((x Int) (n Int)) (=> (p x n) (p (+ x 1) (+ n 1)))))
            (assert (forall ((x Int) (y Int) (n Int)) (=> (and (p x n) (q y)) (q (+ x y)))))
            (assert (forall ((x Int) (y Int) (n Int)) (=> (and (q y) (p x n)) (q (- x y)))))
            (assert (forall ((x Int)) (=> (r x) (r (+ x 1)))))
            (assert (forall ((x Int)) (=> (s x) (s (+ x 1))))) (assert (not (s 5)))";
        let expected = ["false/0 <- q/1", "p/1 <- ", "p/1 <- p/1", "q/1 <- ", "q/1 <- p/1 q/1"];
        assert_eq!(left(question), expected);
    }
}
