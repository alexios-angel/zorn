//! What follows from formulas by their logical structure alone.
//!
//! Take every equation and comparison as a letter that can be true or false. If the
//! formulas can't be true unless a letter has one value, then that value is a fact, and
//! it often defines a constant. Bitwuzla (github.com/bitwuzla/bitwuzla, MIT) does this in
//! its pass "skeleton_preproc" with what its SAT solver finds while it simplifies. This
//! asks about each letter, as in Janota, Lynce and Marques-Silva, "Algorithms for
//! computing backbones of propositional formulae", AI Communications 2015.

use rustc_hash::{FxHashMap, FxHashSet};
use zorn_sat::{Budget, Lit, NoTheory, Outcome, Solver};
use zorn_term::{Op, Term, Terms};

/// The search for facts ends after this many steps, which is a small part of a second.
const MAX_STEPS: u64 = 3_000_000;

/// The logical structure of some formulas.
#[derive(Default)]
struct Skeleton {
    solver: Solver,
    lits: FxHashMap<Term, Lit>,
    /// The terms whose values can be useful facts.
    candidates: Vec<Term>,
}

/// Use what the structure of these facts says about their parts. Returns other facts that
/// mean the same together, or nothing if there is nothing new, with the steps it took.
pub(crate) fn use_structure(terms: &mut Terms, facts: &[Term]) -> (Option<Vec<Term>>, u64) {
    let mut budget = Budget::unlimited().with_steps(MAX_STEPS);
    let Some(forced) = Skeleton::new(terms, facts).forced(&mut budget) else {
        return (Some(vec![terms.bool(false)]), budget.steps());
    };
    let known: FxHashSet<Term> = facts.iter().copied().collect();
    let mut all = facts.to_vec();
    let mut values = FxHashMap::default();
    for (term, value) in forced {
        let fact = if value { term } else { terms.make(Op::Not, &[term]) };
        values.insert(term, terms.bool(value));
        if !known.contains(&fact) {
            all.push(fact);
        }
    }
    let new = use_values(terms, &all, &values);
    ((new != facts).then_some(new), budget.steps())
}

/// Replace formulas by their values wherever they occur in facts, except where such a value
/// is itself the fact.
fn use_values(terms: &mut Terms, facts: &[Term], values: &FxHashMap<Term, Term>) -> Vec<Term> {
    // A formula can't occur in its own arguments.
    let atoms: Vec<Term> = facts.iter().map(|&fact| atom(terms, fact)).collect();
    let args: Vec<Term> = atoms.iter().flat_map(|&atom| terms.args(atom).to_vec()).collect();
    let mut new_args = &terms.substitute_all(&args, values)[..];
    let mut new = Vec::with_capacity(facts.len());
    for (&fact, &atom) in facts.iter().zip(&atoms) {
        let (own, rest) = new_args.split_at(terms.args(atom).len());
        new_args = rest;
        let with_args = if own == terms.args(atom) { atom } else { terms.with_args(atom, own) };
        new.push(if fact == atom { with_args } else { terms.make(Op::Not, &[with_args]) });
    }
    new
}

/// The formula without its negation.
fn atom(terms: &Terms, formula: Term) -> Term {
    if terms.op(formula) == Op::Not { terms.args(formula)[0] } else { formula }
}

/// Whether the value of a formula depends on those of its arguments alone.
fn is_connective(terms: &Terms, formula: Term) -> bool {
    match terms.op(formula) {
        Op::Not | Op::And | Op::Ite => true,
        Op::Eq => terms.is_bool(terms.args(formula)[0]),
        _ => false,
    }
}

impl Skeleton {
    fn new(terms: &Terms, facts: &[Term]) -> Skeleton {
        let mut skeleton = Skeleton::default();
        let mut open = facts.to_vec();
        while let Some(&term) = open.last() {
            if skeleton.lits.contains_key(&term) {
                open.pop();
                continue;
            }
            let args = if is_connective(terms, term) { terms.args(term) } else { &[] };
            let before = open.len();
            open.extend(args.iter().filter(|arg| !skeleton.lits.contains_key(arg)));
            if open.len() == before {
                skeleton.add(terms, term);
            }
        }
        for fact in facts {
            skeleton.solver.add_clause(&[skeleton.lits[fact]]);
        }
        skeleton
    }

    /// Say what a formula means whose arguments are known.
    fn add(&mut self, terms: &Terms, term: Term) {
        let lit = match terms.op(term) {
            Op::Not => !self.lits[&terms.args(term)[0]],
            _ => self.solver.new_var().positive(),
        };
        self.lits.insert(term, lit);
        if !is_connective(terms, term) || terms.op(term) == Op::Eq {
            self.candidates.push(term);
        }
        let arg = |place: usize| self.lits[&terms.args(term)[place]];
        let solver = &mut self.solver;
        match terms.op(term) {
            Op::True | Op::False => {
                let is_true = terms.op(term) == Op::True;
                solver.add_clause(&[if is_true { lit } else { !lit }]);
            }
            Op::And => {
                let args: Vec<Lit> = (0..terms.args(term).len()).map(arg).collect();
                for &arg in &args {
                    solver.add_clause(&[!lit, arg]);
                }
                let negated = args.iter().map(|&arg| !arg);
                solver.add_clause(&negated.chain([lit]).collect::<Vec<Lit>>());
            }
            Op::Eq if is_connective(terms, term) => {
                choose(solver, lit, arg(0), arg(1), !arg(1));
            }
            Op::Ite => choose(solver, lit, arg(0), arg(1), arg(2)),
            _ => {}
        }
    }

    /// The candidates that have the same value in all models, or nothing if there is no
    /// model. When the budget ends, some may be missing.
    fn forced(mut self, budget: &mut Budget) -> Option<Vec<(Term, bool)>> {
        let mut forced = Vec::new();
        match self.solver.solve(&[], &mut NoTheory, budget) {
            Outcome::Sat => {}
            Outcome::Unsat => return None,
            Outcome::Unknown(_) => return Some(forced),
        }
        let value = |solver: &Solver, term: &Term| solver.value(self.lits[term]);
        let mut open: Vec<(Term, bool)> = (self.candidates.iter())
            .filter_map(|term| Some((*term, value(&self.solver, term)?)))
            .collect();
        while let Some((term, is_true)) = open.pop() {
            let lit = self.lits[&term];
            let other = if is_true { !lit } else { lit };
            match self.solver.solve(&[other], &mut NoTheory, budget) {
                Outcome::Unsat => forced.push((term, is_true)),
                Outcome::Unknown(_) => break,
                Outcome::Sat if budget.spend(open.len() as u64, || 0).is_err() => break,
                Outcome::Sat => {
                    open.retain(|(term, is_true)| value(&self.solver, term) == Some(*is_true));
                }
            }
        }
        Some(forced)
    }
}

/// Say that `lit` is `yes` if the condition is true, and `no` otherwise.
fn choose(solver: &mut Solver, lit: Lit, condition: Lit, yes: Lit, no: Lit) {
    for (condition, value) in [(condition, yes), (!condition, no)] {
        solver.add_clause(&[!condition, !value, lit]);
        solver.add_clause(&[!condition, value, !lit]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zorn_term::{Bits, Evaluator, Model, Sort, Value};

    /// Three formulas and a bit-vector, with atoms and connectives over them.
    struct World {
        terms: Terms,
        letters: [Term; 4],
        /// Always gives the same numbers.
        random: u64,
    }

    impl World {
        fn below(&mut self, end: u64) -> usize {
            self.random ^= self.random << 13;
            self.random ^= self.random >> 7;
            self.random ^= self.random << 17;
            (self.random % end) as usize
        }

        fn number(&mut self) -> Term {
            let (number, x) = (Bits::new(2, self.random), self.letters[3]);
            let number = self.terms.bits(&number);
            if self.below(2) == 0 {
                return number;
            }
            let condition = self.formula(1);
            self.terms.make(Op::Ite, &[condition, x, number])
        }

        fn formula(&mut self, depth: usize) -> Term {
            if depth == 0 || self.below(4) == 0 {
                return self.letters[self.below(3)];
            }
            let args = [0; 3].map(|_| self.formula(depth - 1));
            match self.below(6) {
                0 => self.terms.make(Op::Ite, &args),
                1 => self.terms.make(Op::Eq, &args[..2]),
                2 => self.terms.make(Op::And, &args),
                3 => {
                    let number = self.number();
                    self.terms.make(Op::Eq, &[self.letters[3], number])
                }
                _ => self.terms.make(Op::Not, &args[..1]),
            }
        }

        /// In which of the 32 cases all these formulas are true.
        fn cases(&self, formulas: &[Term]) -> Vec<bool> {
            let model = Model::default();
            let is_true = |case: u64| {
                let mut values = Evaluator::new(&self.terms, &model);
                for place in 0..3 {
                    values.set(self.letters[place], Value::Bool(case >> place & 1 == 1));
                }
                values.set(self.letters[3], Value::Bits(Bits::new(2, case >> 3)));
                formulas.iter().all(|&formula| values.value(formula).as_bool())
            };
            (0..32).map(is_true).collect()
        }
    }

    fn world() -> World {
        let mut terms = Terms::new();
        let word = terms.bit_vec_sort(2);
        let [a, b, c] = ["a", "b", "c"].map(|name| terms.constant(name, Sort::BOOL));
        let letters = [a, b, c, terms.constant("x", word)];
        World { terms, letters, random: 7 }
    }

    #[test]
    fn the_new_facts_mean_the_same() {
        let mut world = world();
        let mut changed = 0;
        for _ in 0..3000 {
            let mut facts = vec![world.formula(3), world.formula(3), world.formula(2)];
            facts.dedup();
            let expected = world.cases(&facts);
            if let Some(new) = use_structure(&mut world.terms, &facts).0 {
                assert_eq!(world.cases(&new), expected);
                changed += 1;
            }
        }
        assert!(changed > 1000, "only {changed}");
    }

    #[test]
    fn a_letter_with_one_value_becomes_a_fact() {
        let World { mut terms, letters: [a, b, c, _], .. } = world();
        let [not_a, not_c] = [a, c].map(|letter| terms.make(Op::Not, &[letter]));
        // Whether `a` holds or not, `b` does, and that is why `c` doesn't.
        let both = terms.make(Op::And, &[b, c]);
        let facts = [terms.make(Op::Ite, &[a, b, b]), terms.make(Op::Not, &[both])];
        let new = use_structure(&mut terms, &facts).0.unwrap();
        assert!([b, not_c].iter().all(|fact| new.contains(fact)));
        assert!(![a, not_a].iter().any(|fact| new.contains(fact)));
        // Nothing is new the second time.
        assert_eq!(use_structure(&mut terms, &[b, not_c]).0, None);
    }

    #[test]
    fn facts_that_exclude_each_other_become_false() {
        let World { mut terms, letters: [a, b, ..], .. } = world();
        let facts = [terms.make(Op::And, &[a, b]), terms.make(Op::Not, &[b])];
        let nothing = terms.bool(false);
        assert_eq!(use_structure(&mut terms, &facts).0, Some(vec![nothing]));
    }
}
