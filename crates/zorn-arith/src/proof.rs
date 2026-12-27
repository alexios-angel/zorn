//! Why comparisons of sums can't all be false.

use rustc_hash::FxHashMap;
use zorn_sat::{Budget, Lit, Theory, Var};
use zorn_term::{Linear, Op, Rational, Sort, Term, Terms};

use crate::bounds::{Limit, Numbers, Unknown};
use crate::table::Place;

/// A comparison as a sum of unknown numbers with a limit from above.
pub fn comparison(terms: &Terms, formula: Term) -> (Vec<(Term, Rational)>, Limit) {
    let args = terms.args(formula);
    let mut sum = Linear::of(terms, args[0]);
    sum.add(terms, args[1], &Rational::from(-1));
    sum.tidy();
    sum.parts.iter_mut().for_each(|(term, _)| *term = unconverted(terms, *term));
    (sum.parts, Limit { number: -&sum.constant, is_strict: terms.op(formula) == Op::Lt })
}

/// A whole number is the same number as a real one.
fn unconverted(terms: &Terms, term: Term) -> Term {
    if terms.op(term) == Op::ToReal { terms.args(term)[0] } else { term }
}

/// How often to take what each formula of a clause rules out, so that the sum of it all is a
/// contradiction (Farkas' lemma). The formulas are comparisons as the rewriter writes them, or
/// negations of such. Returns nothing if others are among them, or if they don't contradict
/// each other.
pub fn farkas_factors(terms: &Terms, clause: &[Term]) -> Option<Vec<Rational>> {
    let (mut numbers, mut unknowns) = (Numbers::default(), FxHashMap::default());
    let mut facts = Vec::new();
    for &formula in clause {
        let is_negation = terms.op(formula) == Op::Not;
        let atom = if is_negation { terms.args(formula)[0] } else { formula };
        if !is_comparison(terms, atom) {
            return None;
        }
        let lit = Var::new(facts.len()).positive();
        numbers.bind_comparison(terms, &mut unknowns, atom, lit);
        facts.push(if is_negation { lit } else { !lit });
    }
    facts.into_iter().for_each(|fact| numbers.assign(fact, 0));
    let mut factors = vec![Rational::ZERO; clause.len()];
    for (lit, factor) in numbers.contradiction()? {
        let place = lit.var().index();
        factors[place] = &factors[place] + &factor;
    }
    Some(factors)
}

fn is_comparison(terms: &Terms, formula: Term) -> bool {
    matches!(terms.op(formula), Op::Le | Op::Lt)
}

impl Numbers {
    /// Bind a literal to a comparison, and add the unknown numbers in it that are new.
    fn bind_comparison(
        &mut self,
        terms: &Terms,
        unknowns: &mut FxHashMap<Term, Unknown>,
        atom: Term,
        lit: Lit,
    ) {
        let (parts, limit) = comparison(terms, atom);
        let parts = parts.into_iter().map(|(term, factor)| {
            let new = || self.add(terms.sort(term) == Sort::INT);
            (*unknowns.entry(term).or_insert_with(new), factor)
        });
        let parts = parts.collect();
        let sum = self.sum(parts);
        self.bind(lit, sum, &limit);
    }

    /// Literals that are true and contradict each other, with the factors for their bounds.
    fn contradiction(&mut self) -> Option<Vec<(Lit, Rational)>> {
        if let Err(halt) = self.take_pending() {
            // Two bounds of the same sum leave no room between them.
            let zorn_sat::Halt::Conflict(clause) = halt else { return None };
            return Some(clause.into_iter().map(|lit| (!lit, Rational::ONE)).collect());
        }
        self.repair(&mut Budget::unlimited()).err()?;
        (0..self.owners.len() as Place).find_map(|row| self.stuck_bounds(row))
    }
}
