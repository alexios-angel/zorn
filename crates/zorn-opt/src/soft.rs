//! Formulas that don't all have to be true.

use zorn_solver::Reason;
use zorn_term::{Op, Rational, Term};

use crate::goals::{Optimum, Soft, either};
use crate::search::Search;

impl Search<'_> {
    /// The smallest sum of the weights of soft formulas that are false. After that, all models of
    /// the search have it.
    ///
    /// Ask for all formulas at once. A core says which of them can't all be true, so their
    /// smallest weight has to be paid. After that one of them may be false, but two may not. This
    /// is PM-RES, from Narodytska and Bacchus, "Maximum Satisfiability Using Core-Guided MaxSAT
    /// Resolution", AAAI 2014. The heavy formulas come first, and those that cost too much stay
    /// true, as in Ansótegui, Bonet, Gabàs and Levy, "Improving SAT-Based Weighted MaxSAT
    /// Solvers", CP 2012.
    pub(crate) fn least_cost<'s>(
        &mut self,
        softs: impl Iterator<Item = &'s Soft>,
    ) -> Result<Optimum, Reason> {
        let (mut cost, mut open) = self.without_negative(softs);
        // Only formulas with at least this weight are asked for.
        let mut level = heaviest(&open, None);
        loop {
            open.sort_by(|a, b| b.1.cmp(&a.1));
            let count = open.partition_point(|(_, weight)| *weight >= level);
            let wanted: Vec<Term> = open[..count].iter().map(|&(formula, _)| formula).collect();
            if !self.ask(&wanted)? {
                cost = &cost + &self.pay(&mut open)?;
            } else if count < open.len() {
                level = heaviest(&open, Some(&level));
                self.keep_expensive(&open);
            } else {
                wanted.into_iter().for_each(|formula| self.solver.assert(formula));
                return Ok(Optimum::Number(cost));
            }
        }
    }

    /// Pay for one formula of the last core, and say what is left to pay for.
    fn pay(&mut self, open: &mut Vec<(Term, Rational)>) -> Result<Rational, Reason> {
        let core = &self.solver.core().assumptions;
        let places = core.iter().filter_map(|&place| place.checked_sub(self.assumptions.len()));
        let places: Vec<usize> = places.collect();
        let weights = places.iter().map(|&place| &open[place].1);
        // The best model until now satisfies all that isn't soft.
        let paid = weights.min().ok_or(Reason::WrongUnsat)?.clone();
        places.iter().for_each(|&place| open[place].1 = &open[place].1 - &paid);
        let core: Vec<Term> = places.iter().map(|&place| open[place].0).collect();
        open.retain(|(_, weight)| !weight.is_zero());
        open.extend(self.relax(&core).into_iter().map(|formula| (formula, paid.clone())));
        Ok(paid)
    }

    /// The same soft formulas with positive weights, and what has to be paid anyway.
    fn without_negative<'s>(
        &mut self,
        softs: impl Iterator<Item = &'s Soft>,
    ) -> (Rational, Vec<(Term, Rational)>) {
        let (mut cost, mut open) = (Rational::ZERO, Vec::new());
        for soft in softs.filter(|soft| !soft.weight.is_zero()) {
            let mut formula = soft.formula;
            if soft.weight.is_negative() {
                // To pay less than nothing, the formula has to be false.
                cost = &cost + &soft.weight;
                formula = self.solver.terms_mut().make(Op::Not, &[formula]);
            }
            open.push((formula, soft.weight.abs()));
        }
        (cost, open)
    }

    /// The best model has to pay for some formulas. If one costs more than all of these
    /// together, it's true in all models that are as good.
    fn keep_expensive(&mut self, open: &[(Term, Rational)]) {
        let formulas: Vec<Term> = open.iter().map(|&(formula, _)| formula).collect();
        let values = self.values(&formulas);
        let pairs = open.iter().zip(&values);
        let paid = pairs.filter(|(_, value)| !value.as_bool());
        let paid = paid.fold(Rational::ZERO, |sum, ((_, weight), _)| &sum + weight);
        for (formula, _) in open.iter().filter(|(_, weight)| *weight > paid) {
            self.solver.assert(*formula);
        }
    }

    /// Formulas of which as many are false as there are false ones in a core, less one.
    fn relax(&mut self, core: &[Term]) -> Vec<Term> {
        let terms = self.solver.terms_mut();
        let mut relaxed = Vec::new();
        let (&last, others) = core.split_last().expect("a core isn't empty");
        let mut rest = last;
        for &formula in others.iter().rev() {
            relaxed.push(either(terms, &[formula, rest]));
            rest = terms.make(Op::And, &[formula, rest]);
        }
        let is_one_false = terms.make(Op::Not, &[rest]);
        self.solver.assert(is_one_false);
        relaxed
    }
}

/// The largest weight, or the largest one below a level.
fn heaviest(open: &[(Term, Rational)], level: Option<&Rational>) -> Rational {
    let weights = open.iter().map(|(_, weight)| weight);
    let lighter = weights.filter(|&weight| level.is_none_or(|level| weight < level));
    lighter.max().cloned().unwrap_or(Rational::ZERO)
}
