//! The two ways to turn formulas into clauses: a fast one, and one that gives a proof.

use zorn_bv::Circuits;
use zorn_proof::{Context, Textbook};
use zorn_sat::{Lit, Solver, Stop};
use zorn_term::{Lemma, Term, Terms, Value};

/// Turns formulas and bit-vectors into clauses for a SAT solver.
pub(crate) trait Encoder: Default {
    /// The literal of a simplified formula.
    fn literal(
        &mut self,
        cx: &mut Context<'_>,
        sat: &mut Solver,
        formula: Term,
    ) -> Result<Lit, Stop>;

    /// Say that one of the lemma's formulas is true. Those get into
    /// their simplest form first for which `is_simplified` is true.
    fn lemma(
        &mut self,
        cx: &mut Context<'_>,
        sat: &mut Solver,
        lemma: &Lemma,
        is_simplified: fn(&Terms, Term) -> bool,
    ) -> Result<(), Stop>;

    /// Meet a term and its parts, without saying anything about them.
    fn build(&mut self, cx: &mut Context<'_>, sat: &mut Solver, term: Term) -> Result<(), Stop>;

    /// The terms that were met since the last call, and whose value nothing here decides.
    fn take_leaves(&mut self) -> Vec<Term>;

    /// The value of a leaf in the model that the SAT solver just found.
    fn value(&self, terms: &Terms, leaf: Term, sat: &Solver) -> Option<Value>;

    /// Roughly how much memory this takes.
    fn bytes(&self) -> usize;
}

impl Encoder for Circuits {
    fn literal(
        &mut self,
        cx: &mut Context<'_>,
        sat: &mut Solver,
        formula: Term,
    ) -> Result<Lit, Stop> {
        let wire = self.formula(cx.terms, formula, cx.budget)?;
        Ok(self.literal(sat, wire))
    }

    fn lemma(
        &mut self,
        cx: &mut Context<'_>,
        sat: &mut Solver,
        lemma: &Lemma,
        is_simplified: fn(&Terms, Term) -> bool,
    ) -> Result<(), Stop> {
        let mut clause = Vec::with_capacity(lemma.clause.len());
        for &formula in &lemma.clause {
            let formula = match is_simplified(cx.terms, formula) {
                true => cx.rewriter.rewrite(cx.terms, formula),
                false => formula,
            };
            clause.push(Encoder::literal(self, cx, sat, formula)?);
        }
        sat.add_clause(&clause);
        Ok(())
    }

    fn build(&mut self, cx: &mut Context<'_>, _: &mut Solver, term: Term) -> Result<(), Stop> {
        self.build(cx.terms, term, cx.budget)
    }

    fn take_leaves(&mut self) -> Vec<Term> {
        self.take_leaves()
    }

    fn value(&self, terms: &Terms, leaf: Term, sat: &Solver) -> Option<Value> {
        self.value(terms, leaf, sat)
    }

    fn bytes(&self) -> usize {
        self.bytes()
    }
}

impl Encoder for Textbook {
    fn literal(
        &mut self,
        cx: &mut Context<'_>,
        sat: &mut Solver,
        formula: Term,
    ) -> Result<Lit, Stop> {
        self.literal(cx, sat, formula)
    }

    fn lemma(
        &mut self,
        cx: &mut Context<'_>,
        sat: &mut Solver,
        lemma: &Lemma,
        is_simplified: fn(&Terms, Term) -> bool,
    ) -> Result<(), Stop> {
        self.clause(cx, sat, lemma.rule, &lemma.clause, is_simplified)
    }

    fn build(&mut self, cx: &mut Context<'_>, sat: &mut Solver, term: Term) -> Result<(), Stop> {
        self.build(cx, sat, term)
    }

    fn take_leaves(&mut self) -> Vec<Term> {
        self.take_leaves()
    }

    fn value(&self, terms: &Terms, leaf: Term, sat: &Solver) -> Option<Value> {
        self.value(terms, leaf, sat)
    }

    fn bytes(&self) -> usize {
        self.bytes()
    }
}
