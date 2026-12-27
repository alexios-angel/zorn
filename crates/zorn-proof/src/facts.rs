//! Reasons for what the assertions say before any search: simplified formulas, the parts
//! of conjunctions, and what constants are equal to.

use std::slice;

use rustc_hash::FxHashMap;
use zorn_rewrite::{RULES, Reason};
use zorn_sat::{Solver, Stop};
use zorn_term::{Op, Term, Terms};

use crate::proof::{Arg, Step, StepId};
use crate::rewriting::meant;
use crate::textbook::{Context, Textbook};

impl Textbook {
    /// Assume that a formula is true. That makes it a fact.
    pub fn assume(&mut self, formula: Term) {
        let step = self.step("assume", vec![formula], Vec::new());
        self.facts.entry(formula).or_insert(step);
    }

    /// Give a fact to the SAT solver.
    pub fn assert(
        &mut self,
        cx: &mut Context<'_>,
        sat: &mut Solver,
        fact: Term,
    ) -> Result<(), Stop> {
        self.literal(cx, sat, fact)?;
        self.add_clause(cx.terms, sat, self.facts[&fact]);
        Ok(())
    }

    /// Say which bit-vector stands for a term about floating-point numbers, given the steps that
    /// say the same about its parts. This isn't proved, but the checker tries it out.
    pub fn translate(
        &mut self,
        terms: &mut Terms,
        term: Term,
        bits: Term,
        parts: Vec<StepId>,
    ) -> StepId {
        let step = self.equation(terms, "fp_bits", (term, bits), parts);
        let equation = self.proof.steps()[step as usize].clause[0];
        *self.facts.entry(equation).or_insert(step)
    }

    /// A fact stays one if constants are replaced by what they are equal to, and if the
    /// result is simplified. Returns the new fact.
    pub fn simplify_fact(
        &mut self,
        cx: &mut Context<'_>,
        fact: Term,
        defined: &FxHashMap<Term, Term>,
    ) -> Term {
        let (simple, equal) = self.replace(cx, fact, defined);
        if let Some(equal) = equal {
            let not_fact = cx.terms.make(Op::Not, &[fact]);
            let implies = self.step("equiv1", vec![not_fact, simple], vec![equal]);
            self.conclude(simple, implies, fact);
        }
        simple
    }

    /// All parts of a fact that is a conjunction are facts.
    pub fn split_fact(&mut self, terms: &mut Terms, fact: Term) {
        let not_fact = terms.make(Op::Not, &[fact]);
        for (place, &part) in terms.args(fact).iter().enumerate() {
            let implies = self.proof.add(Step {
                clause: vec![not_fact, part],
                rule: "and_pos",
                premises: Vec::new(),
                args: vec![Arg::Number(place as i64)],
            });
            self.conclude(part, implies, fact);
        }
    }

    /// A fact says that a constant is equal to a term. It has to be the simplest form of
    /// the equation, or say that the constant differs from what the term negates.
    pub fn define_constant(
        &mut self,
        cx: &mut Context<'_>,
        fact: Term,
        constant: Term,
        definition: Term,
    ) {
        let equation = cx.terms.make(Op::Eq, &[constant, definition]);
        let (mut start, mut first) = (equation, None);
        // The simplest form of the negation alone could lead elsewhere.
        if let Some(rule) = rule_for_negation(cx.terms.op(definition))
            && cx.terms.op(fact) == Op::Not
        {
            let other = cx.terms.args(definition)[0];
            let same = cx.terms.make(Op::Eq, &[other, constant]);
            start = cx.terms.make(Op::Not, &[same]);
            first = Some(self.rewriting(cx.terms, equation, rule, start));
        }
        debug_assert_eq!(cx.rewriter.rewrite(cx.terms, start), fact);
        let steps = [first, self.simplest(cx, start)];
        if let Some(equal) = self.chain(cx.terms, (equation, fact), &steps) {
            let not_fact = cx.terms.make(Op::Not, &[fact]);
            let implies = self.step("equiv2", vec![equation, not_fact], vec![equal]);
            self.conclude(equation, implies, fact);
        }
    }

    /// A constant is also equal to what its definition becomes with the other ones. Returns
    /// that.
    pub fn simplify_definition(
        &mut self,
        cx: &mut Context<'_>,
        constant: Term,
        defined: &FxHashMap<Term, Term>,
    ) -> Term {
        let (simple, equal) = self.replace(cx, constant, defined);
        if let Some(equal) = equal {
            let equation = cx.terms.make(Op::Eq, &[constant, simple]);
            self.facts.entry(equation).or_insert(equal);
        }
        simple
    }

    /// Forget what terms become, because there are new definitions.
    pub fn forget_definitions(&mut self) {
        self.replaced.clear();
    }

    /// A formula is true because of a fact, and of a step that says that it follows.
    fn conclude(&mut self, formula: Term, implies: StepId, fact: Term) {
        let step = self.step("resolution", vec![formula], vec![implies, self.facts[&fact]]);
        self.facts.entry(formula).or_insert(step);
    }

    /// What a term becomes if constants are replaced by their definitions, and the step
    /// that says that both are equal. There is none if they are the same.
    fn replace(
        &mut self,
        cx: &mut Context<'_>,
        root: Term,
        defined: &FxHashMap<Term, Term>,
    ) -> (Term, Option<StepId>) {
        let mut open = vec![root];
        while let Some(&term) = open.last() {
            if self.replaced.contains_key(&term) {
                open.pop();
                continue;
            }
            let definition = defined.get(&term);
            let needed = definition.map_or(cx.terms.args(term), slice::from_ref);
            let before = open.len();
            open.extend(needed.iter().filter(|part| !self.replaced.contains_key(part)));
            if open.len() == before {
                let result = match definition {
                    Some(&definition) => self.replace_constant(cx.terms, term, definition),
                    None => self.replace_args(cx, term),
                };
                self.replaced.insert(term, result);
            }
        }
        self.replaced[&root]
    }

    fn replace_constant(
        &mut self,
        terms: &mut Terms,
        constant: Term,
        definition: Term,
    ) -> (Term, Option<StepId>) {
        let equation = terms.make(Op::Eq, &[constant, definition]);
        let (result, equal) = self.replaced[&definition];
        let steps = [Some(self.facts[&equation]), equal];
        (result, self.chain(terms, (constant, result), &steps))
    }

    fn replace_args(&mut self, cx: &mut Context<'_>, term: Term) -> (Term, Option<StepId>) {
        let parts: Vec<_> = cx.terms.args(term).iter().map(|arg| self.replaced[arg]).collect();
        let (mut replaced, mut equal) = (term, None);
        if parts.iter().any(|(_, equal)| equal.is_some()) {
            let args: Vec<Term> = parts.iter().map(|&(arg, _)| arg).collect();
            let changed = meant(cx.terms, term).iter().filter_map(|arg| self.replaced[arg].1);
            let changed = changed.collect();
            replaced = cx.terms.with_args(term, &args);
            equal = Some(self.equation(cx.terms, "cong", (term, replaced), changed));
        }
        let steps = [equal, self.simplest(cx, replaced)];
        let result = cx.rewriter.rewrite(cx.terms, replaced);
        (result, self.chain(cx.terms, (term, result), &steps))
    }

    /// The step that says that two terms are equal, because of equations that lead from one
    /// to the other. There is none if they are the same.
    pub(crate) fn chain(
        &mut self,
        terms: &mut Terms,
        ends: (Term, Term),
        steps: &[Option<StepId>],
    ) -> Option<StepId> {
        let steps: Vec<StepId> = steps.iter().copied().flatten().collect();
        match steps[..] {
            [] => None,
            [only] => Some(only),
            _ => Some(self.equation(terms, "trans", ends, steps)),
        }
    }
}

/// The rule that makes an inequality of an equation with a negation.
fn rule_for_negation(op: Op) -> Option<Reason> {
    let name = match op {
        Op::Not => "eq-not",
        Op::BvNot => "eq-bvnot-bit",
        _ => return None,
    };
    let place = RULES.iter().position(|rule| rule.0 == name).expect("a rule of the table");
    Some(Reason::Rule(place as u16))
}
