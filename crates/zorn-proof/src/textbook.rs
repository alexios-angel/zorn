//! Formulas as clauses, in the simplest way, with a step of a proof for each clause.

use std::{mem, slice};

use rustc_hash::FxHashMap;
use zorn_arith::farkas_factors;
use zorn_rewrite::Rewriter;
use zorn_sat::{Budget, Lit, Origin, Solver, Stop};
use zorn_term::{Bits, Op, Rational, Sort, SortKind, Term, Terms, Value};

use crate::circuits::circuit;
use crate::equality::{explain, signed};
use crate::gates::{RESOLUTION, gates};
use crate::proof::{Arg, Proof, Step, StepId};
use crate::sums::with_small_circuit;

/// What every part of the solver needs while it works on a question.
pub struct Context<'a> {
    /// The store of all terms.
    pub terms: &'a mut Terms,
    /// Simplifies terms, and knows how.
    pub rewriter: &'a mut Rewriter,
    /// What the question may still use.
    pub budget: &'a mut Budget,
}

/// Turns formulas into clauses, and remembers why each clause is true.
#[derive(Default)]
pub struct Textbook {
    pub(crate) proof: Proof,
    /// The literal of each formula that isn't a negation.
    lits: FxHashMap<Term, Lit>,
    /// The formula of each variable.
    formulas: Vec<Term>,
    /// The step that says why a clause of the SAT solver is true, by its number.
    clauses: FxHashMap<u32, StepId>,
    /// The bits of each bit-vector, and for each relation between bit-vectors the formula
    /// over their bits, with the step that says that both are equal.
    circuits: FxHashMap<Term, (Term, StepId)>,
    /// For each term, the step that says that it's equal to its simplest form, unless it
    /// has that form already.
    pub(crate) rewritten: FxHashMap<Term, Option<StepId>>,
    /// The step that says that a formula is true, for all that is known without search.
    pub(crate) facts: FxHashMap<Term, StepId>,
    /// What each term becomes with the definitions of the simplifier, and the step that
    /// says that both are equal, if there is a difference.
    pub(crate) replaced: FxHashMap<Term, (Term, Option<StepId>)>,
    new_leaves: Vec<Term>,
}

/// How a formula gets its meaning.
enum Kind {
    /// By the values of its arguments.
    Connective,
    /// By the bits of its arguments.
    Relation,
    /// It can have any value, as far as the clauses know.
    Leaf,
}

impl Textbook {
    /// Roughly how many bytes the tables take.
    pub fn bytes(&self) -> usize {
        // A step has about three formulas and two premises.
        self.proof.steps().len() * (size_of::<Step>() + 50) + self.lits.len() * 50
    }

    /// The formulas and bit-vectors that were met since the last call, and that can have
    /// any value as far as the clauses know.
    pub fn take_leaves(&mut self) -> Vec<Term> {
        mem::take(&mut self.new_leaves)
    }

    /// Say that one of these formulas is true, which follows from a rule. If `simplify`,
    /// each formula is replaced by its simplest form.
    pub fn clause(
        &mut self,
        cx: &mut Context<'_>,
        sat: &mut Solver,
        rule: &'static str,
        formulas: &[Term],
        is_simplified: fn(&Terms, Term) -> bool,
    ) -> Result<(), Stop> {
        let step = self.step(rule, formulas.into(), Vec::new());
        self.lemma(cx, sat, step, is_simplified)
    }

    /// Say what a quantified formula means for some terms: that it is true for them if it's true
    /// at all, or that they are an example for which it's false, if there is one.
    pub fn instance(
        &mut self,
        cx: &mut Context<'_>,
        sat: &mut Solver,
        quantifier: Term,
        chosen: &[Term],
        is_example: bool,
    ) -> Result<(), Stop> {
        let body = cx.terms.instantiate(quantifier, chosen);
        let not = |terms: &mut Terms, term| terms.make(Op::Not, &[term]);
        let (rule, clause) = if is_example {
            self.proof.add_example(quantifier, chosen);
            ("forall_example", vec![quantifier, not(cx.terms, body)])
        } else {
            ("forall_inst", vec![not(cx.terms, quantifier), body])
        };
        let args = chosen.iter().map(|&term| Arg::Term(term)).collect();
        let step = self.proof.add(Step { clause, rule, premises: Vec::new(), args });
        self.lemma(cx, sat, step, |_, _| true)
    }

    /// Give the clause of a step to the SAT solver, whatever its formulas are.
    fn lemma(
        &mut self,
        cx: &mut Context<'_>,
        sat: &mut Solver,
        step: StepId,
        is_simplified: fn(&Terms, Term) -> bool,
    ) -> Result<(), Stop> {
        let step = self.simplified(cx, step, is_simplified);
        for formula in self.proof.steps()[step as usize].clause.clone() {
            self.literal(cx, sat, formula)?;
        }
        self.add_clause(cx.terms, sat, step);
        Ok(())
    }

    /// The step for the same clause, in which those formulas are simplified.
    fn simplified(
        &mut self,
        cx: &mut Context<'_>,
        step: StepId,
        is_simplified: fn(&Terms, Term) -> bool,
    ) -> StepId {
        let mut premises = vec![step];
        let mut clause = self.proof.steps()[step as usize].clause.clone();
        // A lemma can name a condition twice, and one reason for it is enough.
        clause.sort_unstable();
        clause.dedup();
        for formula in &mut clause {
            if !is_simplified(cx.terms, *formula) {
                continue;
            }
            let simple = cx.rewriter.rewrite(cx.terms, *formula);
            // Two negations make no difference for a literal.
            if signed(cx.terms, simple) == signed(cx.terms, *formula) {
                continue;
            }
            let equation = self.simplest(cx, *formula).expect("they are different");
            let not_formula = cx.terms.make(Op::Not, &[*formula]);
            premises.push(self.step("equiv1", vec![not_formula, simple], vec![equation]));
            *formula = simple;
        }
        if premises.len() == 1 { step } else { self.step("resolution", clause, premises) }
    }

    pub(crate) fn step(
        &mut self,
        rule: &'static str,
        clause: Vec<Term>,
        premises: Vec<StepId>,
    ) -> StepId {
        self.proof.add(Step { clause, rule, premises, args: Vec::new() })
    }

    /// Give the clause of a step to the SAT solver. Its formulas have literals already.
    pub(crate) fn add_clause(&mut self, terms: &Terms, sat: &mut Solver, step: StepId) {
        let clause = &self.proof.steps()[step as usize].clause;
        let lits: Vec<Lit> = clause
            .iter()
            .map(|&formula| self.known_literal(terms, formula).expect("it was just encoded"))
            .collect();
        self.clauses.insert(sat.add_clause(&lits), step);
    }

    fn known_literal(&self, terms: &Terms, formula: Term) -> Option<Lit> {
        let (formula, is_true) = signed(terms, formula);
        self.lits.get(&formula).map(|&lit| if is_true { lit } else { !lit })
    }

    /// The literal of a simplified formula. Adds the clauses that say what it means.
    pub fn literal(
        &mut self,
        cx: &mut Context<'_>,
        sat: &mut Solver,
        formula: Term,
    ) -> Result<Lit, Stop> {
        let mut open = vec![formula];
        while let Some(&next) = open.last() {
            if self.known_literal(cx.terms, next).is_some() {
                open.pop();
                continue;
            }
            let parts = match kind(cx.terms, next) {
                Kind::Connective => cx.terms.args(next).to_vec(),
                Kind::Relation => vec![self.circuit(cx, next)?.0],
                Kind::Leaf => Vec::new(),
            };
            let is_missing = |part: &Term| self.known_literal(cx.terms, *part).is_none();
            let before = open.len();
            open.extend(parts.into_iter().filter(is_missing));
            if open.len() == before {
                self.define(cx.terms, sat, next);
                open.pop();
            }
        }
        Ok(self.known_literal(cx.terms, formula).expect("it was just encoded"))
    }

    /// Give a formula a variable, and say what it means.
    fn define(&mut self, terms: &mut Terms, sat: &mut Solver, formula: Term) {
        self.lits.insert(formula, sat.new_var().positive());
        self.formulas.push(formula);
        match kind(terms, formula) {
            Kind::Leaf if terms.op(formula) == Op::BitOf => {}
            Kind::Leaf => self.new_leaves.push(formula),
            Kind::Relation => {
                let (circuit, equation) = self.circuits[&formula];
                let [not_formula, not_circuit] =
                    [formula, circuit].map(|part| terms.make(Op::Not, &[part]));
                for (rule, clause) in
                    [("equiv1", [not_formula, circuit]), ("equiv2", [formula, not_circuit])]
                {
                    let step = self.step(rule, clause.into(), vec![equation]);
                    self.add_clause(terms, sat, step);
                }
            }
            Kind::Connective => self.define_connective(terms, sat, formula),
        }
    }

    fn define_connective(&mut self, terms: &mut Terms, sat: &mut Solver, formula: Term) {
        let mut parts = vec![formula];
        parts.extend(terms.args(formula));
        for gate in gates(terms, formula) {
            let part = |&sign: &i32| {
                let part = parts[sign.unsigned_abs() as usize - 1];
                if sign > 0 { part } else { terms.make(Op::Not, &[part]) }
            };
            let clause = gate.signs.iter().map(part).collect();
            let last = self.proof.steps().len() as StepId;
            let premises = if gate.rule == RESOLUTION { vec![last - 2, last - 1] } else { vec![] };
            let args = gate.place.map(|place| Arg::Number(place as i64));
            let args = args.into_iter().collect();
            let step = self.proof.add(Step { clause, rule: gate.rule, premises, args });
            self.add_clause(terms, sat, step);
        }
    }

    /// Meet a term and all that it is made of, without saying anything about it.
    pub fn build(
        &mut self,
        cx: &mut Context<'_>,
        sat: &mut Solver,
        term: Term,
    ) -> Result<(), Stop> {
        if cx.terms.is_bool(term) {
            self.literal(cx, sat, term).map(|_| ())
        } else {
            self.circuit(cx, term).map(|_| ())
        }
    }

    /// The bits of a bit-vector, or the formula over bits for a relation.
    fn circuit(&mut self, cx: &mut Context<'_>, root: Term) -> Result<(Term, StepId), Stop> {
        let mut open = vec![root];
        while let Some(&term) = open.last() {
            if self.circuits.contains_key(&term) {
                open.pop();
                continue;
            }
            let other = with_small_circuit(cx.terms, term);
            let needed = match &other {
                Some(other) => slice::from_ref(other),
                None if is_leaf(cx.terms, term) => &[],
                None => cx.terms.args(term),
            };
            let is_missing =
                |&&part: &&Term| !cx.terms.is_bool(part) && !self.circuits.contains_key(&part);
            let before = open.len();
            open.extend(needed.iter().filter(is_missing));
            if open.len() == before {
                let gates = if other.is_some() { 1 } else { cost(cx.terms, term) };
                cx.budget.spend(gates, || self.bytes() + cx.terms.bytes())?;
                let circuit = match other {
                    Some(other) => self.copy_circuit(cx.terms, term, other),
                    None => self.build_circuit(cx, term),
                };
                self.circuits.insert(term, circuit);
                open.pop();
            }
        }
        Ok(self.circuits[&root])
    }

    /// The circuit of a term with the same value as another one.
    fn copy_circuit(&mut self, terms: &mut Terms, term: Term, other: Term) -> (Term, StepId) {
        let (bits, second) = self.circuits[&other];
        let first = self.equation(terms, "polynomial", (term, other), Vec::new());
        (bits, self.equation(terms, "trans", (term, bits), vec![first, second]))
    }

    /// The circuit of a term whose arguments have theirs.
    fn build_circuit(&mut self, cx: &mut Context<'_>, term: Term) -> (Term, StepId) {
        if cx.terms.op(term) == Op::BvValue || is_leaf(cx.terms, term) {
            return self.build_bits(cx.terms, term);
        }
        let (opened, first) = self.open_args(cx.terms, term);
        let (rule, circuit) = circuit(cx.terms, opened).expect("other operators are rewritten");
        let second = self.equation(cx.terms, rule, (opened, circuit), Vec::new());
        let (result, last) = self.simplify_circuit(cx, circuit);
        let steps = [Some(first), Some(second), last];
        let equation = self.chain(cx.terms, (term, result), &steps);
        (result, equation.expect("there are at least two steps"))
    }

    /// A term with the bits of its arguments in their place, and the step that says that
    /// both are equal.
    fn open_args(&mut self, terms: &mut Terms, term: Term) -> (Term, StepId) {
        let mut args = terms.args(term).to_vec();
        let mut premises = Vec::new();
        for arg in &mut args {
            if let Some(&(bits, equation)) = self.circuits.get(arg) {
                *arg = bits;
                premises.push(equation);
            }
        }
        let opened = terms.with_args(term, &args);
        (opened, self.equation(terms, "cong", (term, opened), premises))
    }

    /// The bits of a value, or of a term that can have any value.
    fn build_bits(&mut self, terms: &mut Terms, term: Term) -> (Term, StepId) {
        let value = terms.bits_of(term);
        if value.is_none() {
            self.new_leaves.push(term);
        }
        let bits: Vec<Term> = (0..terms.width(term))
            .map(|place| match &value {
                Some(value) => terms.bool(value.bit(place)),
                None => terms.make_indexed(Op::BitOf, &[place], &[term]),
            })
            .collect();
        let bits = terms.make(Op::FromBits, &bits);
        let rule = if value.is_some() { "bitblast_const" } else { "bitblast_var" };
        (bits, self.equation(terms, rule, (term, bits), Vec::new()))
    }

    /// A circuit with simplified formulas, and the step that says that both are equal. That
    /// leaves much less for the search.
    fn simplify_circuit(&mut self, cx: &mut Context<'_>, circuit: Term) -> (Term, Option<StepId>) {
        if cx.terms.op(circuit) != Op::FromBits {
            return (cx.rewriter.rewrite(cx.terms, circuit), self.simplest(cx, circuit));
        }
        let bits = cx.terms.args(circuit).to_vec();
        let changed: Vec<StepId> = bits.iter().filter_map(|&bit| self.simplest(cx, bit)).collect();
        if changed.is_empty() {
            return (circuit, None);
        }
        let bits: Vec<Term> =
            bits.into_iter().map(|bit| cx.rewriter.rewrite(cx.terms, bit)).collect();
        let result = cx.terms.make(Op::FromBits, &bits);
        (result, Some(self.equation(cx.terms, "cong", (circuit, result), changed)))
    }

    /// A step that says that two terms are equal.
    pub(crate) fn equation(
        &mut self,
        terms: &mut Terms,
        rule: &'static str,
        (a, b): (Term, Term),
        premises: Vec<StepId>,
    ) -> StepId {
        let equation = terms.make(Op::Eq, &[a, b]);
        self.step(rule, vec![equation], premises)
    }

    /// The value of a leaf in the model that the SAT solver just found. Bits that nothing
    /// asked for are false.
    pub fn value(&self, terms: &Terms, leaf: Term, sat: &Solver) -> Option<Value> {
        let is_true = |formula: Term| {
            let lit = self.known_literal(terms, formula);
            lit.and_then(|lit| sat.value(lit)).unwrap_or(false)
        };
        if terms.is_bool(leaf) {
            return Some(Value::Bool(is_true(leaf)));
        }
        let (bits, _) = self.circuits.get(&leaf)?;
        let bits: Vec<bool> = terms.args(*bits).iter().map(|&bit| is_true(bit)).collect();
        Some(Value::Bits(Bits::from_bits(&bits)))
    }

    /// The whole proof, after the SAT solver found that the clauses contradict each other.
    pub fn proof(mut self, terms: &mut Terms, sat: &Solver) -> Proof {
        let last = sat.failed_clause().expect("there is a contradiction");
        for found in sat.proof().expect("it was recorded").needed_for(last) {
            let clause: Vec<Term> = found
                .lits
                .iter()
                .map(|lit| match self.formulas[lit.var().index()] {
                    formula if *lit == lit.var().positive() => formula,
                    formula => terms.make(Op::Not, &[formula]),
                })
                .collect();
            let step = match found.origin {
                Origin::Input => continue,
                Origin::Theory => self.theory_clause(terms, clause),
                Origin::Derived => self.resolution(terms, clause, found.hints),
            };
            self.clauses.insert(found.id, step);
        }
        self.proof.needed()
    }

    /// The step for a clause that follows from others, given by their numbers.
    fn resolution(&mut self, terms: &mut Terms, clause: Vec<Term>, hints: &[u32]) -> StepId {
        // The search starts with what is known, and a resolution with the clause that has
        // nothing left.
        let mut premises: Vec<StepId> = hints.iter().rev().map(|hint| self.clauses[hint]).collect();
        if let &[premise] = &premises[..] {
            premises.extend(self.double_negations(terms, premise));
        }
        let rule = if premises.len() == 1 { "contraction" } else { "resolution" };
        self.step(rule, clause, premises)
    }

    /// A step `(cl (not (not (not x))) x)` for each formula `(not (not x))` of a clause. A
    /// contraction only drops repeated formulas, so it needs these to change the others.
    fn double_negations(&mut self, terms: &mut Terms, step: StepId) -> Vec<StepId> {
        let mut open = self.proof.steps()[step as usize].clause.clone();
        open.sort_unstable();
        open.dedup();
        let mut steps = Vec::new();
        while let Some(formula) = open.pop() {
            let not = |term| (terms.op(term) == Op::Not).then(|| terms.args(term)[0]);
            if let Some(inner) = not(formula).and_then(not) {
                let not_formula = terms.make(Op::Not, &[formula]);
                steps.push(self.step("not_not", vec![not_formula, inner], Vec::new()));
                open.push(inner);
            }
        }
        steps
    }

    /// The step for a clause that a theory gave.
    fn theory_clause(&mut self, terms: &mut Terms, clause: Vec<Term>) -> StepId {
        // No checker accepts a hole, so a fault doesn't stay hidden.
        let Some(axioms) = explain(terms, &clause) else {
            if let Some(factors) = farkas_factors(terms, &clause) {
                return self.contradicting_sum(terms, clause, factors);
            }
            return self.step("hole", clause, Vec::new());
        };
        let mut premises: Vec<StepId> = axioms
            .into_iter()
            .map(|axiom| self.step(axiom.rule, axiom.clause, Vec::new()))
            .collect();
        premises.reverse();
        self.step("resolution", clause, premises)
    }
}

impl Textbook {
    /// The step for comparisons that can't all be false. Each one comes with the number that its
    /// opposite is multiplied with, so that the sum of all is a contradiction.
    fn contradicting_sum(
        &mut self,
        terms: &mut Terms,
        clause: Vec<Term>,
        factors: Vec<Rational>,
    ) -> StepId {
        let args = factors.iter().map(|factor| Arg::Term(terms.number(Sort::REAL, factor)));
        let args = args.collect();
        self.proof.add(Step { clause, rule: "la_generic", premises: Vec::new(), args })
    }
}

fn kind(terms: &Terms, formula: Term) -> Kind {
    match terms.op(formula) {
        Op::True | Op::False | Op::Not | Op::And | Op::Or | Op::Xor | Op::Ite => Kind::Connective,
        Op::Eq => match terms.sort_kind(terms.sort(terms.args(formula)[0])) {
            SortKind::Bool => Kind::Connective,
            SortKind::BitVec(_) => Kind::Relation,
            _ => Kind::Leaf,
        },
        Op::BvUlt | Op::BvSlt => Kind::Relation,
        Op::Le | Op::Lt | Op::Forall => Kind::Leaf,
        Op::Apply | Op::Select | Op::ArrayDiff | Op::BitOf => Kind::Leaf,
        op => unreachable!("{} is rewritten before", op.name()),
    }
}

/// Whether a bit-vector can have any value, as far as the circuits know.
fn is_leaf(terms: &Terms, term: Term) -> bool {
    matches!(terms.op(term), Op::Apply | Op::Select | Op::ArrayDiff)
}

/// Roughly how many gates the circuit of a term has.
fn cost(terms: &Terms, term: Term) -> u64 {
    let widest = terms.args(term).iter().map(|&arg| match *terms.sort_kind(terms.sort(arg)) {
        SortKind::BitVec(width) => u64::from(width),
        _ => 1,
    });
    let width = widest.max().unwrap_or(1);
    match terms.op(term) {
        Op::BvMul | Op::BvUdiv | Op::BvUrem => width * width * 10,
        Op::BvShl | Op::BvLshr | Op::BvAshr => width * 20,
        _ => width * 3 + 1,
    }
}
