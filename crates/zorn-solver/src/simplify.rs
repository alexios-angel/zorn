//! Simplifying formulas by what others say.
//!
//! A formula `x = t` defines `x`, if nothing else is known about `x` yet. Then `t` can
//! take its place everywhere, and the formula itself isn't needed any more. That often
//! makes the rest much smaller, and it is how most programs and circuits are written
//! down. Definitions end with the level that they belong to.

use rustc_hash::{FxHashMap, FxHashSet};
use zorn_proof::{Context, Textbook};
use zorn_rewrite::solve_equation;
use zorn_sat::Stop;
use zorn_term::{Evaluator, Model, Op, Sort, SortKind, Term, Terms};

use crate::answer::Reason;
use crate::engine::has_quantifier;
use crate::floats::facts_without_floats;
use crate::skeleton::use_structure;

/// New definitions can lead to others. After this many rounds, the rest stays as it is.
const MAX_ROUNDS: usize = 60;

/// Simplifies the formulas of the open levels.
#[derive(Default)]
pub(crate) struct Simplifier {
    /// Each term that was met, with its simplest form under the open definitions.
    simplified: Vec<(Term, Term)>,
    /// For each term, one more than its place in `simplified`, or 0.
    places: Vec<u32>,
    /// Constants with what they are equal to. A later constant can occur in the
    /// definition of an earlier one, but not the other way round.
    definitions: Vec<(Term, Term)>,
    defined: FxHashMap<Term, Term>,
    levels: Vec<Mark>,
    /// Gets a reason for each fact, if there has to be a proof.
    proof: Option<Textbook>,
}

/// The state at some moment.
#[derive(Clone, Copy)]
pub(crate) struct Mark {
    simplified: usize,
    definitions: usize,
}

impl Simplifier {
    /// Open a level.
    pub(crate) fn push(&mut self) {
        self.levels.push(self.mark());
    }

    /// Close the last level, and forget what was learned in it.
    pub(crate) fn pop(&mut self) {
        let mark = self.levels.pop().expect("a level is open");
        self.go_back(mark);
    }

    pub(crate) fn mark(&self) -> Mark {
        Mark { simplified: self.simplified.len(), definitions: self.definitions.len() }
    }

    pub(crate) fn go_back(&mut self, mark: Mark) {
        self.forget(mark.simplified);
        for (constant, _) in self.definitions.drain(mark.definitions..) {
            self.defined.remove(&constant);
        }
    }

    fn forget(&mut self, from: usize) {
        self.proof.iter_mut().for_each(Textbook::forget_definitions);
        for (term, _) in self.simplified.drain(from..) {
            self.places[term.index()] = 0;
        }
    }

    /// Add the constants to a model that don't occur in the simplified formulas.
    pub(crate) fn complete(&self, terms: &Terms, model: &mut Model) {
        let mut values = Evaluator::new(terms, model);
        let mut defined = Vec::new();
        for &(constant, definition) in self.definitions.iter().rev() {
            let value = values.value(definition);
            values.set(constant, value.clone());
            defined.push((constant, value));
        }
        for (constant, value) in defined {
            let function = terms.function(constant).expect("a constant is a function");
            model.set(terms, function, Vec::new(), value);
        }
    }

    /// Add formulas that are true on this level, and use what they define. Together
    /// with the definitions, they mean the same as the facts that are returned.
    pub(crate) fn add(
        &mut self,
        cx: &mut Context<'_>,
        formulas: &[Term],
    ) -> Result<Vec<Term>, Stop> {
        let start = self.mark();
        let facts = self.find_facts(cx, formulas, start);
        if facts.is_err() {
            self.go_back(start);
        }
        facts
    }

    /// Like [`Simplifier::add`] in a new session, but with a reason for each fact.
    pub(crate) fn add_with_reasons(
        cx: &mut Context<'_>,
        formulas: &[Term],
    ) -> Result<(Vec<Term>, Textbook), Reason> {
        let mut simplifier = Simplifier::with_reasons(formulas);
        let facts = simplifier.add(cx, formulas)?;
        simplifier.finish(cx, &facts)
    }

    /// The same without using what the formulas define. That could change a quantifier, and then
    /// an instance of it wouldn't fit any more.
    pub(crate) fn rewrite_with_reasons(
        cx: &mut Context<'_>,
        formulas: &[Term],
    ) -> Result<(Vec<Term>, Textbook), Reason> {
        let mut simplifier = Simplifier::with_reasons(formulas);
        let facts = simplifier.simplify_facts(cx, formulas)?;
        simplifier.finish(cx, &facts)
    }

    fn with_reasons(formulas: &[Term]) -> Simplifier {
        let mut proof = Textbook::default();
        formulas.iter().for_each(|&formula| proof.assume(formula));
        Simplifier { proof: Some(proof), ..Simplifier::default() }
    }

    fn finish(self, cx: &mut Context<'_>, facts: &[Term]) -> Result<(Vec<Term>, Textbook), Reason> {
        let mut proof = self.proof.expect("it has reasons");
        Ok((facts_without_floats(cx, &mut proof, facts)?, proof))
    }

    fn find_facts(
        &mut self,
        cx: &mut Context<'_>,
        formulas: &[Term],
        start: Mark,
    ) -> Result<Vec<Term>, Stop> {
        let mut facts = formulas.to_vec();
        // Constants with a definition that led back to them. Another one may not.
        let mut circular = FxHashSet::default();
        for round in 0..=MAX_ROUNDS {
            facts = self.simplify_facts(cx, &facts)?;
            if round == MAX_ROUNDS {
                break;
            }
            let first = self.definitions.len();
            let rest = self.take_definitions(cx, &facts, start, &circular);
            if self.definitions.len() == first {
                let Some(others) = self.use_structure(cx, &rest)? else { break };
                facts = others;
                continue;
            }
            // These may contain constants that have a definition now.
            self.forget(start.simplified);
            facts = rest;
            facts.extend(self.simplify_definitions(cx, first, &mut circular)?);
        }
        Ok(facts)
    }

    /// Other facts that follow from the structure of these, if there are any. They have no
    /// proofs, so a proof has to do without them.
    fn use_structure(
        &mut self,
        cx: &mut Context<'_>,
        facts: &[Term],
    ) -> Result<Option<Vec<Term>>, Stop> {
        if self.proof.is_some() {
            return Ok(None);
        }
        let (others, steps) = use_structure(cx.terms, facts);
        cx.budget.spend(steps, || cx.terms.bytes())?;
        Ok(others)
    }

    /// Use the definitions from this place on in all the others. Returns those that lead
    /// back to themselves as formulas, because they aren't definitions.
    fn simplify_definitions(
        &mut self,
        cx: &mut Context<'_>,
        first: usize,
        circular: &mut FxHashSet<(Term, Term)>,
    ) -> Result<Vec<Term>, Stop> {
        let mut formulas = Vec::new();
        for index in first..self.definitions.len() {
            let (constant, definition) = self.definitions[index];
            let result = self.simplify(cx, constant)?;
            if let Some(proof) = &mut self.proof {
                let same = proof.simplify_definition(cx, constant, &self.defined);
                debug_assert_eq!(result, same);
            }
            if let Some(definition) = self.defined.get_mut(&constant) {
                *definition = result;
                self.definitions[index].1 = result;
            } else {
                circular.insert((constant, definition));
                formulas.push(cx.terms.make(Op::Eq, &[constant, definition]));
            }
        }
        self.definitions.retain(|(constant, _)| self.defined.contains_key(constant));
        Ok(formulas)
    }

    /// The formulas in their simplest form, one for each part of a conjunction.
    fn simplify_facts(
        &mut self,
        cx: &mut Context<'_>,
        formulas: &[Term],
    ) -> Result<Vec<Term>, Stop> {
        let mut open = Vec::with_capacity(formulas.len());
        for &formula in formulas {
            open.push(self.simplify(cx, formula)?);
            if let Some(proof) = &mut self.proof {
                let same = proof.simplify_fact(cx, formula, &self.defined);
                debug_assert_eq!(open.last(), Some(&same));
            }
        }
        open.reverse();
        let (mut facts, mut known) = (Vec::new(), FxHashSet::default());
        while let Some(part) = open.pop() {
            match cx.terms.op(part) {
                Op::And => {
                    open.extend(cx.terms.args(part).iter().rev());
                    self.proof.iter_mut().for_each(|proof| proof.split_fact(cx.terms, part));
                }
                Op::True => {}
                Op::False => return Ok(vec![part]),
                _ if known.insert(part) => facts.push(part),
                _ => {}
            }
        }
        Ok(facts)
    }

    /// Turn facts into definitions where possible, and return the others.
    fn take_definitions(
        &mut self,
        cx: &mut Context<'_>,
        facts: &[Term],
        start: Mark,
        circular: &FxHashSet<(Term, Term)>,
    ) -> Vec<Term> {
        let mut rest = Vec::new();
        for &fact in facts {
            // Nobody can work out a definition with a quantifier in it.
            let has_quantifier = cx.terms.has_quantifiers() && has_quantifier(cx.terms, &[fact]);
            let pairs = if has_quantifier { vec![] } else { possible_definitions(cx.terms, fact) };
            let found = pairs.into_iter().find(|pair| {
                let constant = &pair.0;
                // A constant that was used before has to keep its meaning there.
                let place = self.places.get(constant.index()).map_or(0, |&place| place as usize);
                let is_old = place != 0 && place <= start.simplified;
                !is_old && !circular.contains(pair) && !self.defined.contains_key(constant)
            });
            let Some((constant, definition)) = found else {
                rest.push(fact);
                continue;
            };
            self.defined.insert(constant, definition);
            self.definitions.push((constant, definition));
            if let Some(proof) = &mut self.proof {
                proof.define_constant(cx, fact, constant, definition);
            }
        }
        rest
    }

    fn result(&self, term: Term) -> Option<Term> {
        let place = self.places.get(term.index()).copied().unwrap_or(0);
        place.checked_sub(1).map(|place| self.simplified[place as usize].1)
    }

    fn set_result(&mut self, terms: &Terms, term: Term, result: Term) {
        self.places.resize(terms.len().max(self.places.len()), 0);
        self.simplified.push((term, result));
        self.places[term.index()] = self.simplified.len() as u32;
    }

    /// The simplest form of a term under the open definitions.
    pub(crate) fn simplify(&mut self, cx: &mut Context<'_>, root: Term) -> Result<Term, Stop> {
        let mut open = vec![root];
        // Constants whose definition is being simplified.
        let mut waiting = FxHashSet::default();
        while let Some(&term) = open.last() {
            if self.result(term).is_some() {
                open.pop();
                continue;
            }
            cx.budget.spend(1, || cx.terms.bytes())?;
            if let Some(&definition) = self.defined.get(&term) {
                if let Some(result) = self.result(definition) {
                    self.set_result(cx.terms, term, result);
                } else if waiting.insert(term) {
                    open.push(definition);
                } else {
                    // The definition leads back to the constant, so it's none.
                    self.defined.remove(&term);
                    self.set_result(cx.terms, term, term);
                }
                continue;
            }
            let before = open.len();
            open.extend(cx.terms.args(term).iter().filter(|&&arg| self.result(arg).is_none()));
            if open.len() == before {
                let simplest = |arg: &Term| self.result(*arg).expect("it was just found");
                let args: Vec<Term> = cx.terms.args(term).iter().map(simplest).collect();
                let same = args == cx.terms.args(term);
                let with_args = if same { term } else { cx.terms.with_args(term, &args) };
                let result = cx.rewriter.rewrite(cx.terms, with_args);
                self.set_result(cx.terms, term, result);
            }
        }
        Ok(self.result(root).expect("it was just found"))
    }
}

/// Whether a term is an unknown without arguments. A constructor without any is a value.
fn is_constant(terms: &Terms, term: Term) -> bool {
    let is_alone = terms.op(term) == Op::Apply && terms.args(term).is_empty();
    is_alone && terms.role_of(term).is_none()
}

/// What a fact says about constants: pairs of a constant and what it's equal to.
fn possible_definitions(terms: &mut Terms, fact: Term) -> Vec<(Term, Term)> {
    if is_constant(terms, fact) {
        return vec![(fact, terms.bool(true))];
    }
    let (equation, is_negated) = match terms.op(fact) {
        Op::Not => (terms.args(fact)[0], true),
        _ => (fact, false),
    };
    if is_negated && is_constant(terms, equation) {
        return vec![(equation, terms.bool(false))];
    }
    let (Op::Eq, &[a, b]) = (terms.op(equation), terms.args(equation)) else { return vec![] };
    if !is_negated && matches!(terms.sort(a), Sort::INT | Sort::REAL) {
        return solve_equation(terms, a, b, is_constant);
    }
    // If there are two values, the other value is the only one that differs.
    let negation = match terms.sort_kind(terms.sort(a)) {
        SortKind::Bool => Some(Op::Not),
        SortKind::BitVec(1) => Some(Op::BvNot),
        _ => None,
    };
    let mut found = Vec::new();
    for (constant, other) in [(a, b), (b, a)] {
        if is_constant(terms, constant) {
            match negation {
                _ if !is_negated => found.push((constant, other)),
                Some(negation) => found.push((constant, terms.make(negation, &[other]))),
                None => {}
            }
        }
    }
    found
}
