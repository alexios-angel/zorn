//! Values of datatypes in a projection. What is said about such a value becomes something about
//! its fields, so that each constant in it can go on its own.
//!
//! This follows Bjørner and Janota, "Playing with Quantified Satisfaction", LPAR 2015.

use rustc_hash::{FxHashMap, FxHashSet};
use zorn_term::{Evaluator, Function, Op, Role, Term, Terms, Value};

use crate::project::{Projection, constants};

impl Projection {
    /// Take values apart that are built from other terms, and constants that have to go and of
    /// which a field matters. Returns whether anything changed.
    pub(crate) fn use_fields(&mut self, terms: &mut Terms) -> bool {
        let others: FxHashSet<Term> = self.others(terms).into_iter().collect();
        let mut open = std::mem::take(&mut self.literals);
        let mut is_new = false;
        while let Some(literal) = open.pop() {
            match self.about_fields(terms, &others, literal) {
                Some(parts) => {
                    open.extend(parts);
                    is_new = true;
                }
                None => self.literals.push(literal),
            }
        }
        let mut by = FxHashMap::default();
        let values = with_fields(terms, &self.literals);
        for &value in &values {
            if let Some(Role::Constructor(place)) = terms.role_of(value) {
                let parts = terms.args(value).to_vec();
                open_value(terms, value, place, &parts, &mut by);
            }
        }
        // These parts can have a constant in them, which must not be replaced elsewhere only.
        if by.is_empty() {
            for value in values.into_iter().filter(|value| others.contains(value)) {
                self.build(terms, value, &mut by);
            }
        }
        self.literals = terms.substitute_all(&self.literals, &by);
        is_new || !by.is_empty()
    }

    /// What an equation between two values says about their fields, if one of them is built. When
    /// they differ, one field where they do is enough, and that only helps if a constant in it
    /// has to go.
    fn about_fields(
        &self,
        terms: &mut Terms,
        others: &FxHashSet<Term>,
        literal: Term,
    ) -> Option<Vec<Term>> {
        let is_negated = terms.op(literal) == Op::Not;
        let atom = if is_negated { terms.args(literal)[0] } else { literal };
        let (Op::Eq, &[a, b]) = (terms.op(atom), terms.args(atom)) else { return None };
        let is_wanted = |&(built, _): &(Term, Term)| {
            matches!(terms.role_of(built), Some(Role::Constructor(_)))
                && (!is_negated || has_any(terms, built, others))
        };
        let (built, other) = [(a, b), (b, a)].into_iter().find(is_wanted)?;
        let mut parts = same_parts(terms, built, other);
        if is_negated {
            let place = parts.iter().position(|&part| !self.holds(terms, part))?;
            let differs = match terms.op(parts[place]) {
                Op::False => terms.bool(true),
                _ => terms.make(Op::Not, &[parts[place]]),
            };
            // The fields only count if the constructor is the same one.
            parts.truncate(place.min(1));
            parts.push(differs);
        }
        Some(parts)
    }

    fn holds(&self, terms: &Terms, formula: Term) -> bool {
        Evaluator::new(terms, &self.model).value(formula).as_bool()
    }

    /// Say that a constant is built as in the model, from a new constant for each field.
    fn build(&mut self, terms: &mut Terms, constant: Term, by: &mut FxHashMap<Term, Term>) {
        let value = Evaluator::new(terms, &self.model).value(constant);
        let Value::Data(place, values) = value else { unreachable!("only these have fields") };
        let built = terms.constructors(terms.sort(constant))[place as usize].function;
        let mut parts = Vec::new();
        for (value, sort) in values.iter().zip(terms.signature(built).params.clone()) {
            let part = terms.fresh("field", sort);
            let function = terms.function(part).expect("a constant is a function");
            self.model.set(terms, function, Vec::new(), value.clone());
            parts.push(part);
        }
        open_value(terms, constant, place as usize, &parts, by);
        by.insert(constant, apply(terms, built, &parts));
    }
}

/// What the testers and the fields give for a value that is built from these parts.
fn open_value(
    terms: &mut Terms,
    value: Term,
    place: usize,
    parts: &[Term],
    by: &mut FxHashMap<Term, Term>,
) {
    let all = terms.constructors(terms.sort(value)).to_vec();
    for (number, constructor) in all.iter().enumerate() {
        by.insert(apply(terms, constructor.tester, &[value]), terms.bool(number == place));
    }
    for (&field, &part) in all[place].fields.iter().zip(parts) {
        by.insert(apply(terms, field, &[value]), part);
    }
}

fn apply(terms: &mut Terms, function: Function, args: &[Term]) -> Term {
    terms.apply(function, args).expect("the sorts are those of the datatype")
}

/// What makes a value equal to one that is built: the constructor, then each field.
fn same_parts(terms: &mut Terms, built: Term, other: Term) -> Vec<Term> {
    let Some(Role::Constructor(place)) = terms.role_of(built) else { return Vec::new() };
    let mut parts = vec![is_built_by(terms, other, place)];
    for (number, arg) in terms.args(built).to_vec().into_iter().enumerate() {
        let field = field_of(terms, other, place, number);
        parts.push(terms.make(Op::Eq, &[field, arg]));
    }
    parts
}

/// Says that a value was built by the constructor at this place.
fn is_built_by(terms: &mut Terms, value: Term, place: usize) -> Term {
    if let Some(Role::Constructor(built)) = terms.role_of(value) {
        return terms.bool(built == place);
    }
    let tester = terms.constructors(terms.sort(value))[place].tester;
    apply(terms, tester, &[value])
}

/// A field of a value that was built by the constructor at this place.
fn field_of(terms: &mut Terms, value: Term, place: usize, number: usize) -> Term {
    if terms.role_of(value) == Some(Role::Constructor(place)) {
        return terms.args(value)[number];
    }
    let field = terms.constructors(terms.sort(value))[place].fields[number];
    apply(terms, field, &[value])
}

/// Whether one of these constants is in a term.
fn has_any(terms: &Terms, term: Term, wanted: &FxHashSet<Term>) -> bool {
    constants(terms, &[term]).iter().any(|one| wanted.contains(one))
}

/// The terms of which literals ask for a field, or for the constructor.
fn with_fields(terms: &Terms, literals: &[Term]) -> Vec<Term> {
    let (mut seen, mut found) = (FxHashSet::default(), Vec::new());
    let add = |term| {
        let Some(Role::Field(..) | Role::Tester(_)) = terms.role_of(term) else { return };
        let value = terms.args(term)[0];
        match (terms.role_of(term), terms.role_of(value)) {
            // Nobody says what this gives, so it stays as it is.
            (Some(Role::Field(place, _)), Some(Role::Constructor(built))) if place != built => (),
            _ => found.push(value),
        }
    };
    terms.visit(literals, |term| seen.insert(term), add);
    found.sort_unstable();
    found.dedup();
    found
}
