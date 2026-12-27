//! Saying something about a few constants that a model shows about many.
//!
//! This is the projection along a model of Komuravelli, Gurfinkel and Chaki, "SMT-Based Model
//! Checking for Recursive Programs", CAV 2014. The result is true in the model, and mostly there
//! are values for the other constants wherever it's true. The search only needs the first, so
//! where the second is hard, a constant just gets its value from the model.

use rustc_hash::{FxHashMap, FxHashSet};
use zorn_rewrite::solve_equation;
use zorn_term::{Evaluator, Linear, Model, Op, Rational, Sort, SortKind, Term, Terms, Value};

/// Literals about the constants that are kept, true in the model. Wherever they are true, there
/// are values for the other constants that make the formulas true. The error says which sort
/// has no terms for its values.
pub(crate) fn project(
    terms: &mut Terms,
    model: Model,
    formulas: &[Term],
    kept: &[Term],
) -> Result<Vec<Term>, String> {
    let literals = literals(terms, &model, formulas);
    let mut work = Projection { model, kept: kept.iter().copied().collect(), literals };
    loop {
        work.use_equations(terms);
        work.use_differences(terms);
        if !work.use_fields(terms) {
            break;
        }
    }
    work.use_bounds(terms);
    work.use_values(terms)?;
    work.literals.sort_unstable();
    work.literals.dedup();
    work.literals.retain(|&literal| terms.op(literal) != Op::True);
    Ok(work.literals)
}

fn are_true(terms: &Terms, model: &Model, formulas: &[Term]) -> bool {
    let mut values = Evaluator::new(terms, model);
    formulas.iter().all(|&formula| values.value(formula).as_bool())
}

/// Literals that are true in the model and make the formulas true.
fn literals(terms: &mut Terms, model: &Model, formulas: &[Term]) -> Vec<Term> {
    debug_assert!(are_true(terms, model, formulas), "the model fits");
    let mut found = Vec::new();
    let mut open: Vec<(Term, bool)> = formulas.iter().map(|&one| (one, true)).collect();
    while !open.is_empty() {
        let mut walk = Walk::new(terms, model);
        walk.run(open);
        let (atoms, choices) = (walk.atoms, walk.choices);
        let old: Vec<Term> = atoms.iter().map(|atom| atom.0).collect();
        let new = terms.substitute_all(&old, &choices);
        // An atom that had a choice inside needs another look without it.
        let (done, others): (Vec<_>, Vec<_>) =
            atoms.into_iter().zip(new).partition(|((old, _), new)| old == new);
        done.into_iter().for_each(|(atom, _)| add_atom(terms, model, &mut found, atom));
        open = others.into_iter().map(|((_, value), new)| (new, value)).collect();
    }
    found
}

/// Add an atom with its value to some literals. One that compares several terms becomes the
/// equations between neighbours, or the inequalities between all, that are true.
fn add_atom(terms: &mut Terms, model: &Model, found: &mut Vec<Term>, (atom, value): (Term, bool)) {
    let (op, args) = (terms.op(atom), terms.args(atom).to_vec());
    if op != Op::Distinct && (op != Op::Eq || args.len() == 2) {
        found.push(if value { atom } else { terms.make(Op::Not, &[atom]) });
        return;
    }
    for (place, &a) in args.iter().enumerate() {
        let next = place + 1;
        let end = if op == Op::Eq { args.len().min(next + 1) } else { args.len() };
        for &b in &args[next..end] {
            let equation = terms.make(Op::Eq, &[a, b]);
            let is_equal = Evaluator::new(terms, model).value(equation).as_bool();
            found.push(if is_equal { equation } else { terms.make(Op::Not, &[equation]) });
        }
    }
}

/// The way from formulas to the atoms that give them their values in a model.
struct Walk<'a> {
    terms: &'a Terms,
    values: Evaluator<'a>,
    /// What was looked at, in formulas and inside of atoms.
    formulas: FxHashSet<(Term, bool)>,
    inside: FxHashSet<Term>,
    atoms: Vec<(Term, bool)>,
    /// The choices between terms inside of the atoms, with the branches that the model takes.
    choices: FxHashMap<Term, Term>,
}

impl<'a> Walk<'a> {
    fn new(terms: &'a Terms, model: &'a Model) -> Walk<'a> {
        Walk {
            terms,
            values: Evaluator::new(terms, model),
            formulas: FxHashSet::default(),
            inside: FxHashSet::default(),
            atoms: Vec::new(),
            choices: FxHashMap::default(),
        }
    }

    fn holds(&mut self, formula: Term) -> bool {
        self.values.value(formula).as_bool()
    }

    fn run(&mut self, mut open: Vec<(Term, bool)>) {
        while let Some((formula, value)) = open.pop() {
            if !self.formulas.insert((formula, value)) {
                continue;
            }
            match self.parts(formula, value) {
                Some(parts) => open.extend(parts),
                None => {
                    self.atoms.push((formula, value));
                    open.extend(self.conditions(formula));
                }
            }
        }
    }

    /// Formulas with values that give a formula its value. An atom has none.
    fn parts(&mut self, formula: Term, value: bool) -> Option<Vec<(Term, bool)>> {
        let (terms, op) = (self.terms, self.terms.op(formula));
        let args = terms.args(formula);
        Some(match op {
            Op::True | Op::False => Vec::new(),
            Op::Not => vec![(args[0], !value)],
            Op::And | Op::Or if (op == Op::And) == value => {
                args.iter().map(|&arg| (arg, value)).collect()
            }
            Op::And | Op::Or => {
                let one = args.iter().find(|&&arg| self.holds(arg) == value);
                vec![(*one.expect("one argument gives the value"), value)]
            }
            Op::Implies => {
                let (last, premises) = args.split_last().expect("it has arguments");
                let parts = premises.iter().map(|&arg| (arg, true)).chain([(*last, false)]);
                match value {
                    false => parts.collect(),
                    true => {
                        let one = { parts }.find(|&(arg, wrong)| self.holds(arg) != wrong);
                        one.into_iter().map(|(arg, wrong)| (arg, !wrong)).collect()
                    }
                }
            }
            Op::Ite => {
                let condition = self.holds(args[0]);
                vec![(args[0], condition), (args[if condition { 1 } else { 2 }], value)]
            }
            Op::Xor | Op::Eq | Op::Distinct if terms.is_bool(args[0]) => {
                args.iter().map(|&arg| (arg, self.holds(arg))).collect()
            }
            _ => return None,
        })
    }

    /// Follow the choices between terms inside of an atom. Returns their conditions.
    fn conditions(&mut self, atom: Term) -> Vec<(Term, bool)> {
        let mut found = Vec::new();
        let is_new = |term| {
            let is_choice = self.terms.op(term) == Op::Ite;
            if is_choice {
                found.push(term);
            }
            !is_choice && self.inside.insert(term)
        };
        self.terms.visit(&[atom], is_new, |_| ());
        let mut conditions = Vec::new();
        for choice in found {
            let args = self.terms.args(choice);
            let condition = self.holds(args[0]);
            conditions.push((args[0], condition));
            self.choices.insert(choice, args[if condition { 1 } else { 2 }]);
        }
        conditions
    }
}

pub(crate) struct Projection {
    pub(crate) model: Model,
    kept: FxHashSet<Term>,
    pub(crate) literals: Vec<Term>,
}

impl Projection {
    /// The constants that still have to go, in the order of their numbers.
    pub(crate) fn others(&self, terms: &Terms) -> Vec<Term> {
        let mut found: Vec<Term> = constants(terms, &self.literals).into_iter().collect();
        found.retain(|constant| !self.kept.contains(constant));
        found.sort_unstable();
        found
    }

    fn replace(&mut self, terms: &mut Terms, constant: Term, by: Term) {
        let replaced = FxHashMap::from_iter([(constant, by)]);
        self.literals = terms.substitute_all(&self.literals, &replaced);
    }

    /// An equation says what a constant is, and then it can be replaced everywhere.
    fn use_equations(&mut self, terms: &mut Terms) {
        loop {
            let is_wanted =
                |terms: &Terms, term| is_constant(terms, term) && !self.kept.contains(&term);
            let by = take_solved(terms, &mut self.literals, is_wanted);
            if by.is_empty() {
                return;
            }
            self.literals = terms.substitute_all(&self.literals, &by);
        }
    }

    /// A constant that only has to differ from some things can go, if its sort has more values
    /// than there are things.
    fn use_differences(&mut self, terms: &mut Terms) {
        for constant in self.others(terms) {
            let is_about = |&literal: &Term| constants(terms, &[literal]).contains(&constant);
            let (about, rest): (Vec<_>, Vec<_>) =
                self.literals.iter().partition(|one| is_about(one));
            let differs = |&literal: &Term| differs_from(terms, literal, constant).is_some();
            let enough = about.len() + 1;
            if about.iter().all(differs)
                && terms.some_values(terms.sort(constant), enough).len() == enough
            {
                self.literals = rest;
            }
        }
    }

    /// A number that only has bounds can go, if the bounds agree with each other.
    fn use_bounds(&mut self, terms: &mut Terms) {
        for constant in self.others(terms) {
            if matches!(terms.sort(constant), Sort::INT | Sort::REAL) {
                self.without_bounds(terms, constant);
            }
        }
    }

    /// Compare the largest lower bound with all others, as in Loos and Weispfenning, "Applying
    /// Linear Quantifier Elimination", The Computer Journal 1993. Nothing changes if a literal
    /// says something else about the number than a bound.
    fn without_bounds(&mut self, terms: &mut Terms, constant: Term) -> Option<()> {
        let Bounds { mut lower, upper, mut rest } =
            Bounds::of(terms, &self.model, &self.literals, constant)?;
        let mut values = Evaluator::new(terms, &self.model);
        let value = |bound: &Bound| (sum_value(&mut values, &bound.sum), bound.is_strict);
        let largest = lower.iter().map(value).enumerate().max_by(|a, b| a.1.cmp(&b.1));
        // Without an upper bound, the number only has to be large enough.
        if let (Some((place, _)), false) = (largest, upper.is_empty()) {
            let most = lower.swap_remove(place);
            // The others aren't above the largest one, and less if only they are strict.
            for one in &lower {
                let is_strict = one.is_strict && !most.is_strict;
                rest.push(one.compare(terms, &most, constant, is_strict));
            }
            for one in &upper {
                let is_strict = one.is_strict || most.is_strict;
                rest.push(most.compare(terms, one, constant, is_strict));
            }
        }
        self.literals = rest;
        Some(())
    }

    /// Give the constants that are left their values.
    fn use_values(&mut self, terms: &mut Terms) -> Result<(), String> {
        for constant in self.others(terms) {
            let value = Evaluator::new(terms, &self.model).value(constant);
            let value = value_term(terms, terms.sort(constant), &value)?;
            self.replace(terms, constant, value);
        }
        Ok(())
    }
}

/// What a literal says that a constant isn't, if that is all it says about it.
fn differs_from(terms: &Terms, literal: Term, constant: Term) -> Option<Term> {
    let equation = (terms.op(literal) == Op::Not).then(|| terms.args(literal)[0])?;
    let (Op::Eq, &[a, b]) = (terms.op(equation), terms.args(equation)) else { return None };
    let other = if a == constant { b } else { a };
    let is_free = |term| !constants(terms, &[term]).contains(&constant);
    ((a == constant || b == constant) && is_free(other)).then_some(other)
}

/// The term that always has a value.
pub(crate) fn value_term(terms: &mut Terms, sort: Sort, value: &Value) -> Result<Term, String> {
    let refused = format!("a Horn clause about values of the sort {}", terms.show_sort(sort));
    terms.value_term(sort, value).ok_or(refused)
}

/// Whether a term is a constant that a model gives a value.
pub(crate) fn is_constant(terms: &Terms, term: Term) -> bool {
    terms.function(term).is_some_and(|function| terms.role(function).is_none())
}

/// All constants in some terms.
pub(crate) fn constants(terms: &Terms, roots: &[Term]) -> FxHashSet<Term> {
    let (mut seen, mut found) = (FxHashSet::default(), FxHashSet::default());
    let mut add = |term| {
        if is_constant(terms, term) {
            found.insert(term);
        }
    };
    terms.visit(roots, |term| seen.insert(term), &mut add);
    found
}

/// Take out equations that say what some wanted constants are. Returns what they say, and none
/// of that has one of these constants in it.
pub(crate) fn take_solved(
    terms: &mut Terms,
    literals: &mut Vec<Term>,
    is_wanted: impl Fn(&Terms, Term) -> bool,
) -> FxHashMap<Term, Term> {
    let mut solved = Solved::default();
    literals.retain(|&literal| {
        let found = solutions(terms, literal, &is_wanted);
        !found.into_iter().any(|one| solved.add(terms, one))
    });
    solved.by
}

/// What some constants are, without any of these constants in it.
#[derive(Default)]
struct Solved {
    by: FxHashMap<Term, Term>,
    /// The constants in what the others are.
    used: FxHashSet<Term>,
}

impl Solved {
    /// Remember what a constant is, if that doesn't get in the way of what is known already.
    /// Returns whether it was remembered.
    fn add(&mut self, terms: &Terms, (constant, by): (Term, Term)) -> bool {
        let inside = constants(terms, &[by]);
        let is_free = !self.used.contains(&constant) && !inside.contains(&constant);
        let is_known = |one: &Term| self.by.contains_key(one);
        if !is_free || is_known(&constant) || inside.iter().any(is_known) {
            return false;
        }
        self.used.extend(inside);
        self.by.insert(constant, by);
        true
    }
}

/// What some wanted constants have to be if a literal is true.
fn solutions(
    terms: &mut Terms,
    literal: Term,
    is_wanted: impl Fn(&Terms, Term) -> bool,
) -> Vec<(Term, Term)> {
    if is_wanted(terms, literal) {
        return vec![(literal, terms.bool(true))];
    }
    let args = terms.args(literal).to_vec();
    match (terms.op(literal), &args[..]) {
        (Op::Not, &[inner]) if is_wanted(terms, inner) => vec![(inner, terms.bool(false))],
        (Op::Eq, &[a, b]) => {
            let mut found = [(a, b), (b, a)].to_vec();
            found.retain(|&(constant, _)| is_wanted(terms, constant));
            match terms.sort_kind(terms.sort(a)) {
                SortKind::Int | SortKind::Real => {
                    found.extend(solve_equation(terms, a, b, is_wanted));
                }
                SortKind::BitVec(_) => found.extend(solve_bits(terms, a, b, is_wanted)),
                _ => {}
            }
            found
        }
        _ => Vec::new(),
    }
}

/// What some wanted constants have to be if two sums of bit-vectors are equal.
fn solve_bits(
    terms: &mut Terms,
    a: Term,
    b: Term,
    is_wanted: impl Fn(&Terms, Term) -> bool,
) -> Vec<(Term, Term)> {
    use Op::{BvAdd, BvMul, BvNeg, BvNot, BvSub, BvXor};
    let is_sum = |term| matches!(terms.op(term), BvAdd | BvMul | BvNeg | BvNot | BvSub | BvXor);
    let (mut seen, mut wanted) = (FxHashSet::default(), Vec::new());
    let is_new = |term| (is_sum(term) || is_wanted(terms, term)) && seen.insert(term);
    terms.visit(&[a, b], is_new, |term| wanted.push(term));
    wanted.retain(|&term| is_wanted(terms, term));
    let solve = |constant| {
        let by = terms.undo(a, b, constant).or_else(|| terms.undo(b, a, constant))?;
        Some((constant, by))
    };
    wanted.into_iter().filter_map(solve).collect()
}

/// A sum that is at most 0, or less.
struct Bound {
    sum: Linear,
    is_strict: bool,
}

/// The bounds that literals have for a number, and the literals that don't mention it.
#[derive(Default)]
struct Bounds {
    lower: Vec<Bound>,
    upper: Vec<Bound>,
    rest: Vec<Term>,
}

impl Bounds {
    fn of(terms: &Terms, model: &Model, literals: &[Term], constant: Term) -> Option<Bounds> {
        let mut all = Bounds::default();
        for &literal in literals {
            if !constants(terms, &[literal]).contains(&constant) {
                all.rest.push(literal);
                continue;
            }
            let (bound, is_lower) = Bound::read(terms, model, literal)?.about(terms, constant)?;
            if is_lower { &mut all.lower } else { &mut all.upper }.push(bound);
        }
        Some(all)
    }
}

impl Bound {
    /// The bound that this gives for a constant, and whether that is a lower one. For a whole
    /// number there is only one if it has no factor.
    fn about(mut self, terms: &Terms, constant: Term) -> Option<(Bound, bool)> {
        let place = self.sum.parts.iter().position(|part| part.0 == constant)?;
        let factor = self.sum.parts.remove(place).1;
        let others: Vec<Term> = self.sum.parts.iter().map(|part| part.0).collect();
        let has_factor = terms.sort(constant) == Sort::INT && factor.abs() != Rational::ONE;
        if has_factor || constants(terms, &others).contains(&constant) {
            return None;
        }
        // From `factor * constant + sum <= 0`.
        self.sum.scale(&-&(&Rational::ONE / &factor));
        Some((self, factor.is_negative()))
    }

    /// Read a literal that is true in a model. An inequality says less than it could, but
    /// the model shows which side is larger.
    fn read(terms: &Terms, model: &Model, literal: Term) -> Option<Bound> {
        let is_negated = terms.op(literal) == Op::Not;
        let atom = if is_negated { terms.args(literal)[0] } else { literal };
        let &[a, b] = terms.args(atom) else { return None };
        if !matches!(terms.sort(a), Sort::INT | Sort::REAL) {
            return None;
        }
        let value = |term| Evaluator::new(terms, model).value(term);
        let (small, large, is_strict) = match (terms.op(atom), is_negated) {
            (Op::Le, false) | (Op::Gt, true) => (a, b, false),
            (Op::Lt, false) | (Op::Ge, true) => (a, b, true),
            (Op::Ge, false) | (Op::Lt, true) => (b, a, false),
            (Op::Gt, false) | (Op::Le, true) => (b, a, true),
            (Op::Eq, true) if value(a).as_number() < value(b).as_number() => (a, b, true),
            (Op::Eq, true) => (b, a, true),
            _ => return None,
        };
        let mut sum = Linear::of(terms, small);
        sum.add(terms, large, &Rational::from(-1));
        sum.tidy();
        let is_whole = terms.sort(a) == Sort::INT;
        if is_whole && is_strict {
            sum.constant = &sum.constant + &Rational::ONE;
        }
        Some(Bound { sum, is_strict: is_strict && !is_whole })
    }

    /// Says that this sum, as a lower bound, isn't above another one.
    fn compare(&self, terms: &mut Terms, other: &Bound, constant: Term, is_strict: bool) -> Term {
        let sort = terms.sort(constant);
        let sides = [self.sum.build(terms, sort), other.sum.build(terms, sort)];
        terms.make(if is_strict { Op::Lt } else { Op::Le }, &sides)
    }
}

fn sum_value(values: &mut Evaluator<'_>, sum: &Linear) -> Rational {
    let parts = sum.parts.iter().map(|(part, factor)| match values.value(*part) {
        Value::Number(number) => &number * factor,
        other => unreachable!("a sum of numbers has {other:?}"),
    });
    parts.fold(sum.constant.clone(), |sum, part| &sum + &part)
}

#[cfg(test)]
mod tests;
