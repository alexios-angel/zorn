//! Applying the rules until none is left that applies.

use std::sync::LazyLock;

use zorn_term::{Evaluator, Model, Op, Term, Terms, Value};

use crate::data::simplify_data;
use crate::linear::{divides_by_zero, is_about_numbers, simplify_number};
use crate::pattern::Rule;
use crate::quantifier::simplify_quantifier;
use crate::rules::RULES;
use crate::sum::{simplify_equation, simplify_product, simplify_sum};

/// The terms that the letters of a rule stand for in a term that it was applied to, in the
/// order in which its pattern first has them.
pub fn letters(terms: &Terms, rule: u16, term: Term) -> Vec<Term> {
    let rules = &BY_OP[terms.op(term) as usize];
    let (_, rule) = rules.iter().find(|(place, _)| *place == rule).expect("a rule of the table");
    let letters = rule.letters(terms, term).expect("the rule was applied");
    letters.terms.into_iter().flatten().collect()
}

/// The rules for each operator, with their places in the table.
static BY_OP: LazyLock<Vec<Vec<(u16, Rule)>>> = LazyLock::new(|| {
    let mut by_op: Vec<Vec<(u16, Rule)>> = Op::ALL.iter().map(|_| Vec::new()).collect();
    for (place, text) in RULES.iter().enumerate() {
        let rule = Rule::new(text);
        by_op[rule.op() as usize].push((place as u16, rule));
    }
    by_op
});

/// Why two terms are equal.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Reason {
    /// The arguments were simplified.
    Arguments,
    /// All arguments are values.
    Value,
    /// An operator with many arguments, such as `distinct`, was written with others.
    Definition,
    /// The rule at this place of [`RULES`].
    Rule(u16),
    /// Doubles and nested conjunctions are gone, or a contradiction was found.
    Conjunction,
    /// Both are the same sum, or equations that say the same.
    Sum,
    /// Both are the same number, or compare the same numbers.
    Number,
    /// Both are the same product.
    Product,
    /// The two arguments changed places.
    Order,
    /// A quantifier became simpler, or went away.
    Quantifier,
    /// What a constructor, a field or a tester says is clear.
    Data,
}

/// Simplifies terms, and remembers how.
#[derive(Default)]
pub struct Rewriter {
    /// What was found out about each term.
    entries: Vec<Entry>,
}

#[derive(Clone, Copy, Default)]
struct Entry {
    /// The simplest form.
    result: Option<Term>,
    /// The first step towards it.
    step: Option<(Reason, Term)>,
}

impl Rewriter {
    /// A rewriter that hasn't seen any term.
    pub fn new() -> Rewriter {
        Rewriter::default()
    }

    /// The simplest form of a term. The two are equal in every model.
    pub fn rewrite(&mut self, terms: &mut Terms, root: Term) -> Term {
        let mut open = vec![root];
        while let Some(&term) = open.last() {
            self.entries.resize(terms.len().max(self.entries.len()), Entry::default());
            let entry = self.entries[term.index()];
            if entry.result.is_some() {
                open.pop();
                continue;
            }
            let step = entry.step.or_else(|| {
                let missing = |arg: &Term| self.entries[arg.index()].result.is_none();
                let before = open.len();
                open.extend(terms.args(term).iter().copied().filter(missing));
                if open.len() > before { None } else { self.step(terms, term) }
            });
            if open.last() != Some(&term) {
                self.stop_loops(&open, term);
                continue;
            }
            let Some((_, next)) = step else {
                self.entries[term.index()].result = Some(term);
                continue;
            };
            self.entries.resize(terms.len().max(self.entries.len()), Entry::default());
            self.entries[term.index()].step = step;
            match self.entries[next.index()] {
                Entry { result: Some(result), .. } => {
                    self.entries[term.index()].result = Some(result);
                }
                Entry { step: Some(_), .. } => self.end_loop(next),
                _ => open.push(next),
            }
        }
        self.entries[root.index()].result.expect("it was just found")
    }

    /// Arguments that wait for a step to finish would wait forever.
    fn stop_loops(&mut self, open: &[Term], term: Term) {
        let place = open.iter().rposition(|&other| other == term).expect("the term is open");
        for &arg in &open[place + 1..] {
            if self.entries[arg.index()].step.is_some() {
                self.end_loop(arg);
            }
        }
    }

    /// The steps lead back to a term. It's as simple as it gets then. That shouldn't
    /// happen, but it does no harm: all terms on the way are equal.
    fn end_loop(&mut self, term: Term) {
        debug_assert!(false, "the rules go in circles");
        self.entries[term.index()] = Entry { result: Some(term), step: None };
    }

    /// The steps from a term to its simplest form, which must be known.
    pub fn steps(&self, term: Term) -> impl Iterator<Item = (Reason, Term)> {
        std::iter::successors(self.entries[term.index()].step, |(_, term)| {
            self.entries[term.index()].step
        })
    }

    /// One step for a term whose arguments are as simple as they get.
    fn step(&self, terms: &mut Terms, term: Term) -> Option<(Reason, Term)> {
        let args = terms.args(term);
        if args.is_empty() {
            return None;
        }
        let simplest = |arg: &Term| self.entries[arg.index()].result.expect("it was visited");
        if args.iter().any(|arg| simplest(arg) != *arg) {
            let args: Vec<Term> = args.iter().map(simplest).collect();
            return Some((Reason::Arguments, terms.with_args(term, &args)));
        }
        match terms.op(term) {
            Op::Forall | Op::Exists => {
                let result = simplify_quantifier(terms, term);
                return result.map(|result| (Reason::Quantifier, result));
            }
            Op::Pattern => return None,
            _ => {}
        }
        if let Some(value) = evaluate(terms, term) {
            return Some((Reason::Value, value));
        }
        if is_about_numbers(terms, term) {
            return simplify_number(terms, term).map(|result| (Reason::Number, result));
        }
        if let Some(result) = define(terms, term) {
            return Some((Reason::Definition, result));
        }
        if let Some(result) = simplify_data(terms, term) {
            return Some((Reason::Data, result));
        }
        for (place, rule) in &BY_OP[terms.op(term) as usize] {
            if let Some(result) = rule.apply(terms, term) {
                return Some((Reason::Rule(*place), result));
            }
        }
        last_step(terms, term)
    }
}

/// One step for a term that no rule of the tables fits.
fn last_step(terms: &mut Terms, term: Term) -> Option<(Reason, Term)> {
    match terms.op(term) {
        Op::And => simplify_and(terms, term).map(|result| (Reason::Conjunction, result)),
        // Sums and products choose the order of their parts themselves.
        Op::BvAdd => simplify_sum(terms, term).map(|result| (Reason::Sum, result)),
        Op::BvMul => match simplify_product(terms, term) {
            Some(result) => Some((Reason::Product, result)),
            None => simplify_sum(terms, term).map(|result| (Reason::Sum, result)),
        },
        Op::Eq => match simplify_equation(terms, term) {
            Some(result) => Some((Reason::Sum, result)),
            None => in_order(terms, term),
        },
        _ => in_order(terms, term),
    }
}

/// The value of a term whose arguments are all values.
fn evaluate(terms: &mut Terms, term: Term) -> Option<Term> {
    let is_value = |&arg: &Term| match terms.op(arg) {
        Op::BvValue | Op::NumValue | Op::True | Op::False => true,
        Op::Fp => terms.float_of(arg).is_some(),
        _ => terms.rounding_of(arg).is_some(),
    };
    let is_open = terms.op(term) == Op::Apply || divides_by_zero(terms, term);
    if is_open || !terms.args(term).iter().all(is_value) || terms.is_left_open(term) {
        return None;
    }
    match Evaluator::new(terms, &Model::default()).value(term) {
        Value::Bool(value) => Some(terms.bool(value)),
        Value::Bits(bits) => Some(terms.bits(&bits)),
        Value::Number(number) => Some(terms.number(terms.sort(term), &number)),
        Value::Rounding(mode) => Some(terms.rounding(mode)),
        // A value is made of three others, so it may be the term itself.
        Value::Float(float) => Some(terms.float(&float)).filter(|&value| value != term),
        _ => None,
    }
}

/// Write an operator with one argument, or with more than two, in terms of others.
fn define(terms: &mut Terms, term: Term) -> Option<Term> {
    let (op, args) = (terms.op(term), terms.args(term).to_vec());
    let not = |terms: &mut Terms, term| terms.make(Op::Not, &[term]);
    match (op, &args[..]) {
        (Op::And, _) => None,
        (Op::Or | Op::Xor | Op::Implies, &[only]) => Some(only),
        (Op::Or, [_, _, _, ..]) => {
            let nots: Vec<Term> = args.iter().map(|&arg| not(terms, arg)).collect();
            let and = terms.make(Op::And, &nots);
            Some(not(terms, and))
        }
        // All but the last argument are conditions.
        (Op::Implies, [conditions @ .., last]) if args.len() > 2 => {
            let mut all = conditions.to_vec();
            all.push(not(terms, *last));
            let and = terms.make(Op::And, &all);
            Some(not(terms, and))
        }
        (Op::Eq, [_, _, _, ..]) => {
            let pairs: Vec<Term> = args.windows(2).map(|pair| terms.make(Op::Eq, pair)).collect();
            Some(terms.make(Op::And, &pairs))
        }
        (Op::Distinct, _) => {
            let pairs = (0..args.len()).flat_map(|b| (0..b).map(move |a| (a, b)));
            let differ: Vec<Term> = pairs
                .map(|(a, b)| {
                    let equal = terms.make(Op::Eq, &[args[a], args[b]]);
                    not(terms, equal)
                })
                .collect();
            Some(if let [one] = differ[..] { one } else { terms.make(Op::And, &differ) })
        }
        (Op::Concat, [first @ .., last]) if args.len() > 2 => {
            let join = |low: Term, &high: &Term| terms.make(Op::Concat, &[high, low]);
            Some(first.iter().rev().fold(*last, join))
        }
        // The others group from the left.
        (_, [first, rest @ ..]) if args.len() > 2 && op.is_commutative() => {
            Some(rest.iter().fold(*first, |sum, &arg| terms.make(op, &[sum, arg])))
        }
        _ => None,
    }
}

/// Nested conjunctions are only taken apart up to this many arguments, so that
/// large shared ones aren't copied.
const MAX_CONJUNCTION: usize = 64;

/// A conjunction without doubles and without other conjunctions in it.
fn simplify_and(terms: &mut Terms, term: Term) -> Option<Term> {
    let args = terms.args(term);
    let mut parts = Vec::with_capacity(args.len());
    let mut len = args.len();
    for &arg in args {
        let inner = terms.args(arg);
        if terms.op(arg) == Op::And && len + inner.len() <= MAX_CONJUNCTION {
            len += inner.len();
            parts.extend(inner);
        } else {
            parts.push(arg);
        }
    }
    parts.sort_unstable();
    parts.dedup();
    let is_false = |&part: &Term| {
        terms.op(part) == Op::False
            || terms.op(part) == Op::Not && parts.binary_search(&terms.args(part)[0]).is_ok()
    };
    if parts.iter().any(is_false) {
        return Some(terms.bool(false));
    }
    parts.retain(|&part| terms.op(part) != Op::True);
    let result = match parts[..] {
        [] => terms.bool(true),
        [one] => one,
        _ => terms.make(Op::And, &parts),
    };
    (result != term).then_some(result)
}

/// The arguments of a commutative operator in a fixed order, values at the end.
fn in_order(terms: &mut Terms, term: Term) -> Option<(Reason, Term)> {
    let (op, &[a, b]) = (terms.op(term), terms.args(term)) else { return None };
    let key = |term: Term| (terms.op(term) == Op::BvValue, term);
    let is_wrong = op.is_commutative() && key(b) < key(a);
    is_wrong.then(|| (Reason::Order, terms.make(op, &[b, a])))
}
