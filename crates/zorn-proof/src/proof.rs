//! The steps of a proof, and how they are written down.

use std::fmt::Write;

use rustc_hash::{FxHashMap, FxHashSet};
use zorn_smtlib::write_term;
use zorn_term::{Op, Term, Terms};

/// The number of a step.
pub type StepId = u32;

/// What a rule needs to know besides its premises.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Arg {
    /// The name of a rewrite rule.
    Name(&'static str),
    /// A number, such as the place of an argument.
    Number(i64),
    /// A term.
    Term(Term),
}

/// One step: a clause, and the reason why one of its formulas is true.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    /// The formulas. If there are none, the step is a contradiction.
    pub clause: Vec<Term>,
    /// The name of the rule.
    pub rule: &'static str,
    /// Steps that the rule uses. All of them come before this one.
    pub premises: Vec<StepId>,
    /// What else the rule uses.
    pub args: Vec<Arg>,
}

/// A proof that some formulas have no model. The last step is a contradiction.
#[derive(Clone, Default, Debug)]
pub struct Proof {
    steps: Vec<Step>,
}

impl Proof {
    /// Add a step, and return its number.
    pub(crate) fn add(&mut self, step: Step) -> StepId {
        self.steps.push(step);
        self.steps.len() as StepId - 1
    }

    /// The steps so far, in order.
    pub fn steps(&self) -> &[Step] {
        &self.steps
    }

    /// Only the steps that the last one needs. Assumptions come first, as Alethe wants it.
    pub(crate) fn needed(self) -> Proof {
        let mut is_needed = vec![false; self.steps.len()];
        if let Some(last) = is_needed.last_mut() {
            *last = true;
        }
        for (id, step) in self.steps.iter().enumerate().rev() {
            if is_needed[id] {
                step.premises.iter().for_each(|&premise| is_needed[premise as usize] = true);
            }
        }
        let mut order: Vec<usize> = (0..self.steps.len()).filter(|&id| is_needed[id]).collect();
        order.sort_by_key(|&id| self.steps[id].rule != "assume");
        let mut numbers = vec![0; self.steps.len()];
        for (number, &id) in order.iter().enumerate() {
            numbers[id] = number as StepId;
        }
        let renumbered = |&id: &usize| {
            let mut step = self.steps[id].clone();
            step.premises.iter_mut().for_each(|premise| *premise = numbers[*premise as usize]);
            step
        };
        Proof { steps: order.iter().map(renumbered).collect() }
    }

    /// The proof as text. Terms that occur more than once are written once, with
    /// `define-fun`.
    pub fn show(&self, terms: &Terms) -> String {
        let mut writer = Writer::new(terms, &self.steps);
        for (id, step) in self.steps.iter().enumerate() {
            writer.step(id, step);
        }
        format!("(\n{})", writer.text)
    }
}

/// All terms in a step.
fn terms_of(step: &Step) -> Vec<Term> {
    let args = step.args.iter().filter_map(|arg| match arg {
        Arg::Term(term) => Some(*term),
        _ => None,
    });
    step.clause.iter().copied().chain(args).collect()
}

struct Writer<'a> {
    terms: &'a Terms,
    text: String,
    /// How often each term is used.
    uses: FxHashMap<Term, u32>,
    names: FxHashMap<Term, String>,
    seen: FxHashSet<Term>,
}

impl<'a> Writer<'a> {
    fn new(terms: &'a Terms, steps: &[Step]) -> Writer<'a> {
        let mut uses: FxHashMap<Term, u32> = FxHashMap::default();
        let is_new = |term| {
            let count = uses.entry(term).or_default();
            *count += 1;
            *count == 1
        };
        let roots: Vec<Term> = steps.iter().flat_map(terms_of).collect();
        terms.visit(&roots, is_new, |_| {});
        let (names, seen) = (FxHashMap::default(), FxHashSet::default());
        Writer { terms, text: String::new(), uses, names, seen }
    }

    fn push(&mut self, text: std::fmt::Arguments<'_>) {
        self.text.write_fmt(text).expect("writing to a string can't fail");
    }

    fn term(&mut self, term: Term) {
        write_term(&mut self.text, self.terms, term, &mut self.names);
    }

    /// Give names to the terms of a step that are used again.
    fn define(&mut self, step: &Step) {
        let mut new = Vec::new();
        let is_new = |term| self.seen.insert(term);
        self.terms.visit(&terms_of(step), is_new, |term| new.push(term));
        for term in new {
            // The name of a negation wouldn't be shorter.
            let is_short = self.terms.args(term).is_empty() || self.terms.op(term) == Op::Not;
            if self.uses[&term] > 1 && !is_short {
                let name = format!("@t{}", self.names.len() + 1);
                let sort = self.terms.show_sort(self.terms.sort(term));
                self.push(format_args!("(define-fun {name} () {sort} "));
                self.term(term);
                self.push(format_args!(")\n"));
                self.names.insert(term, name);
            }
        }
    }

    fn step(&mut self, id: usize, step: &Step) {
        self.define(step);
        if step.rule == "assume" {
            self.push(format_args!("(assume s{id} "));
            self.term(step.clause[0]);
            self.push(format_args!(")\n"));
            return;
        }
        self.push(format_args!("(step s{id} (cl"));
        for &formula in &step.clause {
            self.push(format_args!(" "));
            self.term(formula);
        }
        self.push(format_args!(") :rule {}", step.rule));
        if !step.premises.is_empty() {
            let premises: Vec<String> = step.premises.iter().map(|id| format!("s{id}")).collect();
            self.push(format_args!(" :premises ({})", premises.join(" ")));
        }
        if !step.args.is_empty() {
            self.push(format_args!(" :args ("));
            for (place, arg) in step.args.iter().enumerate() {
                self.push(format_args!("{}", if place == 0 { "" } else { " " }));
                match arg {
                    Arg::Name(name) => self.push(format_args!("\"{name}\"")),
                    Arg::Number(number) => self.push(format_args!("{number}")),
                    Arg::Term(term) => self.term(*term),
                }
            }
            self.push(format_args!(")"));
        }
        self.push(format_args!(")\n"));
    }
}
