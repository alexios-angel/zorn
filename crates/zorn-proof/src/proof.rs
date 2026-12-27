//! The steps of a proof, and how they are written down.

use std::fmt::Write;

use rustc_hash::{FxHashMap, FxHashSet};
use zorn_smtlib::write_term;
use zorn_term::{Function, Op, Signature, Sort, Term, Terms, quoted};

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
    /// The constants that stand for examples of quantified formulas: values for which these are
    /// false. Each comes with its formula, and with the place of its variable there.
    examples: FxHashMap<Term, (Term, usize)>,
}

impl Proof {
    /// Add a step, and return its number.
    pub(crate) fn add(&mut self, step: Step) -> StepId {
        self.steps.push(step);
        self.steps.len() as StepId - 1
    }

    /// Remember what these constants stand for.
    pub(crate) fn add_example(&mut self, quantifier: Term, constants: &[Term]) {
        for (place, &constant) in constants.iter().enumerate() {
            self.examples.insert(constant, (quantifier, place));
        }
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
        let steps = order.iter().map(renumbered).collect();
        Proof { steps, examples: self.examples }
    }

    /// The proof as text. Terms that occur more than once are written once, with
    /// `define-fun`.
    pub fn show(&self, terms: &Terms) -> String {
        let mut writer = Writer::new(terms, self);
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
    proof: &'a Proof,
    text: String,
    /// How often each term is used.
    uses: FxHashMap<Term, u32>,
    names: FxHashMap<Term, String>,
    seen: FxHashSet<Term>,
    /// The functions that this proof has declared.
    declared: FxHashSet<Function>,
}

impl<'a> Writer<'a> {
    fn new(terms: &'a Terms, proof: &'a Proof) -> Writer<'a> {
        let mut uses: FxHashMap<Term, u32> = FxHashMap::default();
        let is_new = |term| {
            let count = uses.entry(term).or_default();
            *count += 1;
            *count == 1
        };
        let mut roots: Vec<Term> = proof.steps.iter().flat_map(terms_of).collect();
        roots.extend(proof.examples.values().map(|(quantifier, _)| quantifier));
        terms.visit_all(&roots, is_new, |_| {});
        let (names, seen) = (FxHashMap::default(), FxHashSet::default());
        Writer {
            terms,
            proof,
            text: String::new(),
            uses,
            names,
            seen,
            declared: FxHashSet::default(),
        }
    }

    fn push(&mut self, text: std::fmt::Arguments<'_>) {
        self.text.write_fmt(text).expect("writing to a string can't fail");
    }

    fn term(&mut self, term: Term) {
        write_term(&mut self.text, self.terms, term, &mut self.names);
    }

    /// Give names to what these terms are made of, if it's used again or if only a name can say
    /// what it is.
    fn define(&mut self, roots: &[Term]) {
        let mut new = Vec::new();
        let is_new = |term| self.seen.insert(term);
        self.terms.visit_all(roots, is_new, |term| new.push(term));
        for term in new {
            let sort = self.terms.show_sort(self.terms.sort(term));
            // The name of a negation wouldn't be shorter.
            let is_short = self.terms.args(term).is_empty()
                || matches!(self.terms.op(term), Op::Not | Op::Pattern);
            self.declare(term);
            if self.terms.op(term) == Op::Var {
                let name = format!("(as {} {sort})", self.variable(term));
                self.names.insert(term, name);
            } else if let Some(&(quantifier, place)) = self.proof.examples.get(&term) {
                // ponytail: this calls itself once for each example that leads to another one.
                self.define(&[quantifier]);
                let quantifier = self.names[&quantifier].clone();
                let text = format!("(@quantifiers_skolemize {quantifier} {place})");
                self.name(term, |writer| writer.text.push_str(&text));
            } else if self.terms.is_quantifier(term) {
                self.name(term, |writer| writer.quantifier(term));
            } else if self.uses[&term] > 1 && !is_short {
                self.name(term, |writer| writer.term(term));
            }
        }
    }

    /// Declare the function of a term, if no script knows it.
    fn declare(&mut self, term: Term) {
        let Some(function) = self.terms.function(term) else { return };
        let Signature { name, params, result } = self.terms.signature(function);
        if name.starts_with(Terms::BITS_OF) && self.declared.insert(function) {
            let show = |&sort: &Sort| self.terms.show_sort(sort).to_string();
            let params = params.iter().map(show).collect::<Vec<String>>().join(" ");
            let (name, result) = (quoted(name), self.terms.show_sort(*result));
            self.push(format_args!("(declare-fun {name} ({params}) {result})\n"));
        }
    }

    /// Give a term a name, with the text that says what it is.
    fn name(&mut self, term: Term, write: impl FnOnce(&mut Self)) {
        let name = format!("@t{}", self.names.len() + 1);
        let sort = self.terms.show_sort(self.terms.sort(term));
        self.push(format_args!("(define-fun {name} () {sort} "));
        write(self);
        self.push(format_args!(")\n"));
        self.names.insert(term, name);
    }

    /// The name of a variable has its number, because steps speak about the insides of
    /// quantifiers too.
    fn variable(&self, var: Term) -> String {
        let name = self.terms.variable_name(var);
        quoted(&format!("{name}@{}", self.terms.param(var, 0))).to_string()
    }

    fn quantifier(&mut self, term: Term) {
        let (vars, body, patterns) = self.terms.quantifier(term);
        self.push(format_args!("({} (", self.terms.op(term).name()));
        for &var in vars {
            let sort = self.terms.show_sort(self.terms.sort(var));
            self.push(format_args!("({} {sort})", self.variable(var)));
        }
        self.push(format_args!(") {}", if patterns.is_empty() { "" } else { "(! " }));
        self.term(body);
        for &pattern in patterns {
            self.push(format_args!(" :pattern ("));
            self.terms.args(pattern).iter().for_each(|&part| self.term(part));
            self.push(format_args!(")"));
        }
        self.push(format_args!("{}", if patterns.is_empty() { ")" } else { "))" }));
    }

    fn step(&mut self, id: usize, step: &Step) {
        self.define(&terms_of(step));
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

#[cfg(test)]
mod tests {
    use zorn_term::{Op, Sort, Terms};

    use super::{Proof, Step};

    #[test]
    fn a_formula_is_written_before_its_example() {
        let mut terms = Terms::new();
        let [x, y, example] = ["x", "y", "e"].map(|name| terms.fresh(name, Sort::INT));
        let less = terms.make(Op::Lt, &[x, y]);
        let all = terms.quantify(Op::Forall, &[x], less, &[]).unwrap();
        let clause = vec![terms.make(Op::Lt, &[example, y])];
        let mut proof = Proof::default();
        proof.add(Step { clause, rule: "assume", premises: Vec::new(), args: Vec::new() });
        proof.add_example(all, &[example]);
        let text = proof.show(&terms).to_string();
        let places = ["(forall ", "(@quantifiers_skolemize @t", "(assume "];
        let places = places.map(|part| text.find(part).expect(part));
        assert!(places.is_sorted(), "{text}");
    }
}
