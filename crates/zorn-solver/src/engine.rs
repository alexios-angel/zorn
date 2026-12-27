//! The search for a model: circuits, clauses, classes of equal terms, and lemmas.
//!
//! Formulas and bit-vectors become circuits. Terms of uninterpreted sorts, and the
//! functions on them, go to the congruence closure. All other functions are unknowns
//! at first, and get lemmas once a model contradicts them.

use rustc_hash::FxHashSet;
use zorn_array::{Lemma, congruence, wrong_applications};
use zorn_bv::Circuits;
use zorn_euf::Congruence;
use zorn_sat::{Lit, Outcome, Theory};
use zorn_term::{Evaluator, Function, Model, Op, Sort, SortKind, Term, Terms, Value};

use crate::answer::Reason;
use crate::context::Context;

#[derive(Default)]
pub(crate) struct Engine {
    circuits: Circuits,
    sat: zorn_sat::Solver,
    classes: Congruence,
    /// Terms whose value comes from the search, not from the values of other terms.
    unknowns: Vec<Term>,
    /// The applications among them that only lemmas speak about.
    applications: Vec<Term>,
    /// Everything in their arguments.
    met: FxHashSet<Term>,
    /// The terms that the current question depends on, unless that is all of them.
    relevant: Option<FxHashSet<Term>>,
    /// Whether a limit stopped the engine before it knew what all its terms mean.
    is_unfinished: bool,
    num_lemmas: u64,
}

impl Engine {
    pub(crate) fn bytes(&self) -> usize {
        self.circuits.bytes() + self.sat.bytes() + self.classes.bytes()
    }

    /// Whether this engine can't answer questions any more. That happens if a limit
    /// stops it at a bad moment.
    pub(crate) fn is_unfinished(&self) -> bool {
        self.is_unfinished
    }

    pub(crate) fn statistics(&self) -> Vec<(&'static str, u64)> {
        let search = self.sat.statistics();
        vec![
            ("conflicts", search.conflicts),
            ("decisions", search.decisions),
            ("propagations", search.propagations),
            ("restarts", search.restarts),
            ("reductions", search.reductions),
            ("lemmas", self.num_lemmas),
            ("variables", self.sat.num_vars() as u64),
        ]
    }

    /// A literal that nothing is known about.
    pub(crate) fn new_literal(&mut self) -> Lit {
        self.sat.new_var().positive()
    }

    /// Say that a literal is false from now on.
    pub(crate) fn refute(&mut self, lit: Lit) {
        self.sat.add_clause(&[!lit]);
    }

    /// The literal of a simplified formula.
    pub(crate) fn literal(&mut self, cx: &mut Context<'_>, formula: Term) -> Result<Lit, Reason> {
        let lit = self.build_literal(cx, formula)?;
        self.meet_leaves(cx)?;
        Ok(lit)
    }

    /// Say that a simplified formula is true, or that it follows from `condition`.
    pub(crate) fn assert(
        &mut self,
        cx: &mut Context<'_>,
        formula: Term,
        condition: Option<Lit>,
    ) -> Result<(), Reason> {
        self.count_bytes(cx);
        let wire = self.circuits.formula(cx.terms, formula, cx.budget)?;
        self.circuits.assert(&mut self.sat, wire, condition);
        self.meet_leaves(cx)
    }

    fn build_literal(&mut self, cx: &mut Context<'_>, formula: Term) -> Result<Lit, Reason> {
        self.count_bytes(cx);
        let wire = self.circuits.formula(cx.terms, formula, cx.budget)?;
        Ok(self.circuits.literal(&mut self.sat, wire))
    }

    /// The circuits count their own memory.
    fn count_bytes(&self, cx: &mut Context<'_>) {
        cx.budget.set_bytes_elsewhere(cx.terms.bytes() + self.sat.bytes() + self.classes.bytes());
    }

    /// Give the terms that the circuits don't look into to those who do.
    fn meet_leaves(&mut self, cx: &mut Context<'_>) -> Result<(), Reason> {
        loop {
            let leaves = self.circuits.take_leaves();
            self.is_unfinished = !leaves.is_empty();
            if leaves.is_empty() {
                return Ok(());
            }
            self.classes.backtrack(0);
            for leaf in leaves {
                self.unknowns.push(leaf);
                self.meet(cx, leaf)?;
            }
        }
    }

    fn meet(&mut self, cx: &mut Context<'_>, leaf: Term) -> Result<(), Reason> {
        match cx.terms.op(leaf) {
            _ if belongs_to_classes(cx.terms, leaf) => self.add_to_classes(cx, leaf),
            Op::Apply => self.meet_application(cx, leaf),
            _ => Err(Reason::Unsupported("an array".into())),
        }
    }

    /// Remember an application that needs lemmas, and meet the functions inside of its
    /// arguments. Nothing else in there is needed to work out what the arguments are.
    fn meet_application(&mut self, cx: &mut Context<'_>, application: Term) -> Result<(), Reason> {
        let args = cx.terms.args(application);
        if args.is_empty() {
            return Ok(());
        }
        self.applications.push(application);
        let mut inside = Vec::new();
        cx.terms.visit(args, |term| self.met.insert(term), |term| inside.push(term));
        for term in inside {
            match cx.terms.sort_kind(cx.terms.sort(term)) {
                SortKind::Uninterpreted { .. } => self.add_to_classes(cx, term)?,
                SortKind::Array { .. } => return Err(Reason::Unsupported("an array".into())),
                SortKind::Bool | SortKind::BitVec(_) => {
                    if cx.terms.op(term) == Op::Apply && !cx.terms.args(term).is_empty() {
                        self.circuits.build(cx.terms, term, cx.budget)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// Add a term to the congruence closure, with the terms that it is made of.
    fn add_to_classes(&mut self, cx: &mut Context<'_>, root: Term) -> Result<(), Reason> {
        let mut open = vec![root];
        while let Some(&term) = open.last() {
            if self.classes.contains(term) {
                open.pop();
                continue;
            }
            let is_transparent = belongs_to_classes(cx.terms, term);
            if is_transparent {
                let before = open.len();
                let is_missing = |arg: &&Term| !self.classes.contains(**arg);
                open.extend(cx.terms.args(term).iter().filter(is_missing));
                if open.len() > before {
                    continue;
                }
                self.classes.add(cx.terms, term);
            } else {
                self.classes.add_opaque(cx.terms, term);
            }
            open.pop();
            if cx.terms.is_bool(term) {
                let lit = self.build_literal(cx, term)?;
                self.classes.bind(term, lit);
                self.sat.observe(lit.var());
                continue;
            }
            self.unknowns.push(term);
            match cx.terms.op(term) {
                Op::Ite => self.define_choice(cx, term)?,
                Op::Apply if !is_transparent => self.meet_application(cx, term)?,
                Op::Apply => {}
                _ => return Err(Reason::Unsupported("an array".into())),
            }
        }
        Ok(())
    }

    /// Say which of two terms of an uninterpreted sort a choice is equal to.
    fn define_choice(&mut self, cx: &mut Context<'_>, choice: Term) -> Result<(), Reason> {
        let &[condition, then, other] = cx.terms.args(choice) else {
            unreachable!("a choice has three arguments")
        };
        let condition = self.build_literal(cx, condition)?;
        for (term, unless) in [(then, !condition), (other, condition)] {
            // This isn't simplified: the rewriter knows what a choice means, and would
            // make a formula of it that says nothing about this one.
            let equal = cx.terms.make(Op::Eq, &[choice, term]);
            let equal = self.build_literal(cx, equal)?;
            self.sat.add_clause(&[unless, equal]);
        }
        Ok(())
    }

    /// Say that the next question only depends on these simplified formulas. Lemmas
    /// don't add to that: everything in them is a part of the formulas, or new.
    pub(crate) fn set_relevant(&mut self, terms: &Terms, formulas: &[Term]) {
        let (mut relevant, mut gates) = (FxHashSet::default(), FxHashSet::default());
        let (mut wires, mut vars) = (Vec::new(), Vec::new());
        let circuits = &self.circuits;
        let is_new = |term| relevant.insert(term);
        terms.visit(formulas, is_new, |term| {
            wires.extend(circuits.wires(terms, term).unwrap_or_default());
        });
        circuits.visit_vars(&wires, |gate| gates.insert(gate), |var| vars.push(var));
        self.sat.set_relevant(vars);
        self.relevant = Some(relevant);
    }

    fn is_relevant(&self, term: Term) -> bool {
        self.relevant.as_ref().is_none_or(|relevant| relevant.contains(&term))
    }

    /// Is there a model in which these literals are true?
    pub(crate) fn solve(
        &mut self,
        cx: &mut Context<'_>,
        assumptions: &[Lit],
    ) -> Result<bool, Reason> {
        loop {
            let elsewhere = cx.terms.bytes() + self.circuits.bytes() + self.classes.bytes();
            cx.budget.set_bytes_elsewhere(elsewhere);
            match self.sat.solve(assumptions, &mut self.classes, cx.budget) {
                Outcome::Unsat => return Ok(false),
                Outcome::Unknown(stop) => return Err(stop.into()),
                Outcome::Sat => {}
            }
            let lemmas = self.broken_lemmas(cx.terms);
            if lemmas.is_empty() {
                return Ok(true);
            }
            for lemma in lemmas {
                self.add_lemma(cx, &lemma)?;
            }
        }
    }

    /// The assumptions that can't be true together, after there was no model.
    pub(crate) fn failed(&self) -> &[Lit] {
        self.sat.failed()
    }

    /// Lemmas that are false in the model that the search found.
    fn broken_lemmas(&self, terms: &mut Terms) -> Vec<Lemma> {
        let relevant: Vec<Term> =
            self.applications.iter().copied().filter(|&term| self.is_relevant(term)).collect();
        let nothing = Model::default();
        let wrong = wrong_applications(terms, &relevant, &mut self.values(terms, &nothing));
        wrong.into_iter().map(|(a, b)| congruence(terms, a, b)).collect()
    }

    fn add_lemma(&mut self, cx: &mut Context<'_>, lemma: &Lemma) -> Result<(), Reason> {
        let formulas: Vec<Term> =
            lemma.iter().map(|&formula| cx.rewriter.rewrite(cx.terms, formula)).collect();
        let clause: Vec<Lit> =
            formulas.iter().map(|&formula| self.literal(cx, formula)).collect::<Result<_, _>>()?;
        self.sat.add_clause(&clause);
        self.num_lemmas += 1;
        Ok(())
    }

    /// An evaluator that knows the values of all unknowns.
    fn values<'a>(&self, terms: &'a Terms, nothing: &'a Model) -> Evaluator<'a> {
        let mut values = Evaluator::new(terms, nothing);
        for &unknown in self.unknowns.iter().filter(|&&term| self.is_relevant(term)) {
            let value = match self.classes.class(unknown) {
                Some(class) if !terms.is_bool(unknown) => Value::Element(class),
                _ => self.circuits.value(terms, unknown, &self.sat).expect("it has a circuit"),
            };
            values.set(unknown, value);
        }
        values
    }

    /// The model that the search found.
    pub(crate) fn model(&self, terms: &Terms) -> Model {
        let nothing = Model::default();
        let mut values = self.values(terms, &nothing);
        let mut model = Model::default();
        for &unknown in self.unknowns.iter().filter(|&&term| self.is_relevant(term)) {
            if let Some(function) = terms.function(unknown) {
                let args = terms.args(unknown).iter().map(|&arg| values.value(arg)).collect();
                model.set(terms, function, args, values.value(unknown));
            }
        }
        model
    }
}

/// Whether the congruence closure looks into a term.
fn belongs_to_classes(terms: &Terms, term: Term) -> bool {
    let is_uninterpreted =
        |sort: Sort| matches!(terms.sort_kind(sort), SortKind::Uninterpreted { .. });
    let is_simple = |function: Function| {
        let signature = terms.signature(function);
        let sorts = signature.params.iter().chain([&signature.result]);
        sorts.copied().all(|sort| sort == Sort::BOOL || is_uninterpreted(sort))
    };
    let args = terms.args(term);
    match terms.function(term) {
        Some(function) => !args.is_empty() && is_simple(function),
        None => terms.op(term) == Op::Eq && is_uninterpreted(terms.sort(args[0])),
    }
}
