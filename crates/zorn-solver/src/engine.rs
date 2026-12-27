//! The search for a model: circuits, clauses, classes of equal terms, and lemmas.
//!
//! Formulas and bit-vectors become circuits. Terms of uninterpreted sorts, and the
//! functions on them, go to the congruence closure. All other functions are unknowns
//! at first, and get lemmas once a model contradicts them.

use rustc_hash::FxHashSet;
use zorn_array::{Lemma, congruence, wrong_applications};
use zorn_bv::Circuits;
use zorn_euf::Congruence;
use zorn_proof::{Context, Proof, Textbook};
use zorn_sat::{Lit, Outcome, Theory};
use zorn_term::{Evaluator, Function, Model, Op, Sort, SortKind, Term, Terms, Value};

use crate::answer::Reason;
use crate::encoder::Encoder;
use crate::simplify::Simplifier;

/// The search for one session, or for one proof, depending on how formulas are encoded.
#[derive(Default)]
pub(crate) struct Engine<E> {
    encoder: E,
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

impl<E: Encoder> Engine<E> {
    pub(crate) fn bytes(&self) -> usize {
        self.encoder.bytes() + self.sat.bytes() + self.classes.bytes()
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
            ("eliminated", search.eliminated),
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

    fn build_literal(&mut self, cx: &mut Context<'_>, formula: Term) -> Result<Lit, Reason> {
        self.count_bytes(cx);
        Ok(self.encoder.literal(cx, &mut self.sat, formula)?)
    }

    /// The encoder counts its own memory, and that of the terms.
    fn count_bytes(&self, cx: &mut Context<'_>) {
        cx.budget.set_bytes_elsewhere(self.sat.bytes() + self.classes.bytes());
    }

    /// Give the terms that the circuits don't look into to those who do.
    fn meet_leaves(&mut self, cx: &mut Context<'_>) -> Result<(), Reason> {
        loop {
            let leaves = self.encoder.take_leaves();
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
        inside.into_iter().try_for_each(|term| self.meet_inside(cx, term))
    }

    /// Meet a term in an argument of an application.
    fn meet_inside(&mut self, cx: &mut Context<'_>, term: Term) -> Result<(), Reason> {
        let is_application = cx.terms.op(term) == Op::Apply && !cx.terms.args(term).is_empty();
        match cx.terms.sort_kind(cx.terms.sort(term)) {
            SortKind::Uninterpreted { .. } => self.add_to_classes(cx, term),
            SortKind::Array { .. } => Err(Reason::Unsupported("an array".into())),
            SortKind::Bool | SortKind::BitVec(_) if is_application => {
                Ok(self.encoder.build(cx, &mut self.sat, term)?)
            }
            SortKind::Bool | SortKind::BitVec(_) => Ok(()),
        }
    }

    /// Add a term to the congruence closure, with the terms that it is made of.
    fn add_to_classes(&mut self, cx: &mut Context<'_>, root: Term) -> Result<(), Reason> {
        let mut open = vec![root];
        while let Some(&term) = open.last() {
            let before = open.len();
            if belongs_to_classes(cx.terms, term) {
                let is_missing = |arg: &&Term| !self.classes.contains(**arg);
                open.extend(cx.terms.args(term).iter().filter(is_missing));
            }
            if open.len() == before {
                open.pop();
                self.add_class(cx, term)?;
            }
        }
        Ok(())
    }

    /// Add a term to the congruence closure, which has all its parts already.
    fn add_class(&mut self, cx: &mut Context<'_>, term: Term) -> Result<(), Reason> {
        if self.classes.contains(term) {
            return Ok(());
        }
        let is_transparent = belongs_to_classes(cx.terms, term);
        if is_transparent {
            self.classes.add(cx.terms, term);
        } else {
            self.classes.add_opaque(cx.terms, term);
        }
        if cx.terms.is_bool(term) {
            let lit = self.build_literal(cx, term)?;
            self.classes.bind(term, lit);
            self.sat.observe(lit.var());
            return Ok(());
        }
        self.unknowns.push(term);
        match cx.terms.op(term) {
            Op::Ite => self.define_choice(cx, term),
            Op::Apply if !is_transparent => self.meet_application(cx, term),
            Op::Apply => Ok(()),
            _ => Err(Reason::Unsupported("an array".into())),
        }
    }

    /// Say which of two terms of an uninterpreted sort a choice is equal to.
    fn define_choice(&mut self, cx: &mut Context<'_>, choice: Term) -> Result<(), Reason> {
        let &[condition, then, other] = cx.terms.args(choice) else {
            unreachable!("a choice has three arguments")
        };
        let unless = cx.terms.make(Op::Not, &[condition]);
        for (rule, term, unless) in [("ite_then", then, unless), ("ite_else", other, condition)] {
            let equal = cx.terms.make(Op::Eq, &[choice, term]);
            // This isn't simplified: the rewriter knows what a choice means, and would
            // make a formula of it that says nothing about this one.
            self.add_lemma(cx, &Lemma { rule, clause: vec![unless, equal] }, false)?;
        }
        Ok(())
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
            let elsewhere = cx.terms.bytes() + self.encoder.bytes() + self.classes.bytes();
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
            self.num_lemmas += lemmas.len() as u64;
            for lemma in lemmas {
                self.add_lemma(cx, &lemma, true)?;
                self.meet_leaves(cx)?;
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

    fn add_lemma(
        &mut self,
        cx: &mut Context<'_>,
        lemma: &Lemma,
        simplify: bool,
    ) -> Result<(), Reason> {
        self.count_bytes(cx);
        Ok(self.encoder.lemma(cx, &mut self.sat, lemma, simplify)?)
    }

    /// An evaluator that knows the values of all unknowns.
    fn values<'a>(&self, terms: &'a Terms, nothing: &'a Model) -> Evaluator<'a> {
        let mut values = Evaluator::new(terms, nothing);
        for &unknown in self.unknowns.iter().filter(|&&term| self.is_relevant(term)) {
            let value = match self.classes.class(unknown) {
                Some(class) if !terms.is_bool(unknown) => Value::Element(class),
                _ => self.encoder.value(terms, unknown, &self.sat).expect("it was met"),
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

impl Engine<Circuits> {
    /// Say that a simplified formula is true, or that it follows from `condition`.
    pub(crate) fn assert(
        &mut self,
        cx: &mut Context<'_>,
        formula: Term,
        condition: Option<Lit>,
    ) -> Result<(), Reason> {
        self.count_bytes(cx);
        let wire = self.encoder.formula(cx.terms, formula, cx.budget)?;
        self.encoder.assert(&mut self.sat, wire, condition);
        self.meet_leaves(cx)
    }

    /// Say that the next question only depends on these simplified formulas. Lemmas
    /// don't add to that: everything in them is a part of the formulas, or new.
    pub(crate) fn set_relevant(&mut self, terms: &Terms, formulas: &[Term]) {
        let (mut relevant, mut gates) = (FxHashSet::default(), FxHashSet::default());
        let (mut wires, mut vars) = (Vec::new(), Vec::new());
        let circuits = &self.encoder;
        let is_new = |term| relevant.insert(term);
        terms.visit(formulas, is_new, |term| {
            wires.extend(circuits.wires(terms, term).unwrap_or_default());
        });
        circuits.visit_vars(&wires, |gate| gates.insert(gate), |var| vars.push(var));
        self.sat.set_relevant(vars);
        self.relevant = Some(relevant);
    }

    /// Those of the facts that contradict each other.
    fn contradiction(cx: &mut Context<'_>, facts: &[Term]) -> Result<Vec<Term>, Reason> {
        let mut engine = Engine::<Circuits>::default();
        let lits = facts.iter().map(|&fact| engine.literal(cx, fact));
        let lits = lits.collect::<Result<Vec<Lit>, Reason>>()?;
        if engine.solve(cx, &lits)? {
            return Err(Reason::WrongUnsat);
        }
        let is_needed = |lit: &Lit| engine.failed().contains(lit);
        let needed = facts.iter().zip(&lits).filter(|(_, lit)| is_needed(lit));
        Ok(needed.map(|(&fact, _)| fact).collect())
    }
}

impl Engine<Textbook> {
    /// Prove that these formulas have no model.
    pub(crate) fn prove(cx: &mut Context<'_>, formulas: &[Term]) -> Result<Proof, Reason> {
        let (facts, encoder) = Simplifier::add_with_reasons(cx, formulas)?;
        let needed = Engine::<Circuits>::contradiction(cx, &facts)?;
        let mut engine = Engine { encoder, ..Engine::default() };
        engine.sat.record_proof();
        for fact in needed {
            engine.count_bytes(cx);
            engine.encoder.assert(cx, &mut engine.sat, fact)?;
            engine.meet_leaves(cx)?;
        }
        if engine.solve(cx, &[])? {
            return Err(Reason::WrongUnsat);
        }
        Ok(engine.encoder.proof(cx.terms, &engine.sat))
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
