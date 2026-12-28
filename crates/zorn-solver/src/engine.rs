//! The search for a model: circuits, clauses, classes of equal terms, and lemmas.
//!
//! Formulas and bit-vectors become circuits. Terms of uninterpreted sorts, and the
//! functions on them, go to the congruence closure, and comparisons of numbers to the simplex
//! method. All other functions, and what is read
//! from arrays, are unknowns at first, and get lemmas once a model contradicts them.

mod quantifiers;
mod room;

use rustc_hash::{FxHashMap, FxHashSet};
use zorn_arith::comparison;
use zorn_array::{Clash, Parts, check_arrays, congruence, difference, wrong_applications};
use zorn_bv::Circuits;
use zorn_data::{Built, check_datatypes};
use zorn_euf::shared_equations;
use zorn_proof::{Context, Proof, Textbook};
use zorn_rewrite::Facts;
use zorn_sat::{Lit, Outcome};
use zorn_term::{
    Bits, Evaluator, Function, Lemma, Model, Op, Rational, Role, Sort, SortKind, Term, Terms, Value,
};

use crate::answer::Reason;
use crate::encoder::Encoder;
use crate::floats::refuse_floats;
use crate::numbers::{NumberTerms, definition, is_unknown_number, sides};
use crate::simplify::Simplifier;
use crate::theories::Theories;
use quantifiers::Quantifier;
pub(crate) use quantifiers::{has_quantifier, work_out};
pub use room::Room;

/// What a question depends on.
#[derive(Default)]
struct Relevant {
    terms: FxHashSet<Term>,
    gates: FxHashSet<usize>,
}

/// The elements of uninterpreted sorts in a model.
#[derive(Default)]
struct Elements {
    /// Counted for each sort from 0, by the number of their class.
    numbers: FxHashMap<u32, u32>,
    sizes: FxHashMap<Sort, u32>,
}

/// The search for one session, or for one proof, depending on how formulas are encoded.
#[derive(Default)]
pub(crate) struct Engine<E> {
    encoder: E,
    sat: zorn_sat::Solver,
    theories: Theories,
    numbers: NumberTerms,
    /// Terms whose value comes from the search, not from the values of other terms.
    unknowns: Vec<Term>,
    /// The applications among them that only lemmas speak about.
    applications: Vec<Term>,
    /// All that lemmas for arrays speak about.
    parts: Parts,
    /// The products and quotients that are unknowns at first, and how often a model had to
    /// be told the right result. There is no number any more once a circuit defines them.
    products: Vec<(Term, Option<u32>)>,
    facts: Facts,
    quantifiers: Vec<Quantifier>,
    /// How many instances led to a term, one after the other. The question's own aren't here.
    depths: FxHashMap<Term, u32>,
    /// Formulas that the search has to decide with an equation, because lemmas say with them
    /// what it means.
    meanings: FxHashMap<Term, Vec<Term>>,
    /// Everything in the arguments of the applications, and in the arrays.
    met: FxHashSet<Term>,
    /// What the current question depends on, unless that is everything.
    relevant: Option<Relevant>,
    /// Whether a limit stopped the engine before it knew what all its terms mean.
    is_unfinished: bool,
    num_lemmas: u64,
}

impl<E: Encoder> Engine<E> {
    pub(crate) fn bytes(&self) -> usize {
        self.encoder.bytes() + self.sat.bytes() + self.theories.bytes()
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
        cx.budget.set_bytes_elsewhere(self.sat.bytes() + self.theories.bytes());
    }

    /// Give the terms that the circuits don't look into to those who do.
    fn meet_leaves(&mut self, cx: &mut Context<'_>) -> Result<(), Reason> {
        loop {
            let leaves = self.encoder.take_leaves();
            self.is_unfinished = !leaves.is_empty();
            if leaves.is_empty() {
                return Ok(());
            }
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
            Op::Le | Op::Lt => self.meet_comparison(cx, leaf),
            Op::Forall => {
                self.quantifiers.push(Quantifier::new(cx.terms, leaf));
                Ok(())
            }
            Op::Eq if is_array(cx.terms, cx.terms.args(leaf)[0]) => self.meet_equation(cx, leaf),
            Op::Eq => self.meet_number_equation(cx, leaf),
            Op::BvMul | Op::BvUdiv | Op::BvUrem => {
                self.products.push((leaf, Some(0)));
                let args = cx.terms.args(leaf).to_vec();
                args.into_iter()
                    .try_for_each(|arg| Ok(self.encoder.build(cx, &mut self.sat, arg)?))
            }
            _ => self.meet_read(cx, leaf),
        }
    }

    /// Remember what is read from an array. A place where two arrays differ needs nothing.
    fn meet_read(&mut self, cx: &mut Context<'_>, read: Term) -> Result<(), Reason> {
        if cx.terms.op(read) == Op::Select {
            self.parts.reads.push(read);
        }
        self.meet_args(cx, read)
    }

    /// Remember an equation between arrays, and name a place where they differ if it's false.
    fn meet_equation(&mut self, cx: &mut Context<'_>, equation: Term) -> Result<(), Reason> {
        self.parts.equations.push(equation);
        self.meet_args(cx, equation)?;
        let lemma = difference(cx.terms, equation);
        self.meanings.insert(equation, vec![cx.rewriter.rewrite(cx.terms, lemma.clause[1])]);
        self.add_lemma(cx, &lemma, |_, _| true)
    }

    /// Bind the literal of a comparison to a bound on a sum.
    fn meet_comparison(&mut self, cx: &mut Context<'_>, formula: Term) -> Result<(), Reason> {
        let (parts, limit) = comparison(cx.terms, formula);
        parts.iter().try_for_each(|&(term, _)| self.meet_number(cx, term))?;
        let lit = self.build_literal(cx, formula)?;
        let numbers = &mut self.theories.numbers;
        let sum = self.numbers.sum(numbers, parts);
        numbers.bind(lit, sum, &limit);
        self.sat.observe(lit.var());
        Ok(())
    }

    /// Say that an equation of numbers is true exactly if neither side is larger.
    fn meet_number_equation(&mut self, cx: &mut Context<'_>, equal: Term) -> Result<(), Reason> {
        let [low, high] = sides(cx.terms, equal);
        let [not_equal, not_low, not_high] =
            [equal, low, high].map(|formula| cx.terms.make(Op::Not, &[formula]));
        let meaning = [low, high].map(|side| cx.rewriter.rewrite(cx.terms, side));
        self.meanings.insert(equal, meaning.into());
        let clauses = [vec![not_equal, low], vec![not_equal, high], vec![equal, not_low, not_high]];
        clauses.into_iter().try_for_each(|clause| {
            self.add_lemma(cx, &Lemma { rule: "la_equality", clause }, |_, _| true)
        })
    }

    /// Add an unknown number, and say what it is if the simplex method can't know.
    fn meet_number(&mut self, cx: &mut Context<'_>, term: Term) -> Result<(), Reason> {
        if !self.numbers.add(cx.terms, &mut self.theories.numbers, term) {
            return Ok(());
        }
        self.unknowns.push(term);
        match cx.terms.op(term) {
            Op::Apply => return self.meet_application(cx, term),
            Op::Select | Op::ArrayDiff => return self.meet_read(cx, term),
            _ => {}
        }
        let clauses = definition(cx.terms, term)?;
        let simple = |&formula: &Term| cx.rewriter.rewrite(cx.terms, formula);
        self.meanings.insert(term, clauses.iter().flatten().map(simple).collect());
        clauses.into_iter().try_for_each(|clause| {
            self.add_lemma(cx, &Lemma { rule: "la_definition", clause }, |_, _| true)
        })
    }

    /// Remember an application that needs lemmas.
    fn meet_application(&mut self, cx: &mut Context<'_>, application: Term) -> Result<(), Reason> {
        if !cx.terms.args(application).is_empty() {
            self.applications.push(application);
        }
        self.meet_args(cx, application)
    }

    /// Meet the functions and arrays inside of a term's arguments. Nothing else in there is
    /// needed to work out what the arguments are.
    fn meet_args(&mut self, cx: &mut Context<'_>, term: Term) -> Result<(), Reason> {
        let mut inside = Vec::new();
        cx.terms.visit(cx.terms.args(term), |term| self.met.insert(term), |term| inside.push(term));
        inside.into_iter().try_for_each(|term| self.meet_inside(cx, term))
    }

    /// Meet a term in an argument of an application, or in an array.
    fn meet_inside(&mut self, cx: &mut Context<'_>, term: Term) -> Result<(), Reason> {
        let args = cx.terms.args(term);
        let needs_search = match cx.terms.op(term) {
            Op::Apply => !args.is_empty(),
            Op::Select | Op::ArrayDiff | Op::Forall => true,
            Op::Eq => is_array(cx.terms, args[0]),
            _ => false,
        };
        match *cx.terms.sort_kind(cx.terms.sort(term)) {
            SortKind::Uninterpreted { .. } | SortKind::Datatype { .. } => {
                self.add_to_classes(cx, term)
            }
            SortKind::Array { .. } => {
                self.parts.arrays.push(term);
                match cx.terms.op(term) {
                    Op::Select => self.parts.reads.push(term),
                    Op::ArrayDiff => {}
                    _ if needs_search => self.applications.push(term),
                    _ => {}
                }
                Ok(())
            }
            SortKind::Bool | SortKind::BitVec(_) if needs_search => {
                Ok(self.encoder.build(cx, &mut self.sat, term)?)
            }
            SortKind::Bool | SortKind::BitVec(_) => Ok(()),
            SortKind::Int | SortKind::Real if is_unknown_number(cx.terms, term) => {
                self.meet_number(cx, term)
            }
            SortKind::Int | SortKind::Real => Ok(()),
            SortKind::Rounding | SortKind::Float(_) => unreachable!("they became bit-vectors"),
        }
    }

    /// Add a term to the congruence closure, with the terms that it is made of.
    fn add_to_classes(&mut self, cx: &mut Context<'_>, root: Term) -> Result<(), Reason> {
        let mut open = vec![root];
        while let Some(&term) = open.last() {
            let before = open.len();
            if belongs_to_classes(cx.terms, term) {
                let is_missing = |arg: &&Term| !self.theories.classes.contains(**arg);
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
        if self.theories.classes.contains(term) {
            return Ok(());
        }
        let is_transparent = belongs_to_classes(cx.terms, term);
        if is_transparent {
            self.theories.classes.add(cx.terms, term);
        } else {
            self.theories.classes.add_opaque(cx.terms, term);
        }
        if cx.terms.is_bool(term) {
            let lit = self.build_literal(cx, term)?;
            self.theories.classes.bind(term, lit);
            self.sat.observe(lit.var());
            return Ok(());
        }
        self.unknowns.push(term);
        match cx.terms.op(term) {
            Op::Ite => self.define_choice(cx, term),
            Op::Apply if !is_transparent => self.meet_application(cx, term),
            Op::Apply => Ok(()),
            _ => self.meet_read(cx, term),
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
            self.add_lemma(cx, &Lemma { rule, clause: vec![unless, equal] }, |_, _| false)?;
        }
        Ok(())
    }

    fn is_relevant(&self, term: Term) -> bool {
        self.relevant.as_ref().is_none_or(|relevant| relevant.terms.contains(&term))
    }

    /// Look for a model in which these literals are true. There is none, or it's right and
    /// this returns nothing more, or it breaks lemmas and this returns their formulas.
    fn try_model(
        &mut self,
        cx: &mut Context<'_>,
        assumptions: &[Lit],
    ) -> Result<Option<Vec<Term>>, Reason> {
        let elsewhere = cx.terms.bytes() + self.encoder.bytes() + self.theories.bytes();
        cx.budget.set_bytes_elsewhere(elsewhere);
        match self.sat.solve(assumptions, &mut self.theories, cx.budget) {
            Outcome::Unsat => return Ok(None),
            Outcome::Unknown(stop) => return Err(stop.into()),
            Outcome::Sat => {}
        }
        let is_relevant =
            |term| self.relevant.as_ref().is_none_or(|relevant| relevant.terms.contains(&term));
        let branch = self.numbers.branch(cx.terms, &mut self.theories.numbers, is_relevant);
        if let Some(formula) = branch {
            let formula = cx.rewriter.rewrite(cx.terms, formula);
            self.num_lemmas += 1;
            self.literal(cx, formula)?;
            return Ok(Some(vec![formula]));
        }
        let mut lemmas = self.broken_lemmas(cx.terms)?;
        if !lemmas.is_empty() || !self.quantifiers.is_empty() {
            let unknowns = self.only_relevant(&self.unknowns);
            self.numbers.spread(&mut self.theories.numbers, unknowns.into_iter());
            lemmas = self.broken_lemmas(cx.terms)?;
        }
        self.num_lemmas += lemmas.len() as u64;
        for lemma in &lemmas {
            self.add_lemma(cx, lemma, is_simplified)?;
            self.meet_leaves(cx)?;
        }
        let mut formulas = Vec::new();
        // The search has to decide what a lemma says, or it would break it again.
        for &formula in lemmas.iter().flat_map(|lemma| &lemma.clause) {
            let is_simplified = is_simplified(cx.terms, formula);
            formulas.push(match is_simplified {
                true => cx.rewriter.rewrite(cx.terms, formula),
                false => formula,
            });
        }
        Ok(Some(formulas))
    }

    /// The assumptions that can't be true together, after there was no model.
    pub(crate) fn failed(&self) -> &[Lit] {
        self.sat.failed()
    }

    /// Lemmas that are false in the model that the search found.
    fn broken_lemmas(&self, terms: &mut Terms) -> Result<Vec<Lemma>, Reason> {
        let relevant = self.only_relevant(&self.applications);
        let nothing = Model::default();
        let wrong = match self.values(terms, &nothing) {
            Ok((mut values, _)) => wrong_applications(terms, &relevant, &mut values),
            Err(clashes) if clashes.is_empty() => {
                let what = "a constant array that has to be equal to another one at all \
                            values of a sort";
                return Err(Reason::Unsupported(what.into()));
            }
            Err(clashes) => return Ok(clashes.iter().map(|clash| clash.lemma(terms)).collect()),
        };
        if !wrong.is_empty() || !terms.has_datatypes() {
            return Ok(wrong.into_iter().map(|(a, b)| congruence(terms, a, b)).collect());
        }
        let (mut values, _) = self.values(terms, &nothing).expect("the arrays are right");
        match check_datatypes(terms, &self.unknowns_and_arrays(), &mut values) {
            Ok(_) => Ok(Vec::new()),
            Err(broken) if broken.is_empty() => {
                Err(Reason::Unsupported("datatypes with arrays of few values".into()))
            }
            Err(broken) => Ok(broken.iter().map(|one| one.lemma(terms)).collect()),
        }
    }

    fn only_relevant(&self, terms: &[Term]) -> Vec<Term> {
        terms.iter().copied().filter(|&term| self.is_relevant(term)).collect()
    }

    /// Everything that a field of a datatype can be.
    fn unknowns_and_arrays(&self) -> Vec<Term> {
        [self.only_relevant(&self.unknowns), self.only_relevant(&self.parts.arrays)].concat()
    }

    fn add_lemma(
        &mut self,
        cx: &mut Context<'_>,
        lemma: &Lemma,
        is_simplified: fn(&Terms, Term) -> bool,
    ) -> Result<(), Reason> {
        self.count_bytes(cx);
        Ok(self.encoder.lemma(cx, &mut self.sat, lemma, is_simplified)?)
    }

    /// The value that the search found for an unknown.
    fn unknown_value(
        &self,
        terms: &Terms,
        unknown: Term,
        step: &Rational,
        elements: &Elements,
    ) -> Value {
        if let Some(number) = self.numbers.value(&self.theories.numbers, unknown, step) {
            return Value::Number(number);
        }
        match self.theories.classes.class(unknown) {
            Some(class) if !terms.is_bool(unknown) => Value::Element(elements.numbers[&class]),
            _ => self.encoder.value(terms, unknown, &self.sat).expect("it was met"),
        }
    }

    /// An evaluator that knows the values of all unknowns, and the arrays among them, unless
    /// what is read from arrays contradicts what is written.
    fn values<'a>(
        &self,
        terms: &'a Terms,
        nothing: &'a Model,
    ) -> Result<(Evaluator<'a>, Vec<Term>), Vec<Clash>> {
        let mut values = Evaluator::new(terms, nothing);
        let unknowns = self.only_relevant(&self.unknowns);
        let (step, elements) = (self.theories.numbers.step(), self.elements(terms));
        for &unknown in &unknowns {
            values.set(unknown, self.unknown_value(terms, unknown, &step, &elements));
        }
        let is_name = |&term: &Term| matches!(values.value(term), Value::Element(_));
        let names = unknowns.into_iter().filter(is_name).collect();
        let parts = Parts {
            arrays: self.only_relevant(&self.parts.arrays),
            reads: self.only_relevant(&self.parts.reads),
            equations: self.only_relevant(&self.parts.equations),
            names,
        };
        let arrays = check_arrays(terms, &parts, &mut values)?;
        Ok((values, arrays))
    }

    /// The model that the search found.
    pub(crate) fn model(&self, terms: &Terms) -> Model {
        let nothing = Model::default();
        let (mut values, arrays) = self.values(terms, &nothing).expect("the model is right");
        self.fill_model(terms, &mut values, &arrays).0
    }

    /// The elements of uninterpreted sorts: one for each class of equal terms.
    fn elements(&self, terms: &Terms) -> Elements {
        let mut elements = Elements::default();
        for &unknown in self.unknowns.iter().filter(|&&unknown| self.is_relevant(unknown)) {
            let class = self.theories.classes.class(unknown);
            let Some(class) = class.filter(|_| !terms.is_bool(unknown)) else { continue };
            elements.numbers.entry(class).or_insert_with(|| {
                let size = elements.sizes.entry(terms.sort(unknown)).or_default();
                *size += 1;
                *size - 1
            });
        }
        elements
    }

    /// The values of datatypes, in place of the elements that the search has for them.
    fn data(&self, terms: &Terms, values: &mut Evaluator<'_>) -> Built {
        if !terms.has_datatypes() {
            return Built::default();
        }
        check_datatypes(terms, &self.unknowns_and_arrays(), values).expect("the model is right")
    }

    /// The model in which the unknowns and these arrays have these values, and the values that
    /// it has for datatypes.
    fn fill_model(
        &self,
        terms: &Terms,
        values: &mut Evaluator<'_>,
        arrays: &[Term],
    ) -> (Model, Built) {
        let mut model = Model::default();
        for (sort, size) in self.elements(terms).sizes {
            if !matches!(terms.sort_kind(sort), SortKind::Datatype { .. }) {
                model.set_size(sort, size);
            }
        }
        let data = self.data(terms, values);
        for (sort, largest) in data.largest_elements(terms) {
            model.set_size(sort, model.size(sort).max(largest + 1));
        }
        let mut real_value = |term| data.value_of(terms, term, values);
        for unknown in self.only_relevant(&self.unknowns).into_iter().chain(arrays.iter().copied())
        {
            let function = terms.function(unknown).filter(|&one| !terms.is_defined(one));
            let Some(function) = function else { continue };
            let args: Vec<Value> = terms.args(unknown).iter().map(|&arg| real_value(arg)).collect();
            if !is_in_value(terms, function, &args) {
                model.set(terms, function, args, real_value(unknown));
            }
        }
        // Then fewer instances of the quantifiers are false.
        if !self.quantifiers.is_empty() {
            model.use_common_defaults();
        }
        (model, data)
    }
}

/// Whether the value of a datatype has what this function gives for it in one of its fields.
fn is_in_value(terms: &Terms, function: Function, args: &[Value]) -> bool {
    let Some(Role::Field(constructor, _)) = terms.role(function) else { return false };
    matches!(args[0], Value::Data(place, _) if place as usize == constructor)
}

/// After one result for each of this many bits, a product gets its circuit. The number is
/// that of Bitwuzla.
const MAX_RESULTS: u32 = 8;

/// The right value of a product or quotient. The third number is the one that it has.
fn result(op: Op, [a, b, _]: &[Bits; 3]) -> Bits {
    match op {
        Op::BvMul => a.mul(b),
        Op::BvUdiv => a.udiv(b),
        _ => a.urem(b),
    }
}

/// `(=> (and (= x 3) (= y 5)) (= (bvmul x y) 15))`, in operators that have circuits.
fn one_result(terms: &mut Terms, product: Term, known: &[Bits; 3]) -> Term {
    let args = terms.args(product).to_vec();
    let result = result(terms.op(product), known);
    let mut equation = |term, value: &Bits| {
        let value = terms.bits(value);
        terms.make(Op::Eq, &[term, value])
    };
    let args = [equation(args[0], &known[0]), equation(args[1], &known[1])];
    let is_right = equation(product, &result);
    let is_wrong = terms.make(Op::Not, &[is_right]);
    let all = terms.make(Op::And, &[args[0], args[1], is_wrong]);
    terms.make(Op::Not, &[all])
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
        let shared = shared_equations(cx.terms, formula);
        for formula in shared.into_iter().chain([formula]) {
            let wire = self.encoder.formula(cx.terms, formula, cx.budget)?;
            self.encoder.assert(&mut self.sat, wire, condition);
        }
        self.meet_leaves(cx)
    }

    /// Say that the next question only depends on these simplified formulas.
    pub(crate) fn set_relevant(&mut self, terms: &Terms, formulas: &[Term]) {
        self.relevant = Some(Relevant::default());
        self.sat.set_relevant([]);
        self.add_relevant(terms, formulas);
    }

    /// Say that the question depends on these simplified formulas too, unless it depends on
    /// everything anyway.
    fn add_relevant(&mut self, terms: &Terms, formulas: &[Term]) {
        let Some(relevant) = &mut self.relevant else { return };
        let mut vars = Vec::new();
        let mut open = formulas.to_vec();
        while !open.is_empty() {
            let (mut wires, mut meanings) = (Vec::new(), Vec::new());
            let is_new = |term| relevant.terms.insert(term);
            terms.visit(&open, is_new, |term| {
                wires.extend(self.encoder.wires(terms, term).unwrap_or_default());
                meanings.extend(self.meanings.get(&term).into_iter().flatten());
            });
            let is_new = |gate| relevant.gates.insert(gate);
            self.encoder.visit_vars(&wires, is_new, |var| vars.push(var));
            open = meanings;
        }
        self.sat.add_relevant(vars);
    }

    /// Is there a model in which these literals are true?
    pub(crate) fn solve(
        &mut self,
        cx: &mut Context<'_>,
        assumptions: &[Lit],
    ) -> Result<bool, Reason> {
        while let Some(mut broken) = self.try_model(cx, assumptions)? {
            let is_right = broken.is_empty() && !self.correct_products(cx)?;
            if is_right {
                broken = self.instantiate(cx)?;
            }
            if is_right && broken.is_empty() {
                return Ok(true);
            }
            self.add_relevant(cx.terms, &broken);
        }
        Ok(false)
    }

    /// Add something about each product that has a wrong value in the model. Returns whether
    /// there was one.
    fn correct_products(&mut self, cx: &mut Context<'_>) -> Result<bool, Reason> {
        let nothing = Model::default();
        let mut wrong = Vec::new();
        let (mut values, _) = self.values(cx.terms, &nothing).expect("the arrays are right");
        for (place, &(product, _)) in self.products.iter().enumerate() {
            if !self.is_relevant(product) {
                continue;
            }
            let args = cx.terms.args(product);
            let known = [args[0], args[1], product].map(|term| values.value(term));
            let known = known.map(|value| value.as_bits().clone());
            if result(cx.terms.op(product), &known) != known[2] {
                wrong.push((place, known));
            }
        }
        for (place, known) in &wrong {
            self.correct_product(cx, *place, known)?;
            self.meet_leaves(cx)?;
        }
        Ok(!wrong.is_empty())
    }

    /// Add a fact that rules out these values of a product and its arguments. If there is
    /// none, say what the result is for these arguments, and in the end for all.
    fn correct_product(
        &mut self,
        cx: &mut Context<'_>,
        place: usize,
        known: &[Bits; 3],
    ) -> Result<(), Reason> {
        let (product, times) = &mut self.products[place];
        let product = *product;
        let formula = match self.facts.broken(cx.terms, cx.rewriter, product, known) {
            Some(fact) => fact,
            None => {
                let most = cx.terms.width(product) / MAX_RESULTS;
                let Some(count) = times.filter(|&count| count < most) else {
                    *times = None;
                    self.count_bytes(cx);
                    let sat = &mut self.sat;
                    return Ok(self.encoder.close_product(cx.terms, sat, product, cx.budget)?);
                };
                *times = Some(count + 1);
                one_result(cx.terms, product, known)
            }
        };
        self.num_lemmas += 1;
        // The question depends on the product and its arguments already, and their values
        // decide those of all gates in this formula.
        self.assert(cx, formula, None)
    }

    /// Those of the facts that contradict each other, and the instances of quantifiers that the
    /// search needed to find that out.
    fn contradiction(cx: &mut Context<'_>, facts: &[Term]) -> Result<Contradiction, Reason> {
        let mut engine = Engine::<Circuits>::default();
        let lits = facts.iter().map(|&fact| engine.literal(cx, fact));
        let lits = lits.collect::<Result<Vec<Lit>, Reason>>()?;
        if engine.solve(cx, &lits)? {
            return Err(Reason::WrongUnsat);
        }
        let is_needed = |lit: &Lit| engine.failed().contains(lit);
        let needed = facts.iter().zip(&lits).filter(|(_, lit)| is_needed(lit));
        Ok((needed.map(|(&fact, _)| fact).collect(), engine.instances()))
    }
}

/// Facts, and instances of quantifiers.
type Contradiction = (Vec<Term>, Vec<(Term, Vec<Term>, bool)>);

impl Engine<Textbook> {
    /// Prove that these formulas have no model.
    pub(crate) fn prove(cx: &mut Context<'_>, formulas: &[Term]) -> Result<Proof, Reason> {
        let (facts, encoder) = Simplifier::add_with_reasons(cx, formulas)?;
        let (needed, instances) = Engine::<Circuits>::contradiction(cx, &facts)?;
        Engine::prove_from(cx, encoder, needed, instances)
    }

    /// Prove that these formulas have no model, with these instances of their quantifiers.
    pub(crate) fn prove_from_instances(
        cx: &mut Context<'_>,
        formulas: &[Term],
        instances: &[(Term, Vec<Term>)],
    ) -> Result<Proof, Reason> {
        let quantifiers: Vec<Term> = instances.iter().map(|(term, _)| *term).collect();
        refuse_floats(cx.terms, &quantifiers)?;
        let (facts, encoder) = Simplifier::rewrite_with_reasons(cx, formulas)?;
        let instances = instances.iter().map(|(term, chosen)| (*term, chosen.clone(), false));
        Engine::prove_from(cx, encoder, facts, instances.collect())
    }

    fn prove_from(
        cx: &mut Context<'_>,
        encoder: Textbook,
        facts: Vec<Term>,
        instances: Vec<(Term, Vec<Term>, bool)>,
    ) -> Result<Proof, Reason> {
        let mut engine = Engine { encoder, ..Engine::default() };
        engine.sat.record_proof();
        for fact in facts {
            engine.count_bytes(cx);
            engine.encoder.assert(cx, &mut engine.sat, fact)?;
            engine.meet_leaves(cx)?;
        }
        for (quantifier, chosen, is_example) in instances {
            engine.count_bytes(cx);
            engine.encoder.instance(cx, &mut engine.sat, quantifier, &chosen, is_example)?;
            engine.meet_leaves(cx)?;
        }
        while let Some(broken) = engine.try_model(cx, &[])? {
            if broken.is_empty() {
                return Err(Reason::WrongUnsat);
            }
        }
        Ok(engine.encoder.proof(cx.terms, &engine.sat))
    }
}

/// Whether a formula of a lemma gets into its simplest form first. An equation between terms of
/// a datatype doesn't, nor does a test: the rewriter knows what a constructor is, and would make
/// formulas of them that say nothing about these terms.
fn is_simplified(terms: &Terms, formula: Term) -> bool {
    let atom = if terms.op(formula) == Op::Not { terms.args(formula)[0] } else { formula };
    let is_data = |term: Term| !terms.constructors(terms.sort(term)).is_empty();
    let is_test = matches!(terms.role_of(atom), Some(Role::Tester(_)));
    !is_test && !(terms.op(atom) == Op::Eq && is_data(terms.args(atom)[0]))
}

fn is_array(terms: &Terms, term: Term) -> bool {
    matches!(terms.sort_kind(terms.sort(term)), SortKind::Array { .. })
}

/// Whether the congruence closure looks into a term.
fn belongs_to_classes(terms: &Terms, term: Term) -> bool {
    let is_simple = |function: Function| {
        let signature = terms.signature(function);
        let sorts = signature.params.iter().chain([&signature.result]);
        sorts.copied().all(|sort| sort == Sort::BOOL || terms.has_classes(sort))
    };
    let args = terms.args(term);
    match terms.function(term) {
        Some(function) => !args.is_empty() && is_simple(function),
        None => terms.op(term) == Op::Eq && terms.has_classes(terms.sort(args[0])),
    }
}
