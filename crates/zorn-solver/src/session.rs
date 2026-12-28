//! A session: formulas that come and go, and questions about them.

use std::sync::Arc;

use rustc_hash::FxHashSet;
use zorn_bv::Circuits;
use zorn_fp::Floats;
use zorn_proof::{Context, Proof};
use zorn_rewrite::Rewriter;
use zorn_sat::{Budget, Interrupt, Lit};
use zorn_term::{Evaluator, Model, Op, SortKind, Term, Terms, Value};

use crate::answer::{Answer, Limits, Reason};
use crate::engine::{Engine, Room, work_out};
use crate::floats::without_floats;
use crate::simplify::Simplifier;

/// Formulas that are asserted together, and questions about them.
///
/// Levels open and close like brackets, and take the formulas asserted in them along.
/// What the solver learns stays, so related questions get cheaper.
#[derive(Default)]
pub struct Solver {
    terms: Terms,
    rewriter: Rewriter,
    simplifier: Simplifier,
    floats: Floats,
    engine: Engine<Circuits>,
    assertions: Vec<Assertion>,
    /// How many assertions the engine knows.
    asserted: usize,
    /// The simplified formulas that the engine got for them.
    facts: Vec<Term>,
    levels: Vec<Level>,
    /// How many levels the simplifier knows.
    entered: usize,
    /// Whether the engine has circuits that the open levels don't need.
    has_leftovers: bool,
    interrupt: Option<Interrupt>,
    model: Option<Model>,
    core: Core,
    /// The steps of all questions so far.
    steps: u64,
}

struct Assertion {
    formula: Term,
    /// Whether an unsat core should say if this formula is needed.
    is_tracked: bool,
    /// The literal that the formula follows from, if it is tracked.
    lit: Option<Lit>,
}

/// Where an open level starts.
struct Level {
    assertions: usize,
    facts: usize,
    /// The literal that the level's formulas follow from.
    lit: Option<Lit>,
}

/// What a contradiction needs.
#[derive(Clone, Default, Debug)]
pub struct Core {
    /// The numbers of the tracked assertions, counted among all open assertions.
    pub assertions: Vec<usize>,
    /// The places in the list of assumptions.
    pub assumptions: Vec<usize>,
}

impl Solver {
    /// A session without formulas.
    pub fn new() -> Solver {
        Solver::default()
    }

    /// The store of the terms that the formulas are built from.
    pub fn terms(&self) -> &Terms {
        &self.terms
    }

    /// The store of terms, for building new ones.
    pub fn terms_mut(&mut self) -> &mut Terms {
        &mut self.terms
    }

    /// While a question runs, ask this function now and then whether to stop. The answer is
    /// [`Stop::Cancelled`](zorn_sat::Stop::Cancelled) then.
    pub fn set_interrupt(&mut self, is_over: impl Fn() -> bool + Send + Sync + 'static) {
        self.interrupt = Some(Arc::new(is_over));
    }

    /// What these limits allow, from now on. An interrupt counts too.
    pub fn budget(&self, limits: &Limits) -> Budget {
        match &self.interrupt {
            Some(interrupt) => limits.budget().with_interrupt(Arc::clone(interrupt)),
            None => limits.budget(),
        }
    }

    /// Assert that a formula is true until its level closes.
    pub fn assert(&mut self, formula: Term) {
        self.add_assertion(formula, false);
    }

    /// Like [`Solver::assert`], but an unsat core will say if the formula is needed.
    /// Returns its number.
    pub fn assert_tracked(&mut self, formula: Term) -> usize {
        self.add_assertion(formula, true);
        self.assertions.len() - 1
    }

    fn add_assertion(&mut self, formula: Term, is_tracked: bool) {
        assert!(self.terms.is_bool(formula), "only formulas can be asserted");
        self.assertions.push(Assertion { formula, is_tracked, lit: None });
        self.model = None;
    }

    /// The formulas that are asserted now.
    pub fn assertions(&self) -> impl ExactSizeIterator<Item = Term> {
        self.assertions.iter().map(|assertion| assertion.formula)
    }

    /// How many levels are open.
    pub fn num_levels(&self) -> usize {
        self.levels.len()
    }

    /// Open a level.
    pub fn push(&mut self) {
        self.levels.push(Level { assertions: self.assertions.len(), facts: 0, lit: None });
        self.model = None;
    }

    /// Close this many levels.
    pub fn pop(&mut self, count: usize) {
        let first = self.levels.len().checked_sub(count).expect("as many levels are open");
        let Some(level) = self.levels.get(first) else { return };
        self.model = None;
        if first < self.entered {
            self.facts.truncate(level.facts);
            self.has_leftovers = true;
        }
        let assertions = self.assertions.drain(level.assertions..);
        let lits: Vec<Lit> = assertions.filter_map(|assertion| assertion.lit).collect();
        let levels = self.levels.drain(first..).filter_map(|level| level.lit);
        for lit in lits.into_iter().chain(levels) {
            self.engine.refute(lit);
        }
        while self.entered > first {
            self.simplifier.pop();
            self.entered -= 1;
        }
        self.asserted = self.asserted.min(self.assertions.len());
    }

    /// Take back all assertions and levels.
    pub fn clear(&mut self) {
        self.assertions.clear();
        self.levels.clear();
        self.model = None;
        self.restart();
    }

    /// Forget all that was built for the assertions. The next question builds it again.
    fn restart(&mut self) {
        self.simplifier = Simplifier::default();
        self.engine = Engine::default();
        self.facts.clear();
        (self.asserted, self.entered, self.has_leftovers) = (0, 0, false);
        self.assertions.iter_mut().for_each(|assertion| assertion.lit = None);
        self.levels.iter_mut().for_each(|level| level.lit = None);
    }

    /// Is there a model in which all asserted formulas and these assumptions are true?
    pub fn check(&mut self, assumptions: &[Term], limits: &Limits) -> Answer {
        self.check_within(assumptions, &mut self.budget(limits))
    }

    /// Like [`Solver::check`], for one of many questions that have a budget together.
    pub fn check_within(&mut self, assumptions: &[Term], budget: &mut Budget) -> Answer {
        self.model = None;
        self.core = Core::default();
        let before = budget.steps();
        let found = self.find_model(assumptions, budget);
        self.steps += budget.steps() - before;
        match found {
            Ok(Some(model)) => {
                self.model = Some(model);
                Answer::Sat
            }
            Ok(None) => Answer::Unsat,
            Err(reason) => Answer::Unknown(reason),
        }
    }

    /// How far a number can go from the model while no comparison changes, after
    /// [`Answer::Sat`]. Returns nothing if that isn't clear, or if the question said nothing
    /// about the number.
    pub fn room(&mut self, term: Term, budget: &mut Budget) -> Result<Option<Room>, Reason> {
        assert!(self.model.is_some(), "the last answer was sat");
        let cx = &mut Context { terms: &mut self.terms, rewriter: &mut self.rewriter, budget };
        let mark = self.simplifier.mark();
        let simple = self.simplifier.simplify(cx, term);
        self.simplifier.go_back(mark);
        self.engine.room(cx, simple?)
    }

    /// The simplest form of a term that the rewriting rules find. The assertions don't
    /// matter for it.
    pub fn simplify(&mut self, term: Term) -> Term {
        let budget = &mut Budget::unlimited();
        let cx = &mut Context { terms: &mut self.terms, rewriter: &mut self.rewriter, budget };
        Simplifier::default().simplify(cx, term).expect("there is no limit")
    }

    /// How much work the solver did, as names with numbers.
    pub fn statistics(&self) -> Vec<(&'static str, u64)> {
        let mut statistics = self.engine.statistics();
        statistics.extend([("steps", self.steps), ("terms", self.terms.len() as u64)]);
        statistics
    }

    /// The model, if the last answer was [`Answer::Sat`] and nothing changed since.
    pub fn model(&self) -> Option<&Model> {
        self.model.as_ref()
    }

    /// Whether each quantifier in some terms is true in a model. Each one takes a search of its
    /// own, so a model can't say it alone.
    pub fn work_out(
        &mut self,
        model: &Model,
        asked: &[Term],
        limits: &Limits,
    ) -> Result<Vec<(Term, bool)>, Reason> {
        let budget = &mut self.budget(limits);
        let cx = &mut Context { terms: &mut self.terms, rewriter: &mut self.rewriter, budget };
        work_out(cx, model, asked)
    }

    /// What the contradiction needs, after [`Answer::Unsat`].
    pub fn core(&self) -> &Core {
        &self.core
    }

    /// Prove that there is no model, after [`Answer::Unsat`] with these assumptions.
    ///
    /// This solves the question for a second time, in a slower way of which every step is
    /// easy to check.
    pub fn prove(&mut self, assumptions: &[Term], limits: &Limits) -> Result<Proof, Reason> {
        let core = &self.core;
        let is_needed = |(number, assertion): &(usize, &Assertion)| {
            !assertion.is_tracked || core.assertions.contains(number)
        };
        let assertions = self.assertions.iter().enumerate().filter(is_needed);
        let assumptions = core.assumptions.iter().map(|&place| assumptions[place]);
        let formulas: Vec<Term> =
            assertions.map(|(_, assertion)| assertion.formula).chain(assumptions).collect();
        let budget = &mut self.budget(limits);
        let cx = &mut Context { terms: &mut self.terms, rewriter: &mut self.rewriter, budget };
        Engine::prove(cx, &formulas)
    }

    /// Prove that the assertions have no model, with these instances of their quantifiers: each
    /// a `forall` with a term for every variable.
    pub fn prove_from_instances(
        &mut self,
        instances: &[(Term, Vec<Term>)],
        limits: &Limits,
    ) -> Result<Proof, Reason> {
        let formulas: Vec<Term> = self.assertions().collect();
        let budget = &mut self.budget(limits);
        let cx = &mut Context { terms: &mut self.terms, rewriter: &mut self.rewriter, budget };
        Engine::prove_from_instances(cx, &formulas, instances)
    }

    /// Run something in another solver, which has no formulas, but the terms of this one. It
    /// can be interrupted in the same way.
    pub fn aside<T>(&mut self, run: impl FnOnce(&mut Solver) -> T) -> T {
        let mut other = Solver { interrupt: self.interrupt.clone(), ..Solver::default() };
        std::mem::swap(&mut self.terms, &mut other.terms);
        let result = run(&mut other);
        std::mem::swap(&mut self.terms, &mut other.terms);
        result
    }

    fn find_model(
        &mut self,
        assumptions: &[Term],
        budget: &mut Budget,
    ) -> Result<Option<Model>, Reason> {
        if self.engine.is_unfinished() {
            self.restart();
        }
        for level in self.first_new_level()..=self.levels.len() {
            if let Err(reason) = self.assert_level(level, budget) {
                // The simplifier may have facts that the engine didn't get.
                self.restart();
                return Err(reason);
            }
        }
        let (simple, lits) = self.simplify_assumptions(assumptions, budget)?;
        if self.has_leftovers {
            let formulas = [&self.facts[..], &simple].concat();
            self.engine.set_relevant(&self.terms, &formulas);
        }
        // The next question doesn't need the circuits of these assumptions.
        self.has_leftovers |= !simple.is_empty();
        let levels = self.levels.iter().filter_map(|level| level.lit);
        let tracked = self.assertions.iter().filter_map(|assertion| assertion.lit);
        let all: Vec<Lit> = levels.chain(tracked).chain(lits.iter().copied()).collect();
        let cx = &mut Context { terms: &mut self.terms, rewriter: &mut self.rewriter, budget };
        if self.engine.solve(cx, &all)? {
            return self.checked_model(assumptions, budget).map(Some);
        }
        self.core = self.found_core(&lits);
        Ok(None)
    }

    /// What the contradiction needs that the engine found under these assumptions.
    fn found_core(&self, assumptions: &[Lit]) -> Core {
        let failed = |(place, lit): (usize, Option<Lit>)| {
            lit.is_some_and(|lit| self.engine.failed().contains(&lit)).then_some(place)
        };
        let tracked = self.assertions.iter().map(|assertion| assertion.lit);
        let assumptions = assumptions.iter().copied().map(Some);
        Core {
            assertions: tracked.enumerate().filter_map(failed).collect(),
            assumptions: assumptions.enumerate().filter_map(failed).collect(),
        }
    }

    /// The level of the first assertion that the engine doesn't know.
    fn first_new_level(&self) -> usize {
        self.levels.iter().take_while(|level| level.assertions <= self.asserted).count()
    }

    /// Give the new assertions of a level to the engine.
    fn assert_level(&mut self, level: usize, budget: &mut Budget) -> Result<(), Reason> {
        while self.entered < level {
            self.simplifier.push();
            self.levels[self.entered].facts = self.facts.len();
            self.entered += 1;
        }
        let end = self.levels.get(level).map_or(self.assertions.len(), |next| next.assertions);
        let new = self.asserted..end;
        let cx = &mut Context { terms: &mut self.terms, rewriter: &mut self.rewriter, budget };
        cx.budget.set_bytes_elsewhere(self.engine.bytes());
        let formulas: Vec<Term> = (self.assertions[new.clone()].iter())
            .filter(|assertion| !assertion.is_tracked)
            .map(|assertion| assertion.formula)
            .collect();
        let mut facts = self.simplifier.add(cx, &formulas)?;
        for fact in &mut facts {
            *fact = without_floats(&mut self.floats, cx, *fact)?;
        }
        if let (Some(level), false) = (level.checked_sub(1), facts.is_empty()) {
            self.levels[level].lit.get_or_insert_with(|| self.engine.new_literal());
        }
        let condition = level.checked_sub(1).and_then(|level| self.levels[level].lit);
        for &fact in &facts {
            self.engine.assert(cx, fact, condition)?;
        }
        self.facts.extend(facts);
        for assertion in self.assertions[new].iter_mut().filter(|assertion| assertion.is_tracked) {
            let simple = self.simplifier.simplify(cx, assertion.formula)?;
            let simple = without_floats(&mut self.floats, cx, simple)?;
            let lit = *assertion.lit.get_or_insert_with(|| self.engine.new_literal());
            self.engine.assert(cx, simple, Some(lit))?;
            self.facts.push(simple);
        }
        self.asserted = end;
        Ok(())
    }

    fn simplify_assumptions(
        &mut self,
        assumptions: &[Term],
        budget: &mut Budget,
    ) -> Result<(Vec<Term>, Vec<Lit>), Reason> {
        let cx = &mut Context { terms: &mut self.terms, rewriter: &mut self.rewriter, budget };
        // Constants that only occur here can still be defined later.
        let mark = self.simplifier.mark();
        let simple: Result<Vec<Term>, _> =
            assumptions.iter().map(|&formula| self.simplifier.simplify(cx, formula)).collect();
        self.simplifier.go_back(mark);
        let mut simple = simple?;
        for formula in &mut simple {
            *formula = without_floats(&mut self.floats, cx, *formula)?;
        }
        let lits = simple.iter().map(|&formula| self.engine.literal(cx, formula));
        let lits = lits.collect::<Result<Vec<Lit>, Reason>>()?;
        Ok((simple, lits))
    }

    /// The model that was found, after working out every formula in it.
    fn checked_model(
        &mut self,
        assumptions: &[Term],
        budget: &mut Budget,
    ) -> Result<Model, Reason> {
        let model = self.engine.model(&self.terms);
        let mut model = self.floats.model(&self.terms, model);
        self.simplifier.complete(&self.terms, &mut model);
        let formulas: Vec<Term> = self.assertions().chain(assumptions.iter().copied()).collect();
        let mut quantifiers = Vec::new();
        if self.terms.has_quantifiers() {
            let cx = &mut Context { terms: &mut self.terms, rewriter: &mut self.rewriter, budget };
            quantifiers = work_out(cx, &model, &formulas)?;
            name_sizes(&self.terms, &mut model, &formulas);
        }
        let mut values = Evaluator::new(&self.terms, &model);
        for (quantifier, is_true) in quantifiers {
            values.set(quantifier, Value::Bool(is_true));
        }
        match formulas.iter().position(|&formula| !values.value(formula).as_bool()) {
            Some(number) => Err(Reason::WrongModel(number)),
            None => Ok(model),
        }
    }
}

/// Say how many elements each sort has that a variable in these formulas ranges over.
fn name_sizes(terms: &Terms, model: &mut Model, formulas: &[Term]) {
    let mut seen = FxHashSet::default();
    terms.visit_all(
        formulas,
        |term| seen.insert(term),
        |term| {
            let sort = terms.sort(term);
            if terms.op(term) == Op::Var
                && matches!(terms.sort_kind(sort), SortKind::Uninterpreted { .. })
            {
                model.set_size(sort, model.size(sort));
            }
        },
    );
}
