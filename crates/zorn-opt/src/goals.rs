//! What to optimise, and in which order.

use rustc_hash::FxHashSet;
use zorn_solver::{Answer, Limits, Reason, Solver};
use zorn_term::{Bits, Model, Op, Rational, Sort, SortKind, Term, Terms, Value};

use crate::search::Search;

/// One thing that a model should be good at.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Goal {
    /// Make a term as large as possible. A bit-vector counts as unsigned.
    Maximize(Term),
    /// Make a term as small as possible.
    Minimize(Term),
    /// Make the sum of the weights of the soft formulas with this name that are false as small
    /// as possible.
    Soft(String),
}

/// How good a model can be at a goal.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Optimum {
    /// This number.
    Number(Rational),
    /// This bit-vector.
    Bits(Bits),
    /// Every number below this one, but not the number itself.
    Below(Rational),
    /// Every number above this one, but not the number itself.
    Above(Rational),
    /// There is no largest number.
    Infinity,
    /// There is no smallest number.
    MinusInfinity,
}

impl Optimum {
    /// The optimum of a term, if this is the one of its negation.
    pub(crate) fn negated(self) -> Optimum {
        match self {
            Optimum::Number(number) => Optimum::Number(-&number),
            Optimum::Bits(bits) => Optimum::Bits(bits.not()),
            Optimum::Below(number) => Optimum::Above(-&number),
            Optimum::Above(number) => Optimum::Below(-&number),
            Optimum::Infinity => Optimum::MinusInfinity,
            Optimum::MinusInfinity => Optimum::Infinity,
        }
    }
}

/// What to do if there are many goals.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub enum Priority {
    /// An earlier goal is worth more than all later ones.
    #[default]
    Lexicographic,
    /// Find the optimum of each goal as if it were the only one. The model is the one for the
    /// first goal.
    Box,
    /// Each question gives another model that no model is better than at one goal without being
    /// worse at another. The answer is "unsat" when there are no more.
    Pareto,
}

/// A formula that doesn't have to be true, and what it costs if it isn't.
pub(crate) struct Soft {
    pub(crate) name: String,
    pub(crate) formula: Term,
    pub(crate) weight: Rational,
}

/// The goals of a session. They come and go with the levels of a [`Solver`].
#[derive(Default)]
pub struct Optimizer {
    /// What to do if there are many goals.
    priority: Priority,
    goals: Vec<Goal>,
    pub(crate) softs: Vec<Soft>,
    /// How many goals and soft formulas there were when each level was opened.
    levels: Vec<(usize, usize)>,
    /// The optima of the last question.
    optima: Vec<Optimum>,
    model: Option<Model>,
    /// The values of the goals for the models that were given already, for [`Priority::Pareto`].
    given: Vec<Vec<Value>>,
    /// The assumptions of the question that gave them.
    assumptions: Vec<Term>,
    /// Whether the last answer was that there are no more.
    is_over: bool,
}

impl Optimizer {
    /// Add a goal. A term has to be a number or a bit-vector.
    pub fn add(&mut self, terms: &Terms, goal: Goal) -> Result<(), String> {
        if let Goal::Maximize(term) | Goal::Minimize(term) = goal {
            let sort = terms.sort(term);
            if !matches!(
                terms.sort_kind(sort),
                SortKind::Int | SortKind::Real | SortKind::BitVec(_)
            ) {
                let sort = terms.show_sort(sort);
                return Err(format!("only numbers and bit-vectors have an optimum, not {sort}"));
            }
            refuse_quantifiers(terms, term)?;
        }
        self.goals.push(goal);
        self.changed();
        Ok(())
    }

    /// Add a formula that costs its weight if it's false. A negative weight is a price for the
    /// formula being true.
    pub fn add_soft(
        &mut self,
        terms: &Terms,
        formula: Term,
        weight: Rational,
        name: &str,
    ) -> Result<(), String> {
        refuse_quantifiers(terms, formula)?;
        let goal = Goal::Soft(name.into());
        if !self.goals.contains(&goal) {
            self.goals.push(goal);
        }
        self.softs.push(Soft { name: name.into(), formula, weight });
        self.changed();
        Ok(())
    }

    /// What to do if there are many goals.
    pub fn set_priority(&mut self, priority: Priority) {
        self.priority = priority;
        self.changed();
    }

    /// Say that the formulas of the solver changed.
    pub fn changed(&mut self) {
        self.optima.clear();
        self.model = None;
        self.given.clear();
        self.is_over = false;
    }

    /// Open a level.
    pub fn push(&mut self) {
        self.levels.push((self.goals.len(), self.softs.len()));
        self.changed();
    }

    /// Close this many levels, with the goals in them.
    pub fn pop(&mut self, count: usize) {
        let first = self.levels.len().checked_sub(count).expect("as many levels are open");
        if let Some((goals, softs)) = self.levels.drain(first..).next() {
            self.goals.truncate(goals);
            self.softs.truncate(softs);
        }
        self.changed();
    }

    /// The goals, oldest first.
    pub fn goals(&self) -> &[Goal] {
        &self.goals
    }

    /// The optimum of each goal, if the last answer was [`Answer::Sat`] and nothing changed.
    pub fn optima(&self) -> &[Optimum] {
        &self.optima
    }

    /// The best model, if the last answer was [`Answer::Sat`] and nothing changed.
    pub fn model(&self) -> Option<&Model> {
        self.model.as_ref()
    }

    /// Whether the last answer only says that there are no more models to give.
    pub fn has_given_all(&self) -> bool {
        self.is_over
    }

    /// Find the best model in which all assertions of the solver and these assumptions are
    /// true. The limits are for all that this needs.
    pub fn check(&mut self, solver: &mut Solver, assumptions: &[Term], limits: &Limits) -> Answer {
        if self.is_over || self.assumptions != assumptions {
            self.changed();
            self.assumptions = assumptions.to_vec();
        }
        self.optima.clear();
        self.model = None;
        let mut budget = solver.budget(limits);
        let answer = solver.check_within(assumptions, &mut budget);
        let Some(model) = solver.model().filter(|_| answer == Answer::Sat).cloned() else {
            return answer;
        };
        solver.push();
        let mut search = Search { solver, assumptions, budget: &mut budget, model };
        let found = self.search(&mut search);
        let model = search.model;
        solver.pop(1);
        match found {
            Err(reason) => return Answer::Unknown(reason),
            Ok(None) => return Answer::Unsat,
            Ok(Some(optima)) => self.optima = optima,
        }
        self.model = Some(model);
        Answer::Sat
    }

    /// The optima, or nothing if there are no more models to give.
    fn search(&mut self, search: &mut Search<'_>) -> Result<Option<Vec<Optimum>>, Reason> {
        match self.priority {
            Priority::Lexicographic => self.one_by_one(search).map(Some),
            Priority::Box => self.each_alone(search).map(Some),
            Priority::Pareto => self.next_given(search),
        }
    }

    fn one_by_one(&self, search: &mut Search<'_>) -> Result<Vec<Optimum>, Reason> {
        let count = self.goals.len();
        let goals = self.goals.iter().enumerate();
        goals.map(|(place, goal)| self.optimum(search, goal, place + 1 == count)).collect()
    }

    fn each_alone(&self, search: &mut Search<'_>) -> Result<Vec<Optimum>, Reason> {
        let first = search.model.clone();
        let mut best = None;
        let mut optima = Vec::new();
        for goal in &self.goals {
            search.solver.push();
            search.model = first.clone();
            let optimum = self.optimum(search, goal, true);
            search.solver.pop(1);
            optima.push(optimum?);
            best.get_or_insert_with(|| search.model.clone());
        }
        search.model = best.unwrap_or(first);
        Ok(optima)
    }

    /// The optimum of a goal. After that, all models of the search have it.
    fn optimum(
        &self,
        search: &mut Search<'_>,
        goal: &Goal,
        is_last: bool,
    ) -> Result<Optimum, Reason> {
        match goal {
            Goal::Maximize(term) => search.largest(*term, is_last),
            Goal::Minimize(term) => {
                let negated = negated(search.solver.terms_mut(), *term);
                search.largest(negated, is_last).map(Optimum::negated)
            }
            Goal::Soft(name) => {
                search.least_cost(self.softs.iter().filter(|one| one.name == *name))
            }
        }
    }

    /// A model that is better than each one before at some goal, and that no other model is
    /// better than. Each better model that is found on the way there narrows the search
    /// (Rayside, Estler and Jackson, "The Guided Improvement Algorithm for Exact,
    /// General-Purpose, Many-Objective Combinatorial Optimization", MIT 2009).
    fn next_given(&mut self, search: &mut Search<'_>) -> Result<Option<Vec<Optimum>>, Reason> {
        let terms = search.solver.terms_mut();
        let all: Vec<Term> = self.goals.iter().map(|goal| self.gain(terms, goal)).collect();
        for values in &self.given {
            let is_new = better_somewhere(search.solver.terms_mut(), &all, values);
            search.solver.assert(is_new);
        }
        if !self.given.is_empty() && !search.ask(&[])? {
            self.is_over = true;
            return Ok(None);
        }
        loop {
            let values = search.values(&all);
            let terms = search.solver.terms_mut();
            let mut better = vec![better_somewhere(terms, &all, &values)];
            better
                .extend(all.iter().zip(&values).map(|(&gain, value)| at_least(terms, gain, value)));
            if !search.ask(&better)? {
                let optima =
                    self.goals.iter().zip(&values).map(|(goal, value)| reached(goal, value));
                let optima = optima.collect();
                self.given.push(values);
                return Ok(Some(optima));
            }
        }
    }

    /// A term that is larger the better a model is at a goal.
    fn gain(&self, terms: &mut Terms, goal: &Goal) -> Term {
        let name = match goal {
            Goal::Maximize(term) => return *term,
            Goal::Minimize(term) => return negated(terms, *term),
            Goal::Soft(name) => name,
        };
        let nothing = terms.number(Sort::REAL, &Rational::ZERO);
        let mut parts = vec![nothing];
        for soft in self.softs.iter().filter(|soft| soft.name == *name) {
            let cost = terms.number(Sort::REAL, &-&soft.weight);
            parts.push(terms.make(Op::Ite, &[soft.formula, nothing, cost]));
        }
        terms.make(Op::Add, &parts)
    }
}

/// The optimum of a goal, if this is the value of its [gain](Optimizer::gain).
fn reached(goal: &Goal, gain: &Value) -> Optimum {
    let optimum = match gain {
        Value::Bits(bits) => Optimum::Bits(bits.clone()),
        value => Optimum::Number(value.as_number().clone()),
    };
    if matches!(goal, Goal::Maximize(_)) { optimum } else { optimum.negated() }
}

/// A term that is larger the smaller this one is.
fn negated(terms: &mut Terms, term: Term) -> Term {
    let sort = terms.sort(term);
    if matches!(terms.sort_kind(sort), SortKind::BitVec(_)) {
        return terms.make(Op::BvNot, &[term]);
    }
    let minus = terms.number(sort, &Rational::from(-1));
    terms.make(Op::Mul, &[minus, term])
}

/// Says that a term is at least as large as a value.
pub(crate) fn at_least(terms: &mut Terms, term: Term, value: &Value) -> Term {
    compare(terms, [Op::BvUle, Op::Le], value, term)
}

/// Says that a term is larger than a value.
pub(crate) fn above(terms: &mut Terms, term: Term, value: &Value) -> Term {
    compare(terms, [Op::BvUlt, Op::Lt], value, term)
}

fn compare(terms: &mut Terms, [bits_op, number_op]: [Op; 2], value: &Value, term: Term) -> Term {
    let (op, value) = match value {
        Value::Bits(bits) => (bits_op, terms.bits(bits)),
        value => (number_op, terms.number(terms.sort(term), value.as_number())),
    };
    terms.make(op, &[value, term])
}

/// Says that one of these terms is larger than its value.
fn better_somewhere(terms: &mut Terms, all: &[Term], values: &[Value]) -> Term {
    let better = all.iter().zip(values).map(|(&term, value)| above(terms, term, value));
    let better: Vec<Term> = better.collect();
    either(terms, &better)
}

/// Says that one of these formulas is true.
pub(crate) fn either(terms: &mut Terms, formulas: &[Term]) -> Term {
    match formulas {
        [] => terms.bool(false),
        [only] => *only,
        _ => terms.make(Op::Or, formulas),
    }
}

/// Nobody can work out a quantifier in a model, so a goal can't have one.
fn refuse_quantifiers(terms: &Terms, term: Term) -> Result<(), String> {
    let (mut seen, mut has_one) = (FxHashSet::default(), false);
    terms.visit_all(&[term], |part| seen.insert(part), |part| has_one |= terms.is_quantifier(part));
    if has_one { Err("a quantifier in a goal isn't supported".into()) } else { Ok(()) }
}
