//! The search for definitions of the predicates, or for a contradiction.
//!
//! This is property directed reachability for clauses with several atoms in the body: Hoder and
//! Bjørner, "Generalized Property Directed Reachability", SAT 2012, and Komuravelli, Gurfinkel
//! and Chaki, "SMT-Based Model Checking for Recursive Programs", CAV 2014. A lemma says what a
//! predicate can't be, as far as derivations up to some height go. When the lemmas for one
//! height are also right for the next one, they are right for all.

use rustc_hash::FxHashMap;
use zorn_sat::Budget;
use zorn_solver::{Answer, Reason, Solver};
use zorn_term::{Model, Op, Sort, Term, Terms};

use crate::clauses::{Atom, FALSE, System};
use crate::project::project;

/// The level of a lemma that holds for derivations of any height.
const ALWAYS: usize = usize::MAX;

/// Not all of these literals are true for anything that the predicate holds for.
#[derive(Clone)]
struct Lemma {
    cube: Vec<Term>,
    /// This is right for derivations up to this height.
    level: usize,
}

/// The predicate holds for everything that makes these literals true.
#[derive(Clone)]
pub(crate) struct Fact {
    cube: Vec<Term>,
    pub(crate) clause: usize,
    /// The facts for the atoms of the body.
    pub(crate) children: Vec<usize>,
}

/// Can a derivation up to a height show the predicate for something that makes the cube true?
#[derive(Clone)]
struct Goal {
    predicate: usize,
    cube: Vec<Term>,
    level: usize,
}

impl Goal {
    /// The level that counts for the body of a clause.
    fn below(&self) -> usize {
        if self.level == ALWAYS { ALWAYS } else { self.level - 1 }
    }
}

/// What became of a goal.
enum Step {
    /// There is a new fact, or a new lemma.
    Done,
    /// This one has to be decided first.
    Below(Goal),
}

pub(crate) struct Search<'a> {
    pub(crate) solver: &'a mut Solver,
    pub(crate) budget: &'a mut Budget,
    pub(crate) system: System,
    /// The clauses that have each predicate as their head.
    clauses_for: Vec<Vec<usize>>,
    lemmas: Vec<Vec<Lemma>>,
    pub(crate) facts: Vec<Vec<Fact>>,
}

impl<'a> Search<'a> {
    pub(crate) fn new(
        solver: &'a mut Solver,
        budget: &'a mut Budget,
        mut system: System,
    ) -> Search<'a> {
        let count = system.predicates.len();
        let mut clauses_for = vec![Vec::new(); count];
        for (number, clause) in system.clauses.iter_mut().enumerate() {
            clauses_for[clause.head.predicate].push(number);
            let constraint = conjunction(solver.terms_mut(), &clause.constraint);
            clause.constraint = vec![solver.simplify(constraint)];
        }
        let facts = (0..count).map(|_| Vec::new()).collect();
        Search { solver, budget, system, clauses_for, lemmas: vec![Vec::new(); count], facts }
    }

    /// Returns whether there are definitions that make all clauses true.
    pub(crate) fn run(&mut self) -> Result<bool, Reason> {
        for level in 1.. {
            self.decide(Goal { predicate: FALSE, cube: Vec::new(), level })?;
            if !self.facts[FALSE].is_empty() {
                return Ok(false);
            }
            if let Some(last) = self.raise_lemmas(level)? {
                self.keep_above(last);
                return Ok(true);
            }
        }
        unreachable!("only a limit ends this")
    }

    /// All lemmas for higher levels than this one follow from each other, so they always hold.
    fn keep_above(&mut self, last: usize) {
        for lemma in self.lemmas.iter_mut().flatten() {
            lemma.level = if lemma.level > last { ALWAYS } else { 0 };
        }
    }

    /// Remember a lemma that holds for derivations of any height.
    pub(crate) fn add_known(&mut self, predicate: usize, cube: Vec<Term>) {
        self.lemmas[predicate].push(Lemma { cube, level: ALWAYS });
    }

    /// Is there a model of these formulas?
    pub(crate) fn ask(&mut self, formulas: &[Term]) -> Result<Option<Model>, Reason> {
        match self.solver.check_within(formulas, self.budget) {
            Answer::Sat => Ok(self.solver.model().cloned()),
            Answer::Unsat => Ok(None),
            Answer::Unknown(reason) => Err(reason),
        }
    }

    /// Find a fact or a lemma for a goal, and for all goals on the way there.
    fn decide(&mut self, goal: Goal) -> Result<(), Reason> {
        let mut open = vec![goal];
        while let Some(goal) = open.last().cloned() {
            match self.step(&goal)? {
                Step::Done => drop(open.pop()),
                Step::Below(next) => open.push(next),
            }
        }
        Ok(())
    }

    fn step(&mut self, goal: &Goal) -> Result<Step, Reason> {
        for number in self.clauses_for[goal.predicate].clone() {
            if self.find_fact(number, goal)? {
                return Ok(Step::Done);
            }
        }
        for number in self.clauses_for[goal.predicate].clone() {
            if let Some(next) = self.goal_below(number, goal)? {
                return Ok(Step::Below(next));
            }
        }
        let lemma = self.lemma_against(goal)?;
        let others = &mut self.lemmas[goal.predicate];
        others.push(lemma);
        Ok(Step::Done)
    }

    /// The constraint of a clause, and a cube for its head.
    fn base(&mut self, number: usize, cube: &[Term]) -> Vec<Term> {
        let clause = &self.system.clauses[number];
        let mut formulas = clause.constraint.clone();
        let head = clause.head.clone();
        formulas.extend(self.about(&head, cube));
        formulas
    }

    /// Literals about the places of a predicate, for the arguments of an atom.
    pub(crate) fn about(&mut self, atom: &Atom, cube: &[Term]) -> Vec<Term> {
        let places = &self.system.predicates[atom.predicate].places;
        let replaced: FxHashMap<Term, Term> =
            places.iter().copied().zip(atom.args.iter().copied()).collect();
        self.solver.terms_mut().substitute_all(cube, &replaced)
    }

    /// What the lemmas say about an atom, for derivations up to this height.
    fn lemmas_about(&mut self, atom: &Atom, level: usize) -> Vec<Term> {
        if level == 0 {
            return vec![self.solver.terms_mut().bool(false)];
        }
        let lemmas = self.lemmas[atom.predicate].iter().filter(|lemma| lemma.level >= level);
        let cubes: Vec<Vec<Term>> = lemmas.map(|lemma| lemma.cube.clone()).collect();
        cubes.iter().map(|cube| self.never(atom, cube)).collect()
    }

    /// Says that a cube isn't true for the arguments of an atom.
    fn never(&mut self, atom: &Atom, cube: &[Term]) -> Term {
        let literals = self.about(atom, cube);
        let terms = self.solver.terms_mut();
        let all = conjunction(terms, &literals);
        terms.make(Op::Not, &[all])
    }

    /// The literals of a fact, for the arguments of an atom.
    pub(crate) fn fact_about(&mut self, atom: &Atom, number: usize) -> Vec<Term> {
        let cube = self.facts[atom.predicate][number].cube.clone();
        self.about(atom, &cube)
    }

    /// Says that a fact is known for an atom.
    fn facts_about(&mut self, atom: &Atom) -> Term {
        let mut cases = Vec::new();
        for number in 0..self.facts[atom.predicate].len() {
            let literals = self.fact_about(atom, number);
            cases.push(conjunction(self.solver.terms_mut(), &literals));
        }
        match cases[..] {
            [] => self.solver.terms_mut().bool(false),
            [only] => only,
            _ => self.solver.terms_mut().make(Op::Or, &cases),
        }
    }

    /// Use a clause with facts for all atoms of its body, if that reaches the goal.
    fn find_fact(&mut self, number: usize, goal: &Goal) -> Result<bool, Reason> {
        let body = self.system.clauses[number].body.clone();
        if body.iter().any(|atom| self.facts[atom.predicate].is_empty()) {
            return Ok(false);
        }
        let mut formulas = self.base(number, &goal.cube);
        for atom in &body {
            formulas.push(self.facts_about(atom));
        }
        let Some(model) = self.ask(&formulas)? else { return Ok(false) };
        let children: Vec<usize> = body.iter().map(|atom| self.true_fact(atom, &model)).collect();
        // Only the facts that were used count, so that the new fact is about the same ones.
        let mut formulas = self.system.clauses[number].constraint.clone();
        for (atom, &child) in body.iter().zip(&children) {
            formulas.extend(self.fact_about(atom, child));
        }
        let head = self.system.clauses[number].head.clone();
        let cube = self.seen_from(&model, formulas, &head)?;
        self.facts[goal.predicate].push(Fact { cube, clause: number, children });
        Ok(true)
    }

    /// The first fact that a model uses for an atom.
    fn true_fact(&mut self, atom: &Atom, model: &Model) -> usize {
        for number in 0..self.facts[atom.predicate].len() {
            let literals = self.fact_about(atom, number);
            let mut values = zorn_term::Evaluator::new(self.solver.terms(), model);
            if literals.into_iter().all(|literal| values.value(literal).as_bool()) {
                return number;
            }
        }
        unreachable!("the model uses a fact for each atom")
    }

    /// What formulas say about the arguments of an atom, close to a model.
    fn seen_from(
        &mut self,
        model: &Model,
        mut formulas: Vec<Term>,
        atom: &Atom,
    ) -> Result<Vec<Term>, Reason> {
        let places = self.system.predicates[atom.predicate].places.clone();
        let terms = self.solver.terms_mut();
        // The model knows the arguments, and not the places.
        let mut model = model.clone();
        for (&place, &arg) in places.iter().zip(&atom.args) {
            let value = zorn_term::Evaluator::new(terms, &model).value(arg);
            let function = terms.function(place).expect("a place is a constant");
            model.set(terms, function, Vec::new(), value);
            formulas.push(terms.make(Op::Eq, &[place, arg]));
        }
        let cube = project(terms, model, &formulas, &places).map_err(Reason::Unsupported)?;
        let mut cube: Vec<Term> = cube.into_iter().map(|one| self.solver.simplify(one)).collect();
        cube.sort_unstable();
        cube.dedup();
        cube.retain(|&literal| self.solver.terms().op(literal) != Op::True);
        Ok(cube)
    }

    /// If a clause could reach a goal as far as the lemmas know, the first atom of its body for
    /// which the facts aren't enough, and what would be enough for it.
    fn goal_below(&mut self, number: usize, goal: &Goal) -> Result<Option<Goal>, Reason> {
        let body = self.system.clauses[number].body.clone();
        if body.is_empty() {
            return Ok(None);
        }
        let base = self.base(number, &goal.cube);
        let mut about: Vec<Vec<Term>> =
            body.iter().map(|atom| self.lemmas_about(atom, goal.below())).collect();
        let Some(mut model) = self.ask(&[&base[..], &about.concat()].concat())? else {
            return Ok(None);
        };
        let mut place = 0;
        while place + 1 < body.len() {
            about[place] = vec![self.facts_about(&body[place])];
            let Some(next) = self.ask(&[&base[..], &about.concat()].concat())? else { break };
            (model, place) = (next, place + 1);
        }
        // What the atoms after this one can be stays in. Otherwise there could be a fact that
        // doesn't fit to them, and the search would come back to the same goal.
        about[place].clear();
        let cube = self.seen_from(&model, [base, about.concat()].concat(), &body[place])?;
        Ok(Some(Goal { predicate: body[place].predicate, cube, level: goal.below() }))
    }

    /// If no clause gives the predicate for anything in a cube, up to a height, which literals
    /// say why.
    fn blocked(&mut self, goal: &Goal) -> Result<Option<Vec<Term>>, Reason> {
        let mut needed = vec![false; goal.cube.len()];
        for number in self.clauses_for[goal.predicate].clone() {
            let Some(places) = self.why_not(number, goal)? else { return Ok(None) };
            places.into_iter().for_each(|place| needed[place] = true);
        }
        let cube = goal.cube.iter().zip(needed).filter(|(_, is_needed)| *is_needed);
        Ok(Some(cube.map(|(&literal, _)| literal).collect()))
    }

    /// The places of the literals in a cube that keep a clause from giving the predicate for it.
    /// The lemma against the cube may count on itself for smaller heights.
    fn why_not(&mut self, number: usize, goal: &Goal) -> Result<Option<Vec<usize>>, Reason> {
        let mut formulas = self.base(number, &goal.cube);
        let end = formulas.len();
        for atom in self.system.clauses[number].body.clone() {
            formulas.extend(self.lemmas_about(&atom, goal.below()));
            if atom.predicate == goal.predicate {
                formulas.push(self.never(&atom, &goal.cube));
            }
        }
        if self.ask(&formulas)?.is_some() {
            return Ok(None);
        }
        let first = end - goal.cube.len();
        let core = self.solver.core().assumptions.iter();
        Ok(Some(
            core.filter(|place| (first..end).contains(place)).map(|place| place - first).collect(),
        ))
    }

    /// The strongest lemma against a goal that is found by leaving out literals.
    fn lemma_against(&mut self, goal: &Goal) -> Result<Lemma, Reason> {
        let cube = split_equations(self.solver.terms_mut(), &goal.cube);
        let mut goal = Goal { cube, ..goal.clone() };
        goal.cube = self.blocked(&goal)?.ok_or(Reason::WrongUnsat)?;
        let mut place = 0;
        while place < goal.cube.len() {
            let mut smaller = goal.clone();
            smaller.cube.remove(place);
            match self.blocked(&smaller)? {
                Some(cube) => goal.cube = cube,
                None => place += 1,
            }
        }
        let forever = Goal { level: ALWAYS, ..goal.clone() };
        if self.blocked(&forever)?.is_some() {
            goal.level = ALWAYS;
        }
        Ok(Lemma { cube: goal.cube, level: goal.level })
    }

    /// See which lemmas hold for higher derivations too. Returns a level whose lemmas all do, if
    /// there is one.
    fn raise_lemmas(&mut self, most: usize) -> Result<Option<usize>, Reason> {
        for level in 1..most {
            let mut are_raised = true;
            for predicate in 0..self.lemmas.len() {
                are_raised &= self.raise(predicate, level)?;
            }
            if are_raised {
                return Ok(Some(level));
            }
        }
        Ok(None)
    }

    /// Raise the lemmas for a predicate from one level to the next, as far as they hold there.
    /// Returns whether all do.
    fn raise(&mut self, predicate: usize, level: usize) -> Result<bool, Reason> {
        let mut are_raised = true;
        for place in 0..self.lemmas[predicate].len() {
            if self.lemmas[predicate][place].level != level {
                continue;
            }
            let cube = self.lemmas[predicate][place].cube.clone();
            let is_raised = self.blocked(&Goal { predicate, cube, level: level + 1 })?.is_some();
            self.lemmas[predicate][place].level += usize::from(is_raised);
            are_raised &= is_raised;
        }
        Ok(are_raised)
    }

    /// What the predicates have to mean, as formulas about their places.
    pub(crate) fn meanings(&mut self) -> Vec<Term> {
        let mut meanings = Vec::new();
        for predicate in 0..self.system.predicates.len() {
            let args = self.system.predicates[predicate].places.clone();
            let parts = self.lemmas_about(&Atom { predicate, args }, ALWAYS);
            meanings.push(conjunction(self.solver.terms_mut(), &parts));
        }
        meanings
    }
}

pub(crate) fn conjunction(terms: &mut Terms, parts: &[Term]) -> Term {
    match *parts {
        [] => terms.bool(true),
        [only] => only,
        _ => terms.make(Op::And, parts),
    }
}

/// Two bounds instead of an equation between numbers, because often one is enough.
fn split_equations(terms: &mut Terms, cube: &[Term]) -> Vec<Term> {
    let mut parts = Vec::new();
    for &literal in cube {
        let args = terms.args(literal).to_vec();
        let is_equation = terms.op(literal) == Op::Eq;
        let op = match (is_equation, args.first().map(|&arg| terms.sort(arg))) {
            (true, Some(Sort::INT | Sort::REAL)) => Op::Le,
            (true, Some(sort)) if !terms.constructors(sort).is_empty() => Op::Eq,
            (true, Some(sort))
                if matches!(terms.sort_kind(sort), zorn_term::SortKind::BitVec(_)) =>
            {
                Op::BvUle
            }
            _ => Op::Eq,
        };
        if op == Op::Eq {
            parts.push(literal);
        } else {
            parts.push(terms.make(op, &[args[0], args[1]]));
            parts.push(terms.make(op, &[args[1], args[0]]));
        }
    }
    parts
}
