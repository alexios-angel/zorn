//! Horn clauses: finding a meaning for unknown predicates.
//!
//! A clause says that some predicates and a constraint lead to another predicate, or to a
//! contradiction. That is how loops and recursive functions are described: a predicate stands
//! for all states that a program can reach at some place, and what it means is an invariant.
//!
//! The answer needs no trust in the search. Definitions are put into each clause, and a
//! contradiction comes with instances of the clauses that contradict each other.
//!
//! ```
//! use zorn_horn::{Outcome, solve};
//! use zorn_solver::{Limits, Solver};
//! use zorn_term::{Op, Sort};
//!
//! let mut solver = Solver::new();
//! let terms = solver.terms_mut();
//! let is_reached = terms.declare("is_reached", &[Sort::INT], Sort::BOOL);
//! let x = terms.constant("x", Sort::INT);
//! let [zero, two] = [0, 2].map(|number| terms.number(Sort::INT, &number.into()));
//! let next = terms.make(Op::Add, &[x, two]);
//! let [first, here, there] =
//!     [zero, x, next].map(|state| terms.apply(is_reached, &[state]).unwrap());
//! let step = terms.make(Op::Implies, &[here, there]);
//! let step = terms.quantify(Op::Forall, &[x], step, &[]).unwrap();
//! let is_low = terms.make(Op::Lt, &[x, zero]);
//! let both = terms.make(Op::And, &[here, is_low]);
//! let never = terms.make(Op::Not, &[both]);
//! let never = terms.quantify(Op::Forall, &[x], never, &[]).unwrap();
//!
//! [first, step, never].map(|clause| solver.assert(clause));
//! let outcome = solve(&mut solver, &Limits::default()).unwrap();
//! let Outcome::Sat(invariants) = outcome else { panic!("the state is never below 0") };
//! let definitions = invariants.definitions(&mut solver, &Limits::default()).unwrap();
//! assert_eq!(definitions[0].function, is_reached);
//! ```

mod clauses;
mod derivation;
mod fields;
mod guess;
mod project;
mod search;
mod slice;
mod unfold;

use rustc_hash::FxHashMap;
use zorn_sat::Budget;
use zorn_solver::{Answer, Limits, Proof, Reason, Solver};
use zorn_term::{Function, Op, Term, Terms};

use crate::clauses::{Atom, FALSE, System};
pub use crate::derivation::Instance;
use crate::search::Search;

/// What an unknown predicate means.
pub struct Definition {
    /// The predicate.
    pub function: Function,
    /// A constant for each of its arguments, called `x!0`, `x!1` and so on.
    pub params: Vec<Term>,
    /// A formula about these constants.
    pub body: Term,
}

/// The answer for some clauses.
pub enum Outcome {
    /// There are definitions that make all clauses true.
    Sat(Invariants),
    /// The clauses contradict each other, and so do these instances of them. Each one needs only
    /// those before it.
    Unsat(Vec<Instance>),
}

/// What always holds for the predicates that loops need.
pub struct Invariants {
    system: System,
    /// Formulas about the places of these predicates.
    known: FxHashMap<usize, Term>,
}

/// Whether there are definitions of the unknown predicates that make all assertions of a solver
/// true. The assertions have to be Horn clauses.
pub fn solve(solver: &mut Solver, limits: &Limits) -> Result<Outcome, Reason> {
    let formulas: Vec<Term> = solver.assertions().collect();
    solver.aside(|solver| {
        let budget = &mut solver.budget(limits);
        outcome(solver, &formulas, budget)
    })
}

/// Prove that the assertions of a solver contradict each other, with the instances from
/// [`solve`].
pub fn prove(
    solver: &mut Solver,
    instances: &[Instance],
    limits: &Limits,
) -> Result<Proof, Reason> {
    let opened: Vec<(Term, Vec<Term>)> =
        instances.iter().flat_map(|instance| instance.opened.clone()).collect();
    solver.prove_from_instances(&opened, limits)
}

/// The answer for formulas, from a solver without assertions.
fn outcome(solver: &mut Solver, formulas: &[Term], budget: &mut Budget) -> Result<Outcome, Reason> {
    let system = System::read(solver.terms_mut(), formulas).map_err(Reason::Unsupported)?;
    let smaller = system.unfolded(solver.terms_mut());
    let mut search = Search::new(solver, budget, smaller);
    search.guess()?;
    if !search.run()? {
        let (uses, smaller) = (search.uses(&system), search.system);
        let found = uses.and_then(|uses| system.replay(solver.terms_mut(), &smaller, uses));
        return system.confirmed(solver, budget, found).map(Outcome::Unsat);
    }
    let meanings = search.meanings();
    let smaller = search.system;
    smaller.check(solver, budget, &meanings)?;
    let heads = smaller.clauses.iter().map(|clause| clause.head.predicate);
    let known = heads.map(|predicate| (predicate, meanings[predicate])).collect();
    Ok(Outcome::Sat(Invariants { system, known }))
}

/// A solver with the assertions of a script, and what can read more terms, for tests.
#[cfg(test)]
fn read(text: &str) -> (Solver, zorn_smtlib::Script) {
    use zorn_smtlib::{Command, Reader, Script};

    let (mut solver, mut script) = (Solver::new(), Script::new());
    let mut reader = Reader::new(text.as_bytes());
    while let Some(chunk) = reader.next_chunk().unwrap() {
        let command = script.command(solver.terms_mut(), &chunk).unwrap();
        if let Command::Assert { formula, .. } = command {
            solver.assert(formula);
        }
    }
    (solver, script)
}

impl Invariants {
    /// A definition of every predicate, after trying them in all clauses.
    ///
    /// Between the predicates that are known, there are no loops any more. So finding what the
    /// others have to mean is quick.
    pub fn definitions(
        &self,
        solver: &mut Solver,
        limits: &Limits,
    ) -> Result<Vec<Definition>, Reason> {
        solver.aside(|solver| {
            let budget = &mut solver.budget(limits);
            self.definitions_from(solver, budget)
        })
    }

    fn definitions_from(
        &self,
        solver: &mut Solver,
        budget: &mut Budget,
    ) -> Result<Vec<Definition>, Reason> {
        let rest = self.system.with_known(solver.terms_mut(), &self.known);
        let mut search = Search::new(solver, budget, rest);
        if !search.run()? {
            return Err(Reason::WrongInstance);
        }
        let mut meanings = search.meanings();
        self.known.iter().for_each(|(&predicate, &meaning)| meanings[predicate] = meaning);
        self.system.check(solver, budget, &meanings)?;
        let all = self.system.predicates.iter().zip(meanings).skip(FALSE + 1);
        let definitions = all.map(|(predicate, body)| Definition {
            function: predicate.function,
            params: predicate.places.clone(),
            body: solver.simplify(body),
        });
        Ok(definitions.collect())
    }
}

impl System {
    /// What an atom says if its predicate has this meaning.
    fn meaning(&self, terms: &mut Terms, atom: &Atom, meaning: Term) -> Term {
        let places = &self.predicates[atom.predicate].places;
        let replaced = places.iter().copied().zip(atom.args.iter().copied()).collect();
        terms.substitute(meaning, &replaced)
    }

    /// The clauses for the predicates that aren't known. The meanings of the others are in the
    /// constraints, and it's a contradiction if one of these is wrong.
    fn with_known(&self, terms: &mut Terms, known: &FxHashMap<usize, Term>) -> System {
        let mut system = self.clone();
        for clause in &mut system.clauses {
            let (inside, others) =
                clause.body.drain(..).partition(|atom| known.contains_key(&atom.predicate));
            clause.body = others;
            let inside: Vec<Atom> = inside;
            for atom in inside {
                clause.constraint.push(self.meaning(terms, &atom, known[&atom.predicate]));
            }
            if let Some(&meaning) = known.get(&clause.head.predicate) {
                let holds = self.meaning(terms, &clause.head, meaning);
                clause.constraint.push(terms.make(Op::Not, &[holds]));
                clause.head = Atom { predicate: FALSE, args: Vec::new() };
            }
        }
        system
    }

    /// Instances that contradict each other whatever the values are that SMT-LIB leaves open.
    /// Each step of the search could choose another one, so the solver looks at all of them
    /// together.
    fn confirmed(
        &self,
        solver: &mut Solver,
        budget: &mut Budget,
        found: Result<Vec<Instance>, Reason>,
    ) -> Result<Vec<Instance>, Reason> {
        if !self.has_open_cases(solver.terms()) {
            return found;
        }
        let what = "a contradiction that depends on an open value, such as (div x 0),";
        let is_open = Reason::Unsupported(what.into());
        let instances = match found {
            Err(Reason::WrongUnsat) => return Err(is_open),
            found => found?,
        };
        let formulas: Vec<Term> = instances.iter().map(|instance| instance.formula).collect();
        match solver.check_within(&formulas, budget) {
            Answer::Unsat => Ok(instances),
            Answer::Sat => Err(is_open),
            Answer::Unknown(reason) => Err(reason),
        }
    }

    /// Ask whether all clauses are true if the predicates have these meanings.
    fn check(
        &self,
        solver: &mut Solver,
        budget: &mut Budget,
        meanings: &[Term],
    ) -> Result<(), Reason> {
        for clause in &self.clauses {
            let mut formulas = clause.constraint.clone();
            let terms = solver.terms_mut();
            for atom in &clause.body {
                formulas.push(self.meaning(terms, atom, meanings[atom.predicate]));
            }
            let head = self.meaning(terms, &clause.head, meanings[clause.head.predicate]);
            formulas.push(terms.make(Op::Not, &[head]));
            match solver.check_within(&formulas, budget) {
                Answer::Unsat => {}
                Answer::Sat => return Err(Reason::WrongInstance),
                Answer::Unknown(reason) => return Err(reason),
            }
        }
        Ok(())
    }
}
