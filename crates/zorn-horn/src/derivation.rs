//! From the facts of the search to instances of the clauses.
//!
//! The facts say which clauses are needed, and the solver finds values for them. Then all of it
//! is done again with the clauses of the question, by working out each formula. That is a check
//! which needs neither the search nor the solver, and it finds the values of the arguments that
//! the search left out.

use rustc_hash::{FxHashMap, FxHashSet};
use zorn_solver::Reason;
use zorn_term::{Evaluator, Model, Op, Role, Term, Terms, Value};

use crate::clauses::{Atom, Clause, FALSE, System};
use crate::project::value_term;
use crate::search::Search;

/// A clause of the question for some terms.
#[derive(Clone)]
pub struct Instance {
    /// The clause with these terms instead of its variables.
    pub formula: Term,
    /// Each `forall` that the terms were put into, from the outside in, with the terms for its
    /// variables.
    pub opened: Vec<(Term, Vec<Term>)>,
}

/// A clause of the question, and a model with the values of its variables.
type Use = (usize, Model);

/// A fact for some values, which still needs a clause that gives it.
type Needed = (usize, usize, Vec<Value>);

impl Search<'_> {
    /// Uses of the question's clauses that lead to the contradiction. The last ones come first.
    pub(crate) fn uses(&mut self, question: &System) -> Result<Vec<Use>, Reason> {
        let (mut uses, mut seen) = (Vec::new(), FxHashSet::default());
        let mut open: Vec<Needed> = vec![(FALSE, 0, Vec::new())];
        while let Some(needed) = open.pop() {
            if seen.insert(needed.clone()) {
                let (clause, model) = self.example(&needed, &mut open)?;
                uses.extend(self.steps(question, clause, &model));
            }
        }
        Ok(uses)
    }

    /// The clause that a fact comes from, and a model of it for these values. The facts for its
    /// body are needed then.
    fn example(
        &mut self,
        needed: &Needed,
        open: &mut Vec<Needed>,
    ) -> Result<(usize, Model), Reason> {
        let fact = self.facts[needed.0][needed.1].clone();
        let Clause { body, head, constraint: mut formulas, .. } =
            self.system.clauses[fact.clause].clone();
        formulas.extend(have_values(self.solver.terms_mut(), &head.args, &needed.2)?);
        for (atom, &child) in body.iter().zip(&fact.children) {
            formulas.extend(self.fact_about(atom, child));
        }
        let model = self.ask(&formulas)?.ok_or(Reason::WrongUnsat)?;
        for (atom, &child) in body.iter().zip(&fact.children) {
            let values = values_in(self.solver.terms(), &model, &atom.args);
            open.push((atom.predicate, child, values));
        }
        Ok((fact.clause, model))
    }

    /// The uses of the question's clauses that one of the search's clauses was made of, with the
    /// values that a model has for it.
    fn steps(&self, question: &System, clause: usize, model: &Model) -> Vec<Use> {
        let terms = self.solver.terms();
        let mut uses = Vec::new();
        for (number, values) in &self.system.clauses[clause].steps {
            let variables = question.clauses[*number].variables(terms);
            let mut own = Model::default();
            for (variable, value) in variables.into_iter().zip(values_in(terms, model, values)) {
                set(terms, &mut own, variable, value);
            }
            uses.push((*number, own));
        }
        uses
    }
}

impl System {
    /// The instances that lead to a contradiction, among these uses of the clauses. Each one
    /// needs only those before it. The arguments of `smaller` are those that have the right
    /// values already.
    pub(crate) fn replay(
        &self,
        terms: &mut Terms,
        smaller: &System,
        uses: Vec<Use>,
    ) -> Result<Vec<Instance>, Reason> {
        let given = self.predicates.iter().map(|_| Vec::new()).collect();
        let mut replay = Replay { terms, question: self, smaller, uses, given };
        replay.run()?;
        replay.needed().iter().map(|one| self.instance(terms, one)).collect()
    }

    /// Whether SMT-LIB leaves open what some terms in the clauses give.
    pub(crate) fn has_open_cases(&self, terms: &Terms) -> bool {
        let mut roots = Vec::new();
        for Clause { body, constraint, head, .. } in &self.clauses {
            roots.extend(constraint);
            roots.extend(body.iter().chain([head]).flat_map(|atom| &atom.args));
        }
        let (mut seen, mut is_found) = (FxHashSet::default(), false);
        terms.visit(&roots, |term| seen.insert(term), |term| is_found |= can_be_open(terms, term));
        is_found
    }

    /// A clause with the values of a model instead of the variables.
    fn instance(&self, terms: &mut Terms, (clause, model): &Use) -> Result<Instance, Reason> {
        let clause = &self.clauses[*clause];
        let mut by = FxHashMap::default();
        for variable in clause.variables(terms) {
            let value = Evaluator::new(terms, model).value(variable);
            let value = value_term(terms, terms.sort(variable), &value);
            by.insert(variable, value.map_err(Reason::Unsupported)?);
        }
        let clause = clause.clone().replaced(terms, &by);
        Ok(Instance { formula: self.implication(terms, &clause), opened: clause.opened })
    }
}

/// Something that a predicate holds for, and the use of a clause that gives it.
struct Given {
    values: Vec<Value>,
    by: usize,
    /// How many things were given before this one.
    turn: usize,
    /// What each atom of the clause's body is: a predicate, and which of the things that it
    /// holds for.
    from: Vec<(usize, usize)>,
}

/// The clauses of the question at work, from the first facts up to the contradiction.
struct Replay<'a> {
    terms: &'a Terms,
    question: &'a System,
    smaller: &'a System,
    uses: Vec<Use>,
    given: Vec<Vec<Given>>,
}

impl Replay<'_> {
    /// Use clauses until there is a contradiction.
    fn run(&mut self) -> Result<(), Reason> {
        let mut open: Vec<usize> = (0..self.uses.len()).rev().collect();
        while self.given[FALSE].is_empty() {
            let before = open.len();
            open.retain(|&by| !self.apply(by));
            if open.len() == before {
                return Err(Reason::WrongUnsat);
            }
        }
        Ok(())
    }

    /// Use a clause, if all that it needs is there. Returns whether that was so.
    fn apply(&mut self, by: usize) -> bool {
        let question = self.question;
        let clause = &question.clauses[self.uses[by].0];
        let from = clause.body.iter().map(|atom| self.matching(by, atom));
        let Some(from) = from.collect::<Option<Vec<_>>>() else { return false };
        let mut known = Evaluator::new(self.terms, &self.uses[by].1);
        if !clause.constraint.iter().all(|&one| known.value(one).as_bool()) {
            return false;
        }
        let values = clause.head.args.iter().map(|&arg| known.value(arg)).collect();
        let turn = self.given.iter().map(Vec::len).sum();
        self.given[clause.head.predicate].push(Given { values, by, turn, from });
        true
    }

    /// Something given that fits an atom. Unused arguments get their values from there.
    fn matching(&mut self, by: usize, atom: &Atom) -> Option<(usize, usize)> {
        let predicate = atom.predicate;
        let kept = &self.smaller.predicates[predicate].places;
        let places = &self.question.predicates[predicate].places;
        let wanted = values_in(self.terms, &self.uses[by].1, &atom.args);
        let (kept, mut others): (Vec<usize>, Vec<usize>) =
            (0..places.len()).partition(|&place| kept.contains(&places[place]));
        let fits = |one: &Given| kept.iter().all(|&place| one.values[place] == wanted[place]);
        let number = self.given[predicate].iter().position(fits)?;
        others.retain(|&place| !self.is_free(predicate, place));
        for place in others {
            let value = self.given[predicate][number].values[place].clone();
            set(self.terms, &mut self.uses[by].1, atom.args[place], value);
        }
        Some((predicate, number))
    }

    fn is_free(&self, predicate: usize, place: usize) -> bool {
        self.smaller.free.contains(&(predicate, place))
    }

    /// The uses that the contradiction needs. Free arguments get the values that are needed.
    fn needed(&self) -> Vec<Use> {
        let (mut uses, mut seen) = (Vec::new(), FxHashSet::default());
        let mut open: Vec<Needed> = vec![(FALSE, 0, Vec::new())];
        while let Some(needed) = open.pop() {
            if seen.insert(needed.clone()) {
                let turn = self.given[needed.0][needed.1].turn;
                uses.push((turn, self.use_for(needed, &mut open)));
            }
        }
        uses.sort_by_key(|&(turn, _)| turn);
        uses.into_iter().map(|(_, one)| one).collect()
    }

    fn use_for(&self, needed: Needed, open: &mut Vec<Needed>) -> Use {
        let Given { by, from, .. } = &self.given[needed.0][needed.1];
        let (number, mut model) = self.uses[*by].clone();
        let clause = &self.question.clauses[number];
        for (place, value) in needed.2.into_iter().enumerate() {
            if self.is_free(needed.0, place) {
                set(self.terms, &mut model, clause.head.args[place], value);
            }
        }
        for (atom, &(predicate, number)) in clause.body.iter().zip(from) {
            open.push((predicate, number, values_in(self.terms, &model, &atom.args)));
        }
        (number, model)
    }
}

/// Whether SMT-LIB leaves open what a term gives for some values of its arguments: a division by
/// 0, a field of another constructor, and some operators on floating-point numbers.
fn can_be_open(terms: &Terms, term: Term) -> bool {
    let args = terms.args(term);
    match terms.op(term) {
        Op::Div | Op::IntDiv | Op::Mod => {
            args[1..].iter().any(|&by| terms.number_of(by).is_none_or(|by| by.is_zero()))
        }
        Op::Apply => {
            matches!(terms.role_of(term), Some(Role::Field(..)))
                && terms.constructors(terms.sort(args[0])).len() > 1
        }
        Op::FpToReal => true,
        _ => terms.open_case_name(term).is_some(),
    }
}

/// Says that some terms have these values.
pub(crate) fn have_values(
    terms: &mut Terms,
    asked: &[Term],
    values: &[Value],
) -> Result<Vec<Term>, Reason> {
    let mut equations = Vec::new();
    for (&term, value) in asked.iter().zip(values) {
        let value = value_term(terms, terms.sort(term), value).map_err(Reason::Unsupported)?;
        equations.push(terms.make(Op::Eq, &[term, value]));
    }
    Ok(equations)
}

/// The values that some terms have in a model.
pub(crate) fn values_in(terms: &Terms, model: &Model, asked: &[Term]) -> Vec<Value> {
    let mut values = Evaluator::new(terms, model);
    asked.iter().map(|&term| values.value(term)).collect()
}

fn set(terms: &Terms, model: &mut Model, constant: Term, value: Value) {
    let function = terms.function(constant).expect("a constant is a function");
    model.set(terms, function, Vec::new(), value);
}
