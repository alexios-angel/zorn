//! Reading formulas as Horn clauses.

use rustc_hash::{FxHashMap, FxHashSet};
use zorn_term::{Function, Op, Sort, Term, Terms};

use crate::project::{constants, is_constant, take_solved};
use crate::search::conjunction;
use crate::slice::Place;

/// An unknown predicate.
#[derive(Clone)]
pub(crate) struct Predicate {
    pub(crate) function: Function,
    /// A constant for each argument. What is known about the predicate speaks about these.
    pub(crate) places: Vec<Term>,
}

/// A predicate with its arguments in a clause.
#[derive(Clone)]
pub(crate) struct Atom {
    pub(crate) predicate: usize,
    pub(crate) args: Vec<Term>,
}

/// If all atoms of the body and the constraint are true, so is the head. The variables are
/// constants. Only clauses that were read from the same formula share some of them.
#[derive(Clone)]
pub(crate) struct Clause {
    pub(crate) body: Vec<Atom>,
    pub(crate) constraint: Vec<Term>,
    pub(crate) head: Atom,
    /// Each `forall` that the clause was read from, from the outside in, with what the clause
    /// has instead of its variables.
    pub(crate) opened: Vec<(Term, Vec<Term>)>,
    /// The clauses of the question that this one was made of, each with a term for every
    /// variable. A clause that was only read has none.
    pub(crate) steps: Vec<(usize, Vec<Term>)>,
}

/// The place of the predicate without arguments that stands for a contradiction. A clause
/// without a head has this one.
pub(crate) const FALSE: usize = 0;

/// Clauses with their predicates.
#[derive(Clone)]
pub(crate) struct System {
    pub(crate) predicates: Vec<Predicate>,
    pub(crate) clauses: Vec<Clause>,
    /// The arguments that were left out because each predicate holds for any value there, if it
    /// holds for one.
    pub(crate) free: FxHashSet<Place>,
}

/// How many clauses one formula can be. Each choice between predicates multiplies them.
const MAX_CLAUSES: usize = 100_000;

/// A part of a clause, with the truth value that it has if the clause is false.
type Part = (Term, bool);

/// The parts of a clause while it's read.
#[derive(Clone, Default)]
struct Parts {
    body: Vec<Atom>,
    constraint: Vec<Term>,
    heads: Vec<Atom>,
    /// The quantifiers around, with the constants for their variables.
    opened: Vec<(Term, Vec<Term>)>,
}

impl Parts {
    fn clause(mut self, terms: &mut Terms) -> Result<Clause, String> {
        if self.heads.len() > 1 {
            return Err("a clause with two predicates that follow isn't a Horn clause".into());
        }
        let head = self.heads.pop().unwrap_or(Atom { predicate: FALSE, args: Vec::new() });
        let Parts { body, constraint, opened, .. } = self;
        let mut clause = Clause { body, constraint, head, opened, steps: Vec::new() };
        clause.tidy(terms);
        Ok(clause)
    }
}

impl System {
    /// Read formulas as clauses. The error says what isn't one.
    pub(crate) fn read(terms: &mut Terms, formulas: &[Term]) -> Result<System, String> {
        let contradiction = terms.fresh("false", Sort::BOOL);
        let function = terms.function(contradiction).expect("a constant is a function");
        let first = Predicate { function, places: Vec::new() };
        let (clauses, free) = (Vec::new(), FxHashSet::default());
        let mut system = System { predicates: vec![first], clauses, free };
        let mut numbers = FxHashMap::default();
        for &formula in formulas {
            system.read_formula(terms, &mut numbers, formula)?;
        }
        Ok(system)
    }

    /// The formula that an atom stands for.
    fn formula(&self, terms: &mut Terms, atom: &Atom) -> Term {
        let function = self.predicates[atom.predicate].function;
        terms.apply(function, &atom.args).expect("the arguments were right when it was read")
    }

    /// Read a formula. It is a clause for each way to make it false.
    fn read_formula(
        &mut self,
        terms: &mut Terms,
        numbers: &mut FxHashMap<Function, usize>,
        formula: Term,
    ) -> Result<(), String> {
        let most = self.clauses.len() + MAX_CLAUSES;
        let mut ways = vec![(vec![(formula, false)], Parts::default())];
        while let Some((mut open, mut parts)) = ways.pop() {
            if self.clauses.len() == most {
                return Err(format!("a formula that is more than {MAX_CLAUSES} Horn clauses"));
            }
            let Some(next) = open.pop() else {
                self.clauses.push(parts.clause(terms)?);
                continue;
            };
            let Some(mut cases) = cases(terms, &mut parts, next) else {
                self.read_literal(terms, numbers, &mut parts, next)?;
                ways.push((open, parts));
                continue;
            };
            // Without a choice, nothing has to be copied.
            let first = cases.pop();
            ways.extend(cases.into_iter().map(|case| ([&open[..], &case].concat(), parts.clone())));
            if let Some(first) = first {
                open.extend(first);
                ways.push((open, parts));
            }
        }
        Ok(())
    }

    /// The formula that a clause stands for, about its variables.
    pub(crate) fn implication(&self, terms: &mut Terms, clause: &Clause) -> Term {
        let mut parts = clause.constraint.clone();
        parts.extend(clause.body.iter().map(|atom| self.formula(terms, atom)));
        let head = match clause.head.predicate {
            FALSE => terms.bool(false),
            _ => self.formula(terms, &clause.head),
        };
        let premise = conjunction(terms, &parts);
        terms.make(Op::Implies, &[premise, head])
    }

    fn read_literal(
        &mut self,
        terms: &mut Terms,
        numbers: &mut FxHashMap<Function, usize>,
        parts: &mut Parts,
        (formula, value): Part,
    ) -> Result<(), String> {
        if let Some(function) = unknown_predicate(terms, formula) {
            let predicate = match numbers.get(&function) {
                Some(&predicate) => predicate,
                None => self.new_predicate(terms, numbers, function),
            };
            let args = terms.args(formula).to_vec();
            refuse_unknowns(terms, &args)?;
            let list = if value { &mut parts.body } else { &mut parts.heads };
            list.push(Atom { predicate, args });
            return Ok(());
        }
        refuse_unknowns(terms, &[formula])?;
        parts.constraint.push(if value { formula } else { terms.make(Op::Not, &[formula]) });
        Ok(())
    }

    fn new_predicate(
        &mut self,
        terms: &mut Terms,
        numbers: &mut FxHashMap<Function, usize>,
        function: Function,
    ) -> usize {
        let params = terms.signature(function).params.clone();
        let places = params.into_iter().enumerate();
        let places = places.map(|(place, sort)| terms.fresh(&format!("x!{place}"), sort)).collect();
        self.predicates.push(Predicate { function, places });
        numbers.insert(function, self.predicates.len() - 1);
        self.predicates.len() - 1
    }
}

impl Clause {
    /// All variables, in the order of their numbers.
    pub(crate) fn variables(&self, terms: &Terms) -> Vec<Term> {
        let args = self.body.iter().chain([&self.head]).flat_map(|atom| &atom.args);
        let values = self.opened.iter().flat_map(|(_, values)| values);
        let roots: Vec<Term> = args.chain(values).chain(&self.constraint).copied().collect();
        let mut variables: Vec<Term> = constants(terms, &roots).into_iter().collect();
        variables.sort_unstable();
        variables
    }

    /// The clause with other terms instead of some variables.
    pub(crate) fn replaced(mut self, terms: &mut Terms, by: &FxHashMap<Term, Term>) -> Clause {
        let atoms = self.body.iter_mut().chain([&mut self.head]).map(|atom| &mut atom.args);
        let steps = self.steps.iter_mut().map(|(_, values)| values);
        for list in atoms.chain(steps).chain([&mut self.constraint]) {
            *list = terms.substitute_all(list, by);
        }
        for (quantifier, values) in &mut self.opened {
            *quantifier = terms.substitute(*quantifier, by);
            *values = terms.substitute_all(values, by);
        }
        self
    }

    /// Replace all variables that an equation determines.
    pub(crate) fn tidy(&mut self, terms: &mut Terms) {
        loop {
            // All constants in a clause are variables.
            let by = take_solved(terms, &mut self.constraint, is_constant);
            if by.is_empty() {
                return;
            }
            *self = self.clone().replaced(terms, &by);
        }
    }
}

/// What gives a formula its truth value: all parts of one of these lists. The lists and the parts
/// are in the opposite order. Nothing is returned for an atom, or if the formula as a whole can
/// be in the constraint.
fn cases(terms: &mut Terms, parts: &mut Parts, (formula, value): Part) -> Option<Vec<Vec<Part>>> {
    let (op, args) = (terms.op(formula), terms.args(formula).iter().rev());
    let inner: Vec<Part> = match op {
        Op::Not => args.map(|&arg| (arg, !value)).collect(),
        Op::And | Op::Or => args.map(|&arg| (arg, value)).collect(),
        Op::Implies => args.enumerate().map(|(place, &arg)| (arg, (place == 0) == value)).collect(),
        Op::Forall | Op::Exists if value == (op == Op::Exists) => {
            vec![(open_quantifier(terms, parts, formula), value)]
        }
        _ => return None,
    };
    if inner.len() == 1 || value == (op == Op::And) {
        return Some(vec![inner]);
    }
    if refuse_unknowns(terms, &[formula]).is_ok() {
        return None;
    }
    Some(inner.into_iter().map(|part| vec![part]).collect())
}

/// The name of the constants for the variables of a clause.
pub(crate) const VARIABLE: &str = "variable";

/// The body of a quantifier with new constants instead of its variables.
fn open_quantifier(terms: &mut Terms, parts: &mut Parts, quantifier: Term) -> Term {
    let vars = terms.quantifier(quantifier).0.to_vec();
    let fresh = |&var: &Term| {
        let sort = terms.sort(var);
        terms.fresh(VARIABLE, sort)
    };
    let constants: Vec<Term> = vars.iter().map(fresh).collect();
    let body = terms.instantiate(quantifier, &constants);
    let forall = as_forall(terms, quantifier);
    parts.opened.push((forall, constants));
    body
}

/// If there isn't an example for a formula, it's false for everything.
fn as_forall(terms: &mut Terms, quantifier: Term) -> Term {
    if terms.op(quantifier) == Op::Forall {
        return quantifier;
    }
    let (vars, body, _) = terms.quantifier(quantifier);
    let (count, mut args) = (vars.len() as u32, vars.to_vec());
    args.push(terms.make(Op::Not, &[body]));
    terms.make_indexed(Op::Forall, &[count], &args)
}

/// The function of a formula that is an unknown predicate with arguments.
fn unknown_predicate(terms: &Terms, formula: Term) -> Option<Function> {
    let function = terms.function(formula).filter(|_| terms.op(formula) == Op::Apply)?;
    (!is_known(terms, function) && terms.is_bool(formula)).then_some(function)
}

/// Whether a function is a variable of a clause, or belongs to a datatype.
fn is_known(terms: &Terms, function: Function) -> bool {
    terms.is_fresh(function)
}

/// Constraints speak about variables and known functions, and nothing else.
fn refuse_unknowns(terms: &Terms, roots: &[Term]) -> Result<(), String> {
    let mut seen = FxHashSet::default();
    let mut found = Vec::new();
    terms.visit(roots, |term| seen.insert(term), |term| found.push(term));
    found.into_iter().try_for_each(|term| refuse_unknown(terms, term))
}

fn refuse_unknown(terms: &Terms, term: Term) -> Result<(), String> {
    if terms.is_quantifier(term) {
        return Err("a quantifier inside of the constraint of a Horn clause".into());
    }
    let function = terms.function(term).filter(|_| terms.op(term) == Op::Apply);
    let Some(function) = function.filter(|&function| !is_known(terms, function)) else {
        return Ok(());
    };
    let name = &terms.signature(function).name;
    Err(if terms.is_bool(term) {
        format!("the predicate {name} inside of a constraint of a Horn clause")
    } else {
        format!("the unknown {name} in a Horn clause, which isn't a predicate")
    })
}
