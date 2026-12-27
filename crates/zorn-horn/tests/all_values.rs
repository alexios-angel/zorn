//! Random clauses about small bit-vectors, compared with working out all that they give.

use zorn_horn::{Definition, Instance, Outcome, solve};
use zorn_solver::{Limits, Solver};
use zorn_term::{Bits, Evaluator, Function, Model, Op, Sort, Term, Terms, Value};

/// A small random number generator, the same one in every run.
struct Random(u64);

impl Random {
    fn below(&mut self, limit: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % limit
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len() as u64) as usize]
    }
}

/// Every number has two bits.
const NUM_VALUES: u64 = 4;

/// If the premise is true, so is the head. Without a head there is a contradiction.
struct Clause {
    premise: Term,
    head: Option<Term>,
}

struct Question {
    vars: Vec<Term>,
    /// Terms about the variables, and formulas without predicates.
    words: Vec<Term>,
    formulas: Vec<Term>,
    predicates: Vec<Function>,
    clauses: Vec<Clause>,
}

impl Question {
    fn new(terms: &mut Terms, random: &mut Random) -> Question {
        let word = terms.bit_vec_sort(2);
        let vars = ["x", "y", "z"].map(|name| terms.constant(name, word)).to_vec();
        let arities = [("p", 1), ("q", 2), ("r", 2)];
        let predicates =
            arities.map(|(name, count)| terms.declare(name, &vec![word; count], Sort::BOOL));
        let mut words = vars.clone();
        words.extend((0..NUM_VALUES).map(|n| terms.bits(&Bits::new(2, n))));
        let mut all = Question {
            words,
            vars,
            formulas: Vec::new(),
            predicates: predicates.to_vec(),
            clauses: Vec::new(),
        };
        (0..12).for_each(|_| all.grow(terms, random));
        for _ in 0..5 + random.below(6) {
            let clause = all.clause(terms, random);
            all.clauses.push(clause);
        }
        all
    }

    fn grow(&mut self, terms: &mut Terms, random: &mut Random) {
        let pair = [random.pick(&self.words), random.pick(&self.words)];
        match random.below(5) {
            0 => self.words.push(terms.make(Op::BvAdd, &pair)),
            1 => self.words.push(terms.make(Op::BvMul, &pair)),
            2 => self.formulas.push(terms.make(Op::Eq, &pair)),
            3 => self.formulas.push(terms.make(Op::BvUlt, &pair)),
            _ => {
                let equation = terms.make(Op::Eq, &pair);
                self.formulas.push(terms.make(Op::Not, &[equation]));
            }
        }
    }

    fn atom(&self, terms: &mut Terms, random: &mut Random) -> Term {
        let predicate = random.pick(&self.predicates);
        let count = terms.signature(predicate).params.len();
        let args: Vec<Term> = (0..count).map(|_| random.pick(&self.words)).collect();
        terms.apply(predicate, &args).unwrap()
    }

    /// An atom, or now and then a choice between two.
    fn atoms(&self, terms: &mut Terms, random: &mut Random) -> Term {
        let atom = self.atom(terms, random);
        if random.below(6) > 0 {
            return atom;
        }
        let other = self.atom(terms, random);
        terms.make(Op::Or, &[atom, other])
    }

    fn clause(&self, terms: &mut Terms, random: &mut Random) -> Clause {
        let has_head = random.below(4) > 0;
        let num_atoms = random.pick(&[0, 0, 1, 1, 2]) + u64::from(!has_head);
        let mut parts = vec![terms.bool(true)];
        parts.extend((0..num_atoms).map(|_| self.atoms(terms, random)));
        let num_formulas = random.below(3).min(self.formulas.len() as u64);
        parts.extend((0..num_formulas).map(|_| random.pick(&self.formulas)));
        let head = has_head.then(|| self.atom(terms, random));
        Clause { premise: terms.make(Op::And, &parts), head }
    }

    /// Each clause as a closed formula, and the `forall` that says the same. There are two ways
    /// to write a clause without a head.
    fn formulas(&self, terms: &mut Terms, random: &mut Random) -> Vec<(Term, Term)> {
        let bind = |terms: &mut Terms, op, body| terms.quantify(op, &self.vars, body, &[]).unwrap();
        let mut formulas = Vec::new();
        for &Clause { premise, head } in &self.clauses {
            if head.is_none() && random.below(2) == 0 {
                let example = bind(terms, Op::Exists, premise);
                let denied = terms.make(Op::Not, &[premise]);
                let forall = bind(terms, Op::Forall, denied);
                formulas.push((terms.make(Op::Not, &[example]), forall));
            } else {
                let head = head.unwrap_or(terms.bool(false));
                let body = terms.make(Op::Implies, &[premise, head]);
                let forall = bind(terms, Op::Forall, body);
                formulas.push((forall, forall));
            }
        }
        formulas
    }

    /// The first clause that isn't true for some values of the variables, with these values in
    /// the model.
    fn broken(&self, terms: &Terms, meaning: &Model) -> Option<(&Clause, Model)> {
        every_way(terms, meaning, &self.vars).find_map(|(_, model)| {
            let mut values = Evaluator::new(terms, &model);
            let is_broken = |clause: &&Clause| {
                values.value(clause.premise).as_bool()
                    && !clause.head.is_some_and(|head| values.value(head).as_bool())
            };
            let clause = self.clauses.iter().find(is_broken)?;
            Some((clause, model))
        })
    }

    /// Whether the clauses lead to a contradiction, found by adding what they give until all
    /// are true.
    fn is_contradictory(&self, terms: &Terms) -> bool {
        let mut meaning = Model::default();
        while let Some((clause, model)) = self.broken(terms, &meaning) {
            let Some(head) = clause.head else { return true };
            hold(terms, &mut meaning, &model, head);
        }
        false
    }
}

/// Make a predicate true for the arguments of an atom, as another model sees them.
fn hold(terms: &Terms, meaning: &mut Model, model: &Model, atom: Term) {
    let mut values = Evaluator::new(terms, model);
    let args = terms.args(atom).iter().map(|&arg| values.value(arg)).collect();
    meaning.set(terms, terms.function(atom).unwrap(), args, Value::Bool(true));
}

/// Every way to give some constants values: the values, and a model that has them too.
fn every_way(
    terms: &Terms,
    model: &Model,
    constants: &[Term],
) -> impl Iterator<Item = (Vec<Value>, Model)> {
    let count = constants.len() as u32;
    (0..NUM_VALUES.pow(count)).map(move |number| {
        let digits = (0..count).map(|place| number / NUM_VALUES.pow(place) % NUM_VALUES);
        let values: Vec<Value> = digits.map(|digit| Value::Bits(Bits::new(2, digit))).collect();
        let mut model = model.clone();
        for (&constant, value) in constants.iter().zip(&values) {
            model.set(terms, terms.function(constant).unwrap(), vec![], value.clone());
        }
        (values, model)
    })
}

/// The predicates that have these definitions.
fn meaning(terms: &Terms, definitions: &[Definition]) -> Model {
    let mut meaning = Model::default();
    for Definition { function, params, body } in definitions {
        for (args, model) in every_way(terms, &Model::default(), params) {
            let result = Evaluator::new(terms, &model).value(*body);
            meaning.set(terms, *function, args, result);
        }
    }
    meaning
}

/// Whether instances of clauses contradict each other, if each one is used once, in their order.
fn are_contradictory(terms: &mut Terms, instances: &[Instance]) -> bool {
    let mut meaning = Model::default();
    for one in instances {
        if !is_broken(terms, &meaning, one) {
            continue;
        }
        let head = terms.args(one.formula)[1];
        if terms.op(head) == Op::False {
            return true;
        }
        let before = meaning.clone();
        hold(terms, &mut meaning, &before, head);
    }
    false
}

/// Whether an instance isn't true for these predicates. Then the quantifier that it comes from
/// isn't either. The other way round, that one can say more.
fn is_broken(terms: &mut Terms, meaning: &Model, instance: &Instance) -> bool {
    let (quantifier, values) = &instance.opened[0];
    let same = terms.instantiate(*quantifier, values);
    let mut known = Evaluator::new(terms, meaning);
    let is_true = known.value(instance.formula).as_bool();
    assert!(is_true || !known.value(same).as_bool(), "it isn't an instance");
    !is_true
}

/// The answer to a question, after a look at what comes with it.
fn is_refuted(solver: &mut Solver, question: &Question, formulas: &[(Term, Term)]) -> bool {
    let limits = &Limits::default();
    let (formulas, quantifiers): (Vec<Term>, Vec<Term>) = formulas.iter().copied().unzip();
    formulas.into_iter().for_each(|formula| solver.assert(formula));
    match solve(solver, limits).unwrap() {
        Outcome::Sat(invariants) => {
            let definitions = invariants.definitions(solver, limits).unwrap();
            let meaning = meaning(solver.terms(), &definitions);
            assert!(question.broken(solver.terms(), &meaning).is_none(), "wrong definitions");
            false
        }
        Outcome::Unsat(instances) => {
            let is_given = |one: &Instance| quantifiers.contains(&one.opened[0].0);
            assert!(instances.iter().all(is_given), "an instance of something else");
            assert!(are_contradictory(solver.terms_mut(), &instances), "wrong instances");
            true
        }
    }
}

#[test]
fn answers_are_those_of_working_out_everything() {
    let random = &mut Random(0x5eed_4a11);
    let mut counts = [0, 0];
    for number in 0..1500 {
        let mut solver = Solver::new();
        let question = Question::new(solver.terms_mut(), random);
        let formulas = question.formulas(solver.terms_mut(), random);
        let expected = question.is_contradictory(solver.terms());
        let answer = is_refuted(&mut solver, &question, &formulas);
        assert_eq!(answer, expected, "question {number}");
        counts[usize::from(expected)] += 1;
    }
    assert!(counts.iter().all(|&count| count > 300), "both answers are common: {counts:?}");
}
