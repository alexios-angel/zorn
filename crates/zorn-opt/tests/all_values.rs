//! Random goals over a few small numbers, compared with trying all values.

use zorn_opt::{Goal, Optimizer, Optimum, Priority};
use zorn_solver::{Answer, Limits, Solver};
use zorn_term::{Bits, Evaluator, Model, Op, Rational, Sort, Term, Terms, Value};

/// A small random number generator, the same one in every run.
struct Random(u64);

impl Random {
    fn below(&mut self, limit: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % limit
    }

    fn pick(&mut self, terms: &[Term]) -> Term {
        terms[self.below(terms.len() as u64) as usize]
    }
}

/// Each unknown number is from 0 up to this one, and each bit-vector has two bits.
const MOST: i64 = 3;

/// The unknowns of a question, and terms that are made of them.
struct Terminology {
    numbers: Vec<Term>,
    words: Vec<Term>,
    formulas: Vec<Term>,
}

impl Terminology {
    fn new(terms: &mut Terms, random: &mut Random) -> Terminology {
        let word = terms.bit_vec_sort(2);
        let mut all = Terminology {
            numbers: ["x", "y"].map(|name| terms.constant(name, Sort::INT)).to_vec(),
            words: ["b", "c"].map(|name| terms.constant(name, word)).to_vec(),
            formulas: vec![terms.constant("p", Sort::BOOL)],
        };
        (0..12).for_each(|_| all.grow(terms, random));
        all
    }

    fn grow(&mut self, terms: &mut Terms, random: &mut Random) {
        let numbers = [random.pick(&self.numbers), random.pick(&self.numbers)];
        let words = [random.pick(&self.words), random.pick(&self.words)];
        let formula = random.pick(&self.formulas);
        let factor = terms.number(Sort::INT, &(random.below(7) as i64 - 3).into());
        match random.below(8) {
            0 => self.numbers.push(terms.make(Op::Add, &numbers)),
            1 => self.numbers.push(terms.make(Op::Mul, &[factor, numbers[0]])),
            2 => self.numbers.push(terms.make(Op::Ite, &[formula, numbers[0], numbers[1]])),
            3 => self.words.push(terms.make(Op::BvMul, &words)),
            4 => self.words.push(terms.make(Op::BvAdd, &words)),
            5 => self.formulas.push(terms.make(Op::BvUlt, &words)),
            6 => self.formulas.push(terms.make(Op::Le, &numbers)),
            _ => {
                let either = terms.make(Op::Or, &[formula, random.pick(&self.formulas)]);
                self.formulas.push(terms.make(Op::Not, &[either]));
            }
        }
    }

    /// All models in which these formulas are true.
    fn models(&self, terms: &Terms, formulas: &[Term]) -> Vec<Model> {
        let mut found = Vec::new();
        let size = MOST as u64 + 1;
        for number in 0..size.pow(4) * 2 {
            let mut model = Model::default();
            let mut set =
                |term, value| model.set(terms, terms.function(term).unwrap(), vec![], value);
            let digit = |place: u32| number / 2 / size.pow(place) % size;
            set(self.numbers[0], Value::Number((digit(0) as i64).into()));
            set(self.numbers[1], Value::Number((digit(1) as i64).into()));
            set(self.words[0], Value::Bits(Bits::new(2, digit(2))));
            set(self.words[1], Value::Bits(Bits::new(2, digit(3))));
            set(self.formulas[0], Value::Bool(number % 2 == 1));
            let mut values = Evaluator::new(terms, &model);
            if formulas.iter().all(|&formula| values.value(formula).as_bool()) {
                found.push(model);
            }
        }
        found
    }
}

/// A session with random goals.
struct Case {
    solver: Solver,
    optimizer: Optimizer,
    softs: Vec<(Term, Rational)>,
    models: Vec<Model>,
}

impl Case {
    fn new(random: &mut Random, priority: Priority) -> Case {
        let mut solver = Solver::new();
        let terms = solver.terms_mut();
        let all = Terminology::new(terms, random);
        let mut formulas = vec![random.pick(&all.formulas), random.pick(&all.formulas)];
        for place in 0..2 {
            let ends = [0, MOST].map(|end| terms.number(Sort::INT, &end.into()));
            formulas.push(terms.make(Op::Le, &[ends[0], all.numbers[place]]));
            formulas.push(terms.make(Op::Le, &[all.numbers[place], ends[1]]));
        }
        let models = all.models(terms, &formulas);
        formulas.into_iter().for_each(|formula| solver.assert(formula));
        let mut case = Case { solver, optimizer: Optimizer::default(), softs: vec![], models };
        case.optimizer.set_priority(priority);
        (0..1 + random.below(3)).for_each(|_| case.add_goals(random, &all));
        case
    }

    /// Add a goal and some soft formulas.
    fn add_goals(&mut self, random: &mut Random, all: &Terminology) {
        let is_number = random.below(2) == 0;
        let term = random.pick(if is_number { &all.numbers } else { &all.words });
        let goal = if random.below(2) == 0 { Goal::Maximize(term) } else { Goal::Minimize(term) };
        self.optimizer.add(self.solver.terms(), goal).unwrap();
        for _ in 0..3 {
            let (formula, weight) = (random.pick(&all.formulas), random.below(9) as i64 - 2);
            let weight = &Rational::from(weight) / &Rational::from(2);
            self.optimizer.add_soft(self.solver.terms(), formula, weight.clone(), "s").unwrap();
            self.softs.push((formula, weight));
        }
    }

    /// The values of the goals in a model, so that a larger one is better.
    fn gains(&self, model: &Model) -> Vec<Rational> {
        let mut values = Evaluator::new(self.solver.terms(), model);
        let mut value = |term| match values.value(term) {
            Value::Number(number) => number,
            Value::Bits(bits) => (bits.to_u64().unwrap() as i64).into(),
            Value::Bool(is_true) => i64::from(is_true).into(),
            other => panic!("{other:?}"),
        };
        let mut gain = |goal: &Goal| match goal {
            Goal::Maximize(term) => value(*term),
            Goal::Minimize(term) => -&value(*term),
            Goal::Soft(_) => {
                let costs = self.softs.iter().filter(|(formula, _)| value(*formula).is_zero());
                let cost = costs.collect::<Vec<_>>();
                cost.iter().fold(Rational::ZERO, |sum, (_, weight)| &sum - weight)
            }
        };
        self.optimizer.goals().iter().map(&mut gain).collect()
    }

    /// The optima that were found, in the same way.
    fn found(&self) -> Vec<Rational> {
        let pairs = self.optimizer.goals().iter().zip(self.optimizer.optima());
        let gains = pairs.map(|(goal, optimum)| {
            let number = match optimum {
                Optimum::Number(number) => number.clone(),
                Optimum::Bits(bits) => (bits.to_u64().unwrap() as i64).into(),
                other => panic!("{other:?}"),
            };
            if matches!(goal, Goal::Maximize(_)) { number } else { -&number }
        });
        gains.collect()
    }

    fn check(&mut self) -> Answer {
        self.optimizer.check(&mut self.solver, &[], &Limits::default())
    }
}

fn cases(priority: Priority) -> impl Iterator<Item = Case> {
    (1..300).map(move |seed| Case::new(&mut Random(seed * 0x9e37_79b9), priority))
}

#[test]
fn earlier_goals_are_worth_more() {
    for mut case in cases(Priority::Lexicographic) {
        let best = case.models.iter().map(|model| case.gains(model)).max();
        assert_eq!(case.check() == Answer::Sat, best.is_some());
        if let Some(best) = best {
            assert_eq!(case.found(), best);
            assert_eq!(case.gains(case.optimizer.model().unwrap()), best);
        }
        // The solver can still answer its own questions.
        let answer = case.solver.check(&[], &Limits::default());
        assert_eq!(answer == Answer::Sat, !case.models.is_empty());
    }
}

#[test]
fn each_goal_can_be_alone() {
    for mut case in cases(Priority::Box) {
        let all: Vec<Vec<Rational>> = case.models.iter().map(|model| case.gains(model)).collect();
        assert_eq!(case.check() == Answer::Sat, !all.is_empty());
        for (place, found) in case.found().into_iter().enumerate() {
            assert_eq!(Some(&found), all.iter().map(|gains| &gains[place]).max());
        }
    }
}

#[test]
fn every_good_compromise_is_given_once() {
    let mut largest = 0;
    for mut case in cases(Priority::Pareto) {
        let all: Vec<Vec<Rational>> = case.models.iter().map(|model| case.gains(model)).collect();
        let is_worse = |one: &Vec<Rational>, other: &Vec<Rational>| {
            one != other && one.iter().zip(other).all(|(one, other)| one <= other)
        };
        let is_best = |one: &&Vec<Rational>| !all.iter().any(|other| is_worse(one, other));
        let mut best: Vec<Vec<Rational>> = all.iter().filter(is_best).cloned().collect();
        best.sort();
        best.dedup();
        let mut found = Vec::new();
        while case.check() == Answer::Sat {
            assert_eq!(case.gains(case.optimizer.model().unwrap()), case.found());
            found.push(case.found());
        }
        assert_eq!(case.optimizer.has_given_all(), !best.is_empty());
        // After the last one, it starts again.
        assert_eq!(case.check() == Answer::Sat, !best.is_empty());
        found.sort();
        assert_eq!(found, best);
        largest = largest.max(best.len());
    }
    assert!(largest > 3, "{largest}");
}
