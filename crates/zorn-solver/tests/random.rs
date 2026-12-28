//! Random sessions, compared with trying every value.

use std::fmt::Write;
use std::slice;
use std::sync::Arc;

use zorn_check::replay::check_replies;
use zorn_smtlib::show_term;
use zorn_solver::{Answer, Limits, Reason, Solver, Stop};
use zorn_term::{ArrayValue, Bits, Evaluator, Function, Model, Op, Sort, SortKind, Term, Value};

/// A small random number generator, the same one in every run.
struct Random(u64);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % limit as u64) as usize
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len())]
    }
}

/// Some unknowns, and every way to give them values.
struct World {
    random: Random,
    solver: Solver,
    word: Sort,
    element: Sort,
    /// Arrays with two places, and what they hold.
    array: Sort,
    held: Sort,
    functions: Vec<Function>,
    /// Constants and function applications, each after its arguments. All formulas are
    /// about these.
    unknowns: Vec<Term>,
    /// The values of the unknowns in each case. Equal arguments have equal results.
    cases: Vec<Vec<Value>>,
}

/// A formula in a session.
struct Formula {
    term: Term,
    /// Whether it is true in each case.
    truth: Vec<bool>,
    /// Its number, if an unsat core can name it.
    number: Option<usize>,
}

impl World {
    fn new(seed: u64) -> World {
        let (mut random, mut solver) = (Random(seed), Solver::new());
        let terms = solver.terms_mut();
        let word = terms.bit_vec_sort(1 + random.below(3) as u32);
        let element = terms.uninterpreted_sort("U", &[]);
        let held = random.pick(&[Sort::BOOL, word]);
        let array = terms.array_sort(Sort::BOOL, held);
        let functions = Vec::new();
        let mut world = World {
            random,
            solver,
            word,
            element,
            array,
            held,
            functions,
            unknowns: vec![],
            cases: vec![vec![]],
        };
        world.declare([Sort::BOOL, word, element, array]);
        world
    }

    /// Choose functions, and what the formulas are about.
    fn declare(&mut self, sorts: [Sort; 4]) {
        for place in 0..4 {
            let count = 1 + self.random.below(2);
            let params: Vec<Sort> = (0..count).map(|_| self.random.pick(&sorts)).collect();
            let result = self.random.pick(&sorts);
            let terms = self.solver.terms_mut();
            self.functions.push(terms.declare(&format!("f{place}"), &params, result));
        }
        for (place, sort) in sorts.into_iter().enumerate() {
            let constant = self.solver.terms_mut().constant(&format!("c{place}"), sort);
            self.add_unknown(constant);
        }
        while self.cases.len() < 150 && self.unknowns.len() < 9 {
            let place = self.unknowns.len();
            let sort = self.random.pick(&sorts);
            let unknown = if self.random.below(3) == 0 {
                self.solver.terms_mut().constant(&format!("c{place}"), sort)
            } else {
                self.application()
            };
            if !self.unknowns.contains(&unknown) {
                self.add_unknown(unknown);
            }
        }
    }

    fn application(&mut self) -> Term {
        let function = self.random.pick(&self.functions);
        let params = self.solver.terms().signature(function).params.clone();
        let args: Vec<Term> = params.iter().map(|&sort| self.term(sort, 1)).collect();
        self.solver.terms_mut().apply(function, &args).unwrap()
    }

    /// Split each case into one for each value of a new unknown.
    fn add_unknown(&mut self, unknown: Term) {
        let values = self.all_values(self.solver.terms().sort(unknown));
        self.unknowns.push(unknown);
        let split = |case: &Vec<Value>| {
            let with = |value: &Value| [&case[..], slice::from_ref(value)].concat();
            values.iter().map(with).collect::<Vec<_>>()
        };
        let cases: Vec<Vec<Value>> = self.cases.iter().flat_map(split).collect();
        self.cases = cases.into_iter().filter(|case| self.is_possible(case)).collect();
    }

    fn all_values(&self, sort: Sort) -> Vec<Value> {
        let terms = self.solver.terms();
        if sort == self.array {
            let held = self.simple_values(self.held);
            let pairs = held.iter().flat_map(|a| held.iter().map(move |b| (a, b)));
            let array = |(first, second): (&Value, &Value)| {
                let entries = [(Value::Bool(true), second.clone())].into();
                let array = ArrayValue { entries, default: first.clone() };
                Value::Array(Arc::new(array.canonical(terms, sort)))
            };
            return pairs.map(array).collect();
        }
        if sort != self.element {
            return self.simple_values(sort);
        }
        // Elements only have to differ, so the first is 0, the second 0 or 1, and so on.
        let is_element = |term: &&Term| terms.sort(**term) == self.element;
        let count = self.unknowns.iter().filter(is_element).count();
        (0..=count as u32).map(Value::Element).collect()
    }

    /// All truth values, or all bit-vectors.
    fn simple_values(&self, sort: Sort) -> Vec<Value> {
        if sort == Sort::BOOL {
            return vec![Value::Bool(false), Value::Bool(true)];
        }
        let SortKind::BitVec(width) = *self.solver.terms().sort_kind(sort) else { panic!() };
        (0..1 << width).map(|value| Value::Bits(Bits::new(width, value))).collect()
    }

    /// Whether the last unknown has the result of every equal application before it.
    fn is_possible(&self, case: &[Value]) -> bool {
        let (terms, model) = (self.solver.terms(), Model::default());
        let mut values = self.evaluator(&model, case);
        let last = self.unknowns.len() - 1;
        let mut args = |place: usize| -> Vec<Value> {
            terms.args(self.unknowns[place]).iter().map(|&arg| values.value(arg)).collect()
        };
        let function = |place: usize| terms.function(self.unknowns[place]);
        (0..last).all(|place| {
            function(place) != function(last)
                || args(place) != args(last)
                || case[place] == case[last]
        })
    }

    fn evaluator<'a>(&'a self, model: &'a Model, case: &[Value]) -> Evaluator<'a> {
        let mut values = Evaluator::new(self.solver.terms(), model);
        for (&unknown, value) in self.unknowns.iter().zip(case) {
            values.set(unknown, value.clone());
        }
        values
    }

    /// A random term. All its functions are applied as in the unknowns.
    fn term(&mut self, sort: Sort, depth: usize) -> Term {
        let terms = self.solver.terms();
        let fitting: Vec<Term> =
            self.unknowns.iter().copied().filter(|&term| terms.sort(term) == sort).collect();
        let unknown = self.random.pick(&fitting);
        if depth == 0 || self.random.below(4) == 0 {
            let value = self.random.below(8) as u64;
            return match self.random.below(4) {
                0 if sort == self.word => {
                    let width = self.solver.terms().width(unknown);
                    self.solver.terms_mut().bits(&Bits::new(width, value))
                }
                _ => unknown,
            };
        }
        if self.random.below(6) == 0 {
            return self.make(Op::Ite, &[Sort::BOOL, sort, sort], depth);
        }
        if sort == self.held && self.random.below(4) == 0 {
            return self.make(Op::Select, &[self.array, Sort::BOOL], depth);
        }
        match sort {
            Sort::BOOL => self.formula(depth),
            _ if sort == self.word => {
                use Op::*;
                let op = self.random.pick(&[
                    BvAdd, BvSub, BvMul, BvAnd, BvOr, BvXor, BvUdiv, BvUrem, BvShl, BvLshr, BvAshr,
                ]);
                self.make(op, &[sort, sort], depth)
            }
            _ if sort == self.array && self.random.below(6) == 0 => {
                let everywhere = self.term(self.held, depth - 1);
                let terms = self.solver.terms_mut();
                terms.make_indexed(Op::ConstArray, &[sort.index()], &[everywhere])
            }
            _ if sort == self.array => self.make(Op::Store, &[sort, Sort::BOOL, self.held], depth),
            _ => unknown,
        }
    }

    fn formula(&mut self, depth: usize) -> Term {
        use Op::*;
        let sorts = [Sort::BOOL, self.word, self.word, self.element, self.element, self.array];
        let any = self.random.pick(&sorts);
        match self.random.below(10) {
            0 => self.make(Not, &[Sort::BOOL], depth),
            1..=3 => {
                let op = self.random.pick(&[And, Or, Xor, Implies]);
                self.make(op, &[Sort::BOOL, Sort::BOOL], depth)
            }
            4 => {
                let op = self.random.pick(&[BvUlt, BvSle]);
                self.make(op, &[self.word, self.word], depth)
            }
            5 => self.make(Distinct, &[any, any], depth),
            _ => self.make(Eq, &[any, any], depth),
        }
    }

    fn make(&mut self, op: Op, sorts: &[Sort], depth: usize) -> Term {
        let args: Vec<Term> = sorts.iter().map(|&sort| self.term(sort, depth - 1)).collect();
        self.solver.terms_mut().make(op, &args)
    }

    /// A formula with its truth in every case. Often, it defines an unknown.
    fn random_formula(&mut self) -> Formula {
        let term = if self.random.below(3) == 0 {
            let unknown = self.random.pick(&self.unknowns);
            let sort = self.solver.terms().sort(unknown);
            let other = self.term(sort, 2);
            self.solver.terms_mut().make(Op::Eq, &[unknown, other])
        } else {
            let depth = 1 + self.random.below(3);
            self.formula(depth)
        };
        let model = Model::default();
        let is_true = |case: &Vec<Value>| self.evaluator(&model, case).value(term).as_bool();
        Formula { term, truth: self.cases.iter().map(is_true).collect(), number: None }
    }

    /// Whether some case makes all formulas true.
    fn is_sat<'a>(&self, formulas: impl Iterator<Item = &'a Formula> + Clone) -> bool {
        (0..self.cases.len()).any(|case| formulas.clone().all(|formula| formula.truth[case]))
    }

    /// Assert a random formula. Some of them get a number, so that cores can name them.
    fn assert_one(&mut self) -> Formula {
        let mut formula = self.random_formula();
        if self.random.below(3) == 0 {
            formula.number = Some(self.solver.assert_tracked(formula.term));
        } else {
            self.solver.assert(formula.term);
        }
        formula
    }

    /// One to three threads, and sometimes so few steps that they can run out.
    fn limits(&mut self) -> Limits {
        let steps = (self.random.below(4) == 0).then(|| self.random.below(200) as u64);
        Limits { steps, threads: Some(1 + self.random.below(3)), ..Limits::default() }
    }

    fn check(&mut self, open: &[Formula]) -> Answer {
        let assumptions: Vec<Formula> =
            (0..self.random.below(4)).map(|_| self.random_formula()).collect();
        let (limits, all) = (self.limits(), open.iter().chain(&assumptions));
        let terms: Vec<Term> = assumptions.iter().map(|formula| formula.term).collect();
        let answer = self.solver.check(&terms, &limits);
        let is_sat = self.is_sat(all.clone());
        match &answer {
            Answer::Sat => {
                assert!(is_sat, "there is no model");
                self.check_model(all);
            }
            Answer::Unsat => {
                assert!(!is_sat, "there is a model");
                self.check_core(open, &assumptions);
                self.check_proof(all, &terms);
            }
            Answer::Unknown(Reason::Stopped(Stop::Steps)) => assert!(limits.steps.is_some()),
            Answer::Unknown(reason) => panic!("{reason}\n{}", self.script(all)),
        }
        answer
    }

    fn check_model<'a>(&self, formulas: impl Iterator<Item = &'a Formula>) {
        let model = self.solver.model().expect("a model");
        let mut values = Evaluator::new(self.solver.terms(), model);
        for formula in formulas {
            assert!(values.value(formula.term).as_bool(), "the model is wrong");
        }
    }

    /// The formulas that the solver names must be enough for a contradiction.
    fn check_core(&self, open: &[Formula], assumptions: &[Formula]) {
        let core = self.solver.core();
        let is_needed = |formula: &&Formula| {
            formula.number.is_none_or(|number| core.assertions.contains(&number))
        };
        let assumed = core.assumptions.iter().map(|&place| &assumptions[place]);
        let needed = open.iter().filter(is_needed).chain(assumed);
        assert!(!self.is_sat(needed), "the core has a model");
    }

    /// Let the separate checker go through a proof that these formulas have no model.
    fn check_proof<'a>(
        &mut self,
        formulas: impl Iterator<Item = &'a Formula>,
        assumptions: &[Term],
    ) {
        let script = self.script(formulas);
        let proof = self.solver.prove(assumptions, &Limits::default()).expect("a proof");
        let replies = format!("unsat {}", proof.show(self.solver.terms()));
        if let Err(error) = check_replies(&script, &replies) {
            panic!("{error}\n{script}");
        }
    }

    /// A script that asks for a proof about these formulas.
    fn script<'a>(&self, formulas: impl Iterator<Item = &'a Formula>) -> String {
        let terms = self.solver.terms();
        let mut script = String::from("(declare-sort U 0)\n");
        let constants = self.unknowns.iter().filter(|&&unknown| terms.args(unknown).is_empty());
        let constants = constants.filter_map(|&unknown| terms.function(unknown));
        for function in self.functions.iter().copied().chain(constants) {
            let signature = terms.signature(function);
            let params: Vec<String> =
                signature.params.iter().map(|&sort| terms.show_sort(sort).to_string()).collect();
            let (name, params) = (&signature.name, params.join(" "));
            let result = terms.show_sort(signature.result);
            writeln!(script, "(declare-fun {name} ({params}) {result})").unwrap();
        }
        for formula in formulas {
            writeln!(script, "(assert {})", show_term(terms, formula.term)).unwrap();
        }
        script + "(check-sat)\n(get-proof)\n"
    }
}

/// One session. Returns the answers to its questions, and what the search counted.
fn session(seed: u64) -> (Vec<Answer>, Vec<(&'static str, u64)>) {
    let mut world = World::new(seed);
    let mut open: Vec<Formula> = Vec::new();
    let mut levels = Vec::new();
    let mut answers = Vec::new();
    for _ in 0..30 {
        match world.random.below(10) {
            0..=3 => open.push(world.assert_one()),
            4 | 5 => {
                world.solver.push();
                levels.push(open.len());
            }
            6 if !levels.is_empty() => {
                let count = 1 + world.random.below(levels.len());
                world.solver.pop(count);
                open.truncate(levels[levels.len() - count]);
                levels.truncate(levels.len() - count);
            }
            _ => answers.push(world.check(&open)),
        }
    }
    (answers, world.solver.statistics())
}

#[test]
fn sessions_agree_with_trying_every_value() {
    let (mut sat, mut unsat, mut unknown, mut copies) = (0, 0, 0, 0);
    for seed in 1..=400 {
        let (answers, statistics) =
            std::panic::catch_unwind(|| session(seed)).unwrap_or_else(|_| {
                panic!("the session with seed {seed} is wrong");
            });
        copies += statistics.iter().find(|(name, _)| *name == "copies").expect("a count").1;
        for answer in answers {
            *match answer {
                Answer::Sat => &mut sat,
                Answer::Unsat => &mut unsat,
                Answer::Unknown(_) => &mut unknown,
            } += 1;
        }
    }
    println!("{sat} sat, {unsat} unsat, {unknown} unknown, {copies} copies");
    assert!(sat > 500 && unsat > 500 && unknown > 50, "{sat} {unsat} {unknown}");
    assert!(copies > 500, "several threads worked on many questions: {copies}");
}

#[test]
fn the_same_session_gives_the_same_answers() {
    for seed in 1..=50 {
        assert_eq!(session(seed), session(seed));
    }
}
