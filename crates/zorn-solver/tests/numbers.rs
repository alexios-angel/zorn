//! Questions about whole and real numbers.

use zorn_smtlib::{Command, Reader, Script};
use zorn_solver::{Answer, Limits, Solver};
use zorn_term::{Evaluator, Model, Op, Rational, Sort, Term, Value};

/// Ask whether formulas can be true together. The model is checked on the way. This isn't the
/// first question, so the search only decides what this one depends on.
fn answer(formulas: &str) -> Answer {
    let declarations = "(declare-const n Int) (declare-const m Int) (declare-const x Real)
        (declare-const y Real) (declare-fun f (Int) Int) (declare-const t (Array Int Real))";
    let text = format!("{declarations} {formulas}");
    let (mut solver, mut script) = (Solver::new(), Script::new());
    let mut reader = Reader::new(text.as_bytes());
    while let Some(chunk) = reader.next_chunk().unwrap() {
        let command = script.command(solver.terms_mut(), &chunk).unwrap();
        if let Command::Assert { formula, .. } = command {
            solver.assert(formula);
        }
    }
    let limits = Limits { steps: Some(1_000_000), ..Limits::default() };
    let other = solver.terms_mut().constant("other", Sort::BOOL);
    solver.check(&[other], &limits);
    solver.check(&[], &limits)
}

#[test]
fn numbers_with_a_model() {
    for formulas in [
        "(assert (< 6 (* 3 n) 10))",
        "(assert (and (= (+ x y) 1.5) (< x y) (> x 0.5)))",
        "(assert (= (mod n 7) 3)) (assert (= (div n 7) (- 2)))",
        "(assert (= (mod n (- 7)) 3)) (assert (= (div n (- 7)) 2))",
        "(assert (= (to_int x) (- 3))) (assert (not (is_int x)))",
        "(assert (= (/ x 0) 3)) (assert (= (/ y 0) 4))",
        "(assert (= (div n 0) 3)) (assert (= (mod n 0) 4))",
        "(assert (= (+ (* 6 n) (* 4 m)) 2)) (assert (> n 100))",
        "(assert (= (+ (* 7 n) (* (- 5) m)) 1)) (assert (< 1000 n m))",
        "(assert (distinct (f n) (f m) n m))",
        "(assert (distinct (select t n) (select t m) x y)) (assert (< n m 3))",
        "(assert (= t (store ((as const (Array Int Real)) 1.5) n x))) (assert (< x 1))",
        "(assert (< 0 (- n (* 0.75 x)) (/ 1 1000000000000)))",
        "(assert (= x (* 12345678901234567890123 y))) (assert (> y (to_real n) 98765432109876))",
    ] {
        assert_eq!(answer(formulas), Answer::Sat, "{formulas}");
    }
}

#[test]
fn numbers_without_a_model() {
    for formulas in [
        "(assert (< 3 (* 0 (+ x y))))",
        "(assert (< 6 (* 2 n) 8))",
        "(assert (< x y)) (assert (< y (* 0.5 (+ x y))))",
        "(assert (= (f n) 1)) (assert (= (f m) 2)) (assert (<= n m)) (assert (>= n m))",
        "(assert (= (ite (< n m) n m) 5)) (assert (= (ite (< n m) m n) 4))",
        "(assert (distinct (select (store t n 1.5) (+ m (to_int x))) 1.5)) (assert (< 0 x 1))
         (assert (= n m))",
        "(assert (= (/ x 0) 3)) (assert (= (/ y 0) 4)) (assert (= x y))",
        "(assert (= (div n 7) 2)) (assert (or (< n 14) (> n 20)))",
        "(assert (= (to_int x) 3)) (assert (or (< x 3) (>= x 4)))",
        // Deciding one number after the other would never end here.
        "(assert (= (+ (* 6 n) (* 4 m)) (+ 3 (* 2 (f n)))))",
        "(assert (< 0 (- (* 3 n) (* 3 m)) 3))",
        "(assert (= n (* 2 (f 0)))) (assert (= n (+ 1 (* 2 (f 1)))))",
        "(assert (= (* 2 n) m)) (assert (= (mod m 2) 1))",
        "(assert (<= 0 (- m (* 2 n)) 0)) (assert (<= 1 (- m (* 2 (f 0))) 1))",
        "(assert (or (= (- (* 6 n) (* 4 (f 1))) (+ 3 (* 2 m))) (< 0 (- (* 4 m) (* 2 (f 2))) 2)))",
        "(assert (= ((as const (Array Int Real)) x) (store ((as const (Array Int Real)) y) n x)))
         (assert (< x y))",
    ] {
        assert_eq!(answer(formulas), Answer::Unsat, "{formulas}");
    }
}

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

/// Three whole numbers from -3 to 3, and formulas about them.
struct World {
    random: Random,
    solver: Solver,
    unknowns: [Term; 3],
}

const LARGEST: i64 = 3;

impl World {
    fn new(seed: u64) -> World {
        let mut solver = Solver::new();
        let unknowns = ["a", "b", "c"].map(|name| solver.terms_mut().constant(name, Sort::INT));
        for unknown in unknowns {
            let terms = solver.terms_mut();
            let [low, high] = [-LARGEST, LARGEST].map(|n| terms.number(Sort::INT, &n.into()));
            let formula = terms.make(Op::Le, &[low, unknown, high]);
            solver.assert(formula);
        }
        World { random: Random(seed), solver, unknowns }
    }

    fn make(&mut self, op: Op, args: &[Term]) -> Term {
        self.solver.terms_mut().make(op, args)
    }

    fn literal(&mut self, from: i64, to: i64) -> Term {
        let number = from + self.random.below((to - from + 1) as usize) as i64;
        self.solver.terms_mut().number(Sort::INT, &number.into())
    }

    fn number(&mut self, depth: usize) -> Term {
        if depth == 0 || self.random.below(5) == 0 {
            let unknown = self.random.pick(&self.unknowns);
            return if self.random.below(4) == 0 { self.literal(-5, 5) } else { unknown };
        }
        let [a, b] = [0; 2].map(|_| self.number(depth - 1));
        match self.random.below(8) {
            0 => {
                let factor = self.literal(-4, 4);
                self.make(Op::Mul, &[factor, a])
            }
            1 => {
                let (op, by) = (self.random.pick(&[Op::IntDiv, Op::Mod]), self.literal(2, 4));
                self.make(op, &[a, by])
            }
            2 => {
                let condition = self.formula(depth - 1);
                self.make(Op::Ite, &[condition, a, b])
            }
            3 => self.make(Op::Abs, &[a]),
            4 | 5 => self.make(Op::Sub, &[a, b]),
            _ => self.make(Op::Add, &[a, b]),
        }
    }

    fn formula(&mut self, depth: usize) -> Term {
        if depth > 0 && self.random.below(3) == 0 {
            let [a, b] = [0; 2].map(|_| self.formula(depth - 1));
            let op = self.random.pick(&[Op::And, Op::Or, Op::Xor]);
            return self.make(op, &[a, b]);
        }
        let [a, b] = [0; 2].map(|_| self.number(depth));
        let op = self.random.pick(&[Op::Le, Op::Lt, Op::Ge, Op::Gt, Op::Eq, Op::Distinct]);
        self.make(op, &[a, b])
    }

    /// Ask about random formulas. Returns whether they can be true together.
    fn question(&mut self) -> bool {
        let formulas: Vec<Term> = (0..4).map(|_| self.formula(2)).collect();
        let expected = self.is_sat(&formulas);
        let threads = Some(1 + self.random.below(3));
        let found = self.solver.check(&formulas, &Limits { threads, ..Limits::default() });
        assert_eq!(found == Answer::Sat, expected, "{found:?}");
        if !expected {
            let core = self.solver.core().assumptions.iter().map(|&place| formulas[place]);
            assert!(!self.is_sat(&core.collect::<Vec<Term>>()), "the core has a model");
        }
        expected
    }

    /// Whether some values of the unknowns make all formulas true.
    fn is_sat(&self, formulas: &[Term]) -> bool {
        let (count, model) = (2 * LARGEST + 1, Model::default());
        (0..count.pow(3)).any(|case| {
            let mut values = Evaluator::new(self.solver.terms(), &model);
            for (place, unknown) in self.unknowns.into_iter().enumerate() {
                let number = case / count.pow(place as u32) % count - LARGEST;
                values.set(unknown, Value::Number(Rational::from(number)));
            }
            formulas.iter().all(|&formula| values.value(formula).as_bool())
        })
    }
}

#[test]
fn small_numbers_agree_with_trying_every_value() {
    let mut counts = [0; 2];
    for seed in 1..=600 {
        let mut world = World::new(seed);
        (0..3).for_each(|_| counts[usize::from(world.question())] += 1);
    }
    assert!(counts.iter().all(|&count| count > 300), "{counts:?}");
}
