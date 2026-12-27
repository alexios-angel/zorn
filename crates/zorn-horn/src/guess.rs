//! Guessing what a predicate means from some values that it holds for.
//!
//! The search for lemmas looks back from the contradiction, and finds sums such as `x + y = n`
//! only by luck. But they are easy to see in the values that a program really reaches: all of
//! them are on one plane, or on one side of it. So collect some values, take the planes and
//! bounds that fit, and drop those that some clause breaks, until none does. This is the
//! method of Flanagan and Leino, "Houdini, an Annotation Assistant for ESC/Java", FME 2001,
//! with equations from the values, as in Sharma et al., "A Data Driven Approach for Algebraic
//! Loop Invariants", ESOP 2013.

use zorn_solver::Reason;
use zorn_term::{Evaluator, Linear, Model, Op, Rational, Sort, Term, Terms};

use crate::clauses::{Atom, Clause, FALSE};
use crate::derivation::{have_values, values_in};
use crate::search::{Search, conjunction};

/// How many values to collect for each predicate.
const POINTS: usize = 12;

/// With more numbers than this, only each alone gets bounds, and not their sums.
const MAX_PAIRS: usize = 8;

/// Larger systems have too many clauses to try guesses on.
const MAX_CLAUSES: usize = 200;

/// The numbers that a predicate has as arguments, for one thing that it holds for.
type Point = Vec<Rational>;

/// What was found for each predicate by following the clauses.
struct Found {
    points: Vec<Vec<Point>>,
    /// The same as formulas about the predicate's places.
    known: Vec<Vec<Term>>,
}

impl Found {
    fn count(&self) -> usize {
        self.known.iter().map(Vec::len).sum()
    }
}

impl Search<'_> {
    /// Add lemmas that were guessed from values, and hold for derivations of any height.
    pub(crate) fn guess(&mut self) -> Result<(), Reason> {
        if self.system.clauses.len() > MAX_CLAUSES {
            return Ok(());
        }
        let points = self.collect_points()?;
        let mut guesses: Vec<Vec<Term>> = Vec::new();
        for (predicate, points) in points.iter().enumerate() {
            let numbers = self.numbers_of(predicate);
            guesses.push(fitting(self.solver.terms_mut(), &numbers, points));
        }
        while self.drop_broken(&mut guesses)? {}
        for (predicate, guesses) in guesses.into_iter().enumerate() {
            for guess in guesses {
                let cube = vec![self.solver.terms_mut().make(Op::Not, &[guess])];
                self.add_known(predicate, cube);
            }
        }
        Ok(())
    }

    /// The places of a predicate that are numbers.
    fn numbers_of(&self, predicate: usize) -> Vec<Term> {
        let mut places = self.system.predicates[predicate].places.clone();
        let terms = self.solver.terms();
        places.retain(|&place| matches!(terms.sort(place), Sort::INT | Sort::REAL));
        places
    }

    /// Values that the predicates hold for, found by following the clauses forwards.
    fn collect_points(&mut self) -> Result<Vec<Vec<Point>>, Reason> {
        let count = self.system.predicates.len();
        let mut found = Found { points: vec![Vec::new(); count], known: vec![Vec::new(); count] };
        for _ in 0..POINTS {
            let before = found.count();
            for number in 0..self.system.clauses.len() {
                self.follow(number, &mut found)?;
            }
            if found.count() == before {
                break;
            }
        }
        Ok(found.points)
    }

    /// Find something new that a clause gives, unless there is enough for its head.
    fn follow(&mut self, number: usize, found: &mut Found) -> Result<(), Reason> {
        let Clause { body, head, constraint: mut formulas, .. } =
            self.system.clauses[number].clone();
        let is_missing = |atom: &Atom| found.known[atom.predicate].is_empty();
        let is_enough = found.known[head.predicate].len() >= POINTS;
        if head.predicate == FALSE || is_enough || body.iter().any(is_missing) {
            return Ok(());
        }
        for atom in &body {
            let cases = self.about(atom, &found.known[atom.predicate]);
            formulas.push(either(self.solver.terms_mut(), &cases));
        }
        for old in self.about(&head, &found.known[head.predicate]) {
            formulas.push(self.solver.terms_mut().make(Op::Not, &[old]));
        }
        let Some(model) = self.ask(&formulas)? else { return Ok(()) };
        let Some(place) = self.exactly(&head, &model) else { return Ok(()) };
        found.known[head.predicate].push(place);
        found.points[head.predicate].push(self.point(&head, &model));
        Ok(())
    }

    /// The numbers that a model has as arguments of an atom.
    fn point(&self, atom: &Atom, model: &Model) -> Point {
        let terms = self.solver.terms();
        let is_number = |arg: &&Term| matches!(terms.sort(**arg), Sort::INT | Sort::REAL);
        let mut values = Evaluator::new(terms, model);
        let numbers = atom.args.iter().filter(is_number);
        numbers.map(|&arg| values.value(arg).as_number().clone()).collect()
    }

    /// Says that the places have the values that a model has for an atom. There is no such
    /// formula if a value has no term.
    fn exactly(&mut self, atom: &Atom, model: &Model) -> Option<Term> {
        let values = values_in(self.solver.terms(), model, &atom.args);
        let places = &self.system.predicates[atom.predicate].places;
        let terms = self.solver.terms_mut();
        let equations = have_values(terms, places, &values).ok()?;
        Some(conjunction(terms, &equations))
    }

    /// Drop the guesses that some clause breaks while all others hold. Returns whether there
    /// were any.
    fn drop_broken(&mut self, guesses: &mut [Vec<Term>]) -> Result<bool, Reason> {
        let mut has_changed = false;
        for number in 0..self.system.clauses.len() {
            let head = self.system.clauses[number].head.predicate;
            while !guesses[head].is_empty() {
                let Some(holds) = self.break_guesses(number, guesses)? else { break };
                let mut holds = holds.into_iter();
                guesses[head].retain(|_| holds.next() == Some(true));
                has_changed = true;
            }
        }
        Ok(has_changed)
    }

    /// A clause can break some guesses about its head. Says which of them still hold then.
    fn break_guesses(
        &mut self,
        number: usize,
        guesses: &[Vec<Term>],
    ) -> Result<Option<Vec<bool>>, Reason> {
        let Clause { body, head, constraint: mut formulas, .. } =
            self.system.clauses[number].clone();
        for atom in &body {
            formulas.extend(self.about(atom, &guesses[atom.predicate]));
        }
        let wanted = self.about(&head, &guesses[head.predicate]);
        let terms = self.solver.terms_mut();
        let all = conjunction(terms, &wanted);
        formulas.push(terms.make(Op::Not, &[all]));
        let Some(model) = self.ask(&formulas)? else { return Ok(None) };
        let mut values = Evaluator::new(self.solver.terms(), &model);
        Ok(Some(wanted.into_iter().map(|one| values.value(one).as_bool()).collect()))
    }
}

fn either(terms: &mut Terms, cases: &[Term]) -> Term {
    match *cases {
        [] => terms.bool(false),
        [only] => only,
        _ => terms.make(Op::Or, cases),
    }
}

/// Formulas about numbers that are true for all points: equations, and bounds for each number
/// and for the sum and the difference of two.
fn fitting(terms: &mut Terms, numbers: &[Term], points: &[Point]) -> Vec<Term> {
    if points.is_empty() {
        return Vec::new();
    }
    let count = numbers.len();
    let mut sums = equations(count, points);
    let signs = [1, -1];
    sums.extend((0..count).flat_map(|a| signs.map(|one| factors(count, &[(a, one)]))));
    if count <= MAX_PAIRS {
        let pairs = (0..count).flat_map(|a| (0..a).map(move |b| (a, b)));
        let signs = signs.iter().flat_map(|&one| signs.map(|other| (one, other)));
        let all = pairs.flat_map(|pair| signs.clone().map(move |signs| (pair, signs)));
        sums.extend(all.map(|((a, b), (one, other))| factors(count, &[(a, one), (b, other)])));
    }
    sums.iter().map(|factors| largest(terms, numbers, factors, points)).collect()
}

/// The factors of a sum in which only some numbers have one.
fn factors(count: usize, some: &[(usize, i64)]) -> Vec<Rational> {
    let mut factors = vec![Rational::ZERO; count];
    some.iter().for_each(|&(place, factor)| factors[place] = factor.into());
    factors
}

/// Says that a sum is at most as large as it is at some point.
fn largest(terms: &mut Terms, numbers: &[Term], factors: &[Rational], points: &[Point]) -> Term {
    let at = |point: &Point| {
        let products = point.iter().zip(factors).map(|(number, factor)| number * factor);
        products.fold(Rational::ZERO, |sum, one| &sum + &one)
    };
    let most = points.iter().map(at).max().expect("there is a point");
    let is_real = numbers.iter().any(|&number| terms.sort(number) == Sort::REAL);
    let sort = if is_real { Sort::REAL } else { Sort::INT };
    let mut sum = Linear::default();
    for (&number, factor) in numbers.iter().zip(factors).filter(|(_, factor)| !factor.is_zero()) {
        let is_other = is_real && terms.sort(number) == Sort::INT;
        let part = if is_other { terms.make(Op::ToReal, &[number]) } else { number };
        sum.parts.push((part, factor.clone()));
    }
    let sum = sum.build(terms, sort);
    let most = terms.number(sort, &most);
    terms.make(Op::Le, &[sum, most])
}

/// Sums that have the same value at all points, once with each sign. They are the solutions of
/// `factors * (point - first) = 0`.
fn equations(count: usize, points: &[Point]) -> Vec<Vec<Rational>> {
    let difference =
        |point: &Point| point.iter().zip(&points[0]).map(|(a, b)| a - b).collect::<Vec<_>>();
    let mut rows: Vec<Vec<Rational>> = points[1..].iter().map(difference).collect();
    let pivots = eliminate(count, &mut rows);
    let free = (0..count).filter(|column| !pivots.contains(column));
    free.flat_map(|column| {
        let mut factors = factors(count, &[(column, 1)]);
        for (row, &pivot) in rows.iter().zip(&pivots) {
            factors[pivot] = -&row[column];
        }
        let factors = whole(factors);
        [factors.iter().map(|factor| -factor).collect(), factors]
    })
    .collect()
}

/// Gauss's method: afterwards each row has a column in which it has 1 and all others have 0.
/// Returns these columns.
fn eliminate(count: usize, rows: &mut [Vec<Rational>]) -> Vec<usize> {
    let mut pivots = Vec::new();
    for column in 0..count {
        let done = pivots.len();
        let Some(found) = (done..rows.len()).find(|&row| !rows[row][column].is_zero()) else {
            continue;
        };
        rows.swap(done, found);
        let inverse = &Rational::ONE / &rows[done][column];
        rows[done].iter_mut().for_each(|one| *one = &*one * &inverse);
        let pivot = rows[done].clone();
        for (_, row) in rows.iter_mut().enumerate().filter(|(place, _)| *place != done) {
            let times = row[column].clone();
            row.iter_mut().zip(&pivot).for_each(|(one, by)| *one = &*one - &(by * &times));
        }
        pivots.push(column);
    }
    pivots
}

/// The same direction with whole factors.
fn whole(factors: Vec<Rational>) -> Vec<Rational> {
    let mut multiple = Rational::ONE;
    for factor in &factors {
        let scaled = factor * &multiple;
        multiple = &multiple * &Rational::from(scaled.denom());
    }
    factors.iter().map(|factor| factor * &multiple).collect()
}

#[cfg(test)]
mod tests {
    use zorn_solver::Limits;

    use super::*;
    use crate::clauses::System;

    #[test]
    fn each_step_finds_another_value() {
        let (mut solver, _) = crate::read(
            "(declare-fun p (Int) Bool) (assert (p 0)) (assert (not (p 100)))
             (assert (forall ((x Int)) (=> (p x) (p (+ x 1)))))",
        );
        let formulas: Vec<Term> = solver.assertions().collect();
        let points = solver.aside(|solver| {
            let system = System::read(solver.terms_mut(), &formulas).unwrap();
            let budget = &mut Limits::default().budget();
            Search::new(solver, budget, system).collect_points().unwrap()
        });
        let expected: Vec<Point> = (0..POINTS).map(|one| vec![(one as i64).into()]).collect();
        assert_eq!(points[FALSE + 1], expected);
    }

    #[test]
    fn guesses_are_true_for_all_points() {
        let terms = &mut Terms::new();
        let numbers =
            [("x", Sort::INT), ("y", Sort::REAL)].map(|(name, sort)| terms.constant(name, sort));
        let points = [[0, 10], [3, 4], [1, 9]].map(|point| point.map(Rational::from).to_vec());
        let guesses = fitting(terms, &numbers, &points);
        assert_eq!(guesses.len(), 8, "bounds for each number, their sum and their difference");
        for point in points {
            let mut model = Model::default();
            for (&number, value) in numbers.iter().zip(point) {
                let function = terms.function(number).unwrap();
                model.set(terms, function, Vec::new(), zorn_term::Value::Number(value));
            }
            let mut values = Evaluator::new(terms, &model);
            assert!(guesses.iter().all(|&guess| values.value(guess).as_bool()));
        }
    }

    #[test]
    fn points_on_a_plane_give_its_equation() {
        let point = |all: [i64; 3]| all.map(Rational::from).to_vec();
        // `x + y = 10` and `z = 2x + 1`.
        let points = [[0, 10, 1], [1, 9, 3], [4, 6, 9]].map(point);
        let found = equations(3, &points);
        assert_eq!(found.len(), 4, "two equations, each with both signs");
        for factors in found {
            let at = |point: &Point| {
                let products = point.iter().zip(&factors).map(|(a, b)| a * b);
                products.fold(Rational::ZERO, |sum, one| &sum + &one)
            };
            assert!(points.iter().all(|point| at(point) == at(&points[0])));
        }
        assert_eq!(equations(3, &points[..1]).len(), 6);
    }
}
