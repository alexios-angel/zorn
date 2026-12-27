//! Random searches, compared with the oldest way to solve inequalities.

use zorn_arith::{Limit, Numbers, Unknown};
use zorn_sat::{Budget, Halt, Lit, Theory, Var};
use zorn_term::Rational;

/// A small random number generator, the same one in every run.
struct Random(u64);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % limit as u64) as usize
    }

    fn factor(&mut self) -> Rational {
        Rational::from(self.below(7) as i64 - 3)
    }
}

const NUM_UNKNOWNS: usize = 4;

/// `factors * unknowns <= number`, or `<`.
#[derive(Clone, Debug)]
struct Inequality {
    factors: Vec<Rational>,
    limit: Limit,
}

impl Inequality {
    /// What is true if this isn't.
    fn negated(&self) -> Inequality {
        let limit = Limit { number: -&self.limit.number, is_strict: !self.limit.is_strict };
        Inequality { factors: self.factors.iter().map(|factor| -factor).collect(), limit }
    }

    fn holds(&self, values: &[Rational]) -> bool {
        let products = self.factors.iter().zip(values).map(|(factor, value)| factor * value);
        let sum = products.fold(Rational::ZERO, |sum, product| &sum + &product);
        if self.limit.is_strict { sum < self.limit.number } else { sum <= self.limit.number }
    }

    /// Add multiples of two inequalities so that an unknown is gone. It has a positive factor
    /// in the first one and a negative one in the second.
    fn without(&self, unknown: usize, other: &Inequality) -> Inequality {
        let (mine, theirs) = (-&other.factors[unknown], self.factors[unknown].clone());
        let mix = |a: &Rational, b: &Rational| &(a * &mine) + &(b * &theirs);
        let pairs = self.factors.iter().zip(&other.factors);
        let limit = Limit {
            number: mix(&self.limit.number, &other.limit.number),
            is_strict: self.limit.is_strict || other.limit.is_strict,
        };
        Inequality { factors: pairs.map(|(a, b)| mix(a, b)).collect(), limit }
    }
}

/// Whether there are numbers for which all of these are true, by Fourier and Motzkin's method:
/// put every upper bound of an unknown together with every lower one.
fn have_solution(mut inequalities: Vec<Inequality>) -> bool {
    for unknown in 0..NUM_UNKNOWNS {
        let (with, mut rest): (Vec<_>, Vec<_>) =
            inequalities.into_iter().partition(|one| !one.factors[unknown].is_zero());
        let (upper, lower): (Vec<_>, Vec<_>) =
            with.into_iter().partition(|one| one.factors[unknown].is_positive());
        let pairs = upper.iter().flat_map(|a| lower.iter().map(move |b| a.without(unknown, b)));
        rest.extend(pairs);
        inequalities = rest;
    }
    inequalities.iter().all(|one| one.holds(&[]))
}

/// A search that decides random literals.
struct Search {
    numbers: Numbers,
    unknowns: Vec<Unknown>,
    inequalities: Vec<Inequality>,
    /// The literals that are true, with their levels.
    trail: Vec<(Lit, u32)>,
}

impl Search {
    fn new(random: &mut Random) -> Search {
        let mut numbers = Numbers::default();
        let unknowns: Vec<Unknown> = (0..NUM_UNKNOWNS).map(|_| numbers.add(false)).collect();
        let mut search = Search { numbers, unknowns, inequalities: vec![], trail: vec![] };
        while search.inequalities.len() < 9 {
            search.grow(random);
        }
        search
    }

    fn grow(&mut self, random: &mut Random) {
        // Many unknowns are missing, so that some comparisons are bounds.
        let factor = |random: &mut Random| match random.below(2) {
            0 => Rational::ZERO,
            _ => random.factor(),
        };
        let factors: Vec<Rational> = (0..NUM_UNKNOWNS).map(|_| factor(random)).collect();
        let number = &random.factor() / &Rational::from(1 + random.below(2) as i64);
        let limit = Limit { number, is_strict: random.below(2) == 0 };
        self.add(Inequality { factors, limit });
    }

    fn add(&mut self, inequality: Inequality) {
        let parts = self.unknowns.iter().copied().zip(inequality.factors.iter().cloned());
        let parts: Vec<_> = parts.filter(|(_, factor)| !factor.is_zero()).collect();
        if parts.is_empty() {
            return;
        }
        let sum = self.numbers.sum(parts);
        let lit = Var::new(self.inequalities.len()).positive();
        self.numbers.bind(lit, sum, &inequality.limit);
        self.inequalities.push(inequality);
    }

    fn meaning(&self, lit: Lit) -> Inequality {
        let inequality = &self.inequalities[lit.var().index()];
        if lit.is_positive() { inequality.clone() } else { inequality.negated() }
    }

    fn meanings(&self, lits: impl Iterator<Item = Lit>) -> Vec<Inequality> {
        lits.map(|lit| self.meaning(lit)).collect()
    }

    fn is_true(&self, lit: Lit) -> bool {
        self.trail.iter().any(|&(other, _)| other == lit)
    }

    fn assign(&mut self, lit: Lit, level: u32) {
        self.trail.push((lit, level));
        self.numbers.assign(lit, level);
    }

    /// Make a random literal true, if it doesn't have a value yet.
    fn decide(&mut self, random: &mut Random, level: u32) {
        let lit = Lit::new(Var::new(random.below(self.inequalities.len())), random.below(2) == 0);
        if !self.is_true(lit) && !self.is_true(!lit) {
            self.assign(lit, level);
        }
    }

    /// Check a clause that the theory gave: its literals can't all be false.
    fn check_clause(&self, clause: &[Lit]) {
        let reasons = self.meanings(clause.iter().map(|&lit| !lit));
        assert!(!have_solution(reasons), "no contradiction: {clause:?}");
    }

    /// Propagate until nothing changes. Returns whether there is no conflict.
    fn propagate(&mut self, level: u32) -> bool {
        loop {
            let mut implied = Vec::new();
            match self.numbers.propagate(&mut implied, &mut Budget::unlimited()) {
                Err(Halt::Limit(stop)) => panic!("there is no limit: {stop:?}"),
                Err(Halt::Conflict(clause)) => {
                    assert!(clause.iter().all(|&lit| self.is_true(!lit)), "{clause:?}");
                    self.check_clause(&clause);
                    return false;
                }
                Ok(()) if implied.is_empty() => return true,
                Ok(()) => implied.into_iter().for_each(|lit| self.imply(lit, level)),
            }
        }
    }

    fn imply(&mut self, lit: Lit, level: u32) {
        assert!(!self.is_true(lit) && !self.is_true(!lit), "it had a value");
        let clause = self.numbers.explain(lit);
        assert_eq!(clause[0], lit);
        assert!(clause[1..].iter().all(|&reason| self.is_true(!reason)));
        self.check_clause(&clause);
        self.assign(lit, level);
    }

    /// The numbers that were found keep to everything that is true.
    fn check_values(&self) {
        self.check_guesses();
        let step = self.numbers.step();
        let values: Vec<Rational> =
            self.unknowns.iter().map(|&unknown| self.numbers.value(unknown, &step)).collect();
        for inequality in self.meanings(self.trail.iter().map(|&(lit, _)| lit)) {
            assert!(inequality.holds(&values), "{inequality:?} {values:?}");
        }
    }

    /// What is guessed for a comparison is true for the numbers that were found.
    fn check_guesses(&self) {
        let value = |&unknown: &Unknown| self.numbers.value(unknown, &Rational::ZERO);
        let values: Vec<Rational> = self.unknowns.iter().map(value).collect();
        for (index, inequality) in self.inequalities.iter().enumerate() {
            let mut limit = inequality.clone();
            let holds = [true, false].map(|is_strict| {
                limit.limit.is_strict = is_strict;
                limit.holds(&values)
            });
            // A sum right at its limit depends on tiny steps.
            if holds[0] == holds[1] {
                assert_eq!(self.numbers.guess(Var::new(index)), Some(holds[0]), "{inequality:?}");
            }
        }
    }

    fn backtrack(&mut self, level: u32) {
        self.numbers.backtrack(level);
        self.trail.retain(|&(_, on)| on <= level);
    }
}

/// Decide random literals, and take decisions back after a conflict. Returns how many
/// conflicts and how many models there were.
fn search(random: &mut Random) -> (usize, usize) {
    let mut search = Search::new(random);
    let (mut level, mut conflicts, mut models) = (0, 0, 0);
    for step in 0..60 {
        if step % 20 == 19 {
            // New sums meet numbers that have moved already.
            level = 0;
            search.backtrack(level);
            search.grow(random);
        }
        level += 1;
        // Several at once can contradict each other directly.
        (0..1 + random.below(3)).for_each(|_| search.decide(random, level));
        if search.propagate(level) {
            models += 1;
        } else {
            conflicts += 1;
            level -= 1 + random.below(level as usize) as u32;
            search.backtrack(level);
            assert!(search.propagate(level), "it was fine before");
        }
        search.check_values();
    }
    (conflicts, models)
}

#[test]
fn searches_agree_with_elimination() {
    let counts = (1..1000).map(|seed| search(&mut Random(seed * 0x9e37_79b9)));
    let (conflicts, models) = counts.fold((0, 0), |sum, one| (sum.0 + one.0, sum.1 + one.1));
    assert!(conflicts > 1000 && models > 1000, "{conflicts} {models}");
}

/// Bounds decide other comparisons of the same number, also for a second time.
#[test]
fn bounds_decide_comparisons() {
    let mut numbers = Numbers::default();
    let (x, y) = (numbers.add(false), numbers.add(false));
    let lits: Vec<Lit> = (0..4).map(|index| Var::new(index).positive()).collect();
    let at_most = |number: i64| Limit { number: number.into(), is_strict: false };
    for (lit, number) in lits.iter().zip([3, 3, 5, 1]) {
        numbers.bind(*lit, x, &at_most(number));
    }
    // One literal for two comparisons, which here can't both be decided the same way.
    numbers.bind(!lits[2], y, &at_most(0));
    for _ in 0..2 {
        let mut implied = Vec::new();
        numbers.assign(lits[0], 1);
        assert_eq!(numbers.propagate(&mut implied, &mut Budget::unlimited()), Ok(()));
        assert_eq!(implied, [lits[1], lits[2]]);
        assert_eq!(numbers.explain(lits[2]), [lits[2], !lits[0]]);
        implied.iter().for_each(|&lit| numbers.assign(lit, 1));
        implied.clear();
        assert_eq!(numbers.propagate(&mut implied, &mut Budget::unlimited()), Ok(()));
        assert_eq!(implied, []);
        numbers.backtrack(0);
    }
}

/// Once a literal has been implied, no other number may change the reason.
#[test]
fn a_literal_is_implied_once() {
    let mut numbers = Numbers::default();
    let (x, y) = (numbers.add(false), numbers.add(false));
    let lits: Vec<Lit> = (0..3).map(|index| Var::new(index).positive()).collect();
    let zero = Limit { number: Rational::ZERO, is_strict: false };
    numbers.bind(lits[0], x, &zero);
    numbers.bind(lits[1], y, &zero);
    numbers.bind(lits[2], x, &zero);
    numbers.bind(lits[2], y, &zero);
    numbers.assign(lits[0], 1);
    numbers.assign(lits[1], 1);
    let mut implied = Vec::new();
    assert_eq!(numbers.propagate(&mut implied, &mut Budget::unlimited()), Ok(()));
    assert_eq!(implied, [lits[2]]);
}

/// A sum of whole numbers with a fraction as a factor can be a fraction.
#[test]
fn only_whole_factors_give_whole_sums() {
    let mut numbers = Numbers::default();
    let n = numbers.add(true);
    let half = Rational::new(1.into(), 2.into());
    let sum = numbers.sum(vec![(n, half.clone())]);
    let lits: Vec<Lit> = (0..2).map(|index| Var::new(index).positive()).collect();
    numbers.bind(lits[0], sum, &Limit { number: half.clone(), is_strict: false });
    numbers.bind(lits[1], sum, &Limit { number: half, is_strict: true });
    numbers.assign(lits[0], 1);
    numbers.assign(!lits[1], 1);
    assert_eq!(numbers.propagate(&mut Vec::new(), &mut Budget::unlimited()), Ok(()));
    assert_eq!(numbers.value(n, &numbers.step()), Rational::ONE);
}

/// A whole number between two others has to be one of them.
#[test]
fn bounds_of_whole_numbers_are_whole() {
    let mut numbers = Numbers::default();
    let (n, m) = (numbers.add(true), numbers.add(true));
    let sum = numbers.sum(vec![(n, 2.into()), (m, 2.into())]);
    let lits: Vec<Lit> = (0..3).map(|index| Var::new(index).positive()).collect();
    let half = Rational::new(1.into(), 2.into());
    numbers.bind(lits[0], n, &Limit { number: half.clone(), is_strict: false });
    numbers.bind(lits[1], n, &Limit { number: Rational::ZERO, is_strict: true });
    numbers.bind(lits[2], sum, &Limit { number: Rational::ONE, is_strict: true });
    numbers.assign(lits[0], 1);
    numbers.assign(!lits[1], 1);
    numbers.assign(!lits[2], 1);
    let mut implied = Vec::new();
    assert_eq!(numbers.propagate(&mut implied, &mut Budget::unlimited()), Ok(()));
    let step = numbers.step();
    assert_eq!(numbers.value(n, &step), Rational::ZERO);
    assert_eq!(numbers.value(m, &step), half);
}

/// `0 < 4 * n - 4 * m - x`, where moving only `n` and `m` could go on forever.
#[test]
fn a_real_number_helps_a_whole_one() {
    let mut numbers = Numbers::default();
    let [n, m, x] = [true, true, false].map(|is_whole| numbers.add(is_whole));
    let sum = numbers.sum(vec![(n, 4.into()), (m, (-4).into()), (x, (-1).into())]);
    let lit = Var::new(0).positive();
    numbers.bind(lit, sum, &Limit { number: Rational::ZERO, is_strict: false });
    numbers.assign(!lit, 1);
    assert_eq!(numbers.propagate(&mut Vec::new(), &mut Budget::unlimited()), Ok(()));
    numbers.patch();
    let step = numbers.step();
    let [n, m, x, sum] = [n, m, x, sum].map(|unknown| numbers.value(unknown, &step));
    assert!(n.is_integer() && m.is_integer() && sum.is_positive(), "{n} {m} {x} {sum}");
}

/// Whether `3x + y <= sum` and `x >= least` imply `y <= most`.
fn row_implies(is_whole: bool, sum: Rational, least: Rational, most: Rational) -> bool {
    let mut numbers = Numbers::default();
    let (x, y) = (numbers.add(false), numbers.add(is_whole));
    let both = numbers.sum(vec![(x, 3.into()), (y, 1.into())]);
    let lits = [0, 1, 2].map(|index| Var::new(index).positive());
    numbers.bind(lits[0], both, &Limit { number: sum, is_strict: false });
    numbers.bind(lits[1], x, &Limit { number: least, is_strict: true });
    numbers.bind(lits[2], y, &Limit { number: most, is_strict: false });
    numbers.assign(lits[0], 1);
    numbers.assign(!lits[1], 1);
    let mut implied = Vec::new();
    assert_eq!(numbers.propagate(&mut implied, &mut Budget::unlimited()), Ok(()));
    if implied.contains(&lits[2]) {
        assert_eq!(numbers.explain(lits[2]), [lits[2], !lits[0], lits[1]]);
        return true;
    }
    false
}

#[test]
fn a_row_decides_comparisons() {
    let half = |number: i64| &Rational::from(number) / &Rational::from(2);
    assert!(row_implies(false, 7.into(), 2.into(), 1.into()));
    assert!(!row_implies(false, 7.into(), 2.into(), 0.into()));
    // At most 1/2 is at most 0 for a whole number, and only for that.
    assert!(row_implies(true, half(13), 2.into(), 0.into()));
    assert!(!row_implies(false, half(13), 2.into(), 0.into()));
}
