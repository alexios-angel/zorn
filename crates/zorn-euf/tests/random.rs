//! Random searches, compared with the slowest and simplest closure.

use std::collections::HashMap;

use zorn_euf::Congruence;
use zorn_sat::{Budget, Halt, Lit, Theory, Var};
use zorn_term::{Op, Sort, Term, Terms};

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

/// Some terms, and some formulas on them with a literal each.
struct Problem {
    terms: Terms,
    /// Every term, after its arguments.
    all: Vec<Term>,
    formulas: Vec<(Term, Lit)>,
}

fn problem(random: &mut Random) -> Problem {
    let mut terms = Terms::new();
    let sort = terms.uninterpreted_sort("U", &[]);
    let constants: Vec<Term> =
        (0..3 + random.below(4)).map(|n| terms.constant(&format!("c{n}"), sort)).collect();
    let (f, g) = (terms.declare("f", &[sort], sort), terms.declare("g", &[sort, sort], sort));
    let p = terms.declare("p", &[sort], Sort::BOOL);
    let h = terms.declare("h", &[Sort::BOOL], sort);
    let mut values = constants.clone();
    let mut all = constants;
    let mut formulas: Vec<Term> = Vec::new();
    for _ in 0..4 + random.below(20) {
        let (a, b) = (random.pick(&values), random.pick(&values));
        let term = match random.below(9) {
            0 | 1 => terms.apply(f, &[a]).unwrap(),
            2 => terms.apply(g, &[a, b]).unwrap(),
            3 => terms.apply(p, &[a]).unwrap(),
            4 if !formulas.is_empty() => terms.apply(h, &[random.pick(&formulas)]).unwrap(),
            _ => terms.make(Op::Eq, &[a, b]),
        };
        if all.contains(&term) {
            continue;
        }
        all.push(term);
        if terms.is_bool(term) { &mut formulas } else { &mut values }.push(term);
    }
    // Now and then, two formulas share a variable, or one is the other's negation.
    let formulas = formulas
        .into_iter()
        .enumerate()
        .map(|(n, formula)| {
            let var = if n > 0 && random.below(6) == 0 { random.below(n) } else { n };
            (formula, Lit::new(Var::new(var), random.below(4) != 0))
        })
        .collect();
    Problem { terms, all, formulas }
}

/// Classes with numbers. True formulas are in class 0, and false ones in class 1.
struct Classes {
    of: HashMap<Term, usize>,
    changed: bool,
    contradictory: bool,
}

impl Classes {
    fn join(&mut self, a: usize, b: usize) {
        let (low, high) = (a.min(b), a.max(b));
        self.changed |= low != high;
        self.contradictory |= (low, high) == (0, 1);
        self.of.values_mut().filter(|class| **class == high).for_each(|class| *class = low);
    }
}

impl Problem {
    /// The class of every term when these literals are true, or nothing if they
    /// can't all be.
    fn closure(&self, lits: &[Lit]) -> Option<HashMap<Term, usize>> {
        let of = self.all.iter().enumerate().map(|(n, &term)| (term, n + 2)).collect();
        let mut classes = Classes { of, changed: true, contradictory: false };
        while classes.changed && !classes.contradictory {
            classes.changed = false;
            self.formulas.iter().for_each(|&(formula, lit)| {
                self.apply_literals(&mut classes, formula, lit, lits);
            });
            for (n, &a) in self.all.iter().enumerate() {
                for &b in &self.all[..n] {
                    if self.is_congruent(&classes, a, b) {
                        classes.join(classes.of[&a], classes.of[&b]);
                    }
                }
            }
        }
        (!classes.contradictory).then_some(classes.of)
    }

    fn apply_literals(&self, classes: &mut Classes, formula: Term, lit: Lit, lits: &[Lit]) {
        for (known, truth) in [(lit, 0), (!lit, 1)] {
            if lits.contains(&known) {
                classes.join(classes.of[&formula], truth);
            }
        }
        if self.terms.op(formula) == Op::Eq {
            let [left, right] = [0, 1].map(|side| classes.of[&self.terms.args(formula)[side]]);
            if classes.of[&formula] == 0 {
                classes.join(left, right);
            } else if left == right {
                classes.join(classes.of[&formula], 0);
            }
        }
        // The value of one formula is the value of all with its variable.
        let value = classes.of[&formula];
        for &(other, other_lit) in &self.formulas {
            if value < 2 && other_lit.var() == lit.var() {
                let value = if other_lit == lit { value } else { 1 - value };
                classes.join(classes.of[&other], value);
            }
        }
    }

    /// Whether both apply one function to arguments of equal classes.
    fn is_congruent(&self, classes: &Classes, a: Term, b: Term) -> bool {
        let terms = &self.terms;
        let args = |term: Term| terms.args(term).iter().map(|arg| classes.of[arg]).collect();
        let (args_a, mut args_b): (Vec<usize>, Vec<usize>) = (args(a), args(b));
        let label = |term: Term| (terms.op(term), terms.params(term).next());
        if args_a.is_empty() || label(a) != label(b) {
            return false;
        }
        args_a == args_b
            || terms.op(a) == Op::Eq && {
                args_b.reverse();
                args_a == args_b
            }
    }

    /// The literals of all formulas whose value the classes give.
    fn known(&self, classes: &HashMap<Term, usize>) -> Vec<Lit> {
        let mut known: Vec<Lit> = (self.formulas.iter())
            .filter(|(formula, _)| classes[formula] < 2)
            .map(|(formula, lit)| if classes[formula] == 0 { *lit } else { !*lit })
            .collect();
        known.sort_unstable();
        known.dedup();
        known
    }
}

/// A search that decides at random. It plays the part of the SAT solver.
struct Search {
    problem: Problem,
    congruence: Congruence,
    /// The true literals with their levels. Each one that was implied has the number
    /// of literals before it.
    trail: Vec<(Lit, u32, Option<usize>)>,
}

impl Search {
    fn new(problem: Problem) -> Search {
        let mut congruence = Congruence::default();
        for &term in &problem.all {
            if problem.terms.args(term).is_empty() {
                congruence.add_opaque(&problem.terms, term);
            } else {
                congruence.add(&problem.terms, term);
            }
        }
        for &(formula, lit) in &problem.formulas {
            congruence.bind(formula, lit);
        }
        Search { problem, congruence, trail: Vec::new() }
    }

    fn lits(&self, len: usize) -> Vec<Lit> {
        self.trail[..len].iter().map(|&(lit, ..)| lit).collect()
    }

    /// Propagate until nothing changes. Returns whether there is no conflict.
    fn propagate(&mut self, level: u32) -> bool {
        loop {
            let before = self.trail.len();
            let mut implied = Vec::new();
            match self.congruence.propagate(&mut implied, &mut Budget::unlimited()) {
                Err(Halt::Limit(stop)) => panic!("there is no limit: {stop:?}"),
                Err(Halt::Conflict(clause)) => {
                    let reasons: Vec<Lit> = clause.iter().map(|&lit| !lit).collect();
                    assert!(reasons.iter().all(|reason| self.lits(before).contains(reason)));
                    assert!(self.problem.closure(&reasons).is_none(), "no reason: {clause:?}");
                    return false;
                }
                Ok(()) => {
                    for lit in implied {
                        assert!(!self.lits(self.trail.len()).contains(&lit), "implied again");
                        self.trail.push((lit, level, Some(before)));
                        self.congruence.assign(lit, level);
                    }
                }
            }
            if self.trail.len() == before {
                return true;
            }
        }
    }

    /// The classes and the implied literals must be those of the simple closure.
    fn compare(&self) {
        let lits = self.lits(self.trail.len());
        let classes = self.problem.closure(&lits).expect("a conflict was overlooked");
        let mut known = self.problem.known(&classes);
        known.retain(|lit| !lits.contains(lit));
        assert!(known.is_empty(), "not implied: {known:?}");
        for &a in &self.problem.all {
            for &b in &self.problem.all {
                let equal = self.congruence.class(a) == self.congruence.class(b);
                assert_eq!(equal, classes[&a] == classes[&b], "{lits:?}");
            }
        }
    }

    /// Reasons are asked for later, but only name what came before.
    fn check_reasons(&mut self) {
        for index in 0..self.trail.len() {
            let (lit, _, Some(before)) = self.trail[index] else { continue };
            let clause = self.congruence.explain(lit);
            assert_eq!(clause[0], lit);
            let mut reasons: Vec<Lit> = clause[1..].iter().map(|&lit| !lit).collect();
            assert!(reasons.iter().all(|reason| self.lits(before).contains(reason)));
            reasons.push(!lit);
            assert!(self.problem.closure(&reasons).is_none(), "{clause:?} is no reason");
        }
    }

    fn go_back(&mut self, level: u32) {
        self.trail.retain(|&(_, other, _)| other <= level);
        self.congruence.backtrack(level);
    }
}

#[test]
fn random_searches_agree_with_the_simplest_closure() {
    let mut random = Random(5);
    let (mut conflicts, mut implied) = (0, 0);
    for _ in 0..3000 {
        let problem = problem(&mut random);
        if problem.formulas.is_empty() {
            continue;
        }
        let mut search = Search::new(problem);
        // Two equations that always hold can have opposite literals.
        if !search.propagate(0) {
            continue;
        }
        let mut level = 0;
        for _ in 0..12 {
            level += 1;
            // Clauses can make several literals true before the theory hears of them.
            for _ in 0..1 + random.below(3) {
                let (_, lit) = random.pick(&search.problem.formulas);
                let lit = if random.below(2) == 0 { lit } else { !lit };
                let lits = search.lits(search.trail.len());
                if !lits.contains(&lit) && !lits.contains(&!lit) {
                    search.trail.push((lit, level, None));
                    search.congruence.assign(lit, level);
                }
            }
            // The search may go back before the theory looked at the literals.
            if random.below(8) == 0 {
                level -= 1;
                search.go_back(level);
            }
            if search.propagate(level) {
                search.compare();
                search.check_reasons();
            } else {
                conflicts += 1;
                level = random.below(level as usize) as u32;
                search.go_back(level);
                search.compare();
            }
        }
        implied += search.trail.iter().filter(|(.., before)| before.is_some()).count();
    }
    assert!(conflicts > 300 && implied > 3000, "{conflicts} conflicts, {implied} implied");
}
