//! Random formulas. Every model and every proof is checked, so no other solver is
//! needed to judge the answers.

use zorn_check::lrat::check_lrat;
use zorn_sat::{Budget, Lit, NoTheory, Outcome, Solver, Var};

/// A small random number generator, the same one in every run.
struct Random(u64);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % limit as u64) as usize
    }

    fn lit(&mut self, num_vars: usize) -> Lit {
        Lit::new(Var::new(self.below(num_vars)), self.below(2) == 0)
    }

    fn clause(&mut self, num_vars: usize, max_len: usize) -> Vec<Lit> {
        let len = 1 + self.below(max_len);
        (0..len).map(|_| self.lit(num_vars)).collect()
    }
}

/// Such a solver eliminates variables after one conflict in half of the tests, and before
/// the first one in others.
fn solver_with(num_vars: usize, random: &mut Random) -> Solver {
    let mut solver = Solver::new();
    solver.record_proof();
    solver.eliminate_after([0, 0, 1, 2000][random.below(4)]);
    (0..num_vars).for_each(|_| _ = solver.new_var());
    solver
}

/// Ask a question, and check the answer against the clauses.
fn check(solver: &mut Solver, clauses: &[Vec<Lit>], assumptions: &[Lit]) -> bool {
    match solver.solve(assumptions, &mut NoTheory, &mut Budget::unlimited()) {
        Outcome::Sat => {
            let is_true = |lit: &Lit| solver.value(*lit) == Some(true);
            for clause in clauses {
                assert!(clause.iter().any(is_true), "the model breaks {clause:?}");
            }
            assert!(assumptions.iter().all(is_true), "the model breaks an assumption");
            true
        }
        Outcome::Unsat => {
            let failed = solver.failed();
            assert!(failed.iter().all(|lit| assumptions.contains(lit)), "wrong core {failed:?}");
            match solver.failed_clause() {
                Some(id) => check_proof(solver, clauses, id),
                None => assert!(failed.len() == 2 && failed[0] == !failed[1], "{failed:?}"),
            }
            false
        }
        Outcome::Unknown(stop) => panic!("stopped without a limit: {stop:?}"),
    }
}

fn check_proof(solver: &Solver, clauses: &[Vec<Lit>], id: u32) {
    let numbers = |lits: &[Lit]| lits.iter().map(|lit| lit.to_dimacs()).collect::<Vec<i64>>();
    let mut lrat = Vec::new();
    solver.proof().unwrap().write_lrat(id, &mut lrat).unwrap();
    let inputs: Vec<Vec<i64>> = clauses.iter().map(|clause| numbers(clause)).collect();
    let expected = numbers(&solver.failed().iter().map(|&lit| !lit).collect::<Vec<_>>());
    if lrat.is_empty() {
        assert!(inputs.contains(&expected), "{expected:?} was neither given nor derived");
        return;
    }
    let derived = check_lrat(&inputs, std::str::from_utf8(&lrat).unwrap()).unwrap();
    assert_eq!(derived, expected);
}

/// Try all values. The slowest and most reliable way.
fn has_model(num_vars: usize, clauses: &[Vec<Lit>], assumptions: &[Lit]) -> bool {
    (0..1_u32 << num_vars).any(|model| {
        let is_true = |lit: &Lit| (model >> lit.var().index() & 1 == 1) == lit.is_positive();
        clauses.iter().all(|clause| clause.iter().any(is_true)) && assumptions.iter().all(is_true)
    })
}

#[test]
fn small_formulas_agree_with_trying_everything() {
    let mut random = Random(1);
    for _ in 0..3000 {
        let num_vars = 1 + random.below(9);
        let mut solver = solver_with(num_vars, &mut random);
        let mut clauses = Vec::new();
        for _ in 0..6 {
            for _ in 0..random.below(2 + num_vars) {
                clauses.push(random.clause(num_vars, 4));
                solver.add_clause(clauses.last().unwrap());
            }
            let assumptions: Vec<Lit> =
                (0..random.below(4)).map(|_| random.lit(num_vars)).collect();
            let answer = check(&mut solver, &clauses, &assumptions);
            assert_eq!(answer, has_model(num_vars, &clauses, &assumptions), "{clauses:?}");
        }
    }
}

#[test]
fn hard_random_formulas_have_right_answers() {
    let mut random = Random(7);
    let (mut sat, mut unsat) = (0, 0);
    for _ in 0..30 {
        let num_vars = 100 + random.below(60);
        let mut solver = solver_with(num_vars, &mut random);
        let mut clauses = Vec::new();
        for _ in 0..num_vars * 425 / 100 {
            let mut clause: Vec<Lit> = Vec::new();
            while clause.len() < 3 {
                let lit = random.lit(num_vars);
                if clause.iter().all(|other| other.var() != lit.var()) {
                    clause.push(lit);
                }
            }
            solver.add_clause(&clause);
            clauses.push(clause);
        }
        match check(&mut solver, &clauses, &[]) {
            true => sat += 1,
            false => unsat += 1,
        }
    }
    assert!(sat >= 5 && unsat >= 5, "a lopsided test: {sat} sat, {unsat} unsat");
}

#[test]
fn a_long_session_keeps_its_answers_right() {
    let mut random = Random(3);
    for _ in 0..10 {
        let num_vars = 60;
        let mut solver = solver_with(num_vars, &mut random);
        let mut clauses = Vec::new();
        for _ in 0..60 {
            for _ in 0..4 {
                let clause: Vec<Lit> = (0..3).map(|_| random.lit(num_vars)).collect();
                solver.add_clause(&clause);
                clauses.push(clause);
            }
            let assumptions: Vec<Lit> =
                (0..random.below(12)).map(|_| random.lit(num_vars)).collect();
            check(&mut solver, &clauses, &assumptions);
        }
    }
}

/// With hundreds of levels, the search goes back a little at a time, and what it learned on
/// the way must not get lost.
#[test]
fn far_jumps_lose_nothing() {
    let mut random = Random(11);
    for _ in 0..40 {
        let mut solver = solver_with(NUM_FREE + 40, &mut random);
        solver.eliminate_after(1 << 40);
        let mut clauses = Vec::new();
        // It ends early if the clauses contradict each other.
        let _ = (0..25).all(|_| {
            clauses.extend((0..8).map(|_| crowded_clause(&mut random)));
            // In this order, because a proof names them by their numbers.
            let new = &clauses[clauses.len() - 8..];
            new.iter().for_each(|clause| _ = solver.add_clause(clause));
            check(&mut solver, &clauses, &[])
        });
    }
}

const NUM_FREE: usize = 300;

/// Most of these clauses are about few variables. The others fill the levels between them.
fn crowded_clause(random: &mut Random) -> Vec<Lit> {
    let crowded =
        |random: &mut Random| Lit::new(Var::new(NUM_FREE + random.below(40)), random.below(2) == 0);
    match random.below(6) {
        0 => vec![crowded(random), random.lit(NUM_FREE)],
        _ => (0..3).map(|_| crowded(random)).collect(),
    }
}
