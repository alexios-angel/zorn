//! Solving a formula in the DIMACS format, with the output of the SAT
//! competition.

use std::fs::File;
use std::io::{BufRead, BufWriter, Write};
use std::process::ExitCode;
use std::sync::Arc;
use std::time::Instant;

use zorn_sat::{Lit, NoTheory, Outcome, Solver, parse_dimacs};
use zorn_solver::{Limits, Reason};

/// The exit codes that all SAT solvers use.
const SAT: u8 = 10;
const UNSAT: u8 = 20;

pub(crate) fn run(
    name: &str,
    mut input: impl BufRead,
    proof: Option<&str>,
    limits: Limits,
) -> Result<ExitCode, String> {
    let mut text = String::new();
    input.read_to_string(&mut text).map_err(|error| format!("{name}: {error}"))?;
    let cnf = parse_dimacs(&text).map_err(|error| format!("{name}: {error}"))?;
    drop(text);
    let mut solver = Solver::new();
    if proof.is_some() {
        solver.record_proof();
    }
    let vars: Vec<_> = (0..cnf.num_vars).map(|_| solver.new_var()).collect();
    for clause in &cnf.clauses {
        solver.add_clause(clause);
    }
    let start = Instant::now();
    let outcome = solver.solve(&[], &mut NoTheory, &mut limits.budget(Arc::default()));
    println!("c {:?}", solver.statistics());
    println!("c {:.2} seconds", start.elapsed().as_secs_f64());
    match outcome {
        Outcome::Sat => {
            println!("s SATISFIABLE");
            print!("v");
            for var in vars {
                let value = solver.value(var.positive()).unwrap_or(false);
                print!(" {}", Lit::new(var, value).to_dimacs());
            }
            println!(" 0");
            Ok(SAT.into())
        }
        Outcome::Unsat => {
            println!("s UNSATISFIABLE");
            if let Some(path) = proof {
                write_proof(&solver, path).map_err(|error| format!("{path}: {error}"))?;
            }
            Ok(UNSAT.into())
        }
        Outcome::Unknown(stop) => {
            println!("c {}\ns UNKNOWN", Reason::Stopped(stop));
            Ok(ExitCode::SUCCESS)
        }
    }
}

fn write_proof(solver: &Solver, path: &str) -> std::io::Result<()> {
    let mut out = BufWriter::new(File::create(path)?);
    if let (Some(proof), Some(last)) = (solver.proof(), solver.failed_clause()) {
        proof.write_lrat(last, &mut out)?;
    }
    out.flush()
}
