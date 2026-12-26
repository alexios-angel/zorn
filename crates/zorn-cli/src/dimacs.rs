//! Solving a formula in the DIMACS format, with the output of the SAT
//! competition.

use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::process::ExitCode;
use std::time::Instant;

use zorn_sat::{Budget, NoTheory, Outcome, Solver, parse_dimacs};

/// The exit codes that all SAT solvers use.
const SAT: u8 = 10;
const UNSAT: u8 = 20;

pub(crate) fn run(args: &[String]) -> Result<ExitCode, String> {
    let (file, proof) = match args {
        [file] => (file, None),
        [file, proof] => (file, Some(proof)),
        _ => return Err("usage: zorn FILE.cnf [PROOF.lrat]".into()),
    };
    let text = fs::read_to_string(file).map_err(|error| format!("{file}: {error}"))?;
    let cnf = parse_dimacs(&text).map_err(|error| format!("{file}: {error}"))?;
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
    let outcome = solver.solve(&[], &mut NoTheory, &mut Budget::unlimited());
    println!("c {:?}", solver.statistics());
    println!("c {:.2} seconds", start.elapsed().as_secs_f64());
    match outcome {
        Outcome::Sat => {
            println!("s SATISFIABLE");
            print!("v");
            for var in vars {
                let value = solver.value(var.positive()).unwrap_or(false);
                print!(" {}", zorn_sat::Lit::new(var, value).to_dimacs());
            }
            println!(" 0");
            Ok(SAT.into())
        }
        Outcome::Unsat => {
            println!("s UNSATISFIABLE");
            if let (Some(path), Some(last)) = (proof, solver.failed_clause()) {
                let file = File::create(path).map_err(|error| format!("{path}: {error}"))?;
                let mut out = BufWriter::new(file);
                let proof = solver.proof().expect("recorded");
                (proof.write_lrat(last, &mut out).and_then(|()| out.flush()))
                    .map_err(|error| format!("{path}: {error}"))?;
            }
            Ok(UNSAT.into())
        }
        Outcome::Unknown(stop) => {
            println!("c {stop:?}\ns UNKNOWN");
            Ok(ExitCode::SUCCESS)
        }
    }
}
