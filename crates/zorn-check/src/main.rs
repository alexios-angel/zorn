//! The `zorn-check` command: checks what `zorn` printed for a script.

use std::fs;
use std::process::ExitCode;

use zorn_check::replay::{Checked, check_replies};

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [script, replies] = &args[..] else {
        eprintln!(
            "usage: zorn-check SCRIPT REPLIES\n\nREPLIES is what zorn printed for the script."
        );
        return ExitCode::FAILURE;
    };
    match check(script, replies) {
        Ok(Checked { answers: [sat, unsat, unknown], models, proofs, refused }) => {
            println!("{sat} sat, {unsat} unsat, {unknown} unknown");
            println!(
                "{models} right models, {proofs} right proofs, {refused} proofs refused by zorn"
            );
            ExitCode::SUCCESS
        }
        Err(error) => {
            println!("{script}: {error}");
            ExitCode::FAILURE
        }
    }
}

/// Check the replies in one file to the script in another one.
fn check(script: &str, replies: &str) -> Result<Checked, String> {
    let read = |path: &str| fs::read_to_string(path).map_err(|error| format!("{path}: {error}"));
    check_replies(&read(script)?, &read(replies)?)
}
