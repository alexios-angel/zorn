//! The `zorn-check` command: checks what `zorn` printed for a script.

use std::fs;
use std::process::ExitCode;

use clap::Parser;
use zorn_check::replay::{Checked, check_replies};

/// Checks the models and the proofs in what zorn printed for a script.
#[derive(Parser)]
#[command(version)]
struct Arguments {
    /// The SMT-LIB script
    script: String,
    /// What zorn printed for it
    replies: String,
}

fn main() -> ExitCode {
    let Arguments { script, replies } = Arguments::parse();
    match check(&script, &replies) {
        Ok(checked) => {
            println!("{checked}");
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
