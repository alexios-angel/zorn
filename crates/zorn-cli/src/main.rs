//! The `zorn` command.

mod dimacs;

use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match dimacs::run(&args) {
        Ok(code) => code,
        Err(message) => {
            eprintln!("zorn: {message}");
            ExitCode::FAILURE
        }
    }
}
