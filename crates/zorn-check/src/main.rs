//! The `zorn-check` command: checks what `zorn` printed for a script.

use std::fs;
use std::process::ExitCode;

use zorn_check::replay::check_replies;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [script, replies] = &args[..] else {
        eprintln!(
            "usage: zorn-check SCRIPT REPLIES\n\nREPLIES is what zorn printed for the script."
        );
        return ExitCode::FAILURE;
    };
    let read = |path: &str| fs::read_to_string(path).map_err(|error| format!("{path}: {error}"));
    let checked = read(script)
        .and_then(|script| Ok((script, read(replies)?)))
        .and_then(|(script, replies)| check_replies(&script, &replies));
    match checked {
        Ok(checked) => {
            println!("{checked:?}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            println!("{script}: {error}");
            ExitCode::FAILURE
        }
    }
}
