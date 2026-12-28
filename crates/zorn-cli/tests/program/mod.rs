//! Running the program, for all tests.

use std::io::{ErrorKind, Write};
use std::process::{Command, Stdio};

/// What the program prints for this input, and its exit code.
pub fn run(args: &[&str], input: &str) -> (String, i32) {
    let mut program = Command::new(env!("CARGO_BIN_EXE_zorn"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let sent = program.stdin.take().unwrap().write_all(input.as_bytes());
    if let Err(error) = sent {
        // The program refused its arguments, and ended without reading this.
        assert_eq!(error.kind(), ErrorKind::BrokenPipe, "{error}");
    }
    let output = program.wait_with_output().unwrap();
    (String::from_utf8(output.stdout).unwrap(), output.status.code().unwrap())
}
