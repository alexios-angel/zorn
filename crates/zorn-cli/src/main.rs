//! The `zorn` command. Its options are those of Z3, so that it can take its place.

mod dimacs;
mod script;

use std::ffi::OsString;
use std::fs::File;
use std::io::{self, BufRead, BufReader, Write};
use std::path::Path;
use std::process::{self, ExitCode};
use std::thread;
use std::time::Duration;

use clap::error::ErrorKind;
use clap::{CommandFactory, Parser};
use script::{Session, Settings};

/// Solves the questions of an SMT-LIB script, or a formula in the DIMACS format.
///
/// Options can also be written as for z3, such as -in and -memory:500.
#[derive(Parser)]
#[command(name = "zorn", version, display_name = "Zorn version", arg_required_else_help = true)]
struct Arguments {
    /// The file to read, and settings, as in (set-option :NAME VALUE)
    #[arg(value_name = "FILE|NAME=VALUE")]
    words: Vec<Word>,
    /// Read from standard input
    #[arg(long = "in")]
    is_stdin: bool,
    /// The input is a script, even if its name ends in .cnf
    #[arg(long = "smt2", conflicts_with = "is_dimacs")]
    is_script: bool,
    /// The input is in the DIMACS format, even if its name doesn't end in .cnf
    #[arg(long = "dimacs")]
    is_dimacs: bool,
    /// Write an LRAT proof, for a formula in the DIMACS format
    #[arg(long, value_name = "FILE")]
    proof: Option<String>,
    /// Stop after this time
    #[arg(short = 'T', value_name = "SECONDS", value_parser = amount)]
    seconds: Option<f64>,
    /// Give up on a question after this time
    #[arg(short = 't', value_name = "MILLISECONDS")]
    timeout: Option<u32>,
    /// Give up on a question when the solver's tables get this large
    #[arg(long, value_name = "MEGABYTES", value_parser = amount)]
    memory: Option<f64>,
    /// Print statistics at the end
    #[arg(long = "st")]
    prints_statistics: bool,
}

/// What an argument is if it isn't an option.
#[derive(Clone)]
enum Word {
    File(String),
    Setting(String, String),
}

impl From<String> for Word {
    fn from(word: String) -> Word {
        match word.split_once('=') {
            // The names of files can have this sign too.
            Some((name, value)) if !Path::new(&word).exists() => {
                Word::Setting(name.into(), value.into())
            }
            _ => Word::File(word),
        }
    }
}

fn amount(text: &str) -> Result<f64, &'static str> {
    let number = text.parse().ok().filter(|number| (0.0..1e9).contains(number));
    number.ok_or("this isn't a number that makes sense here")
}

/// Z3 writes `-name:value` for what clap knows as `--name=value`.
fn as_clap_writes_it(arg: OsString) -> OsString {
    let Some(option) = arg.to_str().and_then(|arg| arg.strip_prefix('-')) else { return arg };
    let (name, rest) = option.split_at(option.find([':', '=']).unwrap_or(option.len()));
    let dashes = if name.len() > 1 && !name.starts_with('-') { "--" } else { "-" };
    match (name, rest.strip_prefix(':')) {
        ("?", _) => "--help".into(),
        (_, Some(value)) => format!("{dashes}{name}={value}").into(),
        _ => format!("{dashes}{name}{rest}").into(),
    }
}

/// The settings and the file, or nothing instead of a file for standard input.
fn understand(args: &Arguments) -> Result<(Settings, Option<&str>), String> {
    let (mut settings, mut files) = (Settings::default(), Vec::new());
    for word in &args.words {
        match word {
            Word::File(name) => files.push(name.as_str()),
            Word::Setting(name, value) => settings.set(name, value)?,
        }
    }
    if let Some(milliseconds) = args.timeout {
        settings.set("timeout", &milliseconds.to_string())?;
    }
    settings.limits.bytes = args.memory.map(|megabytes| (megabytes * 1048576.0) as usize);
    match (&files[..], args.is_stdin) {
        ([file], false) => Ok((settings, Some(file))),
        ([], true) => Ok((settings, None)),
        _ => Err("give one file, or --in to read from standard input".into()),
    }
}

fn run(args: &Arguments, settings: Settings, file: Option<&str>) -> Result<ExitCode, String> {
    if let Some(seconds) = args.seconds {
        thread::spawn(move || {
            thread::sleep(Duration::from_secs_f64(seconds));
            println!("timeout");
            process::exit(0);
        });
    }
    let input: Box<dyn BufRead> = match file {
        Some(file) => {
            let input = File::open(file).map_err(|error| format!("{file}: {error}"))?;
            Box::new(BufReader::new(input))
        }
        None => Box::new(io::stdin().lock()),
    };
    let name = file.unwrap_or("stdin");
    if args.is_dimacs || (name.ends_with(".cnf") && !args.is_script) {
        return dimacs::run(name, input, args.proof.as_deref(), settings.limits);
    }
    if args.proof.is_some() {
        return Err("--proof is for formulas in the DIMACS format".into());
    }
    // The thread with the timeout has to print as well, so nobody keeps the lock.
    let mut session = Session::new(name.into(), settings, io::stdout());
    let is_fine = session.run(input).map_err(|error| format!("{name}: {error}"))?;
    if args.prints_statistics {
        println!("{}", session.statistics());
    }
    Ok(if is_fine { ExitCode::SUCCESS } else { ExitCode::FAILURE })
}

fn main() -> ExitCode {
    let args = Arguments::parse_from(std::env::args_os().map(as_clap_writes_it));
    let (settings, file) = understand(&args).unwrap_or_else(|message| {
        Arguments::command().error(ErrorKind::ValueValidation, message).exit()
    });
    run(&args, settings, file).unwrap_or_else(|message| {
        _ = writeln!(io::stderr(), "zorn: {message}");
        ExitCode::FAILURE
    })
}
