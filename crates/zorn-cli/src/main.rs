//! The `zorn` command. Its options are those of Z3, so that it can take its place.

mod dimacs;
mod script;

use std::fs::File;
use std::io::{self, BufRead, BufReader, Write};
use std::path::Path;
use std::process::{self, ExitCode};
use std::thread;
use std::time::Duration;

use script::{Session, Settings};

const USAGE: &str = "usage: zorn [OPTION...] FILE

Solves the questions of an SMT-LIB script, or a formula in the DIMACS format.

  -in                 read from standard input
  -smt2, -dimacs      the format; without this, a file is DIMACS if it ends in .cnf
  -proof:FILE         write an LRAT proof, for a formula in the DIMACS format
  -T:SECONDS          stop after this time
  -t:MILLISECONDS     give up on a question after this time
  -memory:MEGABYTES   give up on a question when the solver's tables get this large
  NAME=VALUE          set an option, as (set-option :NAME VALUE) does
  -st                 print statistics at the end
  -version            print the version
  -h                  print this help";

/// What the command line asks for.
#[derive(Default)]
struct Arguments {
    file: Option<String>,
    is_stdin: bool,
    is_dimacs: Option<bool>,
    proof: Option<String>,
    seconds: Option<f64>,
    settings: Settings,
    prints_statistics: bool,
}

/// The name and the value in `name=value`. The names of files can have this sign too.
fn as_setting(arg: &str) -> Option<(&str, &str)> {
    arg.split_once('=').filter(|_| !Path::new(arg).exists())
}

/// Read the arguments. If they ask for a text, that is the result instead.
fn parse(args: impl Iterator<Item = String>) -> Result<Arguments, String> {
    let mut parsed = Arguments::default();
    for arg in args {
        let number = |text: &str| {
            let number = text.parse::<f64>().ok().filter(|number| (0.0..1e9).contains(number));
            number.ok_or_else(|| format!("{arg}: {text} isn't a number that makes sense here"))
        };
        // Z3 takes two dashes as well.
        let option = arg.strip_prefix("--").or_else(|| arg.strip_prefix('-'));
        let Some(option) = option else {
            if let Some((name, value)) = as_setting(&arg) {
                parsed.settings.set(name, value)?;
            } else if parsed.file.replace(arg).is_some() {
                return Err("only one file can be read at a time".into());
            }
            continue;
        };
        match option.split_once(':').unwrap_or((option, "")) {
            ("in", "") => parsed.is_stdin = true,
            ("smt2", "") => parsed.is_dimacs = Some(false),
            ("dimacs", "") => parsed.is_dimacs = Some(true),
            ("st", "") => parsed.prints_statistics = true,
            ("proof", file) if !file.is_empty() => parsed.proof = Some(file.into()),
            ("T", seconds) => parsed.seconds = Some(number(seconds)?),
            ("t", milliseconds) => parsed.settings.set("timeout", milliseconds)?,
            ("memory", megabytes) => {
                parsed.settings.limits.bytes = Some((number(megabytes)? * 1048576.0) as usize);
            }
            _ => return Err(format!("the option {arg} isn't supported")),
        }
    }
    Ok(parsed)
}

fn run(args: Arguments) -> Result<ExitCode, String> {
    if let Some(seconds) = args.seconds {
        thread::spawn(move || {
            thread::sleep(Duration::from_secs_f64(seconds));
            println!("timeout");
            process::exit(0);
        });
    }
    let (name, input): (String, Box<dyn BufRead>) = match args.file {
        Some(_) if args.is_stdin => return Err("give either a file or -in".into()),
        Some(file) => {
            let input = File::open(&file).map_err(|error| format!("{file}: {error}"))?;
            (file, Box::new(BufReader::new(input)))
        }
        None if args.is_stdin => ("stdin".into(), Box::new(io::stdin().lock())),
        None => return Err(format!("there is no file\n\n{USAGE}")),
    };
    if args.is_dimacs.unwrap_or(name.ends_with(".cnf")) {
        return dimacs::run(&name, input, args.proof.as_deref(), args.settings.limits);
    }
    if args.proof.is_some() {
        return Err("-proof is for formulas in the DIMACS format".into());
    }
    // The thread with the timeout has to print as well, so nobody keeps the lock.
    let mut session = Session::new(name.clone(), args.settings, io::stdout());
    let is_fine = session.run(input).map_err(|error| format!("{name}: {error}"))?;
    if args.prints_statistics {
        println!("{}", session.statistics());
    }
    Ok(if is_fine { ExitCode::SUCCESS } else { ExitCode::FAILURE })
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let is_asked = |names: [&str; 3]| args.iter().any(|arg| names.contains(&arg.as_str()));
    if is_asked(["-h", "-?", "--help"]) {
        println!("{USAGE}");
        return ExitCode::SUCCESS;
    }
    if is_asked(["-version", "--version", "-V"]) {
        println!("Zorn version {}", env!("CARGO_PKG_VERSION"));
        return ExitCode::SUCCESS;
    }
    parse(args.into_iter()).and_then(run).unwrap_or_else(|message| {
        _ = writeln!(io::stderr(), "zorn: {message}");
        ExitCode::FAILURE
    })
}
