//! Running the commands of an SMT-LIB script.

use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};
use std::thread;
use std::time::Duration;

use zorn_horn::Outcome;
use zorn_opt::{Goal, Optimizer, Optimum, Priority};
use zorn_smtlib::{
    Command, Error, Reader, Script, Written, show_model, show_predicates, show_term, show_value,
};
use zorn_solver::{Answer, Limits, Reason, Solver};
use zorn_term::{Evaluator, Model, Rational, Sort, Term, Value, quoted};

/// What a script can set with `set-option`.
#[derive(Clone)]
pub(crate) struct Settings {
    pub(crate) limits: Limits,
    priority: Priority,
    prints_success: bool,
    /// Whether to use as many threads as there are processors, and how many at most.
    is_parallel: bool,
    most_threads: usize,
    /// Whether assertions with a name can be part of an unsat core. That has a price:
    /// they can't be used to simplify the others.
    tracks_names: bool,
    /// Every option as it was written.
    written: BTreeMap<String, String>,
}

impl Default for Settings {
    fn default() -> Settings {
        let written = [
            ("diagnostic-output-channel", "\"stderr\""),
            ("global-declarations", "false"),
            ("interactive-mode", "true"),
            ("opt.priority", "lex"),
            ("parallel.enable", "false"),
            ("parallel.threads.max", "10000"),
            ("print-success", "false"),
            ("produce-assertions", "true"),
            ("produce-assignments", "true"),
            ("produce-models", "true"),
            ("produce-proofs", "true"),
            ("produce-unsat-assumptions", "true"),
            ("produce-unsat-cores", "false"),
            ("regular-output-channel", "\"stdout\""),
            ("reproducible-resource-limit", "0"),
            ("rlimit", "0"),
            ("sat.threads", "1"),
            ("smt.threads", "1"),
            ("threads", "1"),
            ("timeout", "0"),
        ];
        Settings {
            limits: Limits::default(),
            priority: Priority::default(),
            prints_success: false,
            is_parallel: false,
            most_threads: 10_000,
            tracks_names: false,
            written: written.map(|(name, value)| (name.into(), value.into())).into(),
        }
    }
}

impl Settings {
    /// Set an option. The names are those of SMT-LIB, and some of Z3.
    pub(crate) fn set(&mut self, name: &str, value: &str) -> Result<(), String> {
        let Some(old) = self.written.get(name) else {
            return Err(format!("the option {name} isn't supported"));
        };
        let is_on = || match value {
            "true" => Ok(true),
            "false" => Ok(false),
            _ => Err(format!("{name} is true or false, not {value}")),
        };
        // Z3 writes no limit as the largest number, and SMT-LIB as 0.
        let limit = || match value.parse::<u64>() {
            Ok(number) => Ok(Some(number).filter(|number| !matches!(number, 0 | 0xFFFF_FFFF))),
            Err(_) => Err(format!("{name} is a number, not {value}")),
        };
        match name {
            "opt.priority" => self.priority = read_priority(value)?,
            "threads" | "smt.threads" | "sat.threads" => {
                self.limits.threads = Some(read_threads(name, value)?);
            }
            "parallel.threads.max" => self.most_threads = read_threads(name, value)?,
            "parallel.enable" => self.is_parallel = is_on()?,
            "print-success" => self.prints_success = is_on()?,
            "produce-unsat-cores" => self.tracks_names = is_on()?,
            "reproducible-resource-limit" | "rlimit" => self.limits.steps = limit()?,
            "timeout" => self.limits.time = limit()?.map(Duration::from_millis),
            "diagnostic-output-channel" | "regular-output-channel" => {
                if old != value {
                    return Err(format!("{name} can only be {old}"));
                }
            }
            // Scripts can always ask for these things, so there is nothing to switch on.
            _ => _ = is_on()?,
        }
        if name.starts_with("parallel.") {
            let all = thread::available_parallelism().map_or(1, usize::from);
            self.limits.threads = self.is_parallel.then(|| all.min(self.most_threads));
        }
        self.written.insert(name.into(), value.into());
        Ok(())
    }
}

fn read_priority(value: &str) -> Result<Priority, String> {
    match value {
        "lex" => Ok(Priority::Lexicographic),
        "box" => Ok(Priority::Box),
        "pareto" => Ok(Priority::Pareto),
        _ => Err(format!("opt.priority is lex, box or pareto, not {value}")),
    }
}

fn read_threads(name: &str, value: &str) -> Result<usize, String> {
    let count = value.parse().ok().filter(|&count| count > 0);
    count.ok_or_else(|| format!("{name} is a number of threads, not {value}"))
}

/// The last answer, until something changes the question.
enum Last {
    None,
    Sat,
    Unsat,
    Unknown(String),
}

/// Runs one script.
pub(crate) struct Session<W> {
    /// The name of the script, for errors.
    file: String,
    out: W,
    script: Script,
    solver: Solver,
    optimizer: Optimizer,
    /// How the script wrote the terms that it wants to be large or small.
    goals: BTreeMap<Term, String>,
    /// Whether the assertions are Horn clauses, and the question is what their predicates mean.
    is_horn: bool,
    /// What the last question about Horn clauses found.
    outcome: Option<Outcome>,
    /// The settings from the command line. A reset goes back to them.
    initial: Settings,
    settings: Settings,
    last: Last,
    /// The assumptions of the last question.
    assumptions: Vec<Written>,
    /// The names of tracked assertions, with the numbers of these.
    names: Vec<(usize, String)>,
}

impl<W: Write> Session<W> {
    pub(crate) fn new(file: String, settings: Settings, out: W) -> Session<W> {
        Session {
            file,
            out,
            script: Script::new(),
            solver: Solver::new(),
            optimizer: Optimizer::default(),
            goals: BTreeMap::new(),
            is_horn: false,
            outcome: None,
            initial: settings.clone(),
            settings,
            last: Last::None,
            assumptions: Vec::new(),
            names: Vec::new(),
        }
    }

    /// Run all commands. An error doesn't stop the script, but the result tells
    /// whether there was none.
    pub(crate) fn run(&mut self, input: impl BufRead) -> io::Result<bool> {
        let mut reader = Reader::new(input);
        let mut is_fine = true;
        while let Some(chunk) = reader.next_chunk()? {
            let reply = match self.script.command(self.solver.terms_mut(), &chunk) {
                Ok(Command::Exit) => break,
                Ok(command) => self.execute(command).map_err(|message| chunk.error(message)),
                Err(error) => Err(error),
            };
            match reply {
                Ok(Some(reply)) => writeln!(self.out, "{reply}")?,
                Ok(None) if self.settings.prints_success => writeln!(self.out, "success")?,
                Ok(None) => {}
                Err(error) => {
                    is_fine = false;
                    writeln!(self.out, "(error {})", string(&self.place(&error)))?;
                }
            }
            if self.script.refused().is_some() && !matches!(self.last, Last::Unknown(_)) {
                self.last = Last::None;
            }
        }
        Ok(is_fine)
    }

    fn place(&self, error: &Error) -> String {
        format!("{}:{error}", self.file)
    }

    /// Run one command. Returns what it has to say, if anything.
    fn execute(&mut self, command: Command) -> Result<Option<String>, String> {
        match command {
            Command::Declare(_) | Command::Done | Command::Exit => {}
            Command::SetLogic(name) => self.is_horn = name == "HORN",
            Command::SetOption { name, value } => {
                if name == "produce-unsat-cores" && self.solver.assertions().len() > 0 {
                    return Err(format!("{name} has to be set before the first assertion"));
                }
                self.settings.set(&name, &value)?;
                self.optimizer.set_priority(self.settings.priority);
            }
            Command::Assert { .. }
            | Command::Push(_)
            | Command::Pop(_)
            | Command::Reset
            | Command::ResetAssertions => self.change(command),
            Command::Maximize(written) => self.add_goal(written, Goal::Maximize)?,
            Command::Minimize(written) => self.add_goal(written, Goal::Minimize)?,
            Command::AssertSoft { formula, weight, name } => {
                self.last = Last::None;
                self.optimizer.add_soft(self.solver.terms(), formula, weight, &name)?;
            }
            _ => return self.reply(command).map(Some),
        }
        Ok(None)
    }

    fn add_goal(&mut self, written: Written, goal: fn(Term) -> Goal) -> Result<(), String> {
        self.last = Last::None;
        self.optimizer.add(self.solver.terms(), goal(written.term))?;
        self.goals.insert(written.term, written.text);
        Ok(())
    }

    /// Reply to a command that asks for something.
    fn reply(&mut self, command: Command) -> Result<String, String> {
        let terms = self.solver.terms();
        Ok(match command {
            Command::CheckSat => self.check(Vec::new()),
            Command::CheckSatAssuming(assumptions) => self.check(assumptions),
            Command::Echo(text) => text.replace("\"\"", "\""),
            Command::Eval(term) => self.show_values(&[term])?.remove(0),
            Command::GetAssertions => {
                list("\n ", self.solver.assertions().map(|formula| show_term(terms, formula)))
            }
            Command::GetAssignment => self.assignment()?,
            Command::GetInfo(name) => self.info(&name),
            Command::GetModel if self.is_horn => self.predicates()?,
            Command::GetModel => show_model(terms, self.model()?, self.script.functions()),
            Command::GetObjectives => self.objectives()?,
            Command::GetOption(name) => {
                self.settings.written.get(&name).map_or("unsupported", |value| value).to_string()
            }
            Command::GetProof => self.proof()?,
            Command::GetUnsatAssumptions => {
                let core = &self.core()?.assumptions;
                list(" ", core.iter().map(|&place| self.assumptions[place].text.clone()))
            }
            Command::GetUnsatCore => self.named_core()?,
            Command::GetValue(asked) => {
                let asked_terms: Vec<Term> = asked.iter().map(|written| written.term).collect();
                let pairs = asked.iter().zip(self.show_values(&asked_terms)?);
                list("\n ", pairs.map(|(written, value)| format!("({} {value})", written.text)))
            }
            Command::Simplify(term) => {
                let simple = self.solver.simplify(term);
                show_term(self.solver.terms(), simple)
            }
            _ => unreachable!("these commands don't ask for anything"),
        })
    }

    /// Run a command that changes what the next question is about.
    fn change(&mut self, command: Command) {
        self.last = Last::None;
        self.optimizer.changed();
        match command {
            Command::Assert { formula, name: Some(name) } if self.settings.tracks_names => {
                let number = self.solver.assert_tracked(formula);
                self.names.push((number, name));
            }
            Command::Assert { formula, .. } => self.solver.assert(formula),
            Command::Push(levels) => (0..levels).for_each(|_| {
                self.solver.push();
                self.optimizer.push();
            }),
            Command::Pop(levels) => {
                self.solver.pop(levels);
                self.optimizer.pop(levels);
                let left = self.solver.assertions().len();
                self.names.retain(|&(number, _)| number < left);
            }
            Command::Reset => {
                self.solver = Solver::new();
                self.settings = self.initial.clone();
                self.is_horn = false;
                self.forget_goals();
            }
            Command::ResetAssertions => {
                self.solver.clear();
                self.forget_goals();
            }
            _ => unreachable!("the caller knows these commands"),
        }
    }

    fn forget_goals(&mut self) {
        self.names.clear();
        self.goals.clear();
        self.optimizer = Optimizer::default();
        self.optimizer.set_priority(self.settings.priority);
    }

    fn check(&mut self, assumptions: Vec<Written>) -> String {
        let terms: Vec<Term> = assumptions.iter().map(|written| written.term).collect();
        self.assumptions = assumptions;
        // Without a command that was refused, any answer could be wrong.
        let (last, reply) = if let Some(error) = self.script.refused() {
            (Last::Unknown(self.place(error)), "unknown")
        } else {
            let limits = &self.settings.limits;
            let answer = match self.optimizer.goals() {
                _ if self.is_horn => self.check_clauses(&terms),
                [] => self.solver.check(&terms, limits),
                _ => self.optimizer.check(&mut self.solver, &terms, limits),
            };
            match answer {
                // This has no core, because it isn't about the assertions alone.
                Answer::Unsat if self.optimizer.has_given_all() => (Last::None, "unsat"),
                Answer::Sat => (Last::Sat, "sat"),
                Answer::Unsat => (Last::Unsat, "unsat"),
                Answer::Unknown(reason) => (Last::Unknown(reason.to_string()), "unknown"),
            }
        };
        self.last = last;
        reply.to_string()
    }

    /// Is there a meaning for the unknown predicates that makes all clauses true?
    fn check_clauses(&mut self, assumptions: &[Term]) -> Answer {
        if !assumptions.is_empty() || !self.optimizer.goals().is_empty() {
            let what = "a question about Horn clauses with assumptions or goals";
            return Answer::Unknown(Reason::Unsupported(what.into()));
        }
        let outcome = zorn_horn::solve(&mut self.solver, &self.settings.limits);
        let answer = match &outcome {
            Ok(Outcome::Sat(_)) => Answer::Sat,
            Ok(Outcome::Unsat(_)) => Answer::Unsat,
            Err(reason) => Answer::Unknown(reason.clone()),
        };
        self.outcome = outcome.ok();
        answer
    }

    /// What the unknown predicates of Horn clauses mean.
    fn predicates(&mut self) -> Result<String, String> {
        let (Last::Sat, Some(Outcome::Sat(invariants))) = (&self.last, &self.outcome) else {
            return Err(NO_MODEL.into());
        };
        let definitions = invariants.definitions(&mut self.solver, &self.settings.limits);
        let definitions = definitions.map_err(|reason| reason.to_string())?;
        let meanings = definitions.iter().map(|one| (one.function, one.body)).collect();
        Ok(show_predicates(self.solver.terms(), &meanings, self.script.functions()))
    }

    fn model(&self) -> Result<&Model, String> {
        if self.is_horn {
            return Err("the values of terms aren't supported for Horn clauses".into());
        }
        let model = match self.optimizer.goals() {
            [] => self.solver.model(),
            _ => self.optimizer.model(),
        };
        match (&self.last, model) {
            (Last::Sat, Some(model)) => Ok(model),
            _ => Err(NO_MODEL.into()),
        }
    }

    /// The optima as Z3 shows them.
    fn objectives(&self) -> Result<String, String> {
        if !matches!(self.last, Last::Sat) {
            return Err("there are no optima, because the last answer isn't sat".into());
        }
        let pairs = self.optimizer.goals().iter().zip(self.optimizer.optima());
        let lines = pairs.map(|(goal, optimum)| {
            let name = match goal {
                Goal::Maximize(term) | Goal::Minimize(term) => self.goals[term].clone(),
                Goal::Soft(name) if name.is_empty() => String::new(),
                Goal::Soft(name) => quoted(name).to_string(),
            };
            format!(" ({name} {})\n", self.show_optimum(optimum))
        });
        Ok(format!("(objectives\n{})", lines.collect::<String>()))
    }

    fn show_optimum(&self, optimum: &Optimum) -> String {
        let show = |sort, number: &Rational| {
            show_value(self.solver.terms(), sort, &Value::Number(number.clone()))
        };
        let near = |number: &Rational, step: &str| match number.is_zero() {
            true => step.to_string(),
            false => format!("(+ {} {step})", show(Sort::REAL, number)),
        };
        match optimum {
            Optimum::Bits(bits) => bits.to_biguint().to_string(),
            Optimum::Number(number) if number.is_integer() => show(Sort::INT, number),
            Optimum::Number(number) => show(Sort::REAL, number),
            Optimum::Below(number) => near(number, "(* (- 1.0) epsilon)"),
            Optimum::Above(number) => near(number, "epsilon"),
            Optimum::Infinity => "oo".into(),
            Optimum::MinusInfinity => "(* (- 1) oo)".into(),
        }
    }

    fn core(&self) -> Result<&zorn_solver::Core, String> {
        if self.is_horn {
            return Err("an unsat core of Horn clauses isn't supported".into());
        }
        match self.last {
            Last::Unsat => Ok(self.solver.core()),
            _ => Err("there is no core, because the last answer isn't unsat".into()),
        }
    }

    /// The names of the assertions in the core.
    fn named_core(&self) -> Result<String, String> {
        if !self.settings.tracks_names {
            return Err("produce-unsat-cores has to be true for this".into());
        }
        let core = &self.core()?.assertions;
        let needed = self.names.iter().filter(|(number, _)| core.contains(number));
        Ok(list(" ", needed.map(|(_, name)| quoted(name).to_string())))
    }

    fn proof(&mut self) -> Result<String, String> {
        if !matches!(self.last, Last::Unsat) {
            return Err("there is no proof, because the last answer isn't unsat".into());
        }
        let assumptions: Vec<Term> = self.assumptions.iter().map(|written| written.term).collect();
        let limits = &self.settings.limits;
        let proof = match &self.outcome {
            Some(Outcome::Unsat(instances)) if self.is_horn => {
                zorn_horn::prove(&mut self.solver, instances, limits)
            }
            _ => self.solver.prove(&assumptions, limits),
        };
        Ok(proof.map_err(|reason| reason.to_string())?.show(self.solver.terms()))
    }

    /// The values of the formulas that have a name.
    fn assignment(&mut self) -> Result<String, String> {
        let named = self.script.named().iter();
        let (names, formulas): (Vec<String>, Vec<Term>) = named
            .filter(|(_, term)| self.solver.terms().is_bool(*term))
            .map(|(name, term)| (quoted(name).to_string(), *term))
            .unzip();
        let pairs = names.into_iter().zip(self.show_values(&formulas)?);
        Ok(list(" ", pairs.map(|(name, value)| format!("({name} {value})"))))
    }

    /// The values of some terms in the model.
    fn show_values(&mut self, asked: &[Term]) -> Result<Vec<String>, String> {
        let mut quantifiers = Vec::new();
        if !self.solver.terms().quantifiers_in(asked).is_empty() {
            let model = self.model()?.clone();
            let found = self.solver.work_out(&model, asked, &self.settings.limits);
            quantifiers = found.map_err(|reason| reason.to_string())?;
        }
        let terms = self.solver.terms();
        let mut values = Evaluator::new(terms, self.model()?);
        for (quantifier, is_true) in quantifiers {
            values.set(quantifier, Value::Bool(is_true));
        }
        let mut show = |&term| show_value(terms, terms.sort(term), &values.value(term));
        Ok(asked.iter().map(&mut show).collect())
    }

    fn info(&self, name: &str) -> String {
        let value = match (name, &self.last) {
            ("all-statistics", _) => return self.statistics(),
            ("assertion-stack-levels", _) => self.solver.num_levels().to_string(),
            ("authors", _) => string(env!("CARGO_PKG_AUTHORS")),
            ("error-behavior", _) => "continued-execution".into(),
            ("name", _) => string("Zorn"),
            ("reason-unknown", Last::Unknown(reason)) => string(reason),
            ("version", _) => string(env!("CARGO_PKG_VERSION")),
            _ => return "unsupported".into(),
        };
        format!("(:{name} {value})")
    }

    pub(crate) fn statistics(&self) -> String {
        let numbers = self.solver.statistics();
        list("\n ", numbers.into_iter().map(|(name, number)| format!(":{name} {number}")))
    }
}

const NO_MODEL: &str = "there is no model, because the last answer isn't sat";

/// Text as a string of SMT-LIB, which writes a quotation mark twice.
fn string(text: &str) -> String {
    format!("\"{}\"", text.replace('"', "\"\""))
}

fn list(separator: &str, items: impl Iterator<Item = String>) -> String {
    format!("({})", items.collect::<Vec<_>>().join(separator))
}
