//! Going through a script together with the replies that Zorn printed for it.

use std::fmt;

use zorn_smtlib::{Chunk, Command, Reader, Script, Written};
use zorn_term::{Term, Terms};

use crate::model::check_model;
use crate::proof::check_proof;

/// A command that a question depends on.
pub(crate) struct Step {
    pub(crate) chunk: Chunk,
    /// The function or constant that the command declares.
    pub(crate) declared: Option<String>,
    /// The formula that it asserts.
    formula: Option<Term>,
}

impl Step {
    fn new(chunk: &Chunk) -> Step {
        Step { chunk: chunk.clone(), declared: None, formula: None }
    }

    /// An assumption of a question, as if the script had asserted it there.
    fn assume(question: &Chunk, assumption: &Written) -> Step {
        let place = question.error(String::new());
        let text = format!("(assert {})", assumption.text);
        let chunk = Chunk { text, line: place.line, column: place.column };
        Step { chunk, declared: None, formula: Some(assumption.term) }
    }
}

/// What was checked.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Checked {
    /// Answers that are `sat`, `unsat` and neither.
    pub answers: [usize; 3],
    /// Models that make every formula true.
    pub models: usize,
    /// Models with a quantifier that has too many values to try them all. No fault was found.
    pub open_models: usize,
    /// Proofs that there is no model.
    pub proofs: usize,
    /// Proofs that Zorn refused by name.
    pub refused: usize,
}

impl fmt::Display for Checked {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Checked { answers: [sat, unsat, unknown], models, open_models, proofs, refused } = self;
        writeln!(out, "{sat} sat, {unsat} unsat, {unknown} unknown")?;
        write!(out, "{models} right models, {open_models} open models, ")?;
        write!(out, "{proofs} right proofs, {refused} proofs refused by zorn")
    }
}

/// Check every reply of a script that can be checked. An error says what is wrong.
pub fn check_replies(script: &str, replies: &str) -> Result<Checked, String> {
    let (terms, replies) = (Terms::with_joined_numbers(), items(replies).collect());
    let mut replay = Replay { terms, replies, ..Replay::default() };
    replay.replies.reverse();
    let mut reader = Reader::new(script.as_bytes());
    while let Some(chunk) = reader.next_chunk().map_err(|error| error.to_string())? {
        replay.step(&chunk).map_err(|error| chunk.error(error).to_string())?;
    }
    match replay.replies.pop() {
        Some(reply) => Err(format!("nothing asked for this reply: {reply}")),
        None => Ok(replay.checked),
    }
}

#[derive(Default)]
struct Replay<'r> {
    terms: Terms,
    script: Script,
    steps: Vec<Step>,
    /// The number of steps at the start of each open level.
    levels: Vec<usize>,
    /// The assumptions of the last question, as assertions.
    assumptions: Vec<Step>,
    /// The last answer.
    answer: &'r str,
    /// The replies that are left, the next one last.
    replies: Vec<&'r str>,
    checked: Checked,
}

impl<'r> Replay<'r> {
    fn reply(&mut self) -> Result<&'r str, String> {
        self.replies.pop().ok_or_else(|| "a reply is missing".into())
    }

    fn step(&mut self, chunk: &Chunk) -> Result<(), String> {
        let command = self.script.command(&mut self.terms, chunk);
        match command.map_err(|error| error.message)? {
            Command::Declare(function) => {
                let name = self.terms.signature(function).name.to_string();
                self.steps.push(Step { declared: Some(name), ..Step::new(chunk) });
            }
            Command::Done => self.steps.push(Step::new(chunk)),
            Command::Assert { formula, .. } => {
                self.steps.push(Step { formula: Some(formula), ..Step::new(chunk) });
            }
            Command::Push(count) => (0..count).for_each(|_| self.levels.push(self.steps.len())),
            Command::Pop(count) => {
                let left = self.levels.len() - count;
                let num_steps = self.levels.get(left).copied();
                self.steps.truncate(num_steps.unwrap_or(self.steps.len()));
                self.levels.truncate(left);
            }
            Command::CheckSat => self.question(Vec::new())?,
            Command::CheckSatAssuming(assumptions) => {
                let steps = assumptions.iter().map(|assumption| Step::assume(chunk, assumption));
                self.question(steps.collect())?;
            }
            Command::GetModel => self.model()?,
            Command::GetProof => self.proof()?,
            Command::SetLogic(_) | Command::SetOption { .. } | Command::Exit => {}
            // The text of `echo` could look like any other reply.
            Command::Echo(_) | Command::Reset | Command::ResetAssertions => {
                return Err("a script with this command can't be checked".into());
            }
            // The other commands ask for something that isn't checked.
            _ => _ = self.reply()?,
        }
        Ok(())
    }

    /// Check a model. Without one, the reply is an error that Zorn was right to give.
    fn model(&mut self) -> Result<(), String> {
        let model = self.reply()?;
        if self.answer == "sat" {
            let num_steps = self.steps.len();
            self.steps.append(&mut self.assumptions);
            let checked = check_model(&self.steps, model);
            let is_certain = checked.map_err(|error| format!("wrong model: {error}"))?;
            self.steps.truncate(num_steps);
            match is_certain {
                true => self.checked.models += 1,
                false => self.checked.open_models += 1,
            }
        }
        Ok(())
    }

    /// Check a proof. After another answer, the reply is an error that Zorn was right to give.
    fn proof(&mut self) -> Result<(), String> {
        let proof = self.reply()?;
        if proof.starts_with("(error") && proof.contains("isn't supported") {
            self.checked.refused += 1;
        } else if self.answer == "unsat" {
            let steps = self.steps.iter().chain(&self.assumptions);
            let facts: Vec<Term> = steps.filter_map(|step| step.formula).collect();
            let checked = check_proof(&mut self.terms, self.script.clone(), &facts, proof);
            checked.map_err(|error| format!("wrong proof: {error}"))?;
            self.checked.proofs += 1;
        }
        Ok(())
    }

    fn question(&mut self, assumptions: Vec<Step>) -> Result<(), String> {
        self.assumptions = assumptions;
        self.answer = self.reply()?;
        let place = match self.answer {
            "sat" => 0,
            "unsat" => 1,
            "unknown" => 2,
            answer => return Err(format!("{answer} isn't an answer")),
        };
        self.checked.answers[place] += 1;
        Ok(())
    }
}

/// The parts of a list like `(a b (c d))`. Other texts have none.
pub(crate) fn inside(list: &str) -> Vec<&str> {
    let inner = list.strip_prefix('(').and_then(|list| list.strip_suffix(')'));
    inner.map_or(Vec::new(), |inner| items(inner).collect())
}

/// The words and lists that a text consists of, without looking into the lists.
/// Comments are left out.
pub(crate) fn items(text: &str) -> impl Iterator<Item = &str> {
    let mut rest = text;
    std::iter::from_fn(move || {
        rest = rest.trim_start();
        while rest.starts_with(';') {
            rest = rest.split_once('\n').map_or("", |(_, rest)| rest).trim_start();
        }
        let (mut depth, mut quote) = (0, None);
        let end = rest.char_indices().find_map(|(place, char)| {
            match (quote, char) {
                (Some(open), _) if open == char => quote = None,
                (Some(_), _) => return None,
                (None, ';') => quote = Some('\n'),
                (None, '"' | '|') => quote = Some(char),
                (None, '(') => depth += 1,
                (None, ')') => depth -= 1,
                (None, _) if depth == 0 && char.is_whitespace() => return Some(place),
                _ => return None,
            }
            (depth == 0 && char == ')').then_some(place + 1)
        });
        let item = &rest[..end.unwrap_or(rest.len())];
        rest = &rest[item.len()..];
        (!item.is_empty()).then_some(item)
    })
}
