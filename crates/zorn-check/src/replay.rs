//! Going through a script together with the replies that Zorn printed for it.

use zorn_smtlib::{Chunk, Command, Reader, Script};
use zorn_term::Terms;

use crate::model::check_model;

/// A command that a question depends on.
pub(crate) struct Step {
    pub(crate) chunk: Chunk,
    /// The function or constant that the command declares.
    pub(crate) declared: Option<String>,
}

/// What was checked.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Checked {
    /// Answers that are `sat`, `unsat` and neither.
    pub answers: [usize; 3],
    /// Models that make every formula true.
    pub models: usize,
}

/// Check every reply of a script that can be checked. An error says what is wrong.
pub fn check_replies(script: &str, replies: &str) -> Result<Checked, String> {
    let mut replay = Replay { replies: items(replies).collect(), ..Replay::default() };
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
    is_sat: bool,
    /// The replies that are left, the next one last.
    replies: Vec<&'r str>,
    checked: Checked,
}

impl<'r> Replay<'r> {
    fn reply(&mut self) -> Result<&'r str, String> {
        self.replies.pop().ok_or_else(|| "a reply is missing".into())
    }

    fn step(&mut self, chunk: &Chunk) -> Result<(), String> {
        let step = |declared| Step { chunk: chunk.clone(), declared };
        let command = self.script.command(&mut self.terms, chunk);
        match command.map_err(|error| error.message)? {
            Command::Declare(function) => {
                let name = self.terms.signature(function).name.to_string();
                self.steps.push(step(Some(name)));
            }
            Command::Done | Command::Assert { .. } => self.steps.push(step(None)),
            Command::Push(count) => (0..count).for_each(|_| self.levels.push(self.steps.len())),
            Command::Pop(count) => {
                let left = self.levels.len() - count;
                if let Some(&steps) = self.levels.get(left) {
                    self.steps.truncate(steps);
                    self.levels.truncate(left);
                }
            }
            Command::CheckSat => self.question(Vec::new())?,
            Command::CheckSatAssuming(assumptions) => {
                let place = chunk.error(String::new());
                let step = |assumption: &str| {
                    let text = format!("(assert {assumption})");
                    let chunk = Chunk { text, line: place.line, column: place.column };
                    Step { chunk, declared: None }
                };
                self.question(
                    assumptions.iter().map(|assumption| step(&assumption.text)).collect(),
                )?;
            }
            Command::GetModel => {
                let model = self.reply()?;
                if self.is_sat {
                    let num_steps = self.steps.len();
                    self.steps.append(&mut self.assumptions);
                    check_model(&self.steps, model)?;
                    self.steps.truncate(num_steps);
                    self.checked.models += 1;
                }
            }
            Command::GetUnsatAssumptions | Command::GetUnsatCore => _ = self.reply()?,
            Command::SetLogic(_) | Command::SetOption { .. } | Command::Exit => {}
            other => return Err(format!("{other:?} can't be checked")),
        }
        Ok(())
    }

    fn question(&mut self, assumptions: Vec<Step>) -> Result<(), String> {
        self.assumptions = assumptions;
        let answer = self.reply()?;
        self.is_sat = answer == "sat";
        let place = match answer {
            "sat" => 0,
            "unsat" => 1,
            "unknown" => 2,
            _ => return Err(format!("{answer} isn't an answer")),
        };
        self.checked.answers[place] += 1;
        Ok(())
    }
}

/// The words and lists that a text consists of, without looking into the lists.
pub(crate) fn items(text: &str) -> impl Iterator<Item = &str> {
    let mut rest = text;
    std::iter::from_fn(move || {
        rest = rest.trim_start();
        let (mut depth, mut quote) = (0, None);
        let end = rest.char_indices().find_map(|(place, char)| {
            match (quote, char) {
                (Some(open), _) if open == char => quote = None,
                (Some(_), _) => return None,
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
