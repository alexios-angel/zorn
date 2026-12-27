//! Checking models: every formula has to be true.

use std::collections::HashMap;

use zorn_smtlib::{Chunk, Command, Script};
use zorn_term::{Evaluator, Model, Op, Term, Terms, Value};

use crate::replay::{Step, inside, items};

/// Check that a model makes all assertions true.
///
/// The script is read again, with the definitions of the model in place of its
/// declarations. Then the formulas only consist of values, and can be worked out.
pub(crate) fn check_model(steps: &[Step], model: &str) -> Result<(), String> {
    let mut definitions = HashMap::new();
    for item in inside(model) {
        let [_, name, ..] = inside(item)[..] else {
            return Err(format!("{item} isn't a definition"));
        };
        definitions.insert(name.trim_matches('|'), item);
    }
    let mut judge = Judge { script: Script::with_model(), ..Judge::default() };
    for op in [Op::Div, Op::IntDiv, Op::Mod] {
        let name = Terms::by_zero_name(op).expect("it is a division");
        if let Some(definition) = definitions.get(name) {
            judge.run(&chunk(definition))?;
        }
    }
    for step in steps {
        match &step.declared {
            None => judge.run(&step.chunk)?,
            Some(name) => {
                let definition = definitions.get(name.as_str());
                let definition =
                    definition.ok_or_else(|| format!("the model doesn't say what {name} is"))?;
                judge.declare_elements(definition)?;
                judge.run(&chunk(definition))?;
            }
        }
    }
    let mut values = Evaluator::new(&judge.terms, &judge.elements);
    for (formula, line) in judge.formulas {
        if !values.value(formula).as_bool() {
            return Err(format!("the assertion in line {line} is false in the model"));
        }
    }
    Ok(())
}

/// Reads the script once more.
#[derive(Default)]
struct Judge {
    terms: Terms,
    script: Script,
    /// Every element of a sort that a script declares. They are all different.
    elements: Model,
    num_elements: u32,
    declared: Vec<String>,
    /// The formulas, and the lines that they are from.
    formulas: Vec<(Term, usize)>,
}

impl Judge {
    fn run(&mut self, chunk: &Chunk) -> Result<(), String> {
        let command = self.script.command(&mut self.terms, chunk);
        if let Command::Assert { formula, .. } = command.map_err(|error| error.message)? {
            self.formulas.push((formula, chunk.error(String::new()).line));
        }
        Ok(())
    }

    /// Declare the elements that a definition names, as in `(as @U_0 U)`.
    fn declare_elements(&mut self, definition: &str) -> Result<(), String> {
        for (place, _) in definition.match_indices("(as @") {
            let element = items(&definition[place..]).next().unwrap_or_default();
            let [_, name, sort] = inside(element)[..] else {
                return Err(format!("{element} isn't an element"));
            };
            if self.declared.iter().any(|known| known == element) {
                continue;
            }
            self.declared.push(element.to_string());
            let declaration = chunk(&format!("(declare-const {name} {sort})"));
            match self.script.command(&mut self.terms, &declaration) {
                Ok(Command::Declare(function)) => {
                    let value = Value::Element(self.num_elements);
                    self.elements.set(&self.terms, function, Vec::new(), value);
                    self.num_elements += 1;
                }
                other => return Err(format!("{element} can't be declared: {other:?}")),
            }
        }
        Ok(())
    }
}

fn chunk(text: &str) -> Chunk {
    Chunk { text: text.to_string(), line: 0, column: 0 }
}
