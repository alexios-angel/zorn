//! Checking models: every formula has to be true.

use std::collections::HashMap;

use zorn_smtlib::{Chunk, Command, Script, items};
use zorn_term::{Model, Op, Term, Terms, Value};

use crate::quantifier::Trial;
use crate::replay::{Step, inside};

/// Check that a model makes all assertions true. Returns whether that is certain: a
/// quantifier can have too many values to try them all.
pub(crate) fn check_model(steps: &[Step], model: &str) -> Result<bool, String> {
    let mut judge = read_again(steps, model)?;
    let mut trial = Trial::new(&mut judge.terms, &judge.elements, &judge.names);
    let mut is_certain = true;
    for (formula, line) in judge.formulas {
        match trial.is_true(formula) {
            Some(true) => {}
            Some(false) => {
                return Err(format!("the assertion in line {line} is false in the model"));
            }
            None => is_certain = false,
        }
    }
    Ok(is_certain)
}

/// The script is read again, with the definitions of the model in place of its
/// declarations. Then the formulas only consist of values, and can be worked out.
fn read_again(steps: &[Step], model: &str) -> Result<Judge, String> {
    let definitions = definitions(model)?;
    let mut judge = Judge { script: Script::with_model(), ..Judge::default() };
    let by_zero = [Op::Div, Op::IntDiv, Op::Mod].map(Terms::by_zero_name);
    let is_open_case =
        |name: &str| by_zero.contains(&Some(name)) || name.starts_with(Terms::OPEN_CASE);
    for (_, definition) in definitions.iter().filter(|(name, _)| is_open_case(name)) {
        judge.run(&chunk(definition))?;
    }
    for step in steps {
        match &step.declared {
            None => {
                judge.run(&step.chunk)?;
                judge.define_fields(&step.chunk, &definitions)?;
            }
            Some(name) => {
                let definition = definitions.get(name.as_str());
                let definition =
                    definition.ok_or_else(|| format!("the model doesn't say what {name} is"))?;
                judge.declare_elements(definition)?;
                judge.run(&chunk(definition))?;
            }
        }
    }
    judge.declare_sorts(model)?;
    Ok(judge)
}

/// The definitions in a model, by their names.
fn definitions(model: &str) -> Result<HashMap<&str, &str>, String> {
    let mut definitions = HashMap::new();
    for item in inside(model) {
        let [_, name, ..] = inside(item)[..] else {
            return Err(format!("{item} isn't a definition"));
        };
        definitions.insert(name.trim_matches('|'), item);
    }
    Ok(definitions)
}

/// Reads the script once more.
#[derive(Default)]
struct Judge {
    terms: Terms,
    script: Script,
    /// Every element of a sort that a script declares. They are all different.
    elements: Model,
    /// The names of these elements, as constants.
    names: Vec<Term>,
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

    /// After a datatype was declared, the model can say what its fields give for the values of
    /// other constructors.
    fn define_fields(
        &mut self,
        declaration: &Chunk,
        definitions: &HashMap<&str, &str>,
    ) -> Result<(), String> {
        if !declaration.text.contains("(declare-datatype") {
            return Ok(());
        }
        for (name, definition) in definitions {
            let Some(field) = name.strip_prefix(Terms::OPEN_FIELD) else { continue };
            // The arguments of the datatype can follow.
            let field = field.split(' ').next().unwrap_or(field);
            if declaration.text.contains(field) {
                self.declare_elements(definition)?;
                self.run(&chunk(definition))?;
            }
        }
        Ok(())
    }

    /// Declare the elements that no definition names. A comment in the model says how many
    /// a sort has, if there are quantifiers.
    fn declare_sorts(&mut self, model: &str) -> Result<(), String> {
        for line in model.lines() {
            let Some(rest) = line.trim_start().strip_prefix("; cardinality of ") else { continue };
            let (sort, size) = rest.rsplit_once(" is ").ok_or("a sort has no size")?;
            let size: usize = size.parse().map_err(|_| format!("{size} isn't a size"))?;
            for number in 0..size {
                self.declare_elements(&format!("(as @{sort}_{number} {sort})"))?;
            }
            let end = format!(" {sort})");
            if self.declared.iter().filter(|element| element.ends_with(&end)).count() != size {
                return Err(format!("{sort} has more elements than {size}"));
            }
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
                    let value = Value::Element(self.names.len() as u32);
                    self.elements.set(&self.terms, function, Vec::new(), value);
                    self.names.push(self.terms.apply(function, &[])?);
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
