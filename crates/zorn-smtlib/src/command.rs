//! Reading commands.

use std::fmt;
use std::rc::Rc;

use zorn_term::{Function, Op, Rational, Sort, Term, Terms};

use crate::lexer::{Lexer, Result, Token};
use crate::names::{Macro, Meaning, Names, SortMacro, SortMeaning};
use crate::reader::Chunk;
use crate::term::{TermReader, decimal, to_real};

/// One command of a script.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Command {
    /// Nothing is left to do. A definition is complete once it has been read.
    Done,
    /// `(declare-fun name (sorts) sort)` or `(declare-const name sort)`
    Declare(Function),
    /// `(set-logic name)`
    SetLogic(String),
    /// `(set-option :name value)`
    SetOption {
        /// The name, without the colon.
        name: String,
        /// The value as it was written.
        value: String,
    },
    /// `(get-option :name)`
    GetOption(String),
    /// `(get-info :name)`
    GetInfo(String),
    /// `(assert formula)`
    Assert {
        /// The formula.
        formula: Term,
        /// The name from `(assert (! formula :named name))`.
        name: Option<String>,
    },
    /// `(maximize term)`, which SMT-LIB doesn't have. Z3 and others do.
    Maximize(Written),
    /// `(minimize term)`, which isn't in SMT-LIB either.
    Minimize(Written),
    /// `(assert-soft formula :weight number :id name)`, which isn't in SMT-LIB either.
    AssertSoft {
        /// The formula, which can be false.
        formula: Term,
        /// What it costs then.
        weight: Rational,
        /// Formulas with the same name count together. The name can be empty.
        name: String,
    },
    /// `(get-objectives)`
    GetObjectives,
    /// `(check-sat)`
    CheckSat,
    /// `(check-sat-assuming (formulas))`
    CheckSatAssuming(Vec<Written>),
    /// `(push levels)`
    Push(usize),
    /// `(pop levels)`. There are at least this many levels.
    Pop(usize),
    /// `(reset)`
    Reset,
    /// `(reset-assertions)`
    ResetAssertions,
    /// `(get-model)`
    GetModel,
    /// `(get-value (terms))`
    GetValue(Vec<Written>),
    /// `(eval term)`, which only Z3 has.
    Eval(Term),
    /// `(simplify term)`, which only Z3 has.
    Simplify(Term),
    /// `(get-unsat-core)`
    GetUnsatCore,
    /// `(get-unsat-assumptions)`
    GetUnsatAssumptions,
    /// `(get-proof)`
    GetProof,
    /// `(get-assertions)`
    GetAssertions,
    /// `(get-assignment)`
    GetAssignment,
    /// `(echo "text")`, with the text as it was written.
    Echo(String),
    /// `(exit)`
    Exit,
}

/// A term, and how the script wrote it. Answers repeat the text.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Written {
    /// The term.
    pub term: Term,
    /// The text.
    pub text: String,
}

/// Why a command was refused, and where.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Error {
    /// The line, from 1.
    pub line: usize,
    /// The column, from 1.
    pub column: usize,
    /// What is wrong.
    pub message: String,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}: {}", self.line, self.column, self.message)
    }
}

impl std::error::Error for Error {}

/// How much there was of everything that a `pop` takes back.
#[derive(Clone)]
struct Scope {
    names: usize,
    sorts: usize,
    named: usize,
    refused: usize,
}

/// Reads the commands of one script, and remembers what its names mean.
#[derive(Clone, Default)]
pub struct Script {
    pub(crate) names: Names<Meaning>,
    pub(crate) sorts: Names<SortMeaning>,
    /// The terms that got a name from `:named`.
    named: Vec<(String, Term)>,
    /// Commands that were refused, although the answers depend on them.
    refused: Vec<Error>,
    /// One entry for each open `push`.
    scopes: Vec<Scope>,
    /// Whether `pop` keeps declarations and definitions.
    has_global_declarations: bool,
    /// Whether the definitions are those of a model.
    is_model: bool,
}

/// Commands that ask or tell something. If one is refused, later answers are right
/// all the same.
fn is_harmless(command: &str) -> bool {
    let harmless = ["check-sat-assuming", "echo", "eval", "exit", "set-info", "set-option"];
    command.starts_with("get-") || command == "simplify" || harmless.contains(&command)
}

impl Script {
    /// A script without any names yet.
    pub fn new() -> Script {
        Script::default()
    }

    /// A script that can define what a division by zero gives, as models do.
    pub fn with_model() -> Script {
        Script { is_model: true, ..Script::default() }
    }

    /// Read one command.
    pub fn command(
        &mut self,
        terms: &mut Terms,
        chunk: &Chunk,
    ) -> std::result::Result<Command, Error> {
        let mut lexer = Lexer::new(&chunk.text);
        self.read(terms, &mut lexer).map_err(|wrong| {
            let (line, column) = chunk.position(wrong.at);
            let error = Error { line, column, message: wrong.message };
            let mut lexer = Lexer::new(&chunk.text);
            let name = lexer.open().and_then(|()| lexer.symbol());
            if !name.is_ok_and(is_harmless) {
                self.refused.push(error.clone());
            }
            error
        })
    }

    /// The first refused command that answers depend on, unless a `pop` took it back.
    /// While there is one, nothing can be said about the assertions.
    pub fn refused(&self) -> Option<&Error> {
        self.refused.first()
    }

    /// The declared functions and constants that are visible now, oldest first.
    pub fn functions(&self) -> impl Iterator<Item = Function> {
        self.names.iter().filter_map(|meaning| match meaning {
            Meaning::Function(function) => Some(*function),
            _ => None,
        })
    }

    /// The terms that have a name from `:named`, oldest first.
    pub fn named(&self) -> &[(String, Term)] {
        &self.named
    }

    fn read(&mut self, terms: &mut Terms, lexer: &mut Lexer<'_>) -> Result<Command> {
        lexer.open()?;
        let command = match lexer.symbol()? {
            "assert" => return self.assert(terms, lexer),
            "assert-soft" => return self.assert_soft(terms, lexer),
            "check-sat-assuming" => self.assumptions(terms, lexer).map(Command::CheckSatAssuming),
            "declare-const" | "declare-fun" | "declare-sort" | "define-const" | "define-fun"
            | "define-sort" => return self.declaration(terms, lexer),
            "declare-datatype" => return self.declare_datatypes(terms, lexer, false),
            "declare-datatypes" => return self.declare_datatypes(terms, lexer, true),
            "echo" => match lexer.expect()? {
                Token::String(text) => Ok(Command::Echo(text.to_string())),
                _ => lexer.wrong("expected a string"),
            },
            "eval" => self.term(terms, lexer).map(Command::Eval),
            "get-info" => keyword(lexer).map(Command::GetInfo),
            "get-option" => keyword(lexer).map(Command::GetOption),
            "get-value" => self.written_terms(terms, lexer).map(Command::GetValue),
            "maximize" => self.written_term(terms, lexer).map(Command::Maximize),
            "minimize" => self.written_term(terms, lexer).map(Command::Minimize),
            "pop" => return self.pop(lexer),
            "push" => return self.push(lexer),
            "reset" => {
                lexer.close()?;
                *self = Script::default();
                return Ok(Command::Reset);
            }
            "reset-assertions" => {
                lexer.close()?;
                self.reset_assertions();
                return Ok(Command::ResetAssertions);
            }
            "set-info" => return skip_info(lexer),
            "set-logic" => Ok(Command::SetLogic(lexer.symbol()?.to_string())),
            "set-option" => return self.set_option(lexer),
            "simplify" => self.term(terms, lexer).map(Command::Simplify),
            other => match plain(other) {
                Some(command) => Ok(command),
                None => lexer.wrong(format!("the command {other} isn't supported")),
            },
        }?;
        lexer.close()?;
        Ok(command)
    }

    pub(crate) fn reader<'a, 't>(
        &'a mut self,
        terms: &'a mut Terms,
        lexer: &'a mut Lexer<'t>,
    ) -> TermReader<'a, 't> {
        let (names, sorts) = (&mut self.names, &mut self.sorts);
        let (named, outer_name, patterns) = (Vec::new(), None, Vec::new());
        TermReader { lexer, terms, names, sorts, named, outer_name, patterns, is_proof: false }
    }

    /// Read a term of a proof about this script. It can use the names of the script.
    pub fn proof_term(
        &mut self,
        terms: &mut Terms,
        text: &str,
    ) -> std::result::Result<Term, String> {
        let mut lexer = Lexer::new(text);
        let mut reader = self.reader(terms, &mut lexer);
        reader.is_proof = true;
        reader.term().map_err(|wrong| wrong.message)
    }

    /// Declare a function that gives bits in place of floating-point numbers. Only proofs do that.
    pub fn declare_bits(
        &mut self,
        terms: &mut Terms,
        text: &str,
    ) -> std::result::Result<(), String> {
        let mut lexer = Lexer::new(text);
        let mut declare = || {
            lexer.open()?;
            lexer.symbol()?;
            let name = lexer.symbol()?;
            if !name.starts_with(Terms::BITS_OF) || self.names.get(name).is_some() {
                return lexer.wrong("a proof can't declare this");
            }
            self.declare(terms, &mut lexer, name, true)
        };
        declare().map(|_| ()).map_err(|wrong| wrong.message)
    }

    /// Give a term a name, like `(define-fun name () sort term)`.
    pub fn name_term(&mut self, name: &str, term: Term) {
        self.names.add(name, Meaning::Term(term));
    }

    /// Read a term that has no names in it that stay.
    fn term(&mut self, terms: &mut Terms, lexer: &mut Lexer<'_>) -> Result<Term> {
        let mut reader = self.reader(terms, lexer);
        let term = reader.term()?;
        let has_names = !reader.named.is_empty();
        if has_names { lexer.wrong("a name can only be given in an assertion") } else { Ok(term) }
    }

    fn written_terms(&mut self, terms: &mut Terms, lexer: &mut Lexer<'_>) -> Result<Vec<Written>> {
        lexer.open()?;
        let mut written = Vec::new();
        while !lexer.skip_if(Token::Close)? {
            written.push(self.written_term(terms, lexer)?);
        }
        Ok(written)
    }

    fn written_term(&mut self, terms: &mut Terms, lexer: &mut Lexer<'_>) -> Result<Written> {
        let text = lexer.clone().skip_expression()?.to_string();
        Ok(Written { term: self.term(terms, lexer)?, text })
    }

    fn assert_soft(&mut self, terms: &mut Terms, lexer: &mut Lexer<'_>) -> Result<Command> {
        let written = self.written_term(terms, lexer)?;
        let (mut weight, mut name) = (Rational::ONE, String::new());
        while !lexer.skip_if(Token::Close)? {
            match keyword(lexer)?.as_str() {
                "weight" => {
                    let text = lexer.skip_expression()?;
                    let number = weight_of(text);
                    weight = match number {
                        Some(number) => number,
                        None => return lexer.wrong(format!("{text} is not a weight")),
                    };
                }
                "id" => name = lexer.symbol()?.to_string(),
                other => {
                    return lexer.wrong(format!("the attribute :{other} isn't supported here"));
                }
            }
        }
        if !terms.is_bool(written.term) {
            return lexer.wrong(format!("{} is not a formula", written.text));
        }
        Ok(Command::AssertSoft { formula: written.term, weight, name })
    }

    fn assumptions(&mut self, terms: &mut Terms, lexer: &mut Lexer<'_>) -> Result<Vec<Written>> {
        let written = self.written_terms(terms, lexer)?;
        match written.iter().find(|written| !terms.is_bool(written.term)) {
            Some(other) => lexer.wrong(format!("{} is not a formula", other.text)),
            None => Ok(written),
        }
    }

    fn assert(&mut self, terms: &mut Terms, lexer: &mut Lexer<'_>) -> Result<Command> {
        let start = lexer.clone();
        let mut reader = self.reader(terms, lexer);
        let formula = reader.term()?;
        let (named, name) = (reader.named, reader.outer_name);
        lexer.close()?;
        if !terms.is_bool(formula) {
            *lexer = start;
            lexer.expect()?;
            let sort = terms.show_sort(terms.sort(formula));
            return lexer
                .wrong(format!("only a formula can be asserted, not a term of sort {sort}"));
        }
        for (name, term) in named {
            self.names.add(&name, Meaning::Term(term));
            self.named.push((name, term));
        }
        Ok(Command::Assert { formula, name })
    }

    /// A name that no function has yet.
    pub(crate) fn new_name<'t>(&self, lexer: &mut Lexer<'t>) -> Result<&'t str> {
        let name = lexer.symbol()?;
        if self.names.get(name).is_some() {
            return lexer.wrong(format!("{name} has a meaning already"));
        }
        let by_zero = [Op::Div, Op::IntDiv, Op::Mod].map(Terms::by_zero_name);
        let is_reserved = by_zero.contains(&Some(name))
            || [Terms::OPEN_CASE, Terms::OPEN_FIELD].iter().any(|start| name.starts_with(start));
        if !self.is_model && is_reserved {
            return lexer.wrong(format!("{name} is a name that belongs to the solver"));
        }
        Ok(name)
    }

    /// A name that no sort has yet.
    pub(crate) fn new_sort_name<'t>(&self, lexer: &mut Lexer<'t>) -> Result<&'t str> {
        let name = lexer.symbol()?;
        let is_taken = matches!(name, "Bool" | "Int" | "Real" | "Array" | "RoundingMode")
            || self.sorts.get(name).is_some();
        if is_taken { lexer.wrong(format!("{name} has a meaning already")) } else { Ok(name) }
    }

    /// `(name (sorts) sort)` and its relatives.
    fn declaration(&mut self, terms: &mut Terms, lexer: &mut Lexer<'_>) -> Result<Command> {
        let command = lexer.text_from(lexer.at);
        let name = match command {
            "declare-sort" | "define-sort" => self.new_sort_name(lexer)?,
            _ => self.new_name(lexer)?,
        };
        match command {
            "declare-const" => return self.declare(terms, lexer, name, false),
            "declare-fun" => return self.declare(terms, lexer, name, true),
            "define-const" => self.define(terms, lexer, name, false)?,
            "define-fun" => self.define(terms, lexer, name, true)?,
            "declare-sort" => {
                let arity = if lexer.skip_if(Token::Close)? {
                    0
                } else {
                    let arity = lexer.number_u32()?;
                    lexer.close()?;
                    arity as usize
                };
                self.sorts.add(name, SortMeaning::Declared(arity));
            }
            "define-sort" => {
                lexer.open()?;
                let mut params = Vec::new();
                while !lexer.skip_if(Token::Close)? {
                    params.push(lexer.symbol()?.to_string());
                }
                let text = lexer.skip_expression()?.to_string();
                lexer.close()?;
                self.sorts.add(name, SortMeaning::Defined(Rc::new(SortMacro { params, text })));
            }
            _ => unreachable!("the caller knows these commands"),
        }
        Ok(Command::Done)
    }

    fn declare(
        &mut self,
        terms: &mut Terms,
        lexer: &mut Lexer<'_>,
        name: &str,
        has_params: bool,
    ) -> Result<Command> {
        let mut params: Vec<Sort> = Vec::new();
        if has_params {
            lexer.open()?;
            while !lexer.skip_if(Token::Close)? {
                params.push(self.reader(terms, lexer).sort()?);
            }
        }
        let result = self.reader(terms, lexer).sort()?;
        lexer.close()?;
        let function = terms.declare(name, &params, result);
        self.names.add(name, Meaning::Function(function));
        Ok(Command::Declare(function))
    }

    fn define(
        &mut self,
        terms: &mut Terms,
        lexer: &mut Lexer<'_>,
        name: &str,
        has_params: bool,
    ) -> Result<()> {
        let before = self.names.len();
        let mut params = Vec::new();
        if has_params {
            lexer.open()?;
            while !lexer.skip_if(Token::Close)? {
                lexer.open()?;
                let param = lexer.symbol()?;
                let sort = self.reader(terms, lexer).sort()?;
                lexer.close()?;
                params.push((param, terms.fresh(param, sort)));
            }
        }
        let sort = self.reader(terms, lexer).sort()?;
        for &(param, term) in &params {
            self.names.add(param, Meaning::Term(term));
        }
        let body = self.term(terms, lexer);
        self.names.forget(before);
        let mut body = body?;
        if (sort, terms.sort(body)) == (Sort::REAL, Sort::INT) {
            body = to_real(terms, body);
        }
        if terms.sort(body) != sort {
            let (found, sort) = (terms.show_sort(terms.sort(body)), terms.show_sort(sort));
            return lexer.wrong(format!("the definition has the sort {found}, not {sort}"));
        }
        lexer.close()?;
        let meaning = if params.is_empty() {
            Meaning::Term(body)
        } else {
            let params = params.into_iter().map(|(_, term)| term).collect();
            Meaning::Macro(Rc::new(Macro { params, body }))
        };
        self.names.add(name, meaning);
        Ok(())
    }

    /// How many levels `push` or `pop` name. Without a number it is one.
    fn levels(lexer: &mut Lexer<'_>) -> Result<usize> {
        if lexer.skip_if(Token::Close)? {
            return Ok(1);
        }
        let levels = lexer.number_u32()?;
        lexer.close()?;
        Ok(levels as usize)
    }

    fn push(&mut self, lexer: &mut Lexer<'_>) -> Result<Command> {
        let levels = Script::levels(lexer)?;
        for _ in 0..levels {
            self.scopes.push(Scope {
                names: self.names.len(),
                sorts: self.sorts.len(),
                named: self.named.len(),
                refused: self.refused.len(),
            });
        }
        Ok(Command::Push(levels))
    }

    fn pop(&mut self, lexer: &mut Lexer<'_>) -> Result<Command> {
        let levels = Script::levels(lexer)?;
        let Some(left) = self.scopes.len().checked_sub(levels) else {
            return lexer.wrong(format!("there are only {} levels to pop", self.scopes.len()));
        };
        if let Some(scope) = self.scopes.drain(left..).next() {
            self.refused.truncate(scope.refused);
            if !self.has_global_declarations {
                self.names.forget(scope.names);
                self.sorts.forget(scope.sorts);
                self.named.truncate(scope.named);
            }
        }
        Ok(Command::Pop(levels))
    }

    fn reset_assertions(&mut self) {
        self.scopes.clear();
        self.refused.clear();
        if !self.has_global_declarations {
            self.names.forget(0);
            self.sorts.forget(0);
            self.named.clear();
        }
    }

    fn set_option(&mut self, lexer: &mut Lexer<'_>) -> Result<Command> {
        let name = keyword(lexer)?;
        let value = lexer.skip_expression()?.to_string();
        if name == "global-declarations" {
            self.has_global_declarations = match value.as_str() {
                "true" => true,
                "false" => false,
                _ => return lexer.wrong("expected true or false"),
            };
        }
        lexer.close()?;
        Ok(Command::SetOption { name, value })
    }
}

/// A number like `2`, `0.5`, `-2`, `(- 2)` or `(/ 1 3)`.
fn weight_of(text: &str) -> Option<Rational> {
    if let Some(parts) = text.strip_prefix("(/").and_then(|rest| rest.strip_suffix(')')) {
        let (numer, denom) = parts.trim().split_once(' ')?;
        let denom = weight_of(denom.trim()).filter(|denom| !denom.is_zero())?;
        return Some(&weight_of(numer)? / &denom);
    }
    let inside = text.strip_prefix("(-").and_then(|rest| rest.strip_suffix(')'));
    if let Some(rest) = inside.or_else(|| text.strip_prefix('-')) {
        return weight_of(rest.trim()).map(|number| -&number);
    }
    let (whole, part) = text.split_once('.').unwrap_or((text, ""));
    let is_number = |digits: &str| digits.bytes().all(|digit| digit.is_ascii_digit());
    (!whole.is_empty() && is_number(whole) && is_number(part)).then(|| decimal(whole, part))
}

/// The commands that are only a name.
fn plain(name: &str) -> Option<Command> {
    Some(match name {
        "check-sat" => Command::CheckSat,
        "exit" => Command::Exit,
        "get-assertions" => Command::GetAssertions,
        "get-assignment" => Command::GetAssignment,
        "get-model" => Command::GetModel,
        "get-objectives" => Command::GetObjectives,
        "get-proof" => Command::GetProof,
        "get-unsat-assumptions" => Command::GetUnsatAssumptions,
        "get-unsat-core" => Command::GetUnsatCore,
        _ => return None,
    })
}

/// `:name value)`, or `:name)`.
fn skip_info(lexer: &mut Lexer<'_>) -> Result<Command> {
    keyword(lexer)?;
    if !lexer.skip_if(Token::Close)? {
        lexer.skip_expression()?;
        lexer.close()?;
    }
    Ok(Command::Done)
}

fn keyword(lexer: &mut Lexer<'_>) -> Result<String> {
    match lexer.expect()? {
        Token::Keyword(name) => Ok(name.to_string()),
        _ => lexer.wrong("expected a name that starts with a colon"),
    }
}
