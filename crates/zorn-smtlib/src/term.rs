//! Reading terms and sorts.

use std::rc::Rc;

use num_bigint::BigUint;
use zorn_term::{Bits, Op, Sort, SortKind, Term, Terms};

use crate::lexer::{Lexer, Result, Token};
use crate::names::{Macro, Meaning, Names, SortMacro, SortMeaning};

/// What is applied to arguments.
enum Head {
    Op(Op, Vec<u32>),
    Meaning(Meaning),
}

/// Something that was opened, and whose end is still to come.
enum Open<'t> {
    /// `(head arguments`. The arguments are on the stack of terms.
    Application { head: Head, at: usize, first: usize },
    /// `(let ((name term) `. The terms are on the stack.
    Bindings { names: Vec<&'t str>, first: usize },
    /// `(let (bindings) body`. Afterwards, the names have their old meaning.
    Body { names_before: usize },
    /// `(! term`
    Annotated,
}

/// Reads terms, with a stack of its own, so that deep nesting does no harm.
pub(crate) struct TermReader<'a, 't> {
    pub(crate) lexer: &'a mut Lexer<'t>,
    pub(crate) terms: &'a mut Terms,
    pub(crate) names: &'a mut Names<Meaning>,
    pub(crate) sorts: &'a mut Names<SortMeaning>,
    /// The names that `:named` gave to terms. The caller decides what becomes of them.
    pub(crate) named: Vec<(String, Term)>,
    /// The name that `:named` gave to the whole term.
    pub(crate) outer_name: Option<String>,
    /// Whether the term is from a proof, which has some operators of its own.
    pub(crate) is_proof: bool,
}

impl<'t> TermReader<'_, 't> {
    pub(crate) fn term(&mut self) -> Result<Term> {
        let names_before = self.names.len();
        let result = self.read();
        // After an error, bindings may still be open.
        self.names.forget(names_before);
        result
    }

    fn read(&mut self) -> Result<Term> {
        let mut open: Vec<Open<'t>> = Vec::new();
        let mut stack: Vec<Term> = Vec::new();
        loop {
            let token = self.lexer.expect()?;
            let mut term = match token {
                Token::Open => match self.start(&mut open, stack.len())? {
                    Some(term) => term,
                    None => continue,
                },
                token => self.atom(token)?,
            };
            // The term may complete the one around it, and so on.
            loop {
                let Some(around) = open.last_mut() else { return Ok(term) };
                match around {
                    Open::Application { at, first, .. } => {
                        stack.push(term);
                        if !self.lexer.skip_if(Token::Close)? {
                            break;
                        }
                        let (at, first) = (*at, *first);
                        let Some(Open::Application { head, .. }) = open.pop() else {
                            unreachable!("it was just there")
                        };
                        self.lexer.at = at;
                        term = self.apply(&head, &stack[first..])?;
                        stack.truncate(first);
                    }
                    Open::Bindings { names, first } => {
                        stack.push(term);
                        self.lexer.close()?;
                        if self.lexer.skip_if(Token::Open)? {
                            names.push(self.lexer.symbol()?);
                            break;
                        }
                        self.lexer.close()?;
                        let names_before = self.names.len();
                        for (name, term) in names.iter().zip(stack.drain(*first..)) {
                            self.names.add(name, Meaning::Term(term));
                        }
                        *around = Open::Body { names_before };
                        break;
                    }
                    Open::Body { names_before } => {
                        self.lexer.close()?;
                        self.names.forget(*names_before);
                        open.pop();
                    }
                    Open::Annotated => {
                        let before = self.named.len();
                        self.attributes(term)?;
                        open.pop();
                        if open.is_empty() {
                            self.outer_name = self.named.get(before).map(|(name, _)| name.clone());
                        }
                    }
                }
            }
        }
    }

    /// Read what follows an opening parenthesis, up to the first argument. Some
    /// terms are complete already.
    fn start(&mut self, open: &mut Vec<Open<'t>>, first: usize) -> Result<Option<Term>> {
        let at = self.lexer.at;
        let head = match self.lexer.expect()? {
            Token::Symbol("let") => {
                self.lexer.open()?;
                self.lexer.open()?;
                let names = vec![self.lexer.symbol()?];
                open.push(Open::Bindings { names, first });
                return Ok(None);
            }
            Token::Symbol("!") => {
                open.push(Open::Annotated);
                return Ok(None);
            }
            Token::Symbol("_") => return self.indexed_value().map(Some),
            Token::Symbol("as") => return self.qualified_constant().map(Some),
            Token::Symbol(name @ ("forall" | "exists" | "match" | "lambda" | "choice")) => {
                return self.lexer.wrong(format!("{name} isn't supported yet"));
            }
            Token::Symbol(name) => self.head(name, Vec::new())?,
            Token::Open => self.compound_head()?,
            _ => return self.lexer.wrong("expected a function"),
        };
        open.push(Open::Application { head, at, first });
        Ok(None)
    }

    /// The function with this name.
    fn head(&mut self, name: &str, params: Vec<u32>) -> Result<Head> {
        if let (Some(meaning), true) = (self.names.get(name), params.is_empty()) {
            return Ok(Head::Meaning(meaning.clone()));
        }
        match Op::from_name(name).filter(|op| self.is_proof || !op.is_for_proofs()) {
            Some(op) if op.num_params() == params.len() => Ok(Head::Op(op, params)),
            Some(op) => self.lexer.wrong(format!("{name} needs {} numbers", op.num_params())),
            None => self.lexer.wrong(format!("unknown or unsupported function {name}")),
        }
    }

    /// `(_ name numbers)` or `(as const sort)`, after its opening parenthesis.
    fn compound_head(&mut self) -> Result<Head> {
        match self.lexer.symbol()? {
            "_" => {
                let name = self.lexer.symbol()?;
                let mut params = Vec::new();
                while !self.lexer.skip_if(Token::Close)? {
                    params.push(self.lexer.number_u32()?);
                }
                self.head(name, params)
            }
            "as" => {
                let name = self.lexer.symbol()?;
                let sort = self.sort()?;
                self.lexer.close()?;
                match name {
                    "const" => match self.terms.sort_kind(sort) {
                        SortKind::Array { .. } => Ok(Head::Op(Op::ConstArray, vec![sort.index()])),
                        _ => self.lexer.wrong("(as const ...) needs an array sort"),
                    },
                    _ => self.head(name, Vec::new()),
                }
            }
            other => self.lexer.wrong(format!("expected _ or as, not {other}")),
        }
    }

    /// `(_ bvN width)`, after the underscore.
    fn indexed_value(&mut self) -> Result<Term> {
        let name = self.lexer.symbol()?;
        let digits = name.strip_prefix("bv").and_then(|digits| digits.parse::<BigUint>().ok());
        let Some(number) = digits else {
            return self.lexer.wrong(format!("unknown or unsupported value {name}"));
        };
        let width = self.width()?;
        if number.bits() > width.into() {
            return self.lexer.wrong(format!("{number} doesn't fit into {width} bits"));
        }
        self.lexer.close()?;
        Ok(self.terms.bits(&Bits::from_biguint(width, number)))
    }

    fn width(&mut self) -> Result<u32> {
        match self.lexer.number_u32()? {
            0 => self.lexer.wrong("a bit-vector has at least one bit"),
            width if width > Terms::MAX_WIDTH => {
                self.lexer.wrong(format!("more than {} bits aren't supported", Terms::MAX_WIDTH))
            }
            width => Ok(width),
        }
    }

    /// `(as name sort)`, after the `as`.
    fn qualified_constant(&mut self) -> Result<Term> {
        let name = self.lexer.symbol()?;
        let at = self.lexer.at;
        let sort = self.sort()?;
        self.lexer.close()?;
        self.lexer.at = at;
        let term = self.atom(Token::Symbol(name))?;
        if self.terms.sort(term) == sort {
            Ok(term)
        } else {
            self.lexer.wrong(format!("{name} has another sort"))
        }
    }

    /// A term that is a single token.
    fn atom(&mut self, token: Token<'_>) -> Result<Term> {
        let digits = |text: &str, radix, bits_each: usize| {
            let number = BigUint::parse_bytes(text.as_bytes(), radix).expect("checked digits");
            Bits::from_biguint((text.len() * bits_each) as u32, number)
        };
        match token {
            Token::Symbol(name) => {
                let head = self.head(name, Vec::new())?;
                self.apply(&head, &[])
            }
            Token::Hex(text) => Ok(self.terms.bits(&digits(text, 16, 4))),
            Token::Binary(text) => Ok(self.terms.bits(&digits(text, 2, 1))),
            Token::Numeral(text) => {
                self.lexer.wrong(format!("the integer {text} isn't supported yet"))
            }
            Token::Decimal(text) => {
                self.lexer.wrong(format!("the real {text} isn't supported yet"))
            }
            Token::String(_) => self.lexer.wrong("strings aren't supported yet"),
            Token::Keyword(name) => self.lexer.wrong(format!("unexpected attribute :{name}")),
            Token::Open | Token::Close => self.lexer.wrong("expected a term"),
        }
    }

    fn apply(&mut self, head: &Head, args: &[Term]) -> Result<Term> {
        let result = match head {
            Head::Op(op, params) => self.terms.add(*op, params, args),
            Head::Meaning(Meaning::Function(function)) => self.terms.apply(*function, args),
            Head::Meaning(Meaning::Term(term)) if args.is_empty() => Ok(*term),
            Head::Meaning(Meaning::Term(_)) => Err("this is a constant, not a function".into()),
            Head::Meaning(Meaning::Macro(definition)) => self.expand(definition, args),
        };
        result.or_else(|error| self.lexer.wrong(error))
    }

    fn expand(
        &mut self,
        definition: &Rc<Macro>,
        args: &[Term],
    ) -> std::result::Result<Term, String> {
        let sorts = |terms: &[Term]| -> Vec<Sort> {
            terms.iter().map(|&term| self.terms.sort(term)).collect()
        };
        if sorts(&definition.params) != sorts(args) {
            return Err("the arguments don't fit the definition of this function".into());
        }
        let replaced = definition.params.iter().copied().zip(args.iter().copied()).collect();
        Ok(self.terms.substitute(definition.body, &replaced))
    }

    /// The attributes of `(! term attributes)`, up to the closing parenthesis.
    fn attributes(&mut self, term: Term) -> Result<()> {
        loop {
            match self.lexer.expect()? {
                Token::Close => return Ok(()),
                Token::Keyword("named") => {
                    let name = self.lexer.symbol()?;
                    if self.names.get(name).is_some() || self.named.iter().any(|(n, _)| n == name) {
                        return self.lexer.wrong(format!("{name} has a meaning already"));
                    }
                    self.named.push((name.to_string(), term));
                }
                // Other attributes are notes that don't change what is true.
                Token::Keyword(_) => {
                    let next_is_value = {
                        let mut ahead = self.lexer.clone();
                        !matches!(ahead.expect()?, Token::Keyword(_) | Token::Close)
                    };
                    if next_is_value {
                        self.lexer.skip_expression()?;
                    }
                }
                _ => return self.lexer.wrong("expected an attribute"),
            }
        }
    }

    pub(crate) fn sort(&mut self) -> Result<Sort> {
        match self.lexer.expect()? {
            Token::Symbol(name) => self.named_sort(name, &[]),
            Token::Open => {
                let at = self.lexer.at;
                let name = self.lexer.symbol()?;
                if name == "_" {
                    return self.indexed_sort();
                }
                let mut args = Vec::new();
                while !self.lexer.skip_if(Token::Close)? {
                    args.push(self.sort()?);
                }
                self.lexer.at = at;
                self.named_sort(name, &args)
            }
            _ => self.lexer.wrong("expected a sort"),
        }
    }

    fn indexed_sort(&mut self) -> Result<Sort> {
        match self.lexer.symbol()? {
            "BitVec" => {
                let width = self.width()?;
                self.lexer.close()?;
                Ok(self.terms.bit_vec_sort(width))
            }
            name => self.lexer.wrong(format!("the sort {name} isn't supported yet")),
        }
    }

    fn named_sort(&mut self, name: &str, args: &[Sort]) -> Result<Sort> {
        match (self.sorts.get(name).cloned(), name, args) {
            (Some(SortMeaning::Given(sort)), _, []) => Ok(sort),
            (Some(SortMeaning::Declared(arity)), _, args) if arity == args.len() => {
                Ok(self.terms.uninterpreted_sort(name, args))
            }
            (Some(SortMeaning::Defined(definition)), _, args)
                if definition.params.len() == args.len() =>
            {
                self.defined_sort(&definition, args)
            }
            (Some(_), _, _) => self.lexer.wrong(format!("{name} takes another number of sorts")),
            (None, "Bool", []) => Ok(Sort::BOOL),
            (None, "Array", &[index, element]) => Ok(self.terms.array_sort(index, element)),
            (None, "Array", _) => self.lexer.wrong("Array takes two sorts"),
            (
                None,
                "Int" | "Real" | "String" | "RegLan" | "Float16" | "Float32" | "Float64"
                | "Float128" | "RoundingMode" | "Seq",
                _,
            ) => self.lexer.wrong(format!("the sort {name} isn't supported yet")),
            (None, _, _) => self.lexer.wrong(format!("unknown or unsupported sort {name}")),
        }
    }

    fn defined_sort(&mut self, definition: &SortMacro, args: &[Sort]) -> Result<Sort> {
        let before = self.sorts.len();
        for (param, &arg) in definition.params.iter().zip(args) {
            self.sorts.add(param, SortMeaning::Given(arg));
        }
        let mut lexer = Lexer::new(&definition.text);
        let mut reader = TermReader {
            lexer: &mut lexer,
            terms: self.terms,
            names: self.names,
            sorts: self.sorts,
            named: Vec::new(),
            outer_name: None,
            is_proof: false,
        };
        let result = reader.sort();
        self.sorts.forget(before);
        result.or_else(|wrong| self.lexer.wrong(wrong.message))
    }
}
