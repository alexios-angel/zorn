//! Reading terms and sorts.

use std::rc::Rc;

use num_bigint::{BigInt, BigUint};
use rustc_hash::FxHashSet;
use zorn_term::{Bits, Op, Rational, Sort, SortKind, Term, Terms};

use crate::datatypes::Generic;
use crate::floats::short_name;
use crate::lexer::{Lexer, Result, Token};
use crate::names::{Macro, Meaning, Names, SortMeaning};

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
    /// `(forall (variables) `. Until its end, the variables are constants.
    Quantifier(Quantifier),
    /// `(match `
    Subject,
    /// `(match term (case ... (pattern `. The last case has no result yet.
    Case(Match),
}

/// A `match` whose last case is being read.
struct Match {
    subject: Term,
    /// The places of the constructors, if the cases aren't for all, and the results.
    cases: Vec<(Option<usize>, Term)>,
    case: Option<usize>,
    names_before: usize,
}

/// A quantifier whose body is being read, and how many names and patterns there were before.
struct Quantifier {
    op: Op,
    vars: Vec<Term>,
    names: usize,
    named: usize,
    patterns: usize,
}

/// Reads terms, with a stack of its own, so that deep nesting does no harm.
pub(crate) struct TermReader<'a, 't> {
    pub(crate) lexer: &'a mut Lexer<'t>,
    pub(crate) terms: &'a mut Terms,
    pub(crate) names: &'a mut Names<Meaning>,
    pub(crate) sorts: &'a mut Names<SortMeaning>,
    /// The names that `:named` gave to terms. The caller decides what becomes of them.
    pub(crate) named: Vec<(String, Term)>,
    /// The patterns that belong to the quantifiers that are open.
    pub(crate) patterns: Vec<Term>,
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
                let Some(around) = open.pop() else { return Ok(term) };
                match self.put(around, term, &mut open, &mut stack)? {
                    Some(complete) => term = complete,
                    None => break,
                }
            }
        }
    }

    /// Put a term into what was open around it. Returns that if it's complete now, and opens it
    /// again otherwise.
    fn put(
        &mut self,
        around: Open<'t>,
        term: Term,
        open: &mut Vec<Open<'t>>,
        stack: &mut Vec<Term>,
    ) -> Result<Option<Term>> {
        match around {
            Open::Application { head, at, first } => {
                stack.push(term);
                if !self.lexer.skip_if(Token::Close)? {
                    open.push(Open::Application { head, at, first });
                    return Ok(None);
                }
                self.lexer.at = at;
                let result = self.apply(&head, &stack[first..])?;
                stack.truncate(first);
                Ok(Some(result))
            }
            Open::Bindings { names, first } => {
                stack.push(term);
                open.push(self.bind(names, first, stack)?);
                Ok(None)
            }
            Open::Body { names_before } => {
                self.lexer.close()?;
                self.names.forget(names_before);
                Ok(Some(term))
            }
            Open::Quantifier(quantifier) => {
                self.lexer.close()?;
                self.quantify(quantifier, term).map(Some)
            }
            Open::Subject => {
                self.lexer.open()?;
                self.next_case(term, Vec::new(), open)
            }
            Open::Case(case) => self.end_case(case, term, open),
            Open::Annotated => {
                let before = self.named.len();
                self.attributes(term)?;
                if open.is_empty() {
                    self.outer_name = self.named.get(before).map(|(name, _)| name.clone());
                }
                Ok(Some(term))
            }
        }
    }

    /// After the term of a case: another case, or the end of the `match`.
    fn end_case(
        &mut self,
        Match { subject, mut cases, case, names_before }: Match,
        term: Term,
        open: &mut Vec<Open<'t>>,
    ) -> Result<Option<Term>> {
        self.lexer.close()?;
        self.names.forget(names_before);
        cases.push((case, term));
        if !self.lexer.skip_if(Token::Close)? {
            return self.next_case(subject, cases, open);
        }
        self.lexer.close()?;
        self.matched(subject, &cases).map(Some).or_else(|error| self.lexer.wrong(error))
    }

    /// `(pattern `, after the other cases of a `match`.
    fn next_case(
        &mut self,
        subject: Term,
        cases: Vec<(Option<usize>, Term)>,
        open: &mut Vec<Open<'t>>,
    ) -> Result<Option<Term>> {
        if self.terms.constructors(self.terms.sort(subject)).is_empty() {
            return self.lexer.wrong("match needs a term of a datatype");
        }
        self.lexer.open()?;
        let names_before = self.names.len();
        let case = self.case(subject)?;
        open.push(Open::Case(Match { subject, cases, case, names_before }));
        Ok(None)
    }

    /// After a term in the bindings of a `let`: another binding, or the body.
    fn bind(
        &mut self,
        mut names: Vec<&'t str>,
        first: usize,
        stack: &mut Vec<Term>,
    ) -> Result<Open<'t>> {
        self.lexer.close()?;
        if self.lexer.skip_if(Token::Open)? {
            names.push(self.lexer.symbol()?);
            return Ok(Open::Bindings { names, first });
        }
        self.lexer.close()?;
        let names_before = self.names.len();
        for (name, term) in names.iter().zip(stack.drain(first..)) {
            self.names.add(name, Meaning::Term(term));
        }
        Ok(Open::Body { names_before })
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
            Token::Symbol("forall") => {
                open.push(self.variables(Op::Forall)?);
                return Ok(None);
            }
            Token::Symbol("exists") => {
                open.push(self.variables(Op::Exists)?);
                return Ok(None);
            }
            Token::Symbol("match") => {
                open.push(Open::Subject);
                return Ok(None);
            }
            Token::Symbol(name @ ("lambda" | "choice")) => {
                return self.lexer.wrong(format!("{name} isn't supported yet"));
            }
            Token::Symbol(name) => self.head(name, Vec::new())?,
            Token::Open => self.compound_head()?,
            _ => return self.lexer.wrong("expected a function"),
        };
        open.push(Open::Application { head, at, first });
        Ok(None)
    }

    /// `((name sort) ...)` after `forall` or `exists`.
    fn variables(&mut self, op: Op) -> Result<Open<'t>> {
        let before = [self.names.len(), self.named.len(), self.patterns.len()];
        let (mut vars, mut names) = (Vec::new(), Vec::new());
        self.lexer.open()?;
        self.lexer.open()?;
        loop {
            let name = self.lexer.symbol()?;
            let sort = self.sort()?;
            self.lexer.close()?;
            vars.push(match self.numbered(name, sort) {
                Some(var) => var,
                None => self.terms.fresh(name, sort),
            });
            names.push(name);
            if self.lexer.skip_if(Token::Close)? {
                break;
            }
            self.lexer.open()?;
        }
        for (name, &var) in names.iter().zip(&vars) {
            self.names.add(name, Meaning::Term(var));
        }
        let [names, named, patterns] = before;
        Ok(Open::Quantifier(Quantifier { op, vars, names, named, patterns }))
    }

    /// The variable `name@number` of a proof. The steps of a proof can speak about the inside of a
    /// quantifier, so its variables need names that mean the same everywhere.
    fn numbered(&mut self, name: &str, sort: Sort) -> Option<Term> {
        let (name, number) = name.rsplit_once('@').filter(|_| self.is_proof)?;
        Some(self.terms.variable(name, number.parse().ok()?, sort))
    }

    /// Bind the variables of a quantifier, after its body was read.
    fn quantify(&mut self, quantifier: Quantifier, body: Term) -> Result<Term> {
        let Quantifier { op, vars, names, named, patterns } = quantifier;
        self.names.forget(names);
        let named: Vec<Term> = self.named[named..].iter().map(|&(_, term)| term).collect();
        let (mut seen, mut is_open) = (FxHashSet::default(), false);
        self.terms.visit_all(
            &named,
            |term| seen.insert(term),
            |term| is_open |= vars.contains(&term),
        );
        if is_open {
            return self.lexer.wrong("a term with a name can't contain variables of a quantifier");
        }
        let patterns = self.patterns.split_off(patterns);
        let result = if vars.iter().all(|&var| self.terms.op(var) == Op::Var) {
            let args = [&vars[..], &[body], &patterns].concat();
            self.terms.add(op, &[vars.len() as u32], &args)
        } else {
            self.terms.quantify(op, &vars, body, &patterns)
        };
        result.or_else(|error| self.lexer.wrong(error))
    }

    /// `(terms)` after `:pattern`.
    fn pattern(&mut self) -> Result<()> {
        self.lexer.open()?;
        let mut parts = vec![self.read()?];
        while !self.lexer.skip_if(Token::Close)? {
            parts.push(self.read()?);
        }
        let pattern = self.terms.make(Op::Pattern, &parts);
        self.patterns.push(pattern);
        Ok(())
    }

    /// The function with this name.
    fn head(&mut self, name: &str, params: Vec<u32>) -> Result<Head> {
        if let (Some(meaning), true) = (self.names.get(name), params.is_empty()) {
            return Ok(Head::Meaning(meaning.clone()));
        }
        // Only a proof speaks about what a division by zero gives.
        let mut divisions = [Op::Div, Op::IntDiv, Op::Mod].into_iter();
        if let Some(op) = divisions.find(|&op| Terms::by_zero_name(op) == Some(name))
            && self.is_proof
        {
            return Ok(Head::Meaning(Meaning::Function(self.terms.by_zero(op))));
        }
        match Op::from_name(name)
            .or_else(|| short_name(name).or_else(|| name_in_z3(name)))
            .filter(|op| self.is_proof || !op.is_for_proofs())
        {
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
                if name == "is" {
                    return self.tester().map(Head::Meaning);
                }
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
                    _ => match self.generic(name) {
                        Some(generic) => self.qualified(&generic, sort),
                        None => self.head(name, Vec::new()),
                    },
                }
            }
            other => self.lexer.wrong(format!("expected _ or as, not {other}")),
        }
    }

    /// The meaning of a name, if it belongs to a datatype with parameters.
    fn generic(&self, name: &str) -> Option<Generic> {
        match self.names.get(name) {
            Some(Meaning::Generic(generic)) => Some(generic.clone()),
            _ => None,
        }
    }

    /// The function that a name stands for in a datatype.
    fn qualified(&mut self, generic: &Generic, sort: Sort) -> Result<Head> {
        match self.qualified_function(generic, sort) {
            Some(function) => Ok(Head::Meaning(Meaning::Function(function))),
            None => self.lexer.wrong("this belongs to another sort"),
        }
    }

    /// `(_ bvN width)`, after the underscore.
    fn indexed_value(&mut self) -> Result<Term> {
        let name = self.lexer.symbol()?;
        if matches!(name, "+oo" | "-oo" | "+zero" | "-zero" | "NaN") {
            return self.special_float(name);
        }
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
        if let Some(var) = self.numbered(name, sort) {
            return Ok(var);
        }
        self.lexer.at = at;
        if let Some(generic) = self.generic(name) {
            let head = self.qualified(&generic, sort)?;
            return self.apply(&head, &[]);
        }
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
            Token::Numeral(text) => Ok(self.terms.number(Sort::INT, &decimal(text, ""))),
            Token::Decimal(text) => {
                let (whole, part) = text.split_once('.').expect("a decimal has a point");
                Ok(self.terms.number(Sort::REAL, &decimal(whole, part)))
            }
            Token::String(_) => self.lexer.wrong("strings aren't supported yet"),
            Token::Keyword(name) => self.lexer.wrong(format!("unexpected attribute :{name}")),
            Token::Open | Token::Close => self.lexer.wrong("expected a term"),
        }
    }

    fn apply(&mut self, head: &Head, args: &[Term]) -> Result<Term> {
        let real = self.with_reals(head, args);
        let args = real.as_deref().unwrap_or(args);
        let result = match head {
            Head::Op(op @ (Op::Div | Op::IntDiv | Op::Mod), _) => self.divide(*op, args),
            Head::Op(op, params) => {
                self.terms.add(*op, params, args).and_then(|term| self.with_open_case(term))
            }
            Head::Meaning(Meaning::Function(function)) => {
                self.terms.apply(*function, args).and_then(|term| self.with_open_field(term))
            }
            Head::Meaning(Meaning::Generic(generic)) => {
                let function = self.generic_function(generic, args);
                let term = function.and_then(|function| self.terms.apply(function, args));
                term.and_then(|term| self.with_open_field(term))
            }
            Head::Meaning(Meaning::Term(term)) if args.is_empty() => Ok(*term),
            Head::Meaning(Meaning::Term(_)) => Err("this is a constant, not a function".into()),
            Head::Meaning(Meaning::Macro(definition)) => self.expand(definition, args),
        };
        result.or_else(|error| self.lexer.wrong(error))
    }

    /// The arguments with whole numbers as reals, wherever the function takes reals. Scripts
    /// write `(< x 1)` for a real `x`, and in the logics of reals that is right.
    fn with_reals(&mut self, head: &Head, args: &[Term]) -> Option<Vec<Term>> {
        let is_whole = |&arg: &Term| self.terms.sort(arg) == Sort::INT;
        if !args.iter().any(is_whole) {
            return None;
        }
        let becomes_real = |place| is_whole(&args[place]) && self.takes_real(head, args, place);
        let real: Vec<bool> = (0..args.len()).map(becomes_real).collect();
        let pairs = args.iter().zip(real);
        Some(pairs.map(|(&arg, real)| if real { to_real(self.terms, arg) } else { arg }).collect())
    }

    fn takes_real(&self, head: &Head, args: &[Term], place: usize) -> bool {
        use Op::*;
        let sort = |term: Term| self.terms.sort(term);
        let of_array = |sort| match *self.terms.sort_kind(sort) {
            SortKind::Array { index, element } => Some(if place == 1 { index } else { element }),
            _ => None,
        };
        let wanted = match head {
            Head::Op(Div | ToInt | IsInt, _) => Some(Sort::REAL),
            Head::Op(Add | Sub | Mul | Le | Lt | Ge | Gt | Eq | Distinct | Ite, _) => {
                args.iter().map(|&arg| sort(arg)).find(|&sort| sort == Sort::REAL)
            }
            Head::Op(ToFp, _) if place == 1 => Some(Sort::REAL),
            Head::Op(Select | Store, _) => of_array(sort(args[0])),
            Head::Op(ConstArray, params) => self.terms.element_of(params[0]),
            Head::Meaning(Meaning::Function(function)) => {
                self.terms.signature(*function).params.get(place).copied()
            }
            Head::Meaning(Meaning::Macro(definition)) => {
                definition.params.get(place).map(|&param| sort(param))
            }
            _ => None,
        };
        wanted == Some(Sort::REAL)
    }

    /// A division. If a model said what it gives for the divisor zero, that is written out.
    fn divide(&mut self, op: Op, args: &[Term]) -> std::result::Result<Term, String> {
        let name = Terms::by_zero_name(op).expect("it is a division");
        let Some(Meaning::Macro(by_zero)) = self.names.get(name).cloned() else {
            return self.terms.add(op, &[], args);
        };
        self.terms.add(op, &[], args)?;
        let zero = self.terms.number(self.terms.sort(args[0]), &Rational::ZERO);
        let mut result = args[0];
        for &by in &args[1..] {
            let is_zero = self.terms.make(Op::Eq, &[by, zero]);
            let otherwise = self.terms.make(op, &[result, by]);
            let result_for_zero = self.expand(&by_zero, &[result])?;
            result = self.terms.make(Op::Ite, &[is_zero, result_for_zero, otherwise]);
        }
        Ok(result)
    }

    pub(crate) fn expand(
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
                Token::Keyword("pattern") => self.pattern()?,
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
            "FloatingPoint" => self.format(),
            name => self.lexer.wrong(format!("the sort {name} isn't supported yet")),
        }
    }

    fn named_sort(&mut self, name: &str, args: &[Sort]) -> Result<Sort> {
        match (self.sorts.get(name).cloned(), name, args) {
            (Some(SortMeaning::Given(sort)), _, []) => Ok(sort),
            (Some(SortMeaning::Declared(arity)), _, args) if arity == args.len() => {
                Ok(self.terms.uninterpreted_sort(name, args))
            }
            (Some(SortMeaning::Datatype(family, member)), _, args) => {
                self.datatype(&family, member, args)
            }
            (Some(SortMeaning::Defined(definition)), _, args)
                if definition.params.len() == args.len() =>
            {
                self.sort_from(&definition.text, &definition.params, args)
            }
            (Some(_), _, _) => self.lexer.wrong(format!("{name} takes another number of sorts")),
            (None, "Bool", []) => Ok(Sort::BOOL),
            (None, "Int", []) => Ok(Sort::INT),
            (None, "Real", []) => Ok(Sort::REAL),
            (None, "Array", &[index, element]) => Ok(self.terms.array_sort(index, element)),
            (None, "Array", _) => self.lexer.wrong("Array takes two sorts"),
            (None, "RoundingMode", []) => Ok(self.terms.rounding_sort()),
            (None, "String" | "RegLan" | "Seq", _) => {
                self.lexer.wrong(format!("the sort {name} isn't supported yet"))
            }
            (None, _, []) if let Some(sort) = self.usual_format(name) => Ok(sort),
            (None, _, _) => self.lexer.wrong(format!("unknown or unsupported sort {name}")),
        }
    }

    /// Read a sort, with these sorts for the parameters in its text.
    pub(crate) fn sort_from(
        &mut self,
        text: &str,
        params: &[String],
        args: &[Sort],
    ) -> Result<Sort> {
        let before = self.sorts.len();
        for (param, &arg) in params.iter().zip(args) {
            self.sorts.add(param, SortMeaning::Given(arg));
        }
        let mut lexer = Lexer::new(text);
        let mut reader = TermReader {
            lexer: &mut lexer,
            terms: self.terms,
            names: self.names,
            sorts: self.sorts,
            named: Vec::new(),
            outer_name: None,
            patterns: Vec::new(),
            is_proof: false,
        };
        let result = reader.sort();
        self.sorts.forget(before);
        result.or_else(|wrong| self.lexer.wrong(wrong.message))
    }
}

/// The number `whole.part`.
pub(crate) fn decimal(whole: &str, part: &str) -> Rational {
    let digits = [whole, part].concat();
    let numer = BigInt::parse_bytes(digits.as_bytes(), 10).expect("checked digits");
    Rational::new(numer, BigInt::from(10).pow(part.len() as u32))
}

/// A whole number as a real one.
pub(crate) fn to_real(terms: &mut Terms, term: Term) -> Term {
    match terms.number_of(term) {
        Some(number) => terms.number(Sort::REAL, &number),
        None => terms.make(Op::ToReal, &[term]),
    }
}

/// Z3 writes these names for divisions when it prints its own formulas. They mean what the
/// standard says, also for a division by 0.
fn name_in_z3(name: &str) -> Option<Op> {
    let divisions = [Op::BvUdiv, Op::BvUrem, Op::BvSdiv, Op::BvSrem, Op::BvSmod];
    divisions.into_iter().find(|op| name.strip_suffix("_i") == Some(op.name()))
}
