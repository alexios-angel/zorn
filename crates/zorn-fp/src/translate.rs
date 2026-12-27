//! Formulas about floating-point numbers as formulas about bit-vectors, and their models back.

use std::sync::Arc;

use rustc_hash::FxHashMap;
use zorn_rewrite::Rewriter;
use zorn_term::{
    ArrayValue, Float, Format, Function, FunctionValue, Model, Op, Rounding, Sort, SortKind, Term,
    Terms, Value,
};

use crate::parts::mode_number;
use crate::words::Words;

/// Translates formulas, and remembers how.
#[derive(Default)]
pub struct Floats {
    /// What each term became, by its number.
    results: Vec<Option<Term>>,
    /// The functions on bit-vectors that stand for others.
    functions: FxHashMap<Function, Function>,
}

impl Floats {
    /// The same formula without floating-point numbers. It has a model if, and only if, the
    /// original one has. An error names what isn't supported.
    pub fn translate(
        &mut self,
        terms: &mut Terms,
        rewriter: &mut Rewriter,
        root: Term,
    ) -> Result<Term, String> {
        if !terms.has_floats() {
            return Ok(root);
        }
        self.results.resize(terms.len().max(self.results.len()), None);
        let words = &Words::new(terms, rewriter);
        let mut open = vec![root];
        while let Some(&term) = open.last() {
            if self.result(term).is_some() {
                open.pop();
                continue;
            }
            let before = open.len();
            let args = words.args(term);
            open.extend(args.into_iter().filter(|&arg| self.result(arg).is_none()));
            if open.len() == before {
                let result = self.step(words, term)?;
                self.results[term.index()] = Some(result);
                open.pop();
            }
        }
        Ok(self.result(root).expect("it was just found"))
    }

    fn result(&self, term: Term) -> Option<Term> {
        self.results[term.index()]
    }

    /// Translate a term whose arguments are done.
    fn step(&mut self, words: &Words<'_>, term: Term) -> Result<Term, String> {
        let (op, args) = (words.op(term), words.args(term));
        if op.is_about_floats() {
            return self.operator(words, term);
        }
        if let Some(mode) = words.with_terms(|terms| terms.rounding_of(term)) {
            return Ok(words.number(3, mode_number(mode)));
        }
        match op {
            Op::Apply => {
                if args.iter().any(|&arg| words.hides_floats(arg)) {
                    return Err("a function of arrays with floating-point numbers".into());
                }
                let function = words.with_terms(|terms| terms.function(term));
                Ok(self.application(words, function.expect("an application"), &args))
            }
            Op::Eq | Op::Distinct if words.hides_floats(args[0]) => {
                Err("an equation between arrays with floating-point numbers".into())
            }
            Op::Var if words.is_about_floats(term) => {
                Err("a quantifier about floating-point numbers".into())
            }
            // NaN is equal to itself here, and the two zeros aren't equal.
            Op::Eq | Op::Distinct => Ok(words.make(op, &self.exact_args(words, &args))),
            Op::Ite => {
                Ok(words.if_else(self.done(args[0]), self.done(args[1]), self.done(args[2])))
            }
            Op::ConstArray => {
                let sort = words.with_terms(|terms| plain_sort(terms, terms.sort(term)));
                Ok(words.make_indexed(op, &[sort.index()], &self.exact_args(words, &args)))
            }
            Op::Select | Op::Store => {
                let result = words.make(op, &self.exact_args(words, &args));
                Ok(words.known(words.sort(term), result))
            }
            _ => {
                let same: Vec<Term> = args.iter().map(|&arg| self.done(arg)).collect();
                if same == args {
                    return Ok(term);
                }
                Ok(words.simplify(words.with_terms(|terms| terms.with_args(term, &same))))
            }
        }
    }

    fn done(&self, term: Term) -> Term {
        self.result(term).expect("arguments come first")
    }

    /// The bits of a term in the only form that they have in functions and arrays, where NaN
    /// is one value and not many.
    fn exact(&self, words: &Words<'_>, term: Term) -> Term {
        match words.format(term) {
            Some(format) if !words.gives_one_nan(term) => {
                words.with_one_nan(format, self.done(term))
            }
            _ => self.done(term),
        }
    }

    fn exact_args(&self, words: &Words<'_>, args: &[Term]) -> Vec<Term> {
        args.iter().map(|&arg| self.exact(words, arg)).collect()
    }

    fn application(&mut self, words: &Words<'_>, function: Function, args: &[Term]) -> Term {
        let args = self.exact_args(words, args);
        let (sort, result) = words.with_terms(|terms| {
            let copy = self.functions.entry(function);
            let copy = *copy.or_insert_with(|| plain_function(terms, function));
            let result = terms.apply(copy, &args).expect("the sorts were changed in both");
            (terms.signature(function).result, result)
        });
        words.known(sort, words.simplify(result))
    }

    /// Translate an operator on floating-point numbers.
    fn operator(&mut self, words: &Words<'_>, term: Term) -> Result<Term, String> {
        use Op::*;
        let (op, args) = (words.op(term), words.args(term));
        let bits: Vec<Term> = args.iter().map(|&arg| self.done(arg)).collect();
        let format = || words.format(*args.last().expect("it has arguments")).expect("a number");
        Ok(match op {
            FpLe | FpLt | FpGe | FpGt | FpEq => order(words, op, format(), &bits),
            Fp => words.join(words.join(bits[0], bits[1]), bits[2]),
            ToFp if bits.len() == 1 => bits[0],
            ToFp | ToFpUnsigned => return conversion(words, term, bits[0], bits[1]),
            FpMin | FpMax => self.min_or_max(words, term, bits[0], bits[1]),
            FpRem => words.remainder(format(), bits[0], bits[1]),
            FpToUbv | FpToSbv => self.word_of_float(words, term, format(), &bits),
            FpToBits => self.exact(words, args[0]),
            FpToReal => return Err("fp.to_real of an unknown number".into()),
            _ if bits.len() == 1 => with_one(words, op, format(), bits[0]),
            _ => rounded(words, op, format(), &bits),
        })
    }

    /// The nearest whole number, or whatever the model says if it doesn't fit.
    fn word_of_float(
        &mut self,
        words: &Words<'_>,
        term: Term,
        format: Format,
        bits: &[Term],
    ) -> Term {
        let size = (words.width(term), words.op(term) == Op::FpToSbv);
        let (word, fits) = words.float_to_word(format, words.mode(bits[0]), bits[1], size);
        let function = words.with_terms(|terms| terms.open_case(term));
        let other = self.application(words, function, &words.args(term));
        words.if_else(fits, word, other)
    }

    /// The smaller or the larger number. A number is preferred to NaN, and SMT-LIB doesn't
    /// say which one of two different zeros it is.
    fn min_or_max(&mut self, words: &Words<'_>, term: Term, a: Term, b: Term) -> Term {
        let format = words.format(term).expect("it's a number");
        let is_first = match words.op(term) {
            Op::FpMin => words.is_less(format, a, b),
            _ => words.is_less(format, b, a),
        };
        let is_other = words.differ(words.is_negative(a), words.is_negative(b));
        let is_open = words.all(&[words.is_same_number(format, a, b), is_other]);
        let function = words.with_terms(|terms| terms.open_case(term));
        let is_negative = self.application(words, function, &words.args(term)[..1]);
        let zero = words.signed_zero(format, is_negative);
        let nans = [a, b].map(|bits| words.is_nan(format, bits));
        words.first_of(&[(nans[0], b), (nans[1], a), (is_open, zero), (is_first, a)], b)
    }

    /// What a term became, if it was translated.
    pub fn bits(&self, term: Term) -> Option<Term> {
        self.results.get(term.index()).copied().flatten()
    }

    /// The function on bit-vectors that stands for this one.
    pub fn plain(&self, function: Function) -> Function {
        self.functions.get(&function).copied().unwrap_or(function)
    }

    /// The model of the original formulas that belongs to one of the translated ones.
    pub fn model(&self, terms: &Terms, plain: Model) -> Model {
        if self.functions.iter().all(|(function, copy)| function == copy) {
            return plain;
        }
        let mut model = plain.without_functions();
        let changed: FxHashMap<Function, Function> =
            self.functions.iter().map(|(&function, &copy)| (copy, function)).collect();
        for copy in plain.functions() {
            let value = plain.function(copy).expect("the model has it");
            match changed.get(&copy).filter(|&&function| function != copy) {
                Some(&function) => {
                    model.set_function(function, function_value(terms, function, value));
                }
                None => model.set_function(copy, value.clone()),
            }
        }
        model
    }
}

/// The results of a function for the values that the arguments of the original one can have.
fn function_value(terms: &Terms, function: Function, plain: &FunctionValue) -> FunctionValue {
    let signature = terms.signature(function);
    let result = |plain: &Value| original_value(terms, signature.result, plain);
    let entries = plain.entries.iter().filter_map(|(args, value)| {
        let args =
            signature.params.iter().zip(args).map(|(&sort, arg)| exact_value(terms, sort, arg));
        Some((args.collect::<Option<Vec<Value>>>()?, result(value)))
    });
    FunctionValue { entries: entries.collect(), default: result(&plain.default) }
}

/// The value that some bits stand for.
fn original_value(terms: &Terms, sort: Sort, plain: &Value) -> Value {
    match *terms.sort_kind(sort) {
        SortKind::Float(format) => Value::Float(Float::from_bits(format, plain.as_bits())),
        SortKind::Rounding => {
            let number = plain.as_bits().to_u64().expect("it has 3 bits") as usize;
            Value::Rounding(Rounding::ALL.get(number).copied().unwrap_or(Rounding::Zero))
        }
        SortKind::Array { index, element } => {
            let array = plain.as_array();
            let entries = array.entries.iter().filter_map(|(place, value)| {
                let place = exact_value(terms, index, place)?;
                Some((place, original_value(terms, element, value)))
            });
            let entries = entries.collect();
            let default = original_value(terms, element, &array.default);
            Value::Array(Arc::new(ArrayValue { entries, default }.canonical(terms, sort)))
        }
        _ => plain.clone(),
    }
}

/// Like [`original_value`], but only for the bits that stand for a value in functions and
/// arrays. No formula asks what those give for others.
fn exact_value(terms: &Terms, sort: Sort, plain: &Value) -> Option<Value> {
    let value = original_value(terms, sort, plain);
    let is_exact = match &value {
        Value::Float(float) => float.bits() == plain.as_bits(),
        Value::Rounding(mode) => plain.as_bits().to_u64() == Some(mode_number(*mode) as u64),
        _ => true,
    };
    is_exact.then_some(value)
}

/// The nearest number to one of another kind.
fn conversion(words: &Words<'_>, term: Term, mode: Term, number: Term) -> Result<Term, String> {
    let to = words.format(term).expect("it's a number");
    let original = words.args(term)[1];
    if let Some(from) = words.format(original) {
        let is_same = from == to;
        let converted = || words.convert(from, to, words.mode(mode), number);
        return Ok(if is_same { words.with_one_nan(to, number) } else { converted() });
    }
    if words.sort(original) != Sort::REAL {
        let is_signed = words.op(term) == Op::ToFp;
        return Ok(words.word_to_float(to, words.mode(mode), number, is_signed));
    }
    let number = words.with_terms(|terms| terms.number_of(original));
    let number = number.ok_or("to_fp of an unknown real number")?;
    let cases = Rounding::ALL.map(|way| {
        let word = words.constant(Float::round(to, way, &number).bits());
        (words.is(mode, mode_number(way)), word)
    });
    Ok(words.first_of(&cases, cases[4].1))
}

/// `fp.eq`, `fp.lt` and their like, for two numbers or more.
fn order(words: &Words<'_>, op: Op, format: Format, args: &[Term]) -> Term {
    let is_less = |a, b| words.is_less(format, a, b);
    let is_same = |a, b| words.is_same_number(format, a, b);
    let pairs = args.windows(2).map(|pair| (pair[0], pair[1])).map(|(a, b)| match op {
        Op::FpEq => is_same(a, b),
        Op::FpLt => is_less(a, b),
        Op::FpGt => is_less(b, a),
        Op::FpLe => words.any(&[is_less(a, b), is_same(a, b)]),
        _ => words.any(&[is_less(b, a), is_same(a, b)]),
    });
    words.all(&pairs.collect::<Vec<Term>>())
}

/// The operators that only look at the bits of one number.
fn with_one(words: &Words<'_>, op: Op, format: Format, bits: Term) -> Term {
    let [is_low, no_digits, is_highest] = words.kind(format, bits);
    let is_negative = words.is_negative(bits);
    let not_nan = words.not(words.is_nan(format, bits));
    match op {
        Op::FpAbs => words.join(words.zeros(1), words.size(bits)),
        Op::FpNeg => words.negative(bits),
        Op::FpIsNan => words.not(not_nan),
        Op::FpIsInfinite => words.all(&[is_highest, no_digits]),
        Op::FpIsZero => words.all(&[is_low, no_digits]),
        Op::FpIsSubnormal => words.all(&[is_low, words.not(no_digits)]),
        Op::FpIsNormal => words.not(words.any(&[is_low, is_highest])),
        Op::FpIsNegative => words.all(&[not_nan, is_negative]),
        Op::FpIsPositive => words.all(&[not_nan, words.not(is_negative)]),
        _ => unreachable!("{} takes more arguments", op.name()),
    }
}

/// The operators whose result has to be rounded.
fn rounded(words: &Words<'_>, op: Op, format: Format, args: &[Term]) -> Term {
    let mode = words.mode(args[0]);
    // The order of two arguments doesn't matter, so both orders should give the same circuit.
    let ordered = |a: Term, b: Term| if a.index() <= b.index() { [a, b] } else { [b, a] };
    match (op, &args[1..]) {
        (Op::FpAdd, &[a, b]) => words.sum(format, mode, ordered(a, b)),
        (Op::FpSub, &[a, b]) => words.sum(format, mode, ordered(a, words.negative(b))),
        (Op::FpMul, &[a, b]) => words.product(format, mode, ordered(a, b)),
        (Op::FpDiv, &[a, b]) => words.quotient(format, mode, a, b),
        (Op::FpFma, &[a, b, c]) => words.product_and_sum(format, mode, ordered(a, b), c),
        (Op::FpSqrt, &[a]) => words.root(format, mode, a),
        (Op::FpRound, &[a]) => words.round_to_integral(format, mode, a),
        _ => unreachable!("{} isn't rounded", op.name()),
    }
}

impl Words<'_> {
    fn op(&self, term: Term) -> Op {
        self.with_terms(|terms| terms.op(term))
    }

    fn args(&self, term: Term) -> Vec<Term> {
        self.with_terms(|terms| terms.args(term).to_vec())
    }

    fn sort(&self, term: Term) -> Sort {
        self.with_terms(|terms| terms.sort(term))
    }

    /// The format of a term, if it's a floating-point number.
    fn format(&self, term: Term) -> Option<Format> {
        self.with_terms(|terms| match *terms.sort_kind(terms.sort(term)) {
            SortKind::Float(format) => Some(format),
            _ => None,
        })
    }

    /// Whether the bits of a term are never those of an unusual NaN.
    fn gives_one_nan(&self, term: Term) -> bool {
        use Op::*;
        match self.op(term) {
            ToFp => self.args(term).len() == 2,
            FpAdd | FpSub | FpMul | FpDiv | FpFma | FpSqrt | FpRem | FpRound | ToFpUnsigned => true,
            _ => false,
        }
    }

    /// Whether a term is a floating-point number, a way to round, or an array of these.
    fn is_about_floats(&self, term: Term) -> bool {
        self.with_terms(|terms| {
            let sort = terms.sort(term);
            plain_sort(terms, sort) != sort
        })
    }

    /// Whether a term is an array with floating-point numbers inside. Two arrays of bits can
    /// differ although they stand for the same one, so they can't be compared.
    fn hides_floats(&self, term: Term) -> bool {
        self.with_terms(|terms| {
            let sort = terms.sort(term);
            let is_array = matches!(terms.sort_kind(sort), SortKind::Array { .. });
            is_array && plain_sort(terms, sort) != sort
        })
    }

    /// What a function or an array gives, if it isn't a floating-point number.
    fn known(&self, sort: Sort, result: Term) -> Term {
        if sort == Sort::ROUNDING { self.known_mode(result) } else { result }
    }
}

/// The sort without floating-point numbers.
fn plain_sort(terms: &mut Terms, sort: Sort) -> Sort {
    match *terms.sort_kind(sort) {
        SortKind::Float(format) => terms.bit_vec_sort(format.width()),
        SortKind::Rounding => terms.bit_vec_sort(3),
        SortKind::Array { index, element } => {
            let (index, element) = (plain_sort(terms, index), plain_sort(terms, element));
            terms.array_sort(index, element)
        }
        _ => sort,
    }
}

/// The function that stands for another one, or the same one if nothing has to change.
fn plain_function(terms: &mut Terms, function: Function) -> Function {
    let signature = terms.signature(function).clone();
    let params: Vec<Sort> = signature.params.iter().map(|&sort| plain_sort(terms, sort)).collect();
    let result = plain_sort(terms, signature.result);
    if params == *signature.params && result == signature.result {
        return function;
    }
    let name = format!("{}{}", Terms::BITS_OF, signature.name);
    let declare = if terms.is_fresh(function) { Terms::fresh_function } else { Terms::declare };
    declare(terms, &name, &params, result)
}
