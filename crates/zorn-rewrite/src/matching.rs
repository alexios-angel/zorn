//! Finding out whether a rule applies, and building its result.

use zorn_term::{Bits, Op, Sort, SortKind, Term, Terms};

use crate::pattern::{Condition, MAX_LETTERS, Number, Pattern, Property, Rule};
use crate::sum::differ;

/// What the letters of a rule stand for.
#[derive(Clone, Copy, Default)]
pub(crate) struct Letters {
    pub(crate) terms: [Option<Term>; MAX_LETTERS],
    pub(crate) numbers: [Option<i64>; MAX_LETTERS],
}

/// What is still to be matched. It's a list, so that the second order of a
/// commutative operator can be tried when something fails later.
enum Goals<'a> {
    Done(&'a [Condition]),
    Term(&'a Pattern, Term, &'a Goals<'a>),
    /// The numbers of an indexed operator come after its arguments, because they
    /// can depend on their widths.
    Numbers(&'a [Number], Term, &'a Goals<'a>),
}

impl Rule {
    /// The result for this term, if the rule applies.
    pub(crate) fn apply(&self, terms: &mut Terms, term: Term) -> Option<Term> {
        let letters = self.letters(terms, term)?;
        let sort = terms.sort(term);
        let result = build(terms, &self.result, width_of(terms, sort), &letters);
        Some(result.unwrap_or_else(|error| panic!("rule {}: {error}", self.name)))
    }

    /// What the letters stand for in this term, if the rule applies.
    pub(crate) fn letters(&self, terms: &Terms, term: Term) -> Option<Letters> {
        let done = Goals::Done(&self.conditions);
        solve(terms, &Goals::Term(&self.pattern, term, &done), Letters::default())
    }
}

/// The width of a sort, if it's a sort of bit-vectors.
pub(crate) fn width_of(terms: &Terms, sort: Sort) -> Option<u32> {
    match terms.sort_kind(sort) {
        SortKind::BitVec(width) => Some(*width),
        _ => None,
    }
}

fn solve(terms: &Terms, goals: &Goals<'_>, mut letters: Letters) -> Option<Letters> {
    match *goals {
        Goals::Done(conditions) => {
            conditions.iter().all(|condition| holds(terms, condition, &letters)).then_some(letters)
        }
        Goals::Numbers(numbers, term, next) => {
            for (number, param) in numbers.iter().zip(terms.params(term)) {
                let param = i64::from(param);
                match *number {
                    Number::Letter(letter) if letters.numbers[letter].is_none() => {
                        letters.numbers[letter] = Some(param);
                    }
                    ref number if compute(terms, number, &letters) == param => {}
                    _ => return None,
                }
            }
            solve(terms, next, letters)
        }
        Goals::Term(pattern, term, next) => match pattern {
            Pattern::Any(letter) => bind(terms, *letter, term, next, letters),
            Pattern::Value(letter) if terms.op(term) == Op::BvValue => {
                bind(terms, *letter, term, next, letters)
            }
            Pattern::Number(number) if is_number(terms, term, *number) => {
                solve(terms, next, letters)
            }
            Pattern::Apply { op, params, args } if terms.op(term) == *op => {
                let after = Goals::Numbers(params, term, next);
                solve_args(terms, *op, args, terms.args(term), &after, letters)
            }
            _ => None,
        },
    }
}

fn bind(
    terms: &Terms,
    letter: usize,
    term: Term,
    next: &Goals<'_>,
    mut letters: Letters,
) -> Option<Letters> {
    if *letters.terms[letter].get_or_insert(term) == term {
        solve(terms, next, letters)
    } else {
        None
    }
}

fn solve_args(
    terms: &Terms,
    op: Op,
    patterns: &[Pattern],
    args: &[Term],
    after: &Goals<'_>,
    letters: Letters,
) -> Option<Letters> {
    match (patterns, args) {
        ([], []) => solve(terms, after, letters),
        ([p], &[a]) => solve(terms, &Goals::Term(p, a, after), letters),
        ([p, q], &[a, b]) => {
            let in_order = solve(terms, &Goals::Term(p, a, &Goals::Term(q, b, after)), letters);
            if in_order.is_some() || !op.is_commutative() || a == b {
                return in_order;
            }
            solve(terms, &Goals::Term(p, b, &Goals::Term(q, a, after)), letters)
        }
        ([p, q, r], &[a, b, c]) => {
            let last = Goals::Term(r, c, after);
            solve(terms, &Goals::Term(p, a, &Goals::Term(q, b, &last)), letters)
        }
        _ => None,
    }
}

/// Whether a term is the value 0, 1 or -1.
fn is_number(terms: &Terms, term: Term, number: i32) -> bool {
    terms.bits_of(term).is_some_and(|bits| match number {
        0 => bits.is_zero(),
        1 => bits.is_one(),
        _ => bits.is_ones(),
    })
}

fn holds(terms: &Terms, condition: &Condition, letters: &Letters) -> bool {
    let compute = |number| compute(terms, number, letters);
    let term = |letter: usize| letters.terms[letter].expect("the pattern has the letter");
    match condition {
        Condition::Less(a, b) => compute(a) < compute(b),
        Condition::AtMost(a, b) => compute(a) <= compute(b),
        Condition::Equal(a, b) => compute(a) == compute(b),
        Condition::Differ(a, b) => differ(terms, term(*a), term(*b)),
        Condition::Before(a, b) => term(*a) < term(*b),
    }
}

/// Numbers beyond this are only compared, never used.
const LARGE: u64 = 1 << 40;

fn compute(terms: &Terms, number: &Number, letters: &Letters) -> i64 {
    let both = |pair: &(Number, Number)| {
        (compute(terms, &pair.0, letters), compute(terms, &pair.1, letters))
    };
    match number {
        Number::Known(number) => *number,
        Number::Letter(letter) => letters.numbers[*letter].expect("the pattern has the letter"),
        Number::Add(pair) => both(pair).0 + both(pair).1,
        Number::Subtract(pair) => both(pair).0 - both(pair).1,
        Number::Remainder(pair) => both(pair).0.rem_euclid(both(pair).1),
        Number::Of(property, letter) => {
            property_of(terms, *property, letters.terms[*letter].expect("the letter is known"))
        }
    }
}

fn property_of(terms: &Terms, property: Property, term: Term) -> i64 {
    if let Property::Width = property {
        return terms.width(term).into();
    }
    let bits = terms.bits_of(term).expect("only values have this property");
    let width = bits.width();
    let equal_from = |first: u32, value: bool| {
        (0..width).take_while(|&place| bits.bit(first.abs_diff(place)) == value).count() as i64
    };
    match property {
        Property::Width => unreachable!("it was answered above"),
        Property::Value => bits.to_u64().map_or(LARGE, |value| value.min(LARGE)) as i64,
        Property::Log2 => bits.power_of_two().map_or(-1, i64::from),
        Property::Runs => {
            1 + (1..width).filter(|&place| bits.bit(place) != bits.bit(place - 1)).count() as i64
        }
        Property::Zeros => equal_from(width - 1, false),
        Property::Ones => equal_from(width - 1, true),
        Property::LowZeros => equal_from(0, false),
    }
}

/// Build the term that a pattern describes. `width` is the width that the place
/// asks for, if it's known.
pub(crate) fn build(
    terms: &mut Terms,
    pattern: &Pattern,
    width: Option<u32>,
    letters: &Letters,
) -> Result<Term, String> {
    let compute = |terms: &Terms, number: &Number| {
        let result = compute(terms, number, letters);
        u32::try_from(result).map_err(|_| format!("{result} can't be the place of a bit"))
    };
    match pattern {
        Pattern::Any(letter) | Pattern::Value(letter) => {
            Ok(letters.terms[*letter].expect("the pattern has the letter"))
        }
        Pattern::Number(number) => {
            let width = width.ok_or("the width isn't known here")?;
            Ok(value(terms, *number, width))
        }
        Pattern::Bits(number, width) => match compute(terms, width)? {
            0 => Err("a bit-vector has at least one bit".into()),
            width => Ok(value(terms, *number, width)),
        },
        Pattern::Apply { op, params, args } => {
            let args = build_args(terms, *op, args, width, letters)?;
            let params: Result<Vec<u32>, String> =
                params.iter().map(|param| compute(terms, param)).collect();
            terms.add(*op, &params?, &args)
        }
    }
}

/// Numbers such as 0 take their width from the arguments beside them.
fn build_args(
    terms: &mut Terms,
    op: Op,
    patterns: &[Pattern],
    width: Option<u32>,
    letters: &Letters,
) -> Result<Vec<Term>, String> {
    let mut width = if keeps_width(op) { width } else { None };
    let mut args = vec![None; patterns.len()];
    for (arg, pattern) in args.iter_mut().zip(patterns) {
        if !matches!(pattern, Pattern::Number(_)) {
            let term = build(terms, pattern, width, letters)?;
            let sort = terms.sort(term);
            width = width.or(width_of(terms, sort));
            *arg = Some(term);
        }
    }
    let rest = args.into_iter().zip(patterns).map(|(arg, pattern)| match arg {
        Some(term) => Ok(term),
        None if op == Op::Concat => Err("concat needs (bits 0 width) here".into()),
        None => build(terms, pattern, width, letters),
    });
    rest.collect()
}

/// Whether the arguments are as wide as the result.
fn keeps_width(op: Op) -> bool {
    use Op::*;
    matches!(
        op,
        Ite | BvNot | BvNeg | BvAnd | BvXor | BvAdd | BvSub | BvMul | BvUdiv | BvUrem | BvShl
    )
}

/// The value 0, 1 or -1.
fn value(terms: &mut Terms, number: i32, width: u32) -> Term {
    let bits = match number {
        0 => Bits::zero(width),
        1 => Bits::one(width),
        _ => Bits::ones(width),
    };
    terms.bits(&bits)
}
