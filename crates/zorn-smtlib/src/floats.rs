//! Reading and writing floating-point numbers.

use num_bigint::BigInt;
use zorn_term::{Bits, Float, Format, Op, Rational, Rounding, Sort, SortKind, Term, Terms};

use crate::lexer::{Result, Token};
use crate::names::Meaning;
use crate::term::TermReader;

/// The short names of the ways to round.
const SHORT_NAMES: [(&str, Op); 5] = [
    ("RNE", Op::RoundNearestEven),
    ("RNA", Op::RoundNearestAway),
    ("RTP", Op::RoundPositive),
    ("RTN", Op::RoundNegative),
    ("RTZ", Op::RoundToZero),
];

/// The way to round with this short name.
pub(crate) fn short_name(name: &str) -> Option<Op> {
    SHORT_NAMES.iter().find(|(short, _)| *short == name).map(|&(_, op)| op)
}

impl TermReader<'_, '_> {
    /// The sort of floating-point numbers with one of the usual formats.
    pub(crate) fn usual_format(&mut self, name: &str) -> Option<Sort> {
        let (exponent, digits) = match name {
            "Float16" => (5, 11),
            "Float32" => (8, 24),
            "Float64" => (11, 53),
            "Float128" => (15, 113),
            _ => return None,
        };
        Some(self.terms.float_sort(Format { exponent, digits }))
    }

    /// The two numbers of a format and the closing parenthesis.
    pub(crate) fn format(&mut self) -> Result<Sort> {
        let (exponent, digits) = (self.lexer.number_u32()?, self.lexer.number_u32()?);
        if !self.lexer.skip_if(Token::Close)? {
            return self.lexer.wrong("a floating-point format has two numbers");
        }
        let sort = self.terms.sort_of_format(exponent, digits);
        sort.or_else(|error| self.lexer.wrong(error))
    }

    /// `(_ +oo 8 24)` and its like, after the name.
    pub(crate) fn special_float(&mut self, name: &str) -> Result<Term> {
        let sort = self.format()?;
        let &SortKind::Float(format) = self.terms.sort_kind(sort) else {
            unreachable!("a format gives such a sort")
        };
        let float = match name {
            "+oo" => Float::infinity(format, false),
            "-oo" => Float::infinity(format, true),
            "+zero" => Float::zero(format, false),
            "-zero" => Float::zero(format, true),
            _ => Float::nan(format),
        };
        Ok(self.terms.float(&float))
    }

    /// If a model said what this operator gives where SMT-LIB leaves it open, write that out.
    pub(crate) fn with_open_case(&mut self, term: Term) -> std::result::Result<Term, String> {
        let Some(name) = self.terms.open_case_name(term) else { return Ok(term) };
        let Some(Meaning::Macro(definition)) = self.names.get(&name).cloned() else {
            return Ok(term);
        };
        let args = self.terms.args(term).to_vec();
        let result = self.expand(&definition, &args[..definition.params.len()])?;
        let terms = &mut *self.terms;
        let (is_open, result) = match terms.op(term) {
            Op::FpMin | Op::FpMax => {
                let format = terms.format(term);
                let zeros = [true, false].map(|sign| terms.float(&Float::zero(format, sign)));
                let result = terms.make(Op::Ite, &[result, zeros[0], zeros[1]]);
                let mut parts = args.clone();
                parts.iter_mut().for_each(|part| *part = terms.make(Op::FpIsZero, &[*part]));
                parts.push(terms.make(Op::Distinct, &args));
                (terms.make(Op::And, &parts), result)
            }
            op => (does_not_fit(terms, op, term), result),
        };
        Ok(terms.make(Op::Ite, &[is_open, result, term]))
    }
}

/// Whether a number doesn't fit into a bit-vector after rounding.
fn does_not_fit(terms: &mut Terms, op: Op, term: Term) -> Term {
    let (width, args) = (terms.width(term), terms.args(term).to_vec());
    let least = if op == Op::FpToSbv { Bits::min_signed(width).to_signed() } else { 0.into() };
    // One more than the largest number.
    let end = &least + (BigInt::from(1) << width);
    // The next whole number can be too large for a small format, but not with one more bit.
    // For the largest exponent, it always fits, as nobody has so many digits.
    let Format { exponent, digits } = terms.format(args[1]);
    let wide = (exponent + 1).min(Terms::MAX_EXPONENT);
    let number = terms.make_indexed(Op::ToFp, &[wide, digits], &args);
    let whole = terms.make(Op::FpRound, &[args[0], number]);
    let number = terms.make(Op::FpToReal, &[whole]);
    let [least, end] = [least, end].map(|limit| terms.number(Sort::REAL, &Rational::from(limit)));
    let parts = [
        terms.make(Op::FpIsNan, &[whole]),
        terms.make(Op::FpIsInfinite, &[whole]),
        terms.make(Op::Lt, &[number, least]),
        terms.make(Op::Ge, &[number, end]),
    ];
    terms.make(Op::Or, &parts)
}

/// A floating-point number as SMT-LIB writes it.
pub(crate) fn show_float(float: &Float) -> String {
    let Format { exponent, digits } = float.format();
    let sign = if float.is_negative() { '-' } else { '+' };
    let special = |name: String| format!("(_ {name} {exponent} {digits})");
    if float.is_nan() {
        special("NaN".into())
    } else if float.is_infinite() {
        special(format!("{sign}oo"))
    } else if float.is_zero() {
        special(format!("{sign}zero"))
    } else {
        let part = |high, low| float.bits().extract(high, low);
        let last = digits - 1;
        let top = last + exponent;
        format!(
            "(fp {} #b{} #b{})",
            part(top, top),
            binary(&part(top - 1, last)),
            binary(&part(last - 1, 0))
        )
    }
}

/// All bits. The parts of a number read badly in base 16.
fn binary(bits: &Bits) -> String {
    (0..bits.width()).rev().map(|place| if bits.bit(place) { '1' } else { '0' }).collect()
}

/// A way to round as SMT-LIB writes it.
pub(crate) fn show_rounding(rounding: Rounding) -> &'static str {
    let place = Rounding::ALL.iter().position(|&other| other == rounding);
    SHORT_NAMES[place.expect("it is one of them")].1.name()
}
