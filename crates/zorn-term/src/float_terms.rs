//! Terms for floating-point values, and for what SMT-LIB leaves open about them.

use crate::bits::Bits;
use crate::float::{Float, Format, Rounding};
use crate::op::Op;
use crate::sort::{Sort, SortKind};
use crate::terms::{Function, Signature, Term, Terms};

const ROUNDINGS: [(Op, Rounding); 5] = [
    (Op::RoundNearestEven, Rounding::NearestEven),
    (Op::RoundNearestAway, Rounding::NearestAway),
    (Op::RoundPositive, Rounding::Positive),
    (Op::RoundNegative, Rounding::Negative),
    (Op::RoundToZero, Rounding::Zero),
];

impl Terms {
    /// How the names of the functions from [`Terms::open_case`] start.
    pub const OPEN_CASE: &str = "@fp.";
    /// How the names of functions start that give bits in place of floating-point numbers. The
    /// name of the original one follows.
    pub const BITS_OF: &str = "@fp.bits.";

    /// The format of a floating-point number.
    pub fn format(&self, term: Term) -> Format {
        match *self.sort_kind(self.sort(term)) {
            SortKind::Float(format) => format,
            _ => panic!("a term of sort {} has no format", self.show_sort(self.sort(term))),
        }
    }

    /// The term for a floating-point value.
    pub fn float(&mut self, float: &Float) -> Term {
        let (bits, sign, digits) =
            (float.bits(), float.format().width() - 1, float.format().digits - 1);
        let parts = [(sign, sign), (sign - 1, digits), (digits - 1, 0)];
        let parts = parts.map(|(high, low)| self.bits(&bits.extract(high, low)));
        self.make(Op::Fp, &parts)
    }

    /// The value of a term that is written as a floating-point value.
    pub fn float_of(&self, term: Term) -> Option<Float> {
        let (Op::Fp, &[sign, exponent, digits]) = (self.op(term), self.args(term)) else {
            return None;
        };
        let bits = self.bits_of(sign)?.concat(&self.bits_of(exponent)?);
        Some(Float::from_bits(self.format(term), &bits.concat(&self.bits_of(digits)?)))
    }

    /// The term for a way to round.
    pub fn rounding(&mut self, rounding: Rounding) -> Term {
        let same = ROUNDINGS.iter().find(|(_, other)| *other == rounding);
        self.make(same.expect("all of them are in the list").0, &[])
    }

    /// The way to round that a term is written as.
    pub fn rounding_of(&self, term: Term) -> Option<Rounding> {
        ROUNDINGS.iter().find(|(op, _)| *op == self.op(term)).map(|&(_, rounding)| rounding)
    }

    /// Whether SMT-LIB leaves open what an operator gives for these arguments, which are values.
    pub fn is_left_open(&self, term: Term) -> bool {
        let float = |place: usize| self.float_of(self.args(term)[place]).expect("it's a value");
        match self.op(term) {
            Op::FpMin | Op::FpMax => {
                let (a, b) = (float(0), float(1));
                a.is_zero() && b.is_zero() && a != b
            }
            op @ (Op::FpToUbv | Op::FpToSbv) => {
                let mode = self.rounding_of(self.args(term)[0]).expect("it's a value");
                let fits = |number| Bits::fitting(self.param(term, 0), &number, op == Op::FpToSbv);
                float(1).to_integer(mode).and_then(fits).is_none()
            }
            Op::FpToReal => float(0).number().is_none(),
            _ => false,
        }
    }

    /// The function that says what an operator on floating-point numbers gives where SMT-LIB
    /// leaves that open. Every model can choose it.
    ///
    /// For numbers that don't fit into a bit-vector, it takes the arguments of the operator.
    /// For the smaller or the larger one of two zeros with different signs, it takes the first
    /// of them, and says whether the result is the negative one.
    pub fn open_case(&mut self, term: Term) -> Function {
        let Signature { name, params, result } = self.open_signature(term);
        self.declare(&name, &params, result)
    }

    /// Like [`Terms::open_case`], if anybody has asked for this function already.
    pub fn known_open_case(&self, term: Term) -> Option<Function> {
        self.known(&self.open_signature(term))
    }

    /// The name of the function [`Terms::open_case`], if the term needs one.
    pub fn open_case_name(&self, term: Term) -> Option<String> {
        let start = match self.op(term) {
            Op::FpMin => "min0".to_string(),
            Op::FpMax => "max0".to_string(),
            Op::FpToUbv => format!("to_ubv{}", self.param(term, 0)),
            Op::FpToSbv => format!("to_sbv{}", self.param(term, 0)),
            _ => return None,
        };
        let last = self.args(term).last().expect("it has arguments");
        let Format { exponent, digits } = self.format(*last);
        Some(format!("{}{start}_{exponent}_{digits}", Terms::OPEN_CASE))
    }

    fn open_signature(&self, term: Term) -> Signature {
        let name = self.open_case_name(term).expect("SMT-LIB defines the others everywhere");
        let is_choice = matches!(self.op(term), Op::FpMin | Op::FpMax);
        let args = if is_choice { &self.args(term)[..1] } else { self.args(term) };
        let params = args.iter().map(|&arg| self.sort(arg)).collect();
        let result = if is_choice { Sort::BOOL } else { self.sort(term) };
        Signature { name: name.into(), params, result }
    }
}
