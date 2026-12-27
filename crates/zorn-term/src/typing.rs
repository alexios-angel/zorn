//! Which sorts each operator takes, and which sort it gives.

use crate::float::Format;
use crate::op::Op;
use crate::sort::{Sort, SortKind};
use crate::terms::{Term, Terms};

impl Terms {
    /// The largest width of a bit-vector. It keeps widths far from overflowing.
    pub const MAX_WIDTH: u32 = 1 << 28;
    /// The most bits of an exponent. The exact value of a number with more would be too long.
    pub const MAX_EXPONENT: u32 = 20;

    /// The sort of a term that isn't built yet. An error says what doesn't fit.
    pub(crate) fn result_sort(
        &mut self,
        op: Op,
        params: &[u32],
        args: &[Term],
    ) -> Result<Sort, String> {
        use Op::*;
        if params.len() != op.num_params() {
            return Err(format!("{} needs {} numbers", op.name(), op.num_params()));
        }
        match op {
            BvValue | NumValue => unreachable!("values have constructors of their own"),
            True | False => self.takes(op, args, 0, 0).map(|()| Sort::BOOL),
            RoundNearestEven | RoundNearestAway | RoundPositive | RoundNegative | RoundToZero => {
                self.takes(op, args, 0, 0).map(|()| self.rounding_sort())
            }
            Not => self.takes_bool(op, args, 1),
            And | Or | Xor | Implies => self.takes_bool(op, args, usize::MAX),
            Eq | Distinct => {
                self.takes(op, args, 2, usize::MAX)?;
                self.one_sort(op, args).map(|_| Sort::BOOL)
            }
            Ite => {
                self.takes(op, args, 3, 3)?;
                self.takes_bool(op, &args[..1], 1)?;
                self.one_sort(op, &args[1..])
            }
            Apply => self.applied_sort(params[0], args),
            Var => {
                self.takes(op, args, 0, 0)?;
                self.applied_sort(params[1], &[])
            }
            Forall | Exists => {
                self.meet_quantifier();
                self.binds(op, params[0], args).map(|()| Sort::BOOL)
            }
            Pattern => self.takes(op, args, 1, usize::MAX).map(|()| Sort::BOOL),
            Add | Sub | Mul | Div | IntDiv | Mod | Abs | Le | Lt | Ge | Gt | ToReal | ToInt
            | IsInt | Divisible => self.number_result(op, args),
            Select | Store | ConstArray | ArrayDiff => self.array_result(op, params, args),
            _ if op.is_about_floats() => self.float_result(op, params, args),
            _ => self.bits_result(op, params, args),
        }
    }

    /// The sort of an operator on bit-vectors.
    fn bits_result(&mut self, op: Op, params: &[u32], args: &[Term]) -> Result<Sort, String> {
        use Op::*;
        match op {
            BvNot | BvNeg => self.takes_width(op, args, 1, 1).map(|_| self.sort(args[0])),
            BvAnd | BvOr | BvXor | BvAdd | BvMul => {
                self.takes_width(op, args, 2, usize::MAX).map(|_| self.sort(args[0]))
            }
            BvNand | BvNor | BvXnor | BvSub | BvUdiv | BvUrem | BvSdiv | BvSrem | BvSmod
            | BvShl | BvLshr | BvAshr => {
                self.takes_width(op, args, 2, 2).map(|_| self.sort(args[0]))
            }
            BvUlt | BvUle | BvUgt | BvUge | BvSlt | BvSle | BvSgt | BvSge | BvUaddo | BvSaddo
            | BvUmulo | BvSmulo | BvUsubo | BvSsubo | BvSdivo => {
                self.takes_width(op, args, 2, 2).map(|_| Sort::BOOL)
            }
            BvNego => self.takes_width(op, args, 1, 1).map(|_| Sort::BOOL),
            BvComp => self.takes_width(op, args, 2, 2).map(|_| self.bit_vec_sort(1)),
            Concat => {
                self.takes(op, args, 2, usize::MAX)?;
                let widths = args.iter().map(|&arg| self.width_for(op, arg));
                let width = widths.sum::<Result<u64, String>>()?;
                self.sort_of_width(op, width)
            }
            Extract | ZeroExtend | SignExtend | RotateLeft | RotateRight | Repeat => {
                self.takes(op, args, 1, 1)?;
                let width = self.width_for(op, args[0])?;
                let width = indexed_width(op, params, width)?;
                self.sort_of_width(op, width)
            }
            BitOf => match self.takes_width(op, args, 1, 1)? {
                width if u64::from(params[0]) < width => Ok(Sort::BOOL),
                width => Err(format!("{width} bits have no place {}", params[0])),
            },
            FromBits => {
                self.takes_bool(op, args, usize::MAX)?;
                self.sort_of_width(op, args.len() as u64)
            }
            _ => unreachable!("{} has nothing to do with bit-vectors", op.name()),
        }
    }

    /// The sort of an operator on numbers.
    fn number_result(&self, op: Op, args: &[Term]) -> Result<Sort, String> {
        use Op::*;
        let (min, max) = match op {
            Add | Sub | Mul => (1, usize::MAX),
            Div | IntDiv | Le | Lt | Ge | Gt => (2, usize::MAX),
            Mod => (2, 2),
            _ => (1, 1),
        };
        self.takes(op, args, min, max)?;
        let sort = match op {
            Div | ToInt | IsInt => Sort::REAL,
            IntDiv | Mod | ToReal | Divisible => Sort::INT,
            _ => self.sort(args[0]),
        };
        if !matches!(self.sort_kind(sort), SortKind::Int | SortKind::Real) {
            return Err(format!("{} needs numbers, not {}", op.name(), self.show_sort(sort)));
        }
        args.iter().try_for_each(|&arg| self.has_sort(op, arg, sort))?;
        Ok(match op {
            Le | Lt | Ge | Gt | IsInt | Divisible => Sort::BOOL,
            ToReal => Sort::REAL,
            ToInt => Sort::INT,
            _ => sort,
        })
    }

    /// The sort of an operator on floating-point numbers.
    fn float_result(&mut self, op: Op, params: &[u32], args: &[Term]) -> Result<Sort, String> {
        use Op::*;
        let (num_floats, is_rounded) = match op {
            Fp => return self.float_of_parts(args),
            ToFp | ToFpUnsigned => return self.converted(op, params, args),
            FpLe | FpLt | FpGe | FpGt | FpEq => {
                self.takes(op, args, 2, usize::MAX)?;
                (args.len(), false)
            }
            FpFma => (3, true),
            FpAdd | FpSub | FpMul | FpDiv => (2, true),
            FpRem | FpMin | FpMax => (2, false),
            FpSqrt | FpRound | FpToUbv | FpToSbv => (1, true),
            _ => (1, false),
        };
        let count = num_floats + usize::from(is_rounded);
        self.takes(op, args, count, count)?;
        if is_rounded {
            self.has_sort(op, args[0], Sort::ROUNDING)?;
        }
        let sort = self.one_sort(op, &args[usize::from(is_rounded)..])?;
        if !matches!(self.sort_kind(sort), SortKind::Float(_)) {
            let sort = self.show_sort(sort);
            return Err(format!("{} needs floating-point numbers, not {sort}", op.name()));
        }
        Ok(match op {
            FpToReal => Sort::REAL,
            FpToBits => self.bit_vec_sort(self.format(args[0]).width()),
            FpToUbv | FpToSbv => return self.sort_of_width(op, params[0].into()),
            FpLe | FpLt | FpGe | FpGt | FpEq | FpIsNormal | FpIsSubnormal | FpIsZero
            | FpIsInfinite | FpIsNan | FpIsNegative | FpIsPositive => Sort::BOOL,
            _ => sort,
        })
    }

    /// The sort of `(fp sign exponent digits)`.
    fn float_of_parts(&mut self, args: &[Term]) -> Result<Sort, String> {
        self.takes(Op::Fp, args, 3, 3)?;
        let sign = self.bit_vec_sort(1);
        self.has_sort(Op::Fp, args[0], sign)?;
        let exponent = self.width_for(Op::Fp, args[1])?;
        let digits = self.width_for(Op::Fp, args[2])? + 1;
        self.sort_of_format(exponent as u32, digits as u32)
    }

    /// The sort of floating-point numbers with this many bits.
    pub fn sort_of_format(&mut self, exponent: u32, digits: u32) -> Result<Sort, String> {
        if exponent < 2 || digits < 2 {
            return Err("a floating-point number needs at least 2 bits for each part".into());
        }
        if exponent > Terms::MAX_EXPONENT || digits > Terms::MAX_WIDTH / 8 {
            return Err(format!("numbers of {exponent} and {digits} bits aren't supported"));
        }
        Ok(self.float_sort(Format { exponent, digits }))
    }

    /// The sort of `to_fp` and `to_fp_unsigned`: from bits, or from another number.
    fn converted(&mut self, op: Op, params: &[u32], args: &[Term]) -> Result<Sort, String> {
        let result = self.sort_of_format(params[0], params[1])?;
        if let (Op::ToFp, &[bits]) = (op, args) {
            let sort = self.bit_vec_sort(params[0] + params[1]);
            return self.has_sort(op, bits, sort).map(|()| result);
        }
        self.takes(op, args, 2, 2)?;
        self.has_sort(op, args[0], Sort::ROUNDING)?;
        let sort = self.sort(args[1]);
        let fits = match self.sort_kind(sort) {
            SortKind::BitVec(_) => true,
            SortKind::Real | SortKind::Float(_) => op == Op::ToFp,
            _ => false,
        };
        if fits {
            return Ok(result);
        }
        Err(format!("{} can't convert a term of sort {}", op.name(), self.show_sort(sort)))
    }

    /// The sort of an operator on arrays.
    fn array_result(&self, op: Op, params: &[u32], args: &[Term]) -> Result<Sort, String> {
        use Op::*;
        match op {
            Select => {
                self.takes(op, args, 2, 2)?;
                let (index, element) = self.array_for(op, args[0])?;
                self.has_sort(op, args[1], index).map(|()| element)
            }
            Store => {
                self.takes(op, args, 3, 3)?;
                let (index, element) = self.array_for(op, args[0])?;
                self.has_sort(op, args[1], index)?;
                self.has_sort(op, args[2], element).map(|()| self.sort(args[0]))
            }
            ConstArray => {
                self.takes(op, args, 1, 1)?;
                let sort = Sort(params[0]);
                match *self.sort_kind(sort) {
                    SortKind::Array { element, .. } => {
                        self.has_sort(op, args[0], element).map(|()| sort)
                    }
                    _ => Err(format!("const needs an array sort, not {}", self.show_sort(sort))),
                }
            }
            _ => {
                self.takes(op, args, 2, 2)?;
                self.one_sort(op, args)?;
                self.array_for(op, args[0]).map(|(index, _)| index)
            }
        }
    }

    fn takes(&self, op: Op, args: &[Term], min: usize, max: usize) -> Result<(), String> {
        let expected = match (min, max) {
            _ if (min..=max).contains(&args.len()) => return Ok(()),
            (1, 1) => "1 argument".into(),
            (min, max) if min == max => format!("{min} arguments"),
            (min, _) => format!("at least {min} arguments"),
        };
        Err(format!("{} takes {expected}, not {}", op.name(), args.len()))
    }

    fn has_sort(&self, op: Op, arg: Term, expected: Sort) -> Result<(), String> {
        let sort = self.sort(arg);
        if sort == expected {
            return Ok(());
        }
        let (sort, expected) = (self.show_sort(sort), self.show_sort(expected));
        Err(format!("{} needs an argument of sort {expected} here, not {sort}", op.name()))
    }

    fn takes_bool(&self, op: Op, args: &[Term], max: usize) -> Result<Sort, String> {
        self.takes(op, args, 1, max)?;
        args.iter().try_for_each(|&arg| self.has_sort(op, arg, Sort::BOOL))?;
        Ok(Sort::BOOL)
    }

    fn one_sort(&self, op: Op, args: &[Term]) -> Result<Sort, String> {
        let first = self.sort(args[0]);
        match args.iter().find(|&&arg| self.sort(arg) != first) {
            None => Ok(first),
            Some(&other) => Err(format!(
                "{} needs arguments of one sort, not {} and {}",
                op.name(),
                self.show_sort(first),
                self.show_sort(self.sort(other))
            )),
        }
    }

    fn width_for(&self, op: Op, arg: Term) -> Result<u64, String> {
        match self.sort_kind(self.sort(arg)) {
            SortKind::BitVec(width) => Ok((*width).into()),
            _ => {
                let sort = self.show_sort(self.sort(arg));
                Err(format!("{} needs bit-vectors, not {sort}", op.name()))
            }
        }
    }

    fn takes_width(&self, op: Op, args: &[Term], min: usize, max: usize) -> Result<u64, String> {
        self.takes(op, args, min, max)?;
        let width = self.width_for(op, args[0])?;
        self.one_sort(op, args).map(|_| width)
    }

    fn sort_of_width(&mut self, op: Op, width: u64) -> Result<Sort, String> {
        match u32::try_from(width) {
            Ok(width) if width <= Terms::MAX_WIDTH => Ok(self.bit_vec_sort(width)),
            _ => Err(format!("{} gives {width} bits, more than {}", op.name(), Terms::MAX_WIDTH)),
        }
    }

    fn array_for(&self, op: Op, arg: Term) -> Result<(Sort, Sort), String> {
        match *self.sort_kind(self.sort(arg)) {
            SortKind::Array { index, element } => Ok((index, element)),
            _ => {
                let sort = self.show_sort(self.sort(arg));
                Err(format!("{} needs an array, not {sort}", op.name()))
            }
        }
    }

    fn applied_sort(&self, function: u32, args: &[Term]) -> Result<Sort, String> {
        let signature = self.signature_of(function);
        let fits = signature.params.iter().copied().eq(args.iter().map(|&arg| self.sort(arg)));
        if fits {
            return Ok(signature.result);
        }
        let show = |sorts: &mut dyn Iterator<Item = Sort>| {
            let sorts: Vec<String> = sorts.map(|sort| self.show_sort(sort).to_string()).collect();
            format!("({})", sorts.join(" "))
        };
        Err(format!(
            "{} takes {}, not {}",
            signature.name,
            show(&mut signature.params.iter().copied()),
            show(&mut args.iter().map(|&arg| self.sort(arg)))
        ))
    }
}

/// The width that an operator with numbers of its own gives.
fn indexed_width(op: Op, params: &[u32], width: u64) -> Result<u64, String> {
    let number = u64::from(params[0]);
    match op {
        Op::Extract => {
            let low = u64::from(params[1]);
            if low <= number && number < width {
                Ok(number - low + 1)
            } else {
                Err(format!("extract can't take the bits {number} to {low} of {width}"))
            }
        }
        Op::ZeroExtend | Op::SignExtend => Ok(width + number),
        Op::Repeat if number == 0 => Err("repeat needs at least one copy".into()),
        Op::Repeat => Ok(width * number),
        _ => Ok(width),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn errors_name_the_operator_and_the_sorts() {
        let mut terms = Terms::new();
        let (byte, word) = (terms.bit_vec_sort(8), terms.bit_vec_sort(16));
        let (x, y) = (terms.constant("x", byte), terms.constant("y", word));
        let mut error =
            |op, params: &[u32], args: &[Term]| terms.add(op, params, args).unwrap_err();
        assert_eq!(
            error(Op::BvAdd, &[], &[x, y]),
            "bvadd needs arguments of one sort, not (_ BitVec 8) and (_ BitVec 16)"
        );
        assert_eq!(error(Op::BvUdiv, &[], &[x, x, x]), "bvudiv takes 2 arguments, not 3");
        assert_eq!(error(Op::Extract, &[8, 0], &[x]), "extract can't take the bits 8 to 0 of 8");
        assert_eq!(error(Op::Extract, &[8], &[x]), "extract needs 2 numbers");
        assert_eq!(
            error(Op::Not, &[], &[x]),
            "not needs an argument of sort Bool here, not (_ BitVec 8)"
        );
        assert_eq!(error(Op::Select, &[], &[x, y]), "select needs an array, not (_ BitVec 8)");
        assert_eq!(
            error(Op::Repeat, &[u32::MAX], &[x]),
            "repeat gives 34359738360 bits, more than 268435456"
        );
        let f = terms.declare("f", &[byte], word);
        assert_eq!(
            terms.apply(f, &[y]).unwrap_err(),
            "f takes ((_ BitVec 8)), not ((_ BitVec 16))"
        );
    }

    #[test]
    fn whole_numbers_and_reals_stay_apart() {
        let mut terms = Terms::new();
        let (n, x) = (terms.constant("n", Sort::INT), terms.constant("x", Sort::REAL));
        let p = terms.constant("p", Sort::BOOL);
        for (op, args, sort) in [
            (Op::Add, vec![n, n, n], Sort::INT),
            (Op::Sub, vec![x], Sort::REAL),
            (Op::Div, vec![x, x], Sort::REAL),
            (Op::IntDiv, vec![n, n], Sort::INT),
            (Op::Lt, vec![x, x, x], Sort::BOOL),
            (Op::ToReal, vec![n], Sort::REAL),
            (Op::ToInt, vec![x], Sort::INT),
            (Op::IsInt, vec![x], Sort::BOOL),
        ] {
            assert_eq!(terms.add(op, &[], &args).map(|term| terms.sort(term)), Ok(sort), "{op:?}");
        }
        let mut error = |op, args: &[Term]| terms.add(op, &[], args).unwrap_err();
        assert_eq!(error(Op::Add, &[n, x]), "+ needs an argument of sort Int here, not Real");
        assert_eq!(error(Op::Div, &[n, n]), "/ needs an argument of sort Real here, not Int");
        assert_eq!(error(Op::Mod, &[x, x]), "mod needs an argument of sort Int here, not Real");
        assert_eq!(error(Op::Le, &[p, p]), "<= needs numbers, not Bool");
        assert_eq!(error(Op::Divisible, &[n]), "divisible needs 1 numbers");
    }

    #[test]
    fn widths_add_up() {
        let mut terms = Terms::new();
        let byte = terms.bit_vec_sort(8);
        let x = terms.constant("x", byte);
        let long = terms.make(Op::Concat, &[x, x, x]);
        let longer = terms.make_indexed(Op::SignExtend, &[6], &[long]);
        let longest = terms.make_indexed(Op::Repeat, &[2], &[longer]);
        assert_eq!((terms.width(long), terms.width(longer), terms.width(longest)), (24, 30, 60));
    }
}
