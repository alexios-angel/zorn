//! The operators that terms are built from.

macro_rules! operators {
    ($($(#[$doc:meta])* $name:ident = $text:literal,)*) => {
        /// An operator. The names are those of SMT-LIB 2.7.
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        #[expect(missing_docs, reason = "SMT-LIB defines what each operator means")]
        #[repr(u16)]
        pub enum Op { $($(#[$doc])* $name,)* }

        impl Op {
            /// All operators.
            pub const ALL: &[Op] = &[$(Op::$name,)*];

            /// The operator's name in SMT-LIB.
            pub fn name(self) -> &'static str {
                match self { $(Op::$name => $text,)* }
            }

            /// The operator with this name in SMT-LIB.
            pub fn from_name(name: &str) -> Option<Op> {
                match name { $($text => Some(Op::$name),)* _ => None }
            }
        }
    };
}

operators! {
    /// A declared function applied to arguments, or a declared constant. The
    /// parameter is the number of the function. No symbol starts with `#`, so
    /// nobody can write this name.
    Apply = "#apply",
    /// A bit-vector value. The parameters are its words.
    BvValue = "#bits",
    /// A whole number or a fraction. The parameters are its words.
    NumValue = "#number",
    /// A variable of a quantifier. The parameters are its number and the function that has its
    /// name and its sort.
    Var = "#var",

    True = "true",
    False = "false",
    Not = "not",
    And = "and",
    Or = "or",
    Xor = "xor",
    Implies = "=>",
    Eq = "=",
    Distinct = "distinct",
    Ite = "ite",

    /// The parameter is the number of variables. They are the first arguments, and the body
    /// and the patterns follow.
    Forall = "forall",
    Exists = "exists",
    /// Terms that tell which values a quantifier is needed for.
    Pattern = "#pattern",

    BvNot = "bvnot",
    BvNeg = "bvneg",
    BvAnd = "bvand",
    BvOr = "bvor",
    BvXor = "bvxor",
    BvNand = "bvnand",
    BvNor = "bvnor",
    BvXnor = "bvxnor",
    BvAdd = "bvadd",
    BvSub = "bvsub",
    BvMul = "bvmul",
    BvUdiv = "bvudiv",
    BvUrem = "bvurem",
    BvSdiv = "bvsdiv",
    BvSrem = "bvsrem",
    BvSmod = "bvsmod",
    BvShl = "bvshl",
    BvLshr = "bvlshr",
    BvAshr = "bvashr",
    Concat = "concat",
    Extract = "extract",
    ZeroExtend = "zero_extend",
    SignExtend = "sign_extend",
    RotateLeft = "rotate_left",
    RotateRight = "rotate_right",
    Repeat = "repeat",
    BvComp = "bvcomp",
    BvUlt = "bvult",
    BvUle = "bvule",
    BvUgt = "bvugt",
    BvUge = "bvuge",
    BvSlt = "bvslt",
    BvSle = "bvsle",
    BvSgt = "bvsgt",
    BvSge = "bvsge",
    BvNego = "bvnego",
    BvUaddo = "bvuaddo",
    BvSaddo = "bvsaddo",
    BvUmulo = "bvumulo",
    BvSmulo = "bvsmulo",
    BvUsubo = "bvusubo",
    BvSsubo = "bvssubo",
    BvSdivo = "bvsdivo",

    Add = "+",
    /// With one argument, this is the negative number.
    Sub = "-",
    Mul = "*",
    Div = "/",
    IntDiv = "div",
    Mod = "mod",
    Abs = "abs",
    Le = "<=",
    Lt = "<",
    Ge = ">=",
    Gt = ">",
    ToReal = "to_real",
    ToInt = "to_int",
    IsInt = "is_int",
    /// Whether the parameter divides a whole number.
    Divisible = "divisible",

    RoundNearestEven = "roundNearestTiesToEven",
    RoundNearestAway = "roundNearestTiesToAway",
    RoundPositive = "roundTowardPositive",
    RoundNegative = "roundTowardNegative",
    RoundToZero = "roundTowardZero",

    /// A floating-point number of its sign, its exponent and its digits. If all three are
    /// values, so is the number, and NaN has only one form.
    Fp = "fp",
    FpAbs = "fp.abs",
    FpNeg = "fp.neg",
    FpAdd = "fp.add",
    FpSub = "fp.sub",
    FpMul = "fp.mul",
    FpDiv = "fp.div",
    FpFma = "fp.fma",
    FpSqrt = "fp.sqrt",
    FpRem = "fp.rem",
    FpRound = "fp.roundToIntegral",
    FpMin = "fp.min",
    FpMax = "fp.max",
    FpLe = "fp.leq",
    FpLt = "fp.lt",
    FpGe = "fp.geq",
    FpGt = "fp.gt",
    FpEq = "fp.eq",
    FpIsNormal = "fp.isNormal",
    FpIsSubnormal = "fp.isSubnormal",
    FpIsZero = "fp.isZero",
    FpIsInfinite = "fp.isInfinite",
    FpIsNan = "fp.isNaN",
    FpIsNegative = "fp.isNegative",
    FpIsPositive = "fp.isPositive",
    /// The number with these bits, or the nearest one to another number. The arguments say
    /// which of the two, and the parameters are the format.
    ToFp = "to_fp",
    ToFpUnsigned = "to_fp_unsigned",
    FpToUbv = "fp.to_ubv",
    FpToSbv = "fp.to_sbv",
    FpToReal = "fp.to_real",
    /// The bits of a number. SMT-LIB doesn't have this, but other solvers do.
    FpToBits = "fp.to_ieee_bv",

    Select = "select",
    Store = "store",
    /// An array with the same element everywhere. The parameter is its sort.
    ConstArray = "const",

    /// A place where two arrays differ, or any place if they are equal. No script can have
    /// this operator or the next ones, only the solver and its proofs. The name is cvc5's.
    ArrayDiff = "@array_deq_diff",
    /// One bit of a bit-vector, as a truth value. The parameter is its place, from the
    /// lowest. This name and the next one are those of Alethe.
    BitOf = "@bit_of",
    /// The bit-vector with these truth values as bits, the lowest first.
    FromBits = "@bbterm",
}

impl Op {
    /// How many numbers belong to the operator itself, like the two places of
    /// `extract`. A value has as many as it has words.
    pub fn num_params(self) -> usize {
        match self {
            Op::Var | Op::Extract | Op::ToFp | Op::ToFpUnsigned => 2,
            Op::Apply
            | Op::Forall
            | Op::Exists
            | Op::ZeroExtend
            | Op::SignExtend
            | Op::RotateLeft
            | Op::RotateRight
            | Op::Repeat
            | Op::Divisible
            | Op::FpToUbv
            | Op::FpToSbv
            | Op::ConstArray
            | Op::BitOf => 1,
            _ => 0,
        }
    }

    /// Whether scripts can't have this operator, but proofs can.
    pub fn is_for_proofs(self) -> bool {
        matches!(self, Op::ArrayDiff | Op::BitOf | Op::FromBits)
    }

    /// Whether it takes floating-point numbers, or gives one.
    pub fn is_about_floats(self) -> bool {
        (Op::Fp..=Op::FpToBits).contains(&self)
    }

    /// Whether the order of the arguments doesn't matter.
    pub fn is_commutative(self) -> bool {
        use Op::*;
        matches!(
            self,
            And | Or
                | Xor
                | Eq
                | Distinct
                | BvAnd
                | BvOr
                | BvXor
                | BvNand
                | BvNor
                | BvXnor
                | Add
                | Mul
                | BvAdd
                | BvMul
                | BvComp
                | BvUaddo
                | BvSaddo
                | BvUmulo
                | BvSmulo
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_are_unique() {
        assert!(Op::ALL.iter().all(|&op| Op::from_name(op.name()) == Some(op)));
        assert_eq!(Op::from_name("bvfoo"), None);
    }
}
