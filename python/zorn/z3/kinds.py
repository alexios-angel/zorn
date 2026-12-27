"""The numbers that Z3 gives to operators and sorts, from its `z3consts.py`."""

Z3_OP_TRUE = 256
Z3_OP_FALSE = 257
Z3_OP_EQ = 258
Z3_OP_DISTINCT = 259
Z3_OP_ITE = 260
Z3_OP_AND = 261
Z3_OP_OR = 262
Z3_OP_IFF = 263
Z3_OP_XOR = 264
Z3_OP_NOT = 265
Z3_OP_IMPLIES = 266
Z3_OP_ANUM = 512
Z3_OP_LE = 514
Z3_OP_GE = 515
Z3_OP_LT = 516
Z3_OP_GT = 517
Z3_OP_ADD = 518
Z3_OP_SUB = 519
Z3_OP_UMINUS = 520
Z3_OP_MUL = 521
Z3_OP_DIV = 522
Z3_OP_IDIV = 523
Z3_OP_MOD = 525
Z3_OP_TO_REAL = 526
Z3_OP_TO_INT = 527
Z3_OP_IS_INT = 528
Z3_OP_STORE = 768
Z3_OP_SELECT = 769
Z3_OP_CONST_ARRAY = 770
Z3_OP_BNUM = 1024
Z3_OP_BNEG = 1027
Z3_OP_BADD = 1028
Z3_OP_BSUB = 1029
Z3_OP_BMUL = 1030
Z3_OP_BSDIV = 1031
Z3_OP_BUDIV = 1032
Z3_OP_BSREM = 1033
Z3_OP_BUREM = 1034
Z3_OP_BSMOD = 1035
Z3_OP_ULEQ = 1041
Z3_OP_SLEQ = 1042
Z3_OP_UGEQ = 1043
Z3_OP_SGEQ = 1044
Z3_OP_ULT = 1045
Z3_OP_SLT = 1046
Z3_OP_UGT = 1047
Z3_OP_SGT = 1048
Z3_OP_BAND = 1049
Z3_OP_BOR = 1050
Z3_OP_BNOT = 1051
Z3_OP_BXOR = 1052
Z3_OP_BNAND = 1053
Z3_OP_BNOR = 1054
Z3_OP_BXNOR = 1055
Z3_OP_CONCAT = 1056
Z3_OP_SIGN_EXT = 1057
Z3_OP_ZERO_EXT = 1058
Z3_OP_EXTRACT = 1059
Z3_OP_REPEAT = 1060
Z3_OP_BCOMP = 1063
Z3_OP_BSHL = 1064
Z3_OP_BLSHR = 1065
Z3_OP_BASHR = 1066
Z3_OP_ROTATE_LEFT = 1067
Z3_OP_ROTATE_RIGHT = 1068
Z3_OP_FPA_RM_NEAREST_TIES_TO_EVEN = 45056
Z3_OP_FPA_RM_NEAREST_TIES_TO_AWAY = 45057
Z3_OP_FPA_RM_TOWARD_POSITIVE = 45058
Z3_OP_FPA_RM_TOWARD_NEGATIVE = 45059
Z3_OP_FPA_RM_TOWARD_ZERO = 45060
Z3_OP_FPA_NUM = 45061
Z3_OP_FPA_PLUS_INF = 45062
Z3_OP_FPA_MINUS_INF = 45063
Z3_OP_FPA_NAN = 45064
Z3_OP_FPA_PLUS_ZERO = 45065
Z3_OP_FPA_MINUS_ZERO = 45066
Z3_OP_FPA_ADD = 45067
Z3_OP_FPA_SUB = 45068
Z3_OP_FPA_NEG = 45069
Z3_OP_FPA_MUL = 45070
Z3_OP_FPA_DIV = 45071
Z3_OP_FPA_REM = 45072
Z3_OP_FPA_ABS = 45073
Z3_OP_FPA_MIN = 45074
Z3_OP_FPA_MAX = 45075
Z3_OP_FPA_FMA = 45076
Z3_OP_FPA_SQRT = 45077
Z3_OP_FPA_ROUND_TO_INTEGRAL = 45078
Z3_OP_FPA_EQ = 45079
Z3_OP_FPA_LT = 45080
Z3_OP_FPA_GT = 45081
Z3_OP_FPA_LE = 45082
Z3_OP_FPA_GE = 45083
Z3_OP_FPA_IS_NAN = 45084
Z3_OP_FPA_IS_INF = 45085
Z3_OP_FPA_IS_ZERO = 45086
Z3_OP_FPA_IS_NORMAL = 45087
Z3_OP_FPA_IS_SUBNORMAL = 45088
Z3_OP_FPA_IS_NEGATIVE = 45089
Z3_OP_FPA_IS_POSITIVE = 45090
Z3_OP_FPA_FP = 45091
Z3_OP_FPA_TO_FP = 45092
Z3_OP_FPA_TO_FP_UNSIGNED = 45093
Z3_OP_FPA_TO_UBV = 45094
Z3_OP_FPA_TO_SBV = 45095
Z3_OP_FPA_TO_REAL = 45096
Z3_OP_FPA_TO_IEEE_BV = 45097
Z3_OP_UNINTERPRETED = 49167
Z3_OP_DT_CONSTRUCTOR = 2048
Z3_OP_DT_IS = 2050
Z3_OP_DT_ACCESSOR = 2051

Z3_UNINTERPRETED_SORT = 0
Z3_BOOL_SORT = 1
Z3_INT_SORT = 2
Z3_REAL_SORT = 3
Z3_BV_SORT = 4
Z3_ARRAY_SORT = 5
Z3_DATATYPE_SORT = 6
Z3_FLOATING_POINT_SORT = 9
Z3_ROUNDING_MODE_SORT = 10

KINDS = {
    "true": Z3_OP_TRUE,
    "false": Z3_OP_FALSE,
    "=": Z3_OP_EQ,
    "distinct": Z3_OP_DISTINCT,
    "ite": Z3_OP_ITE,
    "and": Z3_OP_AND,
    "or": Z3_OP_OR,
    "xor": Z3_OP_XOR,
    "not": Z3_OP_NOT,
    "=>": Z3_OP_IMPLIES,
    "<=": Z3_OP_LE,
    ">=": Z3_OP_GE,
    "<": Z3_OP_LT,
    ">": Z3_OP_GT,
    "+": Z3_OP_ADD,
    "-": Z3_OP_SUB,
    "*": Z3_OP_MUL,
    "/": Z3_OP_DIV,
    "div": Z3_OP_IDIV,
    "mod": Z3_OP_MOD,
    "to_real": Z3_OP_TO_REAL,
    "to_int": Z3_OP_TO_INT,
    "is_int": Z3_OP_IS_INT,
    "store": Z3_OP_STORE,
    "select": Z3_OP_SELECT,
    "const": Z3_OP_CONST_ARRAY,
    "value": Z3_OP_BNUM,
    "bvneg": Z3_OP_BNEG,
    "bvadd": Z3_OP_BADD,
    "bvsub": Z3_OP_BSUB,
    "bvmul": Z3_OP_BMUL,
    "bvsdiv": Z3_OP_BSDIV,
    "bvudiv": Z3_OP_BUDIV,
    "bvsrem": Z3_OP_BSREM,
    "bvurem": Z3_OP_BUREM,
    "bvsmod": Z3_OP_BSMOD,
    "bvule": Z3_OP_ULEQ,
    "bvsle": Z3_OP_SLEQ,
    "bvuge": Z3_OP_UGEQ,
    "bvsge": Z3_OP_SGEQ,
    "bvult": Z3_OP_ULT,
    "bvslt": Z3_OP_SLT,
    "bvugt": Z3_OP_UGT,
    "bvsgt": Z3_OP_SGT,
    "bvand": Z3_OP_BAND,
    "bvor": Z3_OP_BOR,
    "bvnot": Z3_OP_BNOT,
    "bvxor": Z3_OP_BXOR,
    "bvnand": Z3_OP_BNAND,
    "bvnor": Z3_OP_BNOR,
    "bvxnor": Z3_OP_BXNOR,
    "concat": Z3_OP_CONCAT,
    "sign_extend": Z3_OP_SIGN_EXT,
    "zero_extend": Z3_OP_ZERO_EXT,
    "extract": Z3_OP_EXTRACT,
    "repeat": Z3_OP_REPEAT,
    "bvcomp": Z3_OP_BCOMP,
    "bvshl": Z3_OP_BSHL,
    "bvlshr": Z3_OP_BLSHR,
    "bvashr": Z3_OP_BASHR,
    "rotate_left": Z3_OP_ROTATE_LEFT,
    "rotate_right": Z3_OP_ROTATE_RIGHT,
    "roundNearestTiesToEven": Z3_OP_FPA_RM_NEAREST_TIES_TO_EVEN,
    "roundNearestTiesToAway": Z3_OP_FPA_RM_NEAREST_TIES_TO_AWAY,
    "roundTowardPositive": Z3_OP_FPA_RM_TOWARD_POSITIVE,
    "roundTowardNegative": Z3_OP_FPA_RM_TOWARD_NEGATIVE,
    "roundTowardZero": Z3_OP_FPA_RM_TOWARD_ZERO,
    "fp.numeral": Z3_OP_FPA_NUM,
    "+oo": Z3_OP_FPA_PLUS_INF,
    "-oo": Z3_OP_FPA_MINUS_INF,
    "NaN": Z3_OP_FPA_NAN,
    "+zero": Z3_OP_FPA_PLUS_ZERO,
    "-zero": Z3_OP_FPA_MINUS_ZERO,
    "fp.add": Z3_OP_FPA_ADD,
    "fp.sub": Z3_OP_FPA_SUB,
    "fp.neg": Z3_OP_FPA_NEG,
    "fp.mul": Z3_OP_FPA_MUL,
    "fp.div": Z3_OP_FPA_DIV,
    "fp.rem": Z3_OP_FPA_REM,
    "fp.abs": Z3_OP_FPA_ABS,
    "fp.min": Z3_OP_FPA_MIN,
    "fp.max": Z3_OP_FPA_MAX,
    "fp.fma": Z3_OP_FPA_FMA,
    "fp.sqrt": Z3_OP_FPA_SQRT,
    "fp.roundToIntegral": Z3_OP_FPA_ROUND_TO_INTEGRAL,
    "fp.eq": Z3_OP_FPA_EQ,
    "fp.lt": Z3_OP_FPA_LT,
    "fp.gt": Z3_OP_FPA_GT,
    "fp.leq": Z3_OP_FPA_LE,
    "fp.geq": Z3_OP_FPA_GE,
    "fp.isNaN": Z3_OP_FPA_IS_NAN,
    "fp.isInfinite": Z3_OP_FPA_IS_INF,
    "fp.isZero": Z3_OP_FPA_IS_ZERO,
    "fp.isNormal": Z3_OP_FPA_IS_NORMAL,
    "fp.isSubnormal": Z3_OP_FPA_IS_SUBNORMAL,
    "fp.isNegative": Z3_OP_FPA_IS_NEGATIVE,
    "fp.isPositive": Z3_OP_FPA_IS_POSITIVE,
    "fp": Z3_OP_FPA_FP,
    "to_fp": Z3_OP_FPA_TO_FP,
    "to_fp_unsigned": Z3_OP_FPA_TO_FP_UNSIGNED,
    "fp.to_ubv": Z3_OP_FPA_TO_UBV,
    "fp.to_sbv": Z3_OP_FPA_TO_SBV,
    "fp.to_real": Z3_OP_FPA_TO_REAL,
    "fp.to_ieee_bv": Z3_OP_FPA_TO_IEEE_BV,
    "apply": Z3_OP_UNINTERPRETED,
    "constructor": Z3_OP_DT_CONSTRUCTOR,
    "field": Z3_OP_DT_ACCESSOR,
    "tester": Z3_OP_DT_IS,
}
