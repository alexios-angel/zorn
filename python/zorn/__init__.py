"""An SMT solver: give it formulas, and it finds values that make them true.

from zorn import BitVec, Solver

x = BitVec("x", 32)
solver = Solver(seconds=2)
solver.add(x * x == 49, x.ult(100))
answer = solver.check()
if answer.sat:
    print(answer.model[x])   # 7
"""

from zorn._native import (
    And,
    Answer,
    Array,
    ArraySort,
    BitVec,
    BitVecSort,
    BitVecVal,
    Bool,
    BoolSort,
    BoolVal,
    Concat,
    Const,
    ConstArray,
    DeclareSort,
    Distinct,
    Exists,
    Float,
    FloatSort,
    FloatVal,
    ForAll,
    Function,
    If,
    Implies,
    Int,
    IntSort,
    IntVal,
    Model,
    Not,
    Optimum,
    Or,
    Real,
    RealSort,
    RealVal,
    RoundingSort,
    Scope,
    Solver,
    Sort,
    Term,
    Xor,
    apply,
    parse,
    simplify,
    substitute,
)
from zorn.datatype import Data, Datatype
from zorn.table import Definition, Table

# The ways to round: to the nearest number, where half of the way goes to the even one or away
# from zero, or always up, down, or towards zero.
RNE = apply("roundNearestTiesToEven")
RNA = apply("roundNearestTiesToAway")
RTP = apply("roundTowardPositive")
RTN = apply("roundTowardNegative")
RTZ = apply("roundTowardZero")

__all__ = [
    "RNA",
    "RNE",
    "RTN",
    "RTP",
    "RTZ",
    "And",
    "Answer",
    "Array",
    "ArraySort",
    "BitVec",
    "BitVecSort",
    "BitVecVal",
    "Bool",
    "BoolSort",
    "BoolVal",
    "Concat",
    "Const",
    "ConstArray",
    "Data",
    "Datatype",
    "DeclareSort",
    "Definition",
    "Distinct",
    "Exists",
    "Float",
    "FloatSort",
    "FloatVal",
    "ForAll",
    "Function",
    "If",
    "Implies",
    "Int",
    "IntSort",
    "IntVal",
    "Model",
    "Not",
    "Optimum",
    "Or",
    "Real",
    "RealSort",
    "RealVal",
    "RoundingSort",
    "Scope",
    "Solver",
    "Sort",
    "Table",
    "Term",
    "Xor",
    "apply",
    "parse",
    "simplify",
    "substitute",
]
