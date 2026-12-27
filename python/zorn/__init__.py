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
    Function,
    If,
    Implies,
    Int,
    IntSort,
    IntVal,
    Model,
    Not,
    Or,
    Real,
    RealSort,
    RealVal,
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
from zorn.table import Table

__all__ = [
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
    "DeclareSort",
    "Distinct",
    "Function",
    "If",
    "Implies",
    "Int",
    "IntSort",
    "IntVal",
    "Model",
    "Not",
    "Or",
    "Real",
    "RealSort",
    "RealVal",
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
