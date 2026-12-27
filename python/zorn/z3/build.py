"""The functions of Z3's Python module that build sorts and terms, and ask what a term is."""

from __future__ import annotations

from functools import reduce
from itertools import count
from operator import add, mul
from typing import Any

import zorn
from zorn.z3 import kinds
from zorn.z3.terms import (
    ArithRef,
    ArithSortRef,
    ArrayRef,
    ArraySortRef,
    AstRef,
    BitVecNumRef,
    BitVecRef,
    BitVecSortRef,
    BoolRef,
    BoolSortRef,
    ExprRef,
    FPRef,
    FuncDeclRef,
    IntNumRef,
    PatternRef,
    QuantifierRef,
    RatNumRef,
    SortRef,
    apply,
    coerce,
    get_args,
    guarded,
    refuse,
    variable,
    variable_index,
    wrap,
    wrap_sort,
)

_fresh = count()


def _names(names: str | list[str]) -> list[str]:
    return names.split(" ") if isinstance(names, str) else list(names)


def _formula(value: Any) -> ExprRef:
    return BoolSort().cast(value)


# Sorts.


def BoolSort() -> BoolSortRef:
    """Return the sort of formulas."""
    return BoolSortRef(zorn.BoolSort())


def IntSort() -> ArithSortRef:
    """Return the sort of integers."""
    return ArithSortRef(zorn.IntSort())


def RealSort() -> ArithSortRef:
    """Return the sort of real numbers."""
    return ArithSortRef(zorn.RealSort())


def BitVecSort(sz: int) -> BitVecSortRef:
    """Return the sort of numbers with this many bits."""
    return BitVecSortRef(guarded(zorn.BitVecSort, sz))


def ArraySort(*sig: SortRef) -> ArraySortRef:
    """Return the sort of arrays from the first sort to the second."""
    sig = get_args(sig)
    if len(sig) != 2:
        refuse("only arrays with one index are supported: ArraySort(index, element)")
    return ArraySortRef(guarded(zorn.ArraySort, sig[0].handle, sig[1].handle))


def DeclareSort(name: str) -> SortRef:
    """Return a sort of which only the name is known."""
    return SortRef(guarded(zorn.DeclareSort, name))


# Constants, functions and values.


def Const(name: str, sort: SortRef) -> Any:
    """Return a constant of any sort."""
    return wrap(guarded(zorn.Const, name, sort.handle))


def Consts(names: str | list[str], sort: SortRef) -> list[Any]:
    """Return a constant for each name."""
    return [Const(name, sort) for name in _names(names)]


def FreshConst(sort: SortRef, prefix: str = "c") -> Any:
    """Return a constant with a new name."""
    return Const(f"{prefix}!{next(_fresh)}", sort)


def Bool(name: str) -> Any:
    """Return a constant that is true or false."""
    return Const(name, BoolSort())


def Bools(names: str | list[str]) -> list[Any]:
    """Return a formula for each name."""
    return Consts(names, BoolSort())


def BoolVector(prefix: str, sz: int) -> list[Any]:
    """Return formulas with numbered names."""
    return [Bool(f"{prefix}__{place}") for place in range(sz)]


def FreshBool(prefix: str = "b") -> Any:
    """Return a formula with a new name."""
    return FreshConst(BoolSort(), prefix)


def BoolVal(val: bool) -> Any:
    """Return `True` or `False` as a formula."""
    return BoolRef(zorn.BoolVal(bool(val)))


def Int(name: str) -> Any:
    """Return an integer."""
    return Const(name, IntSort())


def Ints(names: str | list[str]) -> list[Any]:
    """Return an integer for each name."""
    return Consts(names, IntSort())


def IntVector(prefix: str, sz: int) -> list[Any]:
    """Return integers with numbered names."""
    return [Int(f"{prefix}__{place}") for place in range(sz)]


def FreshInt(prefix: str = "x") -> Any:
    """Return an integer with a new name."""
    return FreshConst(IntSort(), prefix)


def IntVal(val: Any) -> Any:
    """Return a known integer, from a number or its digits."""
    return IntSort().cast(val)


def Real(name: str) -> Any:
    """Return a real number."""
    return Const(name, RealSort())


def Reals(names: str | list[str]) -> list[Any]:
    """Return a real number for each name."""
    return Consts(names, RealSort())


def RealVector(prefix: str, sz: int) -> list[Any]:
    """Return real numbers with numbered names."""
    return [Real(f"{prefix}__{place}") for place in range(sz)]


def FreshReal(prefix: str = "b") -> Any:
    """Return a real number with a new name."""
    return FreshConst(RealSort(), prefix)


def RealVal(val: Any) -> Any:
    """Return a known real number, from a number or from text such as "1/3" or "0.25"."""
    return RealSort().cast(val)


def RatVal(a: int | str, b: int | str) -> Any:
    """Return the fraction `a/b`."""
    return simplify(RealVal(a) / RealVal(b))


Q = RatVal


def _width(bv: int | BitVecSortRef) -> BitVecSortRef:
    return bv if isinstance(bv, BitVecSortRef) else BitVecSort(bv)


def BitVec(name: str, bv: int | BitVecSortRef) -> Any:
    """Return a constant with this many bits, or of this sort."""
    return Const(name, _width(bv))


def BitVecs(names: str | list[str], bv: int | BitVecSortRef) -> list[Any]:
    """Return a number for each name."""
    return Consts(names, _width(bv))


def BitVecVal(val: int | str, bv: int | BitVecSortRef) -> Any:
    """Return the lowest bits of a number."""
    return _width(bv).cast(int(val))


def Array(name: str, *sorts: SortRef) -> Any:
    """Return a constant that is an array."""
    return Const(name, ArraySort(*sorts))


def Function(name: str, *sig: SortRef) -> FuncDeclRef:
    """Return a function. The last sort is that of its results."""
    sorts = [sort.handle for sort in get_args(sig)]
    function = guarded(zorn.Function, name, *sorts)
    return FuncDeclRef("apply", (), tuple(sorts), function)


def FreshFunction(*sig: SortRef) -> FuncDeclRef:
    """Return a function with a new name."""
    return Function(f"f!{next(_fresh)}", *sig)


# Formulas.


def _join(op: str, args: tuple[Any, ...]) -> Any:
    formulas = [_formula(arg) for arg in get_args(args)]
    return apply(op, *formulas) if formulas else BoolVal(op == "and")


def And(*args: Any) -> Any:
    """Return whether all are true."""
    return _join("and", args)


def Or(*args: Any) -> Any:
    """Return whether at least one is true."""
    return _join("or", args)


def Not(a: Any) -> Any:
    """Return whether it is false."""
    return apply("not", _formula(a))


def mk_not(a: Any) -> Any:
    """Return the opposite, without two `Not` in a row."""
    return a.arg(0) if is_not(a) else Not(a)


def Implies(a: Any, b: Any) -> Any:
    """Return whether `b` is true if `a` is."""
    return apply("=>", _formula(a), _formula(b))


def Xor(a: Any, b: Any) -> Any:
    """Return whether exactly one is true."""
    return apply("xor", _formula(a), _formula(b))


def If(a: Any, b: Any, c: Any) -> Any:
    """Return `b` if `a` is true, and `c` if not."""
    return apply("ite", _formula(a), *coerce(b, c))


def Distinct(*args: Any) -> Any:
    """Return whether no two are equal."""
    terms = coerce(*get_args(args))
    return apply("distinct", *terms) if len(terms) > 1 else BoolVal(True)


# Bit-vectors.


def Concat(*args: Any) -> Any:
    """Return the bits side by side, two at a time."""
    args = get_args(args)
    if len(args) < 2:
        refuse("Concat needs at least two bit-vectors")
    return reduce(lambda left, right: apply("concat", left, right), args)


def Extract(high: int, low: int, a: Any) -> Any:
    """Return the bits from `high` down to `low`."""
    return apply("extract", a, params=(high, low))


def SignExt(n: int, a: Any) -> Any:
    """Return the same number with more bits, if it has a sign."""
    return apply("sign_extend", a, params=(n,))


def ZeroExt(n: int, a: Any) -> Any:
    """Return the same number with more bits, if it has no sign."""
    return apply("zero_extend", a, params=(n,))


def RepeatBitVec(n: int, a: Any) -> Any:
    """Return the bits several times side by side."""
    return apply("repeat", a, params=(n,))


def _rotate(op: str, there: str, back: str, a: Any, b: Any) -> Any:
    a, b = coerce(a, b)
    if is_bv_value(b):
        return apply(op, a, params=(b.as_long(),))
    # A width always fits into as many bits.
    size = a.size()
    count = URem(b, size)
    return apply("bvor", apply(there, a, count), apply(back, a, size - count))


def RotateLeft(a: Any, b: Any) -> Any:
    """Return the bits moved to the left. Those that fall out come in on the right."""
    return _rotate("rotate_left", "bvshl", "bvlshr", a, b)


def RotateRight(a: Any, b: Any) -> Any:
    """Return the bits moved to the right. Those that fall out come in on the left."""
    return _rotate("rotate_right", "bvlshr", "bvshl", a, b)


def ULE(a: Any, b: Any) -> Any:
    """Return whether `a <= b`, without a sign."""
    return apply("bvule", *coerce(a, b))


def ULT(a: Any, b: Any) -> Any:
    """Return whether `a < b`, without a sign."""
    return apply("bvult", *coerce(a, b))


def UGE(a: Any, b: Any) -> Any:
    """Return whether `a >= b`, without a sign."""
    return apply("bvuge", *coerce(a, b))


def UGT(a: Any, b: Any) -> Any:
    """Return whether `a > b`, without a sign."""
    return apply("bvugt", *coerce(a, b))


def UDiv(a: Any, b: Any) -> Any:
    """Return the quotient, without a sign."""
    return apply("bvudiv", *coerce(a, b))


def URem(a: Any, b: Any) -> Any:
    """Return the rest, without a sign."""
    return apply("bvurem", *coerce(a, b))


def SRem(a: Any, b: Any) -> Any:
    """Return the rest, with the sign of `a`."""
    return apply("bvsrem", *coerce(a, b))


def LShR(a: Any, b: Any) -> Any:
    """Return the bits moved to the right, with zeros from the left."""
    return apply("bvlshr", *coerce(a, b))


def BVRedAnd(a: Any) -> Any:
    """Return one bit: whether all bits are set."""
    return apply("bvcomp", a, a.sort().cast(-1))


def BVRedOr(a: Any) -> Any:
    """Return one bit: whether at least one bit is set."""
    return ~apply("bvcomp", a, a.sort().cast(0))


# `bvsaddo` and its like are true if a result with a sign is too large or too small. Which of
# both it is follows from the signs of the arguments.


def BVAddNoOverflow(a: Any, b: Any, signed: bool) -> Any:
    """Return whether the sum isn't too large."""
    a, b = coerce(a, b)
    if not signed:
        return Not(apply("bvuaddo", a, b))
    return Not(And(apply("bvsaddo", a, b), a >= 0))


def BVAddNoUnderflow(a: Any, b: Any) -> Any:
    """Return whether the sum with a sign isn't too small."""
    a, b = coerce(a, b)
    return Not(And(apply("bvsaddo", a, b), a < 0))


def BVSubNoOverflow(a: Any, b: Any) -> Any:
    """Return whether the difference with a sign isn't too large."""
    a, b = coerce(a, b)
    return Not(And(apply("bvssubo", a, b), a >= 0))


def BVSubNoUnderflow(a: Any, b: Any, signed: bool) -> Any:
    """Return whether the difference isn't too small."""
    a, b = coerce(a, b)
    if not signed:
        return Not(apply("bvusubo", a, b))
    return Not(And(apply("bvssubo", a, b), a < 0))


def BVMulNoOverflow(a: Any, b: Any, signed: bool) -> Any:
    """Return whether the product isn't too large."""
    a, b = coerce(a, b)
    if not signed:
        return Not(apply("bvumulo", a, b))
    return Not(And(apply("bvsmulo", a, b), (a < 0) == (b < 0)))


def BVMulNoUnderflow(a: Any, b: Any) -> Any:
    """Return whether the product with a sign isn't too small."""
    a, b = coerce(a, b)
    return Not(And(apply("bvsmulo", a, b), (a < 0) != (b < 0)))


def BVSDivNoOverflow(a: Any, b: Any) -> Any:
    """Return whether the quotient with a sign isn't too large."""
    return Not(apply("bvsdivo", *coerce(a, b)))


def BVSNegNoOverflow(a: Any) -> Any:
    """Return whether the number has an opposite."""
    return Not(apply("bvnego", a))


def ToReal(a: Any) -> Any:
    """Return an integer as a real number."""
    return RealSort().cast(a)


def ToInt(a: Any) -> Any:
    """Return the largest integer that isn't greater."""
    return apply("to_int", a)


def IsInt(a: Any) -> Any:
    """Return whether nothing is behind the point."""
    return apply("is_int", a)


def Abs(arg: Any) -> Any:
    """Return the number without its sign."""
    return abs(arg)


def _all(op: str, meaning: Any, start: int, args: tuple[Any, ...]) -> Any:
    """Join numbers in one term. Bit-vectors go two at a time and after `start`, as in Z3."""
    args = get_args(args)
    if any(isinstance(arg, FPRef) for arg in args):
        refuse("the order of rounded sums and products counts, so write them with + and *")
    if not any(isinstance(arg, (ArithRef, BoolRef)) for arg in args):
        return reduce(meaning, args, start)
    terms = coerce(*args)
    if is_bool(terms[0]):
        terms = [IntSort().cast(term) for term in terms]
    return apply(op, *terms) if len(terms) > 1 else terms[0]


def Sum(*args: Any) -> Any:
    """Return the sum of all."""
    return _all("+", add, 0, args)


def Product(*args: Any) -> Any:
    """Return the product of all."""
    return _all("*", mul, 1, args)


# Arrays.


def Select(a: Any, *args: Any) -> Any:
    """Return the element at an index."""
    return a[get_args(args)]


def Update(a: Any, *args: Any) -> Any:
    """Return the array with another element at an index."""
    args = get_args(args)
    if len(args) != 2:
        refuse("only arrays with one index are supported: Update(array, index, element)")
    return apply("store", a, a.domain().cast(args[0]), a.range().cast(args[1]))


Store = Update


def K(dom: SortRef, v: Any) -> Any:
    """Return the array with the same element everywhere."""
    element = coerce(v)[0]
    sort = ArraySort(dom, element.sort())
    return wrap(guarded(zorn.ConstArray, sort.handle, element.handle))


# Changing terms.


def substitute(t: Any, *m: Any) -> Any:
    """Replace terms by others. Each pair is (from, to)."""
    pairs = m[0] if len(m) == 1 and isinstance(m[0], list) else m
    return wrap(
        guarded(zorn.substitute, t.handle, [(old.handle, new.handle) for old, new in pairs])
    )


# Quantifiers.


def ForAll(
    vs: Any,
    body: Any,
    weight: int = 1,
    qid: str = "",
    skid: str = "",
    patterns: Any = (),
    no_patterns: Any = (),
) -> Any:
    """Return the formula that is true if the body is, whatever these constants are."""
    # These help Z3's search and name things in its logs. No answer depends on them.
    del weight, qid, skid
    return _quantifier(zorn.ForAll, vs, body, patterns, no_patterns)


def Exists(
    vs: Any,
    body: Any,
    weight: int = 1,
    qid: str = "",
    skid: str = "",
    patterns: Any = (),
    no_patterns: Any = (),
) -> Any:
    """Return the formula that is true if some values of these constants make the body true."""
    # These help Z3's search and name things in its logs. No answer depends on them.
    del weight, qid, skid
    return _quantifier(zorn.Exists, vs, body, patterns, no_patterns)


def _quantifier(build: Any, vs: Any, body: Any, patterns: Any, no_patterns: Any) -> Any:
    if no_patterns:
        refuse("a quantifier has no option no_patterns here")
    names = [vs] if isinstance(vs, ExprRef) else list(vs)
    if not names:
        return _formula(body)
    if isinstance(patterns, ExprRef):
        patterns = [patterns]
    parts = [one.children() if isinstance(one, PatternRef) else [one] for one in patterns]
    handles = [[term.handle for term in part] for part in parts]
    names = [name.handle for name in names]
    return wrap(guarded(build, names, _formula(body).handle, patterns=handles))


def MultiPattern(*args: ExprRef) -> Any:
    """Return a pattern of several terms, which all have to be there."""
    return PatternRef(guarded(zorn.apply, "#pattern", *[arg.handle for arg in args]))


def Var(idx: int, s: SortRef) -> Any:
    """Return a variable without its quantifier. The one that was bound last has number 0."""
    return wrap(variable(idx, s.handle))


def get_var_index(a: Any) -> int:
    """Return the number of a `Var`."""
    place = variable_index(a) if isinstance(a, ExprRef) else None
    return place if place is not None else refuse(f"{a!r} isn't a variable")


def substitute_vars(t: Any, *m: Any) -> Any:
    """Replace `Var(0)` by the first of these terms, `Var(1)` by the second, and so on."""
    pairs = [(variable(place, new.handle.sort), new.handle) for place, new in enumerate(m)]
    return wrap(guarded(zorn.substitute, t.handle, pairs))


def simplify(a: Any, *arguments: Any, **keywords: Any) -> Any:
    """Return a simpler term that is always equal."""
    if arguments or keywords:
        names = ", ".join([*map(str, arguments[::2]), *keywords])
        refuse(f"simplify has no option {names} here")
    return wrap(zorn.simplify(a.handle))


# What a term is.


def eq(a: AstRef, b: AstRef) -> bool:
    """Return whether both are the same term."""
    return a.eq(b)


def is_ast(a: Any) -> bool:
    """Return whether it is a sort, a declaration or a term."""
    return isinstance(a, AstRef)


def is_expr(a: Any) -> bool:
    """Return whether it is a term."""
    return isinstance(a, ExprRef)


def is_app(a: Any) -> bool:
    """Return whether it is an operator or a function with its arguments."""
    return isinstance(a, ExprRef) and not is_quantifier(a) and not is_var(a)


def is_const(a: Any) -> bool:
    """Return whether it is a term without arguments."""
    return is_app(a) and a.num_args() == 0


def is_quantifier(a: Any) -> bool:
    """Return whether it is a `ForAll` or an `Exists`."""
    return isinstance(a, QuantifierRef)


def is_var(a: Any) -> bool:
    """Return whether it is a variable without its quantifier."""
    return isinstance(a, ExprRef) and variable_index(a) is not None


def is_pattern(a: Any) -> bool:
    """Return whether it is a `MultiPattern`."""
    return isinstance(a, PatternRef)


def is_app_of(a: Any, k: int) -> bool:
    """Return whether it is a term with this operator."""
    return isinstance(a, ExprRef) and a.op() in kinds.KINDS and a.kind() == k


def is_sort(s: Any) -> bool:
    """Return whether it is a sort."""
    return isinstance(s, SortRef)


def is_func_decl(a: Any) -> bool:
    """Return whether it is a declaration."""
    return isinstance(a, FuncDeclRef)


def is_bool(a: Any) -> bool:
    """Return whether it is a formula."""
    return isinstance(a, BoolRef)


def is_true(a: Any) -> bool:
    """Return whether it is `True`."""
    return is_app_of(a, kinds.Z3_OP_TRUE)


def is_false(a: Any) -> bool:
    """Return whether it is `False`."""
    return is_app_of(a, kinds.Z3_OP_FALSE)


def is_and(a: Any) -> bool:
    """Return whether it is an `And`."""
    return is_app_of(a, kinds.Z3_OP_AND)


def is_or(a: Any) -> bool:
    """Return whether it is an `Or`."""
    return is_app_of(a, kinds.Z3_OP_OR)


def is_not(a: Any) -> bool:
    """Return whether it is a `Not`."""
    return is_app_of(a, kinds.Z3_OP_NOT)


def is_implies(a: Any) -> bool:
    """Return whether it is an `Implies`."""
    return is_app_of(a, kinds.Z3_OP_IMPLIES)


def is_eq(a: Any) -> bool:
    """Return whether it is an equation."""
    return is_app_of(a, kinds.Z3_OP_EQ)


def is_distinct(a: Any) -> bool:
    """Return whether it is a `Distinct`."""
    return is_app_of(a, kinds.Z3_OP_DISTINCT)


def is_add(a: Any) -> bool:
    """Return whether it is a sum."""
    return is_app_of(a, kinds.Z3_OP_ADD)


def is_mul(a: Any) -> bool:
    """Return whether it is a product."""
    return is_app_of(a, kinds.Z3_OP_MUL)


def is_sub(a: Any) -> bool:
    """Return whether it is a difference."""
    return is_app_of(a, kinds.Z3_OP_SUB)


def is_div(a: Any) -> bool:
    """Return whether it is a quotient of real numbers."""
    return is_app_of(a, kinds.Z3_OP_DIV)


def is_idiv(a: Any) -> bool:
    """Return whether it is a rounded quotient of integers."""
    return is_app_of(a, kinds.Z3_OP_IDIV)


def is_mod(a: Any) -> bool:
    """Return whether it is the rest of a division."""
    return is_app_of(a, kinds.Z3_OP_MOD)


def is_le(a: Any) -> bool:
    """Return whether it is a `<=` of integers or real numbers."""
    return is_app_of(a, kinds.Z3_OP_LE)


def is_lt(a: Any) -> bool:
    """Return whether it is a `<` of integers or real numbers."""
    return is_app_of(a, kinds.Z3_OP_LT)


def is_ge(a: Any) -> bool:
    """Return whether it is a `>=` of integers or real numbers."""
    return is_app_of(a, kinds.Z3_OP_GE)


def is_gt(a: Any) -> bool:
    """Return whether it is a `>` of integers or real numbers."""
    return is_app_of(a, kinds.Z3_OP_GT)


def is_is_int(a: Any) -> bool:
    """Return whether it is an `IsInt`."""
    return is_app_of(a, kinds.Z3_OP_IS_INT)


def is_to_real(a: Any) -> bool:
    """Return whether it is a `ToReal`."""
    return is_app_of(a, kinds.Z3_OP_TO_REAL)


def is_to_int(a: Any) -> bool:
    """Return whether it is a `ToInt`."""
    return is_app_of(a, kinds.Z3_OP_TO_INT)


def is_arith(a: Any) -> bool:
    """Return whether it is an integer or a real number."""
    return isinstance(a, ArithRef)


def is_int(a: Any) -> bool:
    """Return whether it is an integer."""
    return is_arith(a) and a.is_int()


def is_real(a: Any) -> bool:
    """Return whether it is a real number."""
    return is_arith(a) and a.is_real()


def is_int_value(a: Any) -> bool:
    """Return whether it is a known integer."""
    return isinstance(a, IntNumRef)


def is_rational_value(a: Any) -> bool:
    """Return whether it is a known real number."""
    return isinstance(a, RatNumRef)


def is_arith_sort(s: Any) -> bool:
    """Return whether it is the sort of integers or of real numbers."""
    return isinstance(s, ArithSortRef)


def is_bv(a: Any) -> bool:
    """Return whether it is a bit-vector."""
    return isinstance(a, BitVecRef)


def is_bv_value(a: Any) -> bool:
    """Return whether it is a known number."""
    return isinstance(a, BitVecNumRef)


def is_bv_sort(s: Any) -> bool:
    """Return whether it is a sort of bit-vectors."""
    return isinstance(s, BitVecSortRef)


def is_array(a: Any) -> bool:
    """Return whether it is an array."""
    return isinstance(a, ArrayRef)


def is_array_sort(a: Any) -> bool:
    """Return whether it is a sort of arrays, or an array."""
    return isinstance(a.sort() if is_expr(a) else a, ArraySortRef)


def is_select(a: Any) -> bool:
    """Return whether it reads an array."""
    return is_app_of(a, kinds.Z3_OP_SELECT)


def is_store(a: Any) -> bool:
    """Return whether it changes an array."""
    return is_app_of(a, kinds.Z3_OP_STORE)


def is_const_array(a: Any) -> bool:
    """Return whether it is an array with the same element everywhere."""
    return is_app_of(a, kinds.Z3_OP_CONST_ARRAY)


is_K = is_const_array


def is_uninterp_const(a: Any) -> bool:
    """Return whether it is a declared constant."""
    return is_const(a) and is_app_of(a, kinds.Z3_OP_UNINTERPRETED)


def get_sort(a: ExprRef) -> SortRef:
    """Return the sort of a term."""
    return wrap_sort(a.handle.sort)
