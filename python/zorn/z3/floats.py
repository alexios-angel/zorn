"""The functions of Z3's Python module for floating-point numbers."""

from __future__ import annotations

from typing import Any

import zorn
from zorn.z3 import kinds
from zorn.z3.build import Const, Consts, Not, is_bv, is_bv_sort, is_real
from zorn.z3.show import float_defaults
from zorn.z3.terms import (
    BitVecSortRef,
    ExprRef,
    FPNumRef,
    FPRef,
    FPRMRef,
    FPRMSortRef,
    FPSortRef,
    apply,
    coerce,
    guarded,
    read_float,
    refuse,
)

# Sorts.


def FPSort(ebits: int, sbits: int) -> FPSortRef:
    """Return the sort of numbers with these bits for the exponent and for the digits."""
    return FPSortRef(guarded(zorn.FloatSort, ebits, sbits))


def Float16() -> FPSortRef:
    """Return the sort of the usual numbers with 16 bits."""
    return FPSort(5, 11)


FloatHalf = Float16


def Float32() -> FPSortRef:
    """Return the sort of the usual numbers with 32 bits."""
    return FPSort(8, 24)


FloatSingle = Float32


def Float64() -> FPSortRef:
    """Return the sort of the usual numbers with 64 bits."""
    return FPSort(11, 53)


FloatDouble = Float64


def Float128() -> FPSortRef:
    """Return the sort of the usual numbers with 128 bits."""
    return FPSort(15, 113)


FloatQuadruple = Float128


def get_default_fp_sort() -> FPSortRef:
    """Return the sort of `FPVal(1.5)`."""
    return FPSort(int(float_defaults["exponent"]), int(float_defaults["digits"]))


def set_default_fp_sort(ebits: int, sbits: int) -> None:
    """Change the sort of numbers for which none is given."""
    float_defaults.update(exponent=ebits, digits=sbits)


# Ways to round.


def RoundNearestTiesToEven() -> Any:
    """Return the way to round to the nearest number, and from the middle to the even one."""
    return apply("roundNearestTiesToEven")


RNE = RoundNearestTiesToEven


def RoundNearestTiesToAway() -> Any:
    """Return the way to round to the nearest number, and from the middle away from zero."""
    return apply("roundNearestTiesToAway")


RNA = RoundNearestTiesToAway


def RoundTowardPositive() -> Any:
    """Return the way to round up."""
    return apply("roundTowardPositive")


RTP = RoundTowardPositive


def RoundTowardNegative() -> Any:
    """Return the way to round down."""
    return apply("roundTowardNegative")


RTN = RoundTowardNegative


def RoundTowardZero() -> Any:
    """Return the way to round towards zero."""
    return apply("roundTowardZero")


RTZ = RoundTowardZero


def get_default_rounding_mode() -> Any:
    """Return how `+`, `-`, `*` and `/` round."""
    return apply(str(float_defaults["rounding"]))


def set_default_rounding_mode(rm: Any) -> None:
    """Change how `+`, `-`, `*` and `/` round. Z3's number for a way to round is fine, too."""
    kind = rm.kind() if is_fprm_value(rm) else rm
    if kind not in _ROUNDING:
        refuse(f"{rm!r} isn't a way to round such as RNE()")
    float_defaults["rounding"] = _ROUNDING[kind]


_ROUNDING = {kind: op for op, kind in kinds.KINDS.items() if op.startswith("round")}


# Constants and values.


def FP(name: str, fpsort: FPSortRef) -> Any:
    """Return a floating-point number."""
    return Const(name, fpsort)


def FPs(names: str | list[str], fpsort: FPSortRef) -> list[Any]:
    """Return a floating-point number for each name."""
    return Consts(names, fpsort)


def FPVal(sig: Any, exp: Any = None, fps: FPSortRef | None = None) -> Any:
    """Return the number next to `sig * 2**exp`. The sort may take the place of `exp`."""
    if isinstance(exp, FPSortRef):
        exp, fps = None, exp
    sort = fps or get_default_fp_sort()
    return FPNumRef(guarded(zorn.FloatVal, read_float(sig, exp or 0), sort.handle))


def fpNaN(s: FPSortRef) -> Any:
    """Return what isn't a number."""
    return s.cast("NaN")


def fpInfinity(s: FPSortRef, negative: bool) -> Any:
    """Return the infinite number with this sign."""
    return s.cast("-oo" if negative else "+oo")


def fpPlusInfinity(s: FPSortRef) -> Any:
    """Return the infinite number without a minus."""
    return fpInfinity(s, False)


def fpMinusInfinity(s: FPSortRef) -> Any:
    """Return the infinite number with a minus."""
    return fpInfinity(s, True)


def fpZero(s: FPSortRef, negative: bool) -> Any:
    """Return 0 or -0."""
    return s.cast("-0.0" if negative else "+0.0")


def fpPlusZero(s: FPSortRef) -> Any:
    """Return 0."""
    return fpZero(s, False)


def fpMinusZero(s: FPSortRef) -> Any:
    """Return -0."""
    return fpZero(s, True)


# Operators.


def _apply(op: str, *args: Any) -> Any:
    """Apply an operator to numbers. Without a term they get the default sort."""
    if not any(isinstance(arg, ExprRef) for arg in args):
        args = tuple(map(get_default_fp_sort().cast, args))
    return apply(op, *coerce(*args))


def _round(op: str, rm: Any, *args: Any) -> Any:
    """Apply an operator that rounds."""
    if not is_fprm(rm):
        refuse(f"the first argument has to be a way to round such as RNE(), not {rm!r}")
    if not any(isinstance(arg, ExprRef) for arg in args):
        args = tuple(map(get_default_fp_sort().cast, args))
    return apply(op, rm, *coerce(*args))


def fpAdd(rm: Any, a: Any, b: Any) -> Any:
    """Return the sum, rounded."""
    return _round("fp.add", rm, a, b)


def fpSub(rm: Any, a: Any, b: Any) -> Any:
    """Return the difference, rounded."""
    return _round("fp.sub", rm, a, b)


def fpMul(rm: Any, a: Any, b: Any) -> Any:
    """Return the product, rounded."""
    return _round("fp.mul", rm, a, b)


def fpDiv(rm: Any, a: Any, b: Any) -> Any:
    """Return the quotient, rounded."""
    return _round("fp.div", rm, a, b)


def fpFMA(rm: Any, a: Any, b: Any, c: Any) -> Any:
    """Return `a * b + c`, rounded once."""
    return _round("fp.fma", rm, a, b, c)


def fpSqrt(rm: Any, a: Any) -> Any:
    """Return the square root, rounded."""
    return _round("fp.sqrt", rm, a)


def fpRoundToIntegral(rm: Any, a: Any) -> Any:
    """Return the whole number next to it."""
    return _round("fp.roundToIntegral", rm, a)


def fpAbs(a: Any) -> Any:
    """Return the number without its sign."""
    return _apply("fp.abs", a)


def fpNeg(a: Any) -> Any:
    """Return the number with the other sign."""
    return _apply("fp.neg", a)


def fpIsNaN(a: Any) -> Any:
    """Return whether it isn't a number."""
    return _apply("fp.isNaN", a)


def fpIsInf(a: Any) -> Any:
    """Return whether it is infinite."""
    return _apply("fp.isInfinite", a)


def fpIsZero(a: Any) -> Any:
    """Return whether it is 0 or -0."""
    return _apply("fp.isZero", a)


def fpIsNormal(a: Any) -> Any:
    """Return whether it is finite and has all its digits."""
    return _apply("fp.isNormal", a)


def fpIsSubnormal(a: Any) -> Any:
    """Return whether it is so small that it has fewer digits."""
    return _apply("fp.isSubnormal", a)


def fpIsNegative(a: Any) -> Any:
    """Return whether it is a number with a minus."""
    return _apply("fp.isNegative", a)


def fpIsPositive(a: Any) -> Any:
    """Return whether it is a number without a minus."""
    return _apply("fp.isPositive", a)


def fpRem(a: Any, b: Any) -> Any:
    """Return the rest after the nearest multiple of `b`."""
    return _apply("fp.rem", a, b)


def fpMin(a: Any, b: Any) -> Any:
    """Return the lesser number."""
    return _apply("fp.min", a, b)


def fpMax(a: Any, b: Any) -> Any:
    """Return the greater number."""
    return _apply("fp.max", a, b)


def fpLT(a: Any, b: Any) -> Any:
    """Return whether `a < b`."""
    return _apply("fp.lt", a, b)


def fpLEQ(a: Any, b: Any) -> Any:
    """Return whether `a <= b`."""
    return _apply("fp.leq", a, b)


def fpGT(a: Any, b: Any) -> Any:
    """Return whether `a > b`."""
    return _apply("fp.gt", a, b)


def fpGEQ(a: Any, b: Any) -> Any:
    """Return whether `a >= b`."""
    return _apply("fp.geq", a, b)


def fpEQ(a: Any, b: Any) -> Any:
    """Return whether both are the same number. 0 and -0 are, but NaN and NaN aren't."""
    return _apply("fp.eq", a, b)


def fpNEQ(a: Any, b: Any) -> Any:
    """Return the opposite of `fpEQ`."""
    return Not(fpEQ(a, b))


# Conversions.


def fpFP(sgn: Any, exp: Any, sig: Any) -> Any:
    """Return the number that is stored as these three bit-vectors."""
    return apply("fp", sgn, exp, sig)


def _to_float(op: str, sort: Any, *args: ExprRef) -> Any:
    if not is_fp_sort(sort):
        refuse(f"the last argument has to be a sort such as Float32(), not {sort!r}")
    return apply(op, *args, params=(sort.ebits(), sort.sbits()))


def _expect(is_right: bool, what: str, value: Any) -> None:
    if not is_right:
        refuse(f"{what} is expected here, not {value!r}")


def fpBVToFP(v: Any, sort: FPSortRef) -> Any:
    """Return the number that is stored as these bits."""
    _expect(is_bv(v), "a bit-vector", v)
    return _to_float("to_fp", sort, v)


def fpFPToFP(rm: Any, v: Any, sort: FPSortRef) -> Any:
    """Return the number next to one of another format."""
    _expect(is_fprm(rm), "a way to round", rm)
    _expect(is_fp(v), "a floating-point number", v)
    return _to_float("to_fp", sort, rm, v)


def fpRealToFP(rm: Any, v: Any, sort: FPSortRef) -> Any:
    """Return the number next to a real number."""
    _expect(is_fprm(rm), "a way to round", rm)
    _expect(is_real(v), "a real number", v)
    return _to_float("to_fp", sort, rm, v)


def fpSignedToFP(rm: Any, v: Any, sort: FPSortRef) -> Any:
    """Return the number next to a bit-vector with a sign."""
    _expect(is_fprm(rm), "a way to round", rm)
    _expect(is_bv(v), "a bit-vector", v)
    return _to_float("to_fp", sort, rm, v)


def fpUnsignedToFP(rm: Any, v: Any, sort: FPSortRef) -> Any:
    """Return the number next to a bit-vector without a sign."""
    _expect(is_fprm(rm), "a way to round", rm)
    _expect(is_bv(v), "a bit-vector", v)
    return _to_float("to_fp_unsigned", sort, rm, v)


fpToFPUnsigned = fpUnsignedToFP


def fpToFP(a1: Any, a2: Any = None, a3: Any = None) -> Any:
    """Return a floating-point number for bits and a sort, or for a way to round, a number of
    another kind and a sort. A bit-vector has a sign here.
    """
    if a3 is None:
        return fpBVToFP(a1, a2)
    for is_right, convert in ((is_fp, fpFPToFP), (is_real, fpRealToFP), (is_bv, fpSignedToFP)):
        if is_right(a2):
            return convert(a1, a2, a3)
    refuse("Unsupported combination of arguments for conversion to floating-point term.")


def _to_bits(op: str, rm: Any, x: Any, s: Any) -> Any:
    _expect(is_fprm(rm), "a way to round", rm)
    _expect(is_bv_sort(s), "a sort of bit-vectors", s)
    return apply(op, rm, x, params=(s.size(),))


def fpToSBV(rm: Any, x: Any, s: BitVecSortRef) -> Any:
    """Return the whole number next to it as a bit-vector with a sign."""
    return _to_bits("fp.to_sbv", rm, x, s)


def fpToUBV(rm: Any, x: Any, s: BitVecSortRef) -> Any:
    """Return the whole number next to it as a bit-vector without a sign."""
    return _to_bits("fp.to_ubv", rm, x, s)


def fpToReal(x: Any) -> Any:
    """Return it as a real number."""
    return apply("fp.to_real", x)


def fpToIEEEBV(x: Any) -> Any:
    """Return the bits that it is stored as."""
    return apply("fp.to_ieee_bv", x)


# What a term is.


def is_fp(a: Any) -> bool:
    """Return whether it is a floating-point number."""
    return isinstance(a, FPRef)


def is_fp_value(a: Any) -> bool:
    """Return whether it is a known floating-point number."""
    return isinstance(a, FPNumRef)


def is_fp_sort(s: Any) -> bool:
    """Return whether it is a sort of floating-point numbers."""
    return isinstance(s, FPSortRef)


def is_fprm(a: Any) -> bool:
    """Return whether it is a way to round."""
    return isinstance(a, FPRMRef)


def is_fprm_value(a: Any) -> bool:
    """Return whether it is a known way to round."""
    return is_fprm(a) and a.op().startswith("round")


def is_fprm_sort(s: Any) -> bool:
    """Return whether it is the sort of the ways to round."""
    return isinstance(s, FPRMSortRef)
