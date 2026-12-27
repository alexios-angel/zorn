"""Floating-point numbers."""

import math
from fractions import Fraction

import pytest
from zorn import (
    RNA,
    RNE,
    RTN,
    RTP,
    RTZ,
    BitVec,
    Bool,
    Const,
    Float,
    FloatSort,
    FloatVal,
    Function,
    If,
    Int,
    Real,
    RealVal,
    RoundingSort,
    Solver,
    apply,
    simplify,
)

x, y = Float("x", 64), Float("y", 64)
small = Float("s", 32)


def solve(*formulas):
    """Return a model of these formulas, or None if there is none."""
    solver = Solver(seconds=10)
    solver.add(*formulas)
    answer = solver.check()
    assert not answer.unknown, answer.reason
    return answer.model if answer.sat else None


def test_values_are_python_floats():
    model = solve(x + y == 0.3, x == 0.1, small * small == 2.25, small < 0)
    assert (type(model[x]), model[x]) == (float, 0.1)
    assert model[x] + model[y] == 0.3
    assert model[small] == -1.5
    model = solve(x.is_nan(), y.is_infinite(), y < 0, small.same_number(0), small != 0)
    assert math.isnan(model[x])
    assert (model[y], math.copysign(1, model[small])) == (-math.inf, -1)
    assert model[small] == 0


# What each term is for the numbers `a` and `b`, as Python works it out.
OPERATORS = {
    "sum": (x + y + 1, lambda a, b: a + b + 1),
    "difference": (1.5 - x - y, lambda a, b: 1.5 - a - b),
    "product": (2 * x * y, lambda a, b: 2 * a * b),
    "quotient": (x / y, lambda a, b: a / b),
    "inverse": (1 / y, lambda _, b: 1 / b),
    "opposite": (-x, lambda a, _: -a),
    "size": (abs(y), lambda _, b: abs(b)),
    "root": (abs(x).sqrt(), lambda a, _: math.sqrt(abs(a))),
    "whole": (x.round(), lambda a, _: float(round(a))),
    "less": (x < y, lambda a, b: a < b),
    "at most": (x <= y, lambda a, b: a <= b),
    "greater": (x > y, lambda a, b: a > b),
    "at least": (x >= y, lambda a, b: a >= b),
    "same": (x.same_number(y), lambda a, b: a == b),
    "rest": (apply("fp.rem", x, y), math.remainder),
    "choice": (If(x < 1, y, 0.25), lambda a, b: b if a < 1 else 0.25),
}


@pytest.mark.parametrize("name", OPERATORS)
def test_operators_agree_with_python(name):
    term, expected = OPERATORS[name]
    for a, b in [(0.1, 0.2), (-7.5, 3.0), (1e300, -1e-300), (5e-324, 3.5), (-0.0, 2.0)]:
        model = solve(x == a, y == b, term == Const("r", term.sort))
        assert model[term] == expected(a, b), (a, b)


def test_ways_to_round():
    tenth = Fraction(1, 10)
    exact = [FloatVal(tenth, 32, mode).value or 0 for mode in (RTN, RTP, RTZ, RNE, RNA)]
    assert exact[0] == exact[2] < tenth < exact[1] == exact[3] == exact[4]
    assert FloatVal(0.1, 32).value == exact[1]
    assert FloatVal(2.5, 32).round().sort == FloatSort(8, 24)
    rounded = {mode: simplify(FloatVal(-2.5, 32).round(mode)).value for mode in (RNE, RNA, RTP)}
    assert list(rounded.values()) == [-2, -3, -2]
    mode = Const("mode", RoundingSort())
    model = solve(apply("fp.add", mode, small, 2.0**-40) > small, small == 1)
    assert model[mode] == "roundTowardPositive"


def test_conversions():
    word = BitVec("w", 32)
    model = solve(word == 0xFFFFFFFF, word.bits_to_float(32) == small)
    assert math.isnan(model[small])
    assert model[word.to_float(64, signed=False)] == 2**32 - 1
    assert model[word.to_float(64, signed=True)] == -1
    assert model[FloatVal(-1.5, 32).to_bits()] == 0xBFC00000
    assert model[FloatVal(-1.5, 32).to_bit_vec(8, RTZ, signed=True)] == 0xFF
    assert model[FloatVal(0.1, 32).to_float(64)] == FloatVal(0.1, 32).value
    assert simplify(RealVal(Fraction(1, 3)).to_float(64)).value == 1 / 3
    with pytest.raises(TypeError, match="signed=True or signed=False"):
        word.to_float(64)
    solver = Solver()
    solver.add(Real("r").to_float(64) > x)
    assert "unknown real number" in solver.check().reason
    solver = Solver()
    solver.add(Int("i").to_float(64) > x)
    assert "unknown real number" in solver.check().reason


def test_a_number_has_to_fit_exactly():
    with pytest.raises(ValueError, match=r"FloatVal\(0.1, format\)"):
        _ = small + 0.1
    with pytest.raises(ValueError, match="1/3"):
        _ = x * Fraction(1, 3)
    with pytest.raises(ValueError, match="isn't exactly"):
        _ = x > 2**60 + 1
    with pytest.raises(TypeError, match="arguments"):
        _ = x + small
    with pytest.raises(TypeError, match="isn't exact"):
        _ = Real("r") + 0.5
    with pytest.raises(TypeError, match=r"fp\.rem"):
        _ = x % 2
    assert str((x + math.nan).args[2].value) == "nan"
    assert (x < math.inf).args[1].value == math.inf


def test_formats():
    tiny = FloatSort(3, 4)
    assert repr(tiny) == "(_ FloatingPoint 3 4)"
    assert (tiny.format, BitVec("w", 8).sort.format) == ((3, 4), None)
    assert Float("q", 128).sort == FloatSort(15, 113)
    third = FloatVal(Fraction(1, 3), 128).value
    assert type(third) is Fraction
    assert 0 < abs(third - Fraction(1, 3)) < Fraction(1, 2**113)
    assert FloatVal(100, tiny).value == math.inf
    assert (FloatVal(1.5, tiny).op, FloatVal(1.5, tiny).args) == ("value", ())
    with pytest.raises(ValueError, match="at least 2 bits"):
        FloatSort(1, 4)
    with pytest.raises(TypeError, match="16, 32, 64 and 128"):
        Float("q", 80)
    with pytest.raises(TypeError, match="RNE"):
        FloatVal(1, 32, Bool("b"))


def test_functions_and_what_is_left_open():
    f = Function("f", FloatSort(8, 24), RoundingSort())
    zeros = FloatVal(0.0, 32), FloatVal(-0.0, 32)
    model = solve(f(small) != f(-small), small.same_number(0))
    assert model[f(zeros[0])] != model[f(zeros[1])]
    for expected in zeros:
        assert solve(apply("fp.min", *zeros) == expected) is not None
    nan = FloatVal(math.nan, 32)
    assert solve(nan.to_bit_vec(8, signed=False) == 77) is not None
    assert solve(nan.to_bit_vec(8, signed=False) != (-nan).to_bit_vec(8, signed=False)) is None
