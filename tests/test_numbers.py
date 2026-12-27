"""Integers and real numbers."""

from fractions import Fraction
from typing import Any

import pytest
from zorn import (
    Array,
    BitVec,
    Function,
    If,
    Int,
    IntSort,
    IntVal,
    Real,
    RealSort,
    RealVal,
    Solver,
    parse,
    simplify,
    substitute,
)

X, Y, R = Int("x"), Int("y"), Real("r")


def solve(*formulas):
    """Return a model of these formulas, or None if there is none."""
    solver = Solver(seconds=10)
    solver.add(*formulas)
    answer = solver.check()
    assert not answer.unknown, answer.reason
    return answer.model if answer.sat else None


def test_values_are_python_numbers():
    model = solve(3 * X + 2 * Y == 7, X > 10, Y < 0, 3 * R == 1)
    x, y, r = model[X], model[Y], model[R]
    assert (type(x), type(y), type(r)) == (int, int, Fraction)
    assert 3 * x + 2 * y == 7
    assert x > 10
    assert r == Fraction(1, 3)
    assert solve(2 * X == 7) is None


def test_terms_that_are_values_know_them():
    assert (IntVal(-3).value, IntVal(2**100).value) == (-3, 2**100)
    half = RealVal(Fraction(1, 2)).value
    assert (type(half), half) == (Fraction, Fraction(1, 2))
    assert (type(RealVal(2).value), IntVal(3).op, IntVal(3).params) == (Fraction, "value", ())
    assert (X.sort, R.sort) == (IntSort(), RealSort())
    assert len({IntVal(3), IntVal(4), IntVal(3)}) == 2
    assert bool(IntVal(3) != 4)


# What each term is for a whole number `a` and a real number `q`, as Python works it out.
OPERATORS = {
    "sum": (X + 2 + X, lambda a, _: 2 * a + 2),
    "difference": (1 - X, lambda a, _: 1 - a),
    "negative": (-X * 3, lambda a, _: -3 * a),
    "quotient of whole numbers": (X // 3, lambda a, _: a // 3),
    "remainder": (X % 3, lambda a, _: a % 3),
    "remainder without a sign": (X.mod(-3), lambda a, _: a % 3),
    "quotient for it": (X.div(-3), lambda a, _: -(a // 3)),
    "size": (abs(X), lambda a, _: abs(a)),
    "size of a real number": (abs(R), lambda _, q: abs(q)),
    "fraction": (X / 4, lambda a, _: Fraction(a, 4)),
    "both kinds": (X + R * Fraction(1, 2), lambda a, q: a + q / 2),
    "a number first": (Fraction(1, 2) - R, lambda _, q: Fraction(1, 2) - q),
    "whole part": (R.floor(), lambda _, q: q.__floor__()),
    "comparison": (If(X <= R, IntVal(1), 0), lambda a, q: int(a <= q)),
    "the other way": (If(X >= R, IntVal(1), 0), lambda a, q: int(a >= q)),
    "strict": (
        If(X < R, IntVal(1), 0) + If(X > R, IntVal(2), 0),
        lambda a, q: (a < q) + 2 * (a > q),
    ),
    "whole or not": (If(R.is_int(), IntVal(1), 0), lambda _, q: int(q.denominator == 1)),
}


@pytest.mark.parametrize("name", OPERATORS)
def test_operators_mean_what_python_means(name):
    term, expected = OPERATORS[name]
    for a in range(-5, 6):
        q = Fraction(a * 3 - 1, 2)
        given = simplify(substitute(term, [(X, a), (R, q)]))
        assert given.value == expected(a, q), (a, q)


def test_functions_and_arrays_hold_numbers():
    f = Function("f", IntSort(), RealSort())
    table = Array("t", IntSort(), IntSort())
    model = solve(f(X) == Fraction(5, 2), X == 7, table[X] == 4, table[8] == -1)
    assert model[f][7] == Fraction(5, 2)
    assert (model[table][7], model[table][8]) == (4, -1)
    [formula] = parse("(declare-const x Int) (assert (< x 3))")
    assert formula.same(X < 3)


TENTH: Any = 0.1
REFUSED = {
    "a float": (lambda: R < TENTH, r'Fraction\("0.1"\)'),
    "a fraction as an integer": (lambda: X + Fraction(1, 2), "1/2 can't stand for .* Int"),
    "an integer and bits": (lambda: X + BitVec("b", 8), "sort"),
    "a number without a sort": (lambda: If(BitVec("b", 8) == 1, 1, 2), r"IntVal\(1\)"),
    "// with a term": (lambda: X // Y, r"x\.div\(y\)"),
    "% with a negative number": (lambda: X % -3, r"x\.mod\(y\)"),
    "// of bits": (lambda: BitVec("b", 8) // 3, "udiv"),
    "< of bits": (lambda: BitVec("b", 8) < 3, "ult"),
    "/ of bits": (lambda: 3 / BitVec("b", 8), "udiv"),
    "a comparison as a truth value": (lambda: bool(X < 3), "neither true nor false"),
}


@pytest.mark.parametrize("case", REFUSED)
def test_refused(case):
    work, message = REFUSED[case]
    with pytest.raises(TypeError, match=message):
        work()
