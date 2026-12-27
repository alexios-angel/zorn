"""Formulas about all values, or about some value."""

import pytest
from zorn import Const, DeclareSort, Exists, ForAll, Function, Implies, Int, IntSort, Solver

X, Y = Int("x"), Int("y")
F = Function("f", IntSort(), IntSort())


def ask(*formulas):
    solver = Solver(seconds=20)
    solver.add(*formulas)
    return solver.check()


def test_a_function_with_an_inverse():
    different = ForAll([X, Y], Implies(F(X) == F(Y), X == Y), patterns=[[F(X), F(Y)]])
    assert ask(different, F(1) == F(2)).unsat
    assert ask(ForAll(X, F(X) == 3), F(1) != 3).unsat


def test_some_value():
    answer = ask(Exists(X, X * 2 == Y), Y > 3)
    assert answer.sat
    assert answer.model[Y] % 2 == 0
    assert ask(Exists(X, X * 2 == Y), Y == 3).unsat


def test_the_constants_are_free_outside():
    """The `x` in the quantifier isn't the one beside it."""
    assert ask(ForAll(X, X + Y > X), X == -5).sat
    assert ask(ForAll(X, X != 3)).unsat


def test_the_size_of_a_sort():
    sort = DeclareSort("Alone")
    a, b, c = (Const(name, sort) for name in ("a", "b", "c"))
    assert ask(ForAll([a, b], a == b)).model.size(sort) == 1
    assert ask(ForAll(a, Exists(b, a != b)), c == c).model.size(sort) == 2
    assert ask(ForAll([a, b], a == b), Const("d", sort) != c).unsat


@pytest.mark.parametrize(
    ("build", "message"),
    [
        (lambda: ForAll([], X == 1), "needs variables"),
        (lambda: ForAll(X + 1, X == 1), "constant"),
        (lambda: ForAll([X, X], X == 1), "twice"),
        (lambda: ForAll(X, X), "formula"),
        (lambda: ask(X == 1).model[ForAll(X, X == 1)], "ForAll"),
    ],
)
def test_refused(build, message):
    with pytest.raises((TypeError, ValueError), match=message):
        build()
