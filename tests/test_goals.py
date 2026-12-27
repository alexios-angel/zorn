"""Goals: the best model instead of any model."""

from fractions import Fraction
from math import inf
from typing import Any

import pytest
from zorn import BitVec, Bool, Int, Not, Or, Real, Solver

x, y = Int("x"), Int("y")
r = Real("r")
p, q = Bool("p"), Bool("q")
BEST: Any = "best"


def test_the_best_model():
    solver = Solver()
    solver.add(x + y <= 10, x <= 7, y >= 1)
    solver.maximize(2 * x + y)
    solver.minimize(y)
    answer = solver.check()
    assert (answer.model[x], answer.model[y]) == (7, 3)
    assert [(one.value, one.reached) for one in answer.optima] == [(17, True), (3, True)]
    assert repr(answer.optima[0]) == "Optimum(value=17, reached=True)"


@pytest.mark.parametrize(
    ("formula", "value", "is_reached"),
    [
        (r < 5, 5, False),
        (r * 2 <= 5, Fraction(5, 2), True),
        (r > 5, inf, False),
        (Or(r < 5, r == 6), 6, True),
    ],
)
def test_the_end_of_real_numbers(formula, value, is_reached):
    solver = Solver()
    solver.add(formula)
    solver.maximize(r)
    (optimum,) = solver.check().optima
    assert (optimum.value, optimum.reached) == (value, is_reached)


def test_there_can_be_no_smallest_number():
    solver = Solver()
    solver.minimize(x)
    assert solver.check().optima[0].value == -inf


def test_preferred_formulas_have_a_price():
    solver = Solver()
    solver.add(Or(Not(p), Not(q)))
    solver.prefer(p, weight=2)
    solver.prefer(q, weight=Fraction(1, 2))
    solver.prefer(q, group="others")
    answer = solver.check()
    assert answer.model[p]
    assert not answer.model[q]
    assert [one.value for one in answer.optima] == [Fraction(1, 2), 1]


def test_priorities():
    byte = BitVec("byte", 8)
    solver = Solver(priority="pareto")
    solver.add(byte.ult(3), byte.uge(1))
    solver.maximize(byte)
    solver.prefer(byte == 1)
    found = set()
    while (answer := solver.check()).sat:
        found.add(tuple(one.value for one in answer.optima))
    assert found == {(1, 0), (2, 1)}
    with pytest.raises(RuntimeError, match="has given all"):
        answer.proof()
    solver.set_priority("box")
    assert [one.value for one in solver.check().optima] == [2, 0]


def test_goals_go_with_their_level():
    solver = Solver()
    solver.add(x < 5)
    with solver.scope():
        solver.maximize(x)
        assert solver.check().optima[0].value == 4
        assert solver.check(x < 3).optima[0].value == 2
    assert solver.check().optima == []


def test_limits_hold_for_all_that_a_goal_needs():
    solver = Solver(steps=1)
    solver.add(x < 5, x * 3 + y * 5 < 7, y > x)
    solver.maximize(x)
    assert solver.check().unknown


@pytest.mark.parametrize(
    ("work", "error", "message"),
    [
        (lambda solver: solver.maximize(p), TypeError, "not Bool"),
        (lambda solver: solver.prefer(p, weight=0.5), TypeError, "Fraction"),
        (lambda solver: solver.set_priority(BEST), ValueError, "pareto"),
        (lambda _: Solver(priority=BEST), ValueError, "pareto"),
        (lambda solver: solver.check(x < 0, x > 0).optima, RuntimeError, "no optimum"),
    ],
)
def test_refused(work, error, message):
    with pytest.raises(error, match=message):
        work(Solver())
