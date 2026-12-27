"""`Optimize` of the Z3 module. What is expected was printed by Z3 5.3.3."""

import pytest
from zorn.z3 import BitVec, Bools, Ints, Not, Optimize, Or, Real, Z3Exception, sat, unsat

x, y = Ints("x y")
r = Real("r")
p, q = Bools("p q")
b = BitVec("b", 8)


def test_optima_are_terms():
    opt = Optimize()
    opt.add(x < 5, r < 5, y > 0, Or(Not(p), Not(q)))
    goals = [opt.maximize(x), opt.maximize(r), opt.minimize(y), opt.maximize(y)]
    goals += [
        opt.add_soft(p, 2, "g"),
        opt.add_soft(q, "1.5", "g"),
        opt.add_soft(q),
        opt.minimize(b),
    ]
    assert opt.check() == sat
    values = ["4", "5 + -1*epsilon", "1", "1", "3/2", "3/2", "1", "0"]
    assert [str(goal.value()) for goal in goals] == values
    assert [str(goal.lower()) for goal in goals] == [str(opt.upper(goal)) for goal in goals]
    assert str(goals[0].lower_values()) == "[0, 4, 0]"
    assert str(goals[1].upper_values()) == "[0, 5, -1]"
    assert [str(goals[0]), str(goals[2])] == ["0:True", "2:False"]


def test_numbers_without_an_end():
    opt = Optimize()
    opt.set(priority="box")
    goals = [opt.maximize(x), opt.minimize(x), opt.minimize(r)]
    opt.add(r > 1)
    assert opt.check() == sat
    assert [str(goal.value()) for goal in goals] == ["oo", "-1*oo", "1 + epsilon"]


def test_every_good_compromise():
    opt = Optimize()
    opt.set(priority="pareto")
    opt.add(x >= 0, x <= 1, y >= 0, y <= 1, x + y <= 1)
    goals = opt.maximize(x), opt.maximize(y)
    found = set()
    while opt.check() == sat:
        found.add(tuple(str(goal.value()) for goal in goals))
    assert found == {("0", "1"), ("1", "0")}


def test_goals_go_with_their_level():
    opt = Optimize()
    opt.add(x < 5)
    first = opt.maximize(x)
    opt.push()
    opt.add_soft(x < 0)
    opt.add(x > 9)
    assert opt.check() == unsat
    opt.pop()
    assert len(opt.objectives()) == 1
    assert opt.check(x < 2) == sat
    assert first.value() == 1


def test_core():
    opt = Optimize()
    opt.assert_and_track(x > 3, "a")
    opt.assert_and_track(x < 3, "c")
    opt.maximize(x)
    assert opt.check() == unsat
    assert {str(name) for name in opt.unsat_core()} == {"a", "c"}


def test_goals_are_printed_as_a_script():
    opt = Optimize()
    opt.add(x < 5)
    opt.maximize(x)
    opt.add_soft(p, 2, "g")
    opt.add_soft(q, "1.5", "g")
    opt.minimize(y)
    lines = str(opt).splitlines()
    assert lines[-6:] == [
        "(assert (< x 5))",
        "(maximize x)",
        "(assert-soft p :weight 2 :id g)",
        "(assert-soft q :weight 1.5 :id g)",
        "(minimize y)",
        "(check-sat)",
    ]
    assert str(opt.objectives()) == "[-x, If(p, 0, 2) + If(q, 0, 3/2), y]"


@pytest.mark.parametrize(
    "work",
    [
        lambda opt: opt.maximize(p),
        lambda opt: opt.maximize(3),
        lambda opt: opt.add_soft(p, "heavy"),
        lambda opt: opt.set(priority="best"),
        lambda opt: opt.lower(3),
        lambda opt: opt.maximize(x).value(),
    ],
)
def test_refused(work):
    with pytest.raises(Z3Exception):
        work(Optimize())
