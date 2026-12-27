"""Horn clauses: what unknown predicates have to mean."""

from typing import Any

import pytest
from zorn import (
    And,
    BitVec,
    BitVecSort,
    Bool,
    BoolSort,
    Const,
    Datatype,
    Definition,
    ForAll,
    Function,
    Implies,
    Int,
    IntSort,
    Not,
    Or,
    Solver,
)

x, y, z = Int("x"), Int("y"), Int("z")
p = Function("p", IntSort(), BoolSort())
q = Function("q", IntSort(), IntSort(), BoolSort())


def loop(p: Any, end: int) -> list[Any]:
    """Say what a loop does that adds 2 to a number below 10, and that it never gets to an end."""
    return [p(0), Implies(And(p(x), x < 10), p(x + 2)), Implies(p(x), x != end)]


def ask(clauses, names, **limits):
    """Ask about clauses in which these names can be anything."""
    solver = Solver(horn=True, **limits)
    solver.add(*[ForAll(names, clause) for clause in clauses])
    return solver, solver.check()


def is_valid(formula):
    """Return whether a formula is always true."""
    solver = Solver()
    solver.add(Not(formula))
    return solver.check().unsat


def test_a_loop_has_an_invariant():
    _, answer = ask(loop(p, 7), [x])
    assert (answer.sat, answer.unsat, str(answer)) == (True, False, "sat")
    invariants = answer.invariants()
    assert list(invariants) == [p]
    assert isinstance(invariants[p], Definition)
    assert is_valid(And(*loop(invariants[p], 7)))
    # Not everything is a meaning that fits.
    assert not is_valid(And(*loop(lambda _: Bool("anything"), 7)))


def test_a_definition_takes_as_many_arguments_as_the_predicate():
    _, answer = ask([Implies(x + y == 5, q(x, y)), Implies(q(x, y), x + y < 6)], [x, y])
    definition = answer.invariants()[q]
    assert [str(param) for param in definition.params] == ["x!0", "x!1"]
    assert is_valid(definition(2, 3))
    assert is_valid(Not(definition(y, 6 - y)))
    with pytest.raises(ValueError, match="shorter"):
        definition(2)


def test_a_contradiction_has_instances_and_a_proof():
    _, answer = ask(loop(p, 6), [x])
    assert (answer.sat, answer.unsat, str(answer)) == (False, True, "unsat")
    # The loop starts, takes three steps and is at the end then.
    assert len(answer.instances) == 5
    assert str(answer.instances[-1]).startswith("(=> (p 6) ")
    solver = Solver()
    solver.add(*answer.instances)
    assert solver.check().unsat
    # Without the last one, nothing is wrong.
    solver = Solver()
    solver.add(*answer.instances[:-1])
    assert solver.check().sat
    assert ":rule forall_inst" in answer.proof()


def test_a_proof_uses_the_instances():
    # The Fibonacci number with this place is 34. Without the instances, the search for a proof
    # doesn't end soon.
    clauses = [
        q(0, 0),
        q(1, 1),
        Implies(And(x > 1, q(x - 1, y), q(x - 2, z)), q(x, y + z)),
        Implies(q(9, x), x <= 33),
    ]
    _, answer = ask(clauses, [x, y, z], steps=2_000_000)
    assert answer.unsat
    # The first two clauses have no variables to put something in for.
    assert answer.proof().count(":rule forall_inst") == len(answer.instances) - 2


def test_each_answer_says_what_it_has():
    solver, answer = ask(loop(p, 7), [x])
    for name in ("model", "core", "optima", "reason", "instances"):
        with pytest.raises(RuntimeError, match=r"the answer is sat.*there is invariants\(\)"):
            getattr(answer, name)
    with pytest.raises(RuntimeError, match="there is no proof: the answer is sat"):
        answer.proof()
    solver.add(p(1))
    with pytest.raises(RuntimeError, match=r"has changed since.*Ask for the invariants before"):
        answer.invariants()
    _, answer = ask(loop(p, 6), [x])
    for name in ("model", "core"):
        with pytest.raises(RuntimeError, match=r"the answer is unsat.*there are instances and"):
            getattr(answer, name)
    with pytest.raises(RuntimeError, match="there is no invariant"):
        answer.invariants()
    answer = Solver().check()
    with pytest.raises(RuntimeError, match="without horn=True: the answer is sat"):
        answer.invariants()


def test_what_isnt_a_clause_gives_a_reason():
    solver, answer = ask([Or(p(x), q(x, x))], [x])
    assert answer.unknown
    assert answer.reason.startswith("a clause with two predicates that follow")
    with pytest.raises(RuntimeError, match="there is no invariant"):
        answer.invariants()
    solver = Solver(horn=True)
    assert solver.check(p(3)).reason.endswith("with assumptions or goals isn't supported")
    solver.maximize(x)
    assert solver.check().reason.endswith("with assumptions or goals isn't supported")


def test_clauses_come_and_go_with_their_level():
    solver, answer = ask(loop(p, 7), [x])
    assert answer.sat
    with solver.scope():
        solver.add(Not(p(4)))
        assert len(solver.check().instances) == 4
    assert solver.check().sat


def test_a_limit_gives_a_reason():
    # The first loop makes squares, and no sum says which numbers those are.
    r = Function("r", IntSort(), IntSort(), IntSort(), BoolSort())
    clauses = [
        r(0, 0, 1),
        Implies(r(x, y, z), r(x + 1, y + z, z + 2)),
        Implies(And(r(x, y, z), y == 7 + 11 * z), x < 100),
    ]
    _, answer = ask(clauses, [x, y, z], steps=2000)
    assert answer.reason == "the step limit was reached"


def test_invariants_about_other_sorts_are_in_pythons_terms():
    fields = {"first": BitVecSort(8), "rest": "NumberList"}
    lists = Datatype("NumberList", {"empty": {}, "link": fields})
    byte = BitVec("byte", 8)
    even = Function("even", lists.sort, BoolSort(), BoolSort())

    def clauses(even):
        some = Const("some", lists.sort)
        longer = lists.link(byte, lists.link(byte, some))
        return [even(lists.empty, True), Implies(even(some, True), even(longer, True))]

    odd = even(lists.link(3, lists.empty), True)
    _, answer = ask([*clauses(even), Not(odd)], [byte, Const("some", lists.sort)])
    definition = answer.invariants()[even]
    assert [param.sort for param in definition.params] == list(even.sorts[:-1])
    assert is_valid(And(*clauses(definition)))
    assert is_valid(Not(definition(lists.link(3, lists.empty), True)))

    pair = even(lists.link(3, lists.link(3, lists.empty)), True)
    _, answer = ask([*clauses(even), Not(pair)], [byte, Const("some", lists.sort)])
    assert is_valid(Implies(And(*answer.instances[:-1]), pair))
