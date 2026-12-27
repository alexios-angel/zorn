"""Horn clauses with the names of Z3's module: `Fixedpoint`, and the solver for the logic `HORN`."""

import re
from pathlib import Path

import pytest
from zorn import z3

GUIDE = Path(__file__).parent / "guide"

x, y = z3.Ints("x y")
p = z3.Function("p", z3.IntSort(), z3.BoolSort())
q = z3.Function("q", z3.IntSort(), z3.IntSort(), z3.BoolSort())


def counter():
    """Return rules for a number that goes from 0 to 5 in steps of 1, and for two of them."""
    rules = z3.Fixedpoint()
    rules.register_relation(p, q)
    rules.declare_var(x, y)
    rules.fact(p(0), "start")
    rules.add_rule(p(x + 1), [p(x), x < 5], "step")
    rules.rule(q(x, y), z3.And(p(x), p(y), x < y))
    return rules


def follows(formula, *given):
    """Return whether a formula is true if others are."""
    solver = z3.Solver()
    solver.add(*given, z3.Not(formula))
    return solver.check() == z3.unsat


@pytest.mark.parametrize(
    ("name", "answers"),
    [
        ("01", "unsat sat"),
        ("02", "sat"),
        ("04", "unsat unsat sat"),
        ("05", "unsat"),
        ("06", "unsat"),
    ],
)
def test_answers_of_the_guide(name, answers, capsys):
    """What is known about the relations depends on the search, so only the answers are compared."""
    code = (GUIDE / f"04-fixedpoints-{name}.example").read_text()
    exec(compile(code, name, "exec"), {name: getattr(z3, name) for name in z3.__all__})
    assert re.findall(r"^(?:un)?sat$", capsys.readouterr().out, re.MULTILINE) == answers.split()


def test_what_follows_from_rules():
    rules = counter()
    assert [rules.query(p(5)), rules.query(p(6)), rules.query(p(x), x > 5)] == [
        z3.sat,
        z3.unsat,
        z3.unsat,
    ]
    assert (rules.query(q(x, x)), rules.query(q(3, y)), rules.query()) == (
        z3.unsat,
        z3.sat,
        z3.sat,
    )
    assert rules.reason_unknown() == "ok"
    # A relation can be empty, and one that isn't is enough.
    rules.register_relation(r := z3.Function("r", z3.BitVecSort(8), z3.BoolSort()))
    assert (rules.query(r), rules.query(r, q), rules.query([p])) == (z3.unsat, z3.sat, z3.sat)
    # What was asked before is forgotten, and new rules count.
    rules.fact(p(6))
    assert rules.query(p(6)) == z3.sat


def test_the_answer_says_why():
    rules = counter()
    assert rules.query(q(x, y), x + y > 9) == z3.unsat
    meaning = rules.get_answer()
    assert re.match(r"And\(ForAll\((\[A, B\], q\(A, B\)|(\[A\]|A), p\(A\)) ==", str(meaning))
    # The meaning fits all rules, but never the question.
    for rule in [*rules.get_rules(), z3.ForAll([x, y], z3.Not(z3.And(q(x, y), x + y > 9)))]:
        assert follows(rule, meaning)
    assert rules.query(p(2)) == z3.sat
    instances = rules.get_answer().children()
    assert len(instances) == 4
    assert follows(z3.BoolVal(False), *instances)
    assert not follows(z3.BoolVal(False), *instances[:-1])
    assert all(follows(one, *rules.get_rules()) for one in instances[:-1])


def test_rules_are_printed_as_z3_does():
    rules = counter()
    rules += x > 3
    rules.vars = []
    byte = z3.BitVecSort(8)
    rules.fact(z3.Function("a relation", byte, z3.BoolSort())(z3.Var(3, byte)))
    assert repr(rules) == (
        "(declare-fun |a relation| ((_ BitVec 8)) Bool)\n"
        "(declare-rel p (Int))\n"
        "(declare-rel q (Int Int))\n"
        "(declare-var A Int)\n"
        "(declare-var B Int)\n"
        "(declare-var C (_ BitVec 8))\n"
        "(assert (forall ((x Int) (y Int)) (> x 3)))\n"
        "(rule (! (p 0) :named start))\n"
        "(rule (! (=> (and (p B) (< B 5)) (p (+ B 1))) :named step))\n"
        "(rule (=> (and (and (p B) (p A) (< B A))) (q B A)))\n"
        "(rule (|a relation| C))\n"
    )
    assert str(rules.get_rules()[1]) == "ForAll([x, y], Implies(And(p(x), x < 5), p(x + 1)))"
    assert str(rules.get_assertions()) == "[ForAll([x, y], x > 3)]"
    assert repr(z3.Fixedpoint()) == ""


def test_printed_variables_have_names_of_their_own():
    rules = z3.Fixedpoint()
    relation = z3.Function("A", z3.IntSort(), z3.BoolSort(), z3.BoolSort())
    rules.register_relation(relation)
    number, truth = z3.Var(0, z3.IntSort()), z3.Var(1, z3.BoolSort())
    rules.rule(relation(number, truth), truth)
    assert repr(rules) == (
        "(declare-rel A (Int Bool))\n"
        "(declare-var B Int)\n"
        "(declare-var C Bool)\n"
        "(rule (=> (and C) (A B C)))\n"
    )
    assert rules.query(relation(3, False)) == z3.unsat
    assert str(rules.get_answer()).startswith("ForAll([A, B], A(A, B) == ")


def test_mistakes_in_rules():
    rules = counter()
    assert rules.reason_unknown() == "ok"
    with pytest.raises(z3.Z3Exception, match="the last question has no answer"):
        rules.get_answer()
    with pytest.raises(z3.Z3Exception, match="no option 'speed'"):
        rules.set(speed=3)
    rules.set("engine", "spacer", timeout=60000)
    rules.set("spacer.random_seed", 3)
    rules.rule(p(z3.Int("z")), z3.Int("z") > 90)
    with pytest.raises(z3.Z3Exception, match="z is neither a registered relation nor a declared"):
        rules.query(p(91))
    rules = counter()
    rules.rule(z3.Or(p(x), q(x, x)))
    assert rules.query(p(7)) == z3.unknown
    assert rules.reason_unknown().startswith("a clause with two predicates")
    with pytest.raises(z3.Z3Exception, match="logic 'QF_NOPE' is not recognized"):
        z3.SolverFor("QF_NOPE")
    logics = ["ALL", "QF_AUFBV", "QF_AX", "QF_SLIA", "UFDTNIRA", "QF_ABVFPLRA", "QF_RDL", "LIA"]
    assert all(z3.SolverFor(logic).check() == z3.sat for logic in logics)


def test_a_solver_for_clauses():
    solver = z3.SolverFor("HORN")
    start = z3.ForAll([x, y], z3.Implies(z3.And(x == 0, y == 5), q(x, y)))
    step = z3.ForAll([x, y], z3.Implies(z3.And(q(x, y), x < 5), q(x + 1, y - 1)))
    solver.add(start, step)
    solver.push()
    solver.add(z3.ForAll([x, y], z3.Implies(q(x, y), x + y == 5)))
    assert solver.check() == z3.sat
    model = solver.model()
    assert (model.decls(), len(model), model[q].num_entries()) == ([q], 1, 0)
    assert str(model).startswith("[q = [else ->")
    assert "Var(0)" in str(model[q].else_value())
    assert str(model.eval(q(2, 3))) == "True"
    assert str(model.eval(z3.Or(q(2, 4), x <= 2))) == "x <= 2"
    assert follows(model.eval(q(x, y)) == z3.substitute_vars(model[q].else_value(), x, y))
    # The text in SMT-LIB means the same.
    [same] = z3.parse_smt2_string(f"{model.sexpr()} (declare-const x Int) (assert (q x 3))")
    assert follows(same == model.eval(q(x, 3)))
    solver.pop()
    solver.add(z3.ForAll([x, y], z3.Implies(q(x, y), x < 3)))
    assert (solver.check(), list(solver.unsat_core())) == (z3.unsat, [])
    with pytest.raises(z3.Z3Exception, match="model is not available"):
        solver.model()


def test_a_predicate_without_arguments():
    solver = z3.SolverFor("HORN")
    a, b = z3.Bools("a b")
    solver.add(p(3), z3.Implies(p(3), a), z3.Implies(b, z3.BoolVal(False)))
    assert solver.check() == z3.sat
    model = solver.model()
    assert [str(one) for one in (model[a], model[b], model.eval(z3.And(a, b)))] == [
        "True",
        "False",
        "False",
    ]
    assert [decl.name() for decl in model.decls()][-1] == "p"
