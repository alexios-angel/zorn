"""The module that stands in for Z3's: what it prints, how it answers, and Z3's own examples."""

import itertools
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest
import zorn
from record import SETUP
from zorn import z3

HERE = Path(__file__).parent
PRINTED = (HERE / "printed.txt").read_text().splitlines()
BYTE, WORD = z3.BitVecSort(8), z3.BitVecSort(16)


def recorded():
    """Each term, with what Z3 printed for it."""
    found = {}
    for line in PRINTED:
        if line.startswith("    "):
            last = list(found)[-1]
            found[last] += [line[4:]]
        else:
            found[line] = []
    return [(term, "\n".join(lines)) for term, lines in found.items()]


def names():
    """What a program has after `from zorn.z3 import *` and the setup."""
    found = {name: getattr(z3, name) for name in z3.__all__}
    exec(SETUP, found)
    return found


def test_there_is_a_record_for_each_term():
    terms = (HERE / "terms.txt").read_text().splitlines()
    assert [term for term, _ in recorded()] == terms


@pytest.mark.parametrize(("term", "printed"), recorded())
def test_prints_what_z3_prints(term, printed):
    assert str(eval(term, names())) == printed


def run_example(name):
    """What an example of the guide defines, with only its import changed."""
    code = (HERE / "guide" / f"{name}.example").read_text()
    found = {name: getattr(z3, name) for name in z3.__all__}
    exec(compile(code.replace("from z3 import", "from zorn.z3 import"), name, "exec"), found)
    return found


@pytest.mark.parametrize("name", sorted(path.stem for path in (HERE / "guide").glob("*.out")))
def test_example_of_the_guide(name):
    """Each runs alone, because a model lists constants in the order of their first use."""
    code = (
        (HERE / "guide" / f"{name}.example")
        .read_text()
        .replace("from z3 import", "from zorn.z3 import")
    )
    code = "from zorn.z3 import *\n" + code
    done = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, check=False)
    assert done.stderr == ""
    assert done.stdout == (HERE / "guide" / f"{name}.out").read_text()


def test_examples_of_the_guide_that_print_statistics_and_hashes(capsys):
    """Those numbers may change with each version, so only the rest is compared."""
    run_example("01-introduction-16")
    assert "x - y < 2)\nsat\n" in capsys.readouterr().out
    run_example("02-advanced-03")
    assert len(capsys.readouterr().out.split()) == 3


def test_eight_queens_of_the_guide(capsys):
    """The puzzle has 92 right answers, so its rules are checked and not the text."""
    run_example("01-introduction-38")
    printed = capsys.readouterr().out
    queens = [int(number) for number in re.findall(r"= (\d)", printed)]
    lines = [f"Q_{row} = {column}" for row, column in enumerate(queens, 1)]
    assert printed == "[" + ",\n ".join(lines) + "]\n"
    assert sorted(queens) == list(range(1, 9))
    for (i, one), (j, other) in itertools.combinations(enumerate(queens), 2):
        assert abs(one - other) != j - i


def test_models_with_floating_point_numbers():
    s, n = z3.FP("s", z3.Float32()), z3.FP("n", z3.Float64())
    rm = z3.Const("rm", z3.RNE().sort())
    f = z3.Function("f", z3.Float32(), z3.RNE().sort())
    solver = z3.Solver()
    solver.add(z3.fpAdd(rm, s, z3.FPVal(2.0**-40, z3.Float32())) > s, s == 1, z3.fpIsNaN(n))
    solver.add(f(s) == rm)
    assert solver.check() == z3.sat
    model = solver.model()
    assert str([model[s], model[n], model[rm], model.eval(f(s))]) == "[1, NaN, RTP(), RTP()]"
    assert str(model.eval(s + s)) == "1*(2**1)"
    assert str(model.eval(z3.fpToSBV(z3.RTZ(), s, z3.BitVecSort(8)))) == "1"
    wide = z3.FP("wide", z3.Float128())
    solver.add(wide * 3 == 1, wide > 0)
    assert solver.check() == z3.sat
    third = solver.model()[wide]
    assert (third.ebits(), third.exponent(False), third.py_value()) == (15, "-2", 1 / 3)


def test_theorems_about_floating_point_numbers(capsys):
    s, t = z3.FPs("s t", z3.Float32())
    z3.prove(s + t == t + s)
    z3.prove(z3.fpEQ(s, s))
    z3.prove(z3.Implies(z3.And(s >= 0, s <= 1), s * s <= s))
    assert capsys.readouterr().out == "proved\ncounterexample\n[s = NaN]\nproved\n"


def test_defaults_of_floating_point_numbers():
    s, t = z3.FPs("s t", z3.Float32())
    try:
        z3.set_default_rounding_mode(z3.RTZ())
        z3.set_default_fp_sort(8, 24)
        assert str((s + t, z3.fpAdd(z3.RNE(), s, t))) == "(s + t, fpAdd(RNE(), s, t))"
        assert str(((s + t).arg(0), z3.get_default_rounding_mode())) == "(RTZ(), RTZ())"
        assert z3.FPVal(0.1).sort() == z3.fpAbs(0.5).sort() == z3.Float32()
        with pytest.raises(z3.Z3Exception, match="way to round"):
            z3.set_default_rounding_mode(17)
    finally:
        z3.set_default_rounding_mode(z3.Z3_OP_FPA_RM_NEAREST_TIES_TO_EVEN)
        z3.set_default_fp_sort(11, 53)


# Each would build another term than the one that was meant, or none.
REFUSED_FLOATS: list[Any] = [
    lambda s: z3.fpAdd(s, s, s),
    lambda s: z3.fpSqrt(1, s),
    lambda s: z3.fpBVToFP(s, z3.Float32()),
    lambda s: z3.fpToFP(z3.RNE(), True, z3.Float32()),
    lambda s: z3.fpToFP(z3.RNE(), s, z3.BitVecSort(8)),
    lambda s: z3.fpFPToFP(z3.RNE(), z3.BitVec("x", 8), z3.Float32()),
    lambda s: z3.fpRealToFP(z3.RNE(), s, z3.Float32()),
    lambda s: z3.fpSignedToFP(z3.RNE(), s, z3.Float32()),
    lambda s: z3.fpUnsignedToFP(z3.RNE(), s, z3.Float32()),
    lambda s: z3.fpToSBV(z3.RNE(), s, s.sort()),
    lambda s: z3.fpToUBV(s, s, z3.BitVecSort(8)),
    lambda s: s + z3.FP("other", z3.Float64()),
    lambda s: s + z3.BitVec("x", 32),
    lambda s: s == "one",
    lambda s: z3.fpNaN(z3.Float32()).sign(),
    lambda s: z3.Sum(s, s),
]


@pytest.mark.parametrize("build", REFUSED_FLOATS)
def test_floating_point_terms_that_z3_refuses(build):
    with pytest.raises(z3.Z3Exception):
        build(z3.FP("s", z3.Float32()))


def test_trees_of_the_guide(capsys):
    """Its last answer has any three different lists."""
    found = run_example("02-advanced-18")
    first, second, model = capsys.readouterr().out.split("\n", 2)
    assert (first, second) == ("node(cons(leaf(10), nil), nil)", "10")
    assert all(f"{found[name]} = " in model for name in ("t1", "t2", "t3"))


def test_datatypes():
    pairs = z3.Datatype("Two")
    pairs.declare("two", ("one", z3.IntSort()), ("other", BYTE))
    pairs = pairs.create()
    p, q = z3.Consts("p q", pairs)
    changed = p.update_field(pairs.one, 5)
    z3.prove(pairs.other(changed) == pairs.other(p))
    solver = z3.Solver()
    solver.add(q == changed, pairs.other(p) == 200)
    assert solver.check() == z3.sat
    value = solver.model()[q]
    assert str(value) == "two(5, 200)"
    assert value.sort() == pairs
    assert z3.is_datatype(value)
    # The text declares the datatype again, so its formulas are about another one.
    again = z3.Solver()
    again.from_string(solver.sexpr())
    assert again.check() == z3.sat
    with pytest.raises(z3.Z3Exception, match="declare the datatype"):
        z3.parse_smt2_string("(assert true)", sorts={"Two": pairs})
    alone = z3.Datatype("Alone")
    alone.declare("one", ("other", z3.Datatype("Other")))
    with pytest.raises(z3.Z3Exception, match="same time"):
        alone.create()


def test_clauses_of_the_guide_mean_the_same():
    """Their order isn't fixed, because the program goes through sets of terms."""
    found = run_example("04-formula-simplification")
    clauses = list(found["to_cnf"](found["fml"]))
    solver = z3.Solver()
    solver.add(z3.And(clauses) != found["fml"])
    assert solver.check() == z3.unsat
    assert all(z3.is_or(clause) for clause in clauses)


def test_numbers_have_a_sign_unless_the_name_says_otherwise():
    x = z3.BitVec("x", 8)
    solver = z3.Solver()
    solver.add(x < 0, z3.ULT(x, 129))
    assert solver.check() == z3.sat
    value = solver.model()[x]
    assert (value.as_long(), value.as_signed_long()) == (128, -128)


@pytest.mark.parametrize("signed", [True, False])
def test_overflow_is_right_for_all_small_numbers(signed):
    low, high = (-4, 3) if signed else (0, 7)
    a, b = z3.BitVecs("a b", 3)
    checks: list[Any] = [
        (z3.BVAddNoOverflow(a, b, signed), lambda i, j: i + j <= high),
        (z3.BVSubNoUnderflow(a, b, signed), lambda i, j: i - j >= low),
        (z3.BVMulNoOverflow(a, b, signed), lambda i, j: i * j <= high),
    ]
    if signed:
        checks += [
            (z3.BVAddNoUnderflow(a, b), lambda i, j: i + j >= low),
            (z3.BVSubNoOverflow(a, b), lambda i, j: i - j <= high),
            (z3.BVMulNoUnderflow(a, b), lambda i, j: i * j >= low),
            (z3.BVSDivNoOverflow(a, b), lambda i, j: (i, j) != (low, -1)),
            (z3.BVSNegNoOverflow(a), lambda i, _: i != low),
        ]
    for i, j in itertools.product(range(low, high + 1), repeat=2):
        for formula, expected in checks:
            given = z3.substitute(formula, (a, z3.BitVecVal(i, 3)), (b, z3.BitVecVal(j, 3)))
            assert bool(z3.simplify(given)) == expected(i, j), (formula, i, j)


@pytest.mark.parametrize("size", [2, 3, 8])
def test_rotate_by_a_term(size):
    x, y = z3.BitVecs("x y", size)
    for rotate in (z3.RotateLeft, z3.RotateRight):
        for count in range(min(2**size, 20)):
            by_term = z3.substitute(rotate(x, y), (y, z3.BitVecVal(count, size)))
            solver = z3.Solver()
            solver.add(by_term != rotate(x, count))
            assert solver.check() == z3.unsat


def test_reduced_bits():
    x = z3.BitVec("x", 3)
    for i in range(8):
        given = [z3.substitute(f(x), (x, z3.BitVecVal(i, 3))) for f in (z3.BVRedAnd, z3.BVRedOr)]
        assert [z3.simplify(bit).as_long() for bit in given] == [i == 7, i != 0]


def test_core_has_only_names_and_assumptions():
    p, q = z3.Bools("p q")
    x = z3.BitVec("x", 8)
    solver = z3.Solver()
    solver.add(x < 5)
    solver.assert_and_track(x > 7, p)
    solver.assert_and_track(x != 3, "unused")
    assert solver.check(q) == z3.unsat
    assert solver.unsat_core() == [p]
    with pytest.raises(z3.Z3Exception, match="isn't in use"):
        solver.assert_and_track(x > 8, "p")


def test_a_closed_level_forgets_its_names():
    x = z3.BitVec("x", 8)
    solver = z3.Solver()
    with solver:
        solver.assert_and_track(x != x, "p")
        assert solver.check() == z3.unsat
        assert solver.num_scopes() == 1
    assert (solver.check(), solver.num_scopes(), len(solver.assertions())) == (z3.sat, 0, 0)
    solver.assert_and_track(x == 1, "p")
    assert solver.check() == z3.sat


def test_model_leaves_open_what_no_formula_mentions():
    x, y = z3.BitVecs("x y", 8)
    f = z3.Function("f", BYTE, BYTE)
    solver = z3.Solver()
    solver.add(x == 0, f(x) == 3)
    assert solver.check() == z3.sat
    model = solver.model()
    assert model[y] is None
    assert str(model.eval(x + y + f(x))) == "y + 3"
    assert model.eval(x + y, model_completion=True).as_long() == 0
    assert {str(decl) for decl in model} == {"x", "f"}
    # The value of `r` follows from the others, so the solver never searches for it.
    p, r = z3.Bools("p r")
    solver.add(r == z3.Not(p), p)
    assert solver.check() == z3.sat
    assert z3.is_false(solver.model()[r])


def test_model_of_a_function():
    f = z3.Function("f", BYTE, z3.BoolSort(), BYTE)
    solver = z3.Solver()
    solver.add(f(1, True) == 2, f(1, False) == 5)
    solver.check()
    table = solver.model()[f]
    entries = {tuple(map(str, entry[:-1])): str(entry[-1]) for entry in table.as_list()[:-1]}
    other = str(table.else_value())
    assert entries.get(("1", "True"), other) == "2"
    assert entries.get(("1", "False"), other) == "5"
    assert table.arity() == 2


def test_model_of_an_array_is_a_term():
    m = z3.Array("m", BYTE, BYTE)
    solver = z3.Solver()
    solver.add(m[1] == 2, m[2] == 3)
    solver.check()
    model = solver.model()
    assert z3.simplify(z3.Select(model[m], 1)).as_long() == 2
    assert model.eval(m[2]).as_long() == 3


def test_elements_can_be_used_in_terms():
    sort = z3.DeclareSort("A")
    a, b, c = z3.Consts("a b c", sort)
    f = z3.Function("f", sort, sort)
    solver = z3.Solver()
    solver.add(f(a) == b, f(b) == a, a != b)
    assert solver.check() == z3.sat
    model = solver.model()
    assert model.eval(f(model[a])).eq(model[b])
    assert model.eval(f(f(model[b]))).eq(model[b])
    # A second question may use an element of the first model as if it were any constant.
    solver.add(c == model[a], c != a, c != b)
    assert solver.check() == z3.sat
    second = solver.model()
    values = [second[a], second[b], second[c]]
    assert all(not x.eq(y) for x, y in itertools.combinations(values, 2))
    assert second.eval(model[a]).eq(second[c])
    assert z3.is_true(second.eval(f(second[a]) == b))


def test_solutions_are_all_values():
    x = z3.BitVec("x", 4)
    solver = z3.Solver()
    solver.add(z3.ULT(x, 5))
    solver.assert_and_track(x != 2, "p")
    assert sorted(value.as_long() for value in solver.solutions(x)) == [0, 1, 3, 4]


def test_text_and_back():
    sort = z3.DeclareSort("A")
    f = z3.Function("f", z3.ArraySort(BYTE, sort), sort)
    m = z3.Array("m", BYTE, sort)
    solver, copy = z3.Solver(), z3.Solver()
    solver.add(f(m) == m[1], z3.Bool("p"))
    copy.from_string(solver.sexpr())
    assert all(a.eq(b) for a, b in zip(solver.assertions(), copy.assertions(), strict=True))
    x = z3.BitVec("x", 8)
    [formula] = z3.parse_smt2_string("(assert (= x #x01))", decls={"x": x})
    assert formula.eq(x == 1)


def test_limits():
    x, y = z3.BitVecs("x y", 64)
    solver = z3.Solver()
    solver.add(x * y == 0xFFFFFFFFFFFFFFC5, z3.UGT(x, 1), z3.UGT(y, 1), z3.ULT(x, 2**32), y < 2**32)
    solver.set("rlimit", 1000)
    assert solver.check() == z3.unknown
    assert "step" in solver.reason_unknown()
    with pytest.raises(z3.Z3Exception, match="model is not available"):
        solver.model()
    solver.reset()
    solver.set(timeout=60_000)
    solver.set("max_memory", 100)
    assert solver.check() == z3.sat
    # Two large primes. Nobody finds them in this time.
    solver.reset()
    a, b = (z3.ZeroExt(32, factor) for factor in z3.BitVecs("a b", 32))
    solver.add(a * b == 1000000007 * 1000000009, z3.UGT(a, 1), z3.UGT(b, a))
    solver.set(rlimit=None, timeout=100)
    assert solver.check() == z3.unknown
    assert "time" in solver.reason_unknown()


def test_threads():
    x, y = z3.BitVecs("x y", 32)
    product = z3.ZeroExt(32, x) * z3.ZeroExt(32, y)

    def copies():
        solver = z3.Solver()
        solver.add(product == 1000000007 * 1000000009, z3.UGT(x, 1), z3.UGT(y, 1))
        # A released build lets other threads join after two million steps.
        solver.set(rlimit=2_500_000)
        solver.check()
        statistics = solver.statistics()
        return solver, statistics.get_key_value("copies")

    assert copies()[1] == 0
    z3.set_param("smt.threads", 2)
    solver, count = copies()
    assert count == 2
    solver.set("threads", 3)
    solver.check()
    assert solver.statistics().get_key_value("copies") == 5
    z3.set_param("parallel.threads.max", 1)
    z3.set_param("parallel.enable", True)
    assert copies()[1] == 0
    z3.set_param(**{"parallel.enable": False, "threads": 1, "parallel.threads.max": 10_000})
    with pytest.raises(z3.Z3Exception, match="there is no option 'thread'"):
        z3.set_param("thread", 1)


REFUSED = {
    "a formula as a truth value": (lambda x: bool(x < 1), "concrete Boolean"),
    "two widths": (lambda x: x + z3.BitVec("w", 9), "sort"),
    "a formula as a number": (lambda x: x + z3.Bool("p"), "sort"),
    "a number as a formula": (lambda x: z3.And(x, True), "formula"),
    "an option of a solver": (lambda _: z3.Solver().set(foo=1), "foo"),
    "an option for printing": (lambda _: z3.set_option(html_mode=True), "html_mode"),
    "an option to simplify": (lambda x: z3.simplify(x, som=True), "som"),
    "an array with two indices": (lambda _: z3.Array("m", BYTE, BYTE, BYTE), "one index"),
    "no term at all": (lambda _: z3.Distinct("a", 2), "term"),
    "a bit-vector in a sum of integers": (lambda x: x + z3.Int("i"), "sort"),
    "a real number as an integer": (lambda _: z3.IntSort().cast(z3.Real("c")), "sort"),
    "a rest of real numbers": (lambda _: z3.Real("c") % 2, "mod"),
    "a power": (lambda _: z3.Int("i") ** 2, "powers"),
    "digits that aren't any": (lambda _: z3.IntVal("one"), "one"),
    "a fraction without a value": (lambda _: z3.RealVal("1/0"), "1, 0"),
    "a fraction as an integer": (lambda _: z3.RealVal(0.5).as_long(), "1/2"),
    "a list that isn't one": (lambda _: z3.print_matrix(1), "rows"),
    "an argument of another sort": (lambda x: z3.Function("f", WORD, BYTE)(x), "sort"),
    "too few arguments": (lambda x: z3.Function("f", BYTE, BYTE, BYTE)(x), "2 arguments"),
    "too many levels": (lambda _: z3.Solver().pop(), "level"),
}


@pytest.mark.parametrize("case", REFUSED)
def test_refused(case):
    work, message = REFUSED[case]
    with pytest.raises(z3.Z3Exception, match=message):
        work(z3.BitVec("x", 8))


def test_values_of_numbers():
    i, c, p = z3.Int("i"), z3.Real("c"), z3.Bool("p")
    solver = z3.Solver()
    solver.add(3 * c == 1, i > c, i < 2, p + 1 == 2 * i)
    assert solver.check() == z3.sat
    model = solver.model()
    assert (model[i].as_long(), str(model[c]), str(model[p])) == (1, "1/3", "True")
    assert str(model.eval(i + c)) == "4/3"
    solver.add(z3.Not(p))
    assert solver.check() == z3.unsat


def test_division_rounds_as_in_smt_lib():
    i = z3.Int("i")
    for number, by in itertools.product(range(-7, 8), (-3, -1, 1, 3)):
        quotient, rest = (
            z3.simplify(z3.substitute(t, (i, z3.IntVal(number)))).as_long()
            for t in (i / by, i % by)
        )
        assert quotient * by + rest == number
        assert 0 <= rest < abs(by)


def test_decimals():
    z3.set_option(rational_to_decimal=True, precision=3)
    try:
        assert (
            str([z3.Q(1, 3), z3.Q(-1, 8), z3.Q(1, 16), z3.Q(4, 2)]) == "[0.333?, -0.125, 0.062?, 2]"
        )
    finally:
        z3.set_option(rational_to_decimal=False, precision=10)


def test_option_for_printing():
    x = z3.BitVec("x", 8)
    z3.set_option(max_depth=2)
    try:
        assert str(((x + 1) * 2 / 3) == 4) == "((...)*...)/3 == 4"
    finally:
        z3.set_option(max_depth=20)


def test_names_are_not_those_of_helpers():
    assert "Solver" in z3.__all__
    assert "Z3_OP_AND" in z3.__all__
    assert not {"zorn", "guarded", "Any", "annotations", "reduce"} & set(z3.__all__)
    assert zorn.Solver is not z3.Solver


def test_a_quantifier_is_taken_apart_as_in_z3():
    f = z3.Function("f", z3.IntSort(), z3.IntSort(), z3.IntSort())
    x, y = z3.Ints("x y")
    every = z3.ForAll([x, y], f(x, y) == 0)
    first = every.body().arg(0).arg(0)
    assert (str(every), str(every.body())) == (
        "ForAll([x, y], f(x, y) == 0)",
        "f(Var(1), Var(0)) == 0",
    )
    assert z3.eq(first, z3.Var(1, z3.IntSort()))
    assert (every.num_vars(), every.var_name(0), every.is_forall()) == (2, "x", True)
    assert (z3.is_quantifier(every), z3.is_app(every), z3.is_const(first)) == (True, False, False)
    assert str(z3.substitute_vars(every.body(), y, x + 1)) == "f(x + 1, y) == 0"
    assert z3.Exists(x, x > y, patterns=[f(x, y)]).num_patterns() == 1


def test_a_script_declares_no_bound_variables():
    f = z3.Function("f", z3.IntSort(), z3.IntSort())
    x = z3.Int("x")
    solver = z3.Solver()
    solver.add(z3.ForAll(x, f(x) == 0, patterns=[f(x)]))
    assert solver.sexpr().splitlines()[0] == "(declare-fun f (Int) Int)"
    assert solver.sexpr().count("declare-fun") == 1
    again = z3.Solver()
    again.from_string(solver.to_smt2())
    assert again.check() == z3.sat


def test_names_with_spaces_in_a_script():
    some = z3.DeclareSort("some thing")
    pair = z3.Datatype("a pair")
    pair.declare("make it", ("the first", some), ("the second", z3.IntSort()))
    pair = pair.create()
    f = z3.Function("f of", pair, z3.BoolSort())
    thing, both = z3.Const("one thing", some), z3.Const("both", pair)
    solver = z3.Solver()
    solver.add(f(both), both == pair.constructor(0)(thing, 7), z3.Not(f(both)))
    again = z3.Solver()
    again.from_string(solver.to_smt2())
    assert again.sexpr() == solver.sexpr()
    assert again.check() == z3.unsat


def test_the_universe_has_elements_without_a_name():
    sort = z3.DeclareSort("Universe")
    a, b = z3.Consts("a b", sort)
    solver = z3.Solver()
    solver.add(z3.ForAll(a, z3.Exists(b, a != b)), z3.Const("c", sort) == z3.Const("d", sort))
    assert solver.check() == z3.sat
    universe = solver.model().get_universe(sort)
    assert universe is not None
    assert len(universe) == 2
