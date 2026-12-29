"""Questions, answers, and what stops a question."""

import signal
import subprocess
import threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pytest
from zorn import (
    And,
    Array,
    BitVec,
    BitVecSort,
    Bool,
    Const,
    ConstArray,
    DeclareSort,
    Function,
    Solver,
    Table,
    parse,
)

X, Y = BitVec("x", 8), BitVec("y", 8)
P, Q = Bool("p"), Bool("q")
A, B = (BitVec(name, 32) for name in "ab")
# The factors of a product of two large primes. No solver finds them in seconds.
HARD = [
    A.zero_extend(32) * B.zero_extend(32) == 1000000007 * 1000000009,
    A.ugt(1),
    B.ugt(1),
]


def test_a_square_root():
    x = BitVec("x", 32)
    solver = Solver(seconds=2)
    solver.add(x * x == 49, x.ult(100))
    answer = solver.check()
    assert (answer.sat, answer.unsat, answer.unknown) == (True, False, False)
    assert (answer.model[x], str(answer)) == (7, "sat")


def test_levels_take_formulas_back():
    solver = Solver()
    solver.add(X.ult(5))
    with solver.scope():
        solver.add(X == 7)
        assert solver.check().unsat
    solver.push()
    solver.add(X == 3)
    assert solver.check().model[X] == 3
    solver.push()
    solver.pop(2)
    assert solver.check().sat and [f.same(X.ult(5)) for f in solver.formulas] == [True]
    with pytest.raises(ValueError, match="0 are open"):
        solver.pop()
    with pytest.raises(ZeroDivisionError), solver.scope():
        solver.add(False)
        _ = 1 / 0
    assert solver.check().sat


def test_a_model_names_what_the_solver_has_seen():
    solver, z = Solver(), BitVec("z", 8)
    solver.add(X == 0, Function("f", X.sort, X.sort)(X) == 1)
    model = solver.check().model
    # The value of `x` is found without a search, and is the same as if nothing were known.
    assert [function.name for function in model.functions] == ["x", "f"]
    assert model.missing(X + z) == [Function("z", z.sort)] and model.missing(X) == []


def test_a_constant_can_name_an_element():
    thing = DeclareSort("Thing")
    a, b, name = (Const(text, thing) for text in ["a", "b", "name"])
    solver = Solver()
    solver.add(a != b)
    model = solver.check().model
    number = int(model[a].rpartition("_")[2])
    named = model.naming([(Function("name", thing), number)])
    assert (named[name == a], named[name == b]) == (True, False)
    with pytest.raises(TypeError, match="x isn't a constant of a declared sort"):
        model.naming([(Function("x", X.sort), 0)])


def test_limits_can_change():
    solver = Solver(steps=1000)
    solver.add(*HARD)
    assert "step" in solver.check().reason
    solver.limit(seconds=0.1)
    assert "time" in solver.check().reason
    with pytest.raises(ValueError, match="seconds"):
        solver.limit(seconds=-1)


def test_a_core_names_what_takes_part():
    solver = Solver(cores=True)
    solver.add(P, X == 1, X.ugt(Y))
    answer = solver.check(Q, Y == 200)
    assert answer.unsat and {str(term) for term in answer.core} == {
        str(X == 1),
        str(X.ugt(Y)),
        str(Y == 200),
    }
    assert solver.check(Q).sat
    # Without cores, only the assumptions are named.
    solver = Solver()
    solver.add(X == 1)
    assert [term.same(X == 2) for term in solver.check(Q, X == 2).core] == [True]


def test_values_of_all_sorts():
    thing, byte = DeclareSort("Thing"), BitVecSort(8)
    f, g = Function("f", byte, byte), Function("g", byte, byte, byte)
    a, b = Const("a", thing), Const("b", thing)
    solver = Solver()
    solver.add(P, f(X) == 3, X == 5, f(Y) == 4, g(X, Y) == 9, a != b)
    model = solver.check().model
    assert model[P] is True and model[Q] is False
    assert (model[X], model[X + 1], model[f(X)], model[f][5]) == (5, 6, 3, 3)
    assert model[f][model[Y]] == 4 and model[g][5, model[Y]] == 9
    assert isinstance(model[f], Table) and set(model[f].known) == {5, model[Y]}
    assert isinstance(model[a], str) and model[a] != model[b]
    assert "(define-fun x () (_ BitVec 8)\n    #x05)" in str(model)
    with pytest.raises(TypeError, match="str"):
        model["x"]  # ty: ignore[invalid-argument-type]


def test_arrays():
    byte = BitVecSort(8)
    memory = Array("memory", byte, byte)
    f = Function("f", memory.sort, byte)
    solver = Solver()
    solver.add(memory[X] == 3, memory[Y] == 4, f(memory) == 5, f(memory.store(X, 4)) == 6)
    model = solver.check().model
    assert isinstance(model[memory], Table)
    assert (model[memory][model[X]], model[memory][model[Y]]) == (3, 4)
    assert model[f][model[memory]] == 5 and model[f][model[memory.store(X, 4)]] == 6
    assert solver.check(X == Y).unsat
    # Writing back what was read changes nothing.
    assert solver.check(memory.store(X, memory[X]) != memory).unsat
    zeros = ConstArray(memory.sort, 0)
    assert solver.check(memory == zeros).unsat and Solver().check(memory == zeros).sat
    proof = solver.check(X == Y).proof()
    assert proof.count("assume") >= 1


def test_a_model_stays_when_the_solver_goes_on():
    solver = Solver()
    solver.add(X == 5)
    answer = solver.check()
    solver.add(X == 6)
    assert solver.check().unsat and answer.model[X] == 5


def test_wrong_questions_say_so():
    solver = Solver()
    solver.add(X == 5)
    with pytest.raises(RuntimeError, match="no core: the answer is sat"):
        _ = solver.check().core
    with pytest.raises(RuntimeError, match="no reason"):
        _ = solver.check().reason
    with pytest.raises(RuntimeError, match="no proof"):
        solver.check().proof()
    with pytest.raises(RuntimeError, match="no model: the answer is unsat"):
        _ = solver.check(False).model
    with pytest.raises(TypeError, match=r"answer\.sat"):
        bool(solver.check())
    with pytest.raises(TypeError, match="only a formula"):
        solver.add(X)
    with pytest.raises(ValueError, match="seconds"):
        Solver(seconds=-1)
    assert len(solver.formulas) == 1


def test_a_proof_can_be_checked(tmp_path):
    text = "(declare-const x (_ BitVec 8))(assert (bvult x #x03))(assert (bvugt x #x05))"
    solver = Solver()
    solver.add(*parse(text))
    answer = solver.check()
    script, replies = tmp_path / "script.smt2", tmp_path / "replies"
    script.write_text(f"{text}(check-sat)(get-proof)")
    replies.write_text(f"unsat\n{answer.proof()}\n")
    command = ["cargo", "run", "--quiet", "--locked", "--package=zorn-check", script, replies]
    root = Path(__file__).parent
    checked = subprocess.run(command, cwd=root, check=False, capture_output=True, text=True)
    assert "1 right proofs" in checked.stdout, checked
    solver.push()
    with pytest.raises(RuntimeError, match="changed"):
        answer.proof()


@pytest.mark.parametrize(
    ("limit", "reason"), [({"seconds": 0.1}, "time"), ({"steps": 1000000}, "step")]
)
def test_a_limit_gives_a_reason(limit, reason):
    solver = Solver(**limit)
    solver.add(*HARD)
    answer = solver.check()
    assert answer.unknown and reason in answer.reason and reason in str(answer)
    # A limit is for one question, and the next one starts again.
    solver.push()
    solver.add(A == 1000000007)
    assert solver.check().model[B] == 1000000009


def test_the_memory_has_a_limit():
    solver = Solver(megabytes=1, seconds=20)
    solver.add(*HARD)
    assert "memory" in solver.check().reason


@pytest.mark.parametrize("threads", [None, 3])
def test_the_same_steps_lead_to_the_same_place(threads):
    def look():
        # A released build lets other threads join after two million steps.
        solver = Solver(steps=2_500_000, threads=threads)
        solver.add(*HARD)
        return str(solver.check()), solver.statistics

    assert look() == look()
    assert look()[1]["copies"] == (threads or 0)


def test_several_threads_ask_at_once():
    """Each question has threads of its own, and none of them waits for Python."""

    def ask(number):
        solver = Solver(threads=2)
        solver.add(number == A * B, A.ugt(1), B.ugt(A), B.ult(1000))
        model = solver.check().model
        return model[A] * model[B]

    numbers = [7 * 11, 13 * 17, 19 * 23, 29 * 31]
    with ThreadPoolExecutor() as pool:
        assert list(pool.map(ask, numbers)) == numbers
    solver = Solver()
    with pytest.raises(ValueError, match="at least one"):
        solver.limit(threads=0)


@pytest.mark.parametrize("threads", [None, 3])
def test_another_thread_can_cancel(threads):
    """The other thread only runs if the question doesn't keep Python to itself."""
    solver = Solver(seconds=30, threads=threads)
    solver.add(*HARD)
    solver.cancel()  # This changes nothing, because no question runs.
    refused = []

    def disturb():
        try:
            solver.push()
        except RuntimeError as error:
            refused.append(str(error))
        solver.cancel()

    timer = threading.Timer(0.2, disturb)
    timer.start()
    answer = solver.check()
    timer.join()
    assert "cancel" in answer.reason and "another thread" in refused[0]
    assert solver.check(False).unsat


@pytest.mark.parametrize("threads", [None, 3])
def test_ctrl_c_stops_a_question(threads):
    solver = Solver(seconds=30, threads=threads)
    solver.add(*HARD)
    timer = threading.Timer(0.2, signal.raise_signal, [signal.SIGINT])
    timer.start()
    with pytest.raises(KeyboardInterrupt):
        solver.check()
    assert solver.check(A == 1000000007).sat


def test_a_large_formula_in_one_call():
    names = [BitVec(f"n{number}", 16) for number in range(20000)]
    solver = Solver()
    solver.add(And(*(name == number for number, name in enumerate(names))))
    model = solver.check().model
    assert model[names[12345]] == 12345
