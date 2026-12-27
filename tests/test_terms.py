"""Building and reading terms."""

import operator

import pytest
from zorn import (
    And,
    Array,
    ArraySort,
    BitVec,
    BitVecSort,
    BitVecVal,
    Bool,
    BoolSort,
    BoolVal,
    Concat,
    Const,
    ConstArray,
    DeclareSort,
    Distinct,
    Function,
    If,
    Implies,
    Not,
    Or,
    Xor,
    apply,
    parse,
    simplify,
    substitute,
)

X, Y = BitVec("x", 8), BitVec("y", 8)
P, Q = Bool("p"), Bool("q")


def test_operators_and_methods_mean_what_they_say():
    meant = {
        "bvadd": X + Y,
        "bvsub": X - Y,
        "bvmul": X * Y,
        "bvand": X & Y,
        "bvor": X | Y,
        "bvxor": X ^ Y,
        "bvshl": X << Y,
        "=": X == Y,
        "distinct": Distinct(X, Y),
        "concat": Concat(X, Y),
    }
    methods = "ult ule ugt uge slt sle sgt sge udiv urem sdiv srem smod lshr ashr"
    meant |= {f"bv{name}": getattr(X, name)(Y) for name in methods.split()}
    for name, term in meant.items():
        assert term.same(apply(name, X, Y)), name
        assert str(term) == f"({name} x y)"
    formulas = {"and": And(P, Q), "or": Or(P, Q), "xor": Xor(P, Q), "=>": Implies(P, Q)}
    for name, term in formulas.items():
        assert term.same(apply(name, P, Q)), name
    assert (P & Q).same(And(P, Q)) and (P | Q).same(Or(P, Q)) and (P ^ Q).same(Xor(P, Q))
    assert (~P).same(Not(P)) and (~X).same(apply("bvnot", X)) and (-X).same(apply("bvneg", X))
    assert (X != Y).same(Not(X == Y))
    assert If(P, X, Y).same(apply("ite", P, X, Y))


def test_operators_with_numbers_of_their_own():
    assert str(X.extract(3, 0)) == "((_ extract 3 0) x)"
    assert X.zero_extend(4).same(apply("zero_extend", X, params=[4]))
    assert X.sign_extend(4).same(apply("sign_extend", X, params=[4]))
    assert X.rotate_left(1).same(apply("rotate_left", X, params=[1]))
    assert X.rotate_right(1).same(apply("rotate_right", X, params=[1]))
    assert (X.extract(3, 0).params, X.extract(3, 0).sort) == ((3, 0), BitVecSort(4))
    with pytest.raises(TypeError, match="extract"):
        X.extract(8, 0)


def test_a_number_stands_for_a_term():
    assert (X + 1).same(X + BitVecVal(1, 8)) and (1 + X).same(BitVecVal(1, 8) + X)
    assert (X - 1).args[1].value == 1 and (1 - X).args[0].value == 1
    assert (X == -1).same(X == 255) and (X == -128).same(X == 128)
    assert If(P, 3, X).args[1].value == 3
    for number in [256, -129]:
        with pytest.raises(ValueError, match="8 bits"):
            X + number
    with pytest.raises(TypeError, match="BitVecVal"):
        If(P, 1, 2)
    with pytest.raises(TypeError, match="Bool"):
        And(P, 1)


UNCLEAR = ["lt", "le", "gt", "ge", "rshift", "truediv", "floordiv", "mod"]


@pytest.mark.parametrize("name", UNCLEAR)
def test_what_needs_a_sign_is_refused(name):
    with pytest.raises(TypeError, match=r"sign.*x\."):
        getattr(operator, name)(X, Y)


@pytest.mark.parametrize("other", ["7", None, 1.5, [X]])
def test_what_is_no_term_is_refused(other):
    for compare in [operator.eq, operator.ne]:
        with pytest.raises(TypeError, match="expected a term"):
            compare(X, other)


def test_other_sorts_are_refused():
    for other in [P, BitVec("wide", 9)]:
        with pytest.raises(TypeError, match="one sort"):
            X + other


def test_an_open_question_is_no_truth_value():
    for formula in [P, X == Y, X != Y, X.ult(Y)]:
        with pytest.raises(TypeError, match="Solver"):
            bool(formula)
    with pytest.raises(TypeError, match="Solver"):
        X in [Y]  # noqa: B015
    assert bool(X == X) and not bool(X != X) and bool(BoolVal(True))
    assert BitVecVal(1, 8) != BitVecVal(2, 8)


def test_terms_are_keys():
    names = {X: "x", Y: "y", X + Y: "sum", 1: "one"}
    assert names[BitVec("x", 8)] == "x" and names[X + Y] == "sum" and names[1] == "one"
    assert len({X, Y, BitVec("x", 8)}) == 2 and X in {Y, X}


def test_no_formulas_and_one():
    assert And().value is True and Or().value is False
    assert And(P).same(P) and Or(P).same(P) and Distinct(X).value is True


def test_parts_of_a_term():
    f = Function("f", BitVecSort(8), BoolSort())
    term = f(X)
    assert (term.op, term.function, term.sort) == ("apply", f, BoolSort())
    assert (X.op, X.args, X.function, X.value) == ("apply", (), Function("x", X.sort), None)
    assert Function("x", X.sort).name == "x"
    assert ((X + 7).args[1].op, (X + 7).args[1].value) == ("value", 7)
    assert (BoolSort().width, BitVecSort(9).width) == (None, 9)
    with pytest.raises(TypeError, match="f takes"):
        f(X, X)


def test_sorts_without_a_meaning():
    thing = DeclareSort("Thing")
    a, b = Const("a", thing), Const("b", thing)
    assert (a == b).sort == BoolSort() and a.sort == thing != DeclareSort("Other")
    with pytest.raises(TypeError, match="Thing"):
        a == 1  # noqa: B015


def test_parts_of_a_sort_and_of_a_function():
    thing, byte = DeclareSort("Thing"), BitVecSort(8)
    assert (thing.name, thing.parts, byte.name, byte.parts) == ("Thing", None, None, None)
    assert ArraySort(byte, thing).parts == (byte, thing)
    assert Function("f", byte, thing, BoolSort()).sorts == [byte, thing, BoolSort()]


def test_widths_have_limits():
    for width in [0, 2**28 + 1]:
        with pytest.raises(ValueError, match="bits"):
            BitVec("x", width)


def test_a_text_becomes_formulas():
    text = "(declare-const x (_ BitVec 8))(define-fun low () Bool (bvult x #x05))(assert low)"
    assert [f.same(X.ult(5)) for f in parse(text)] == [True]
    faults = {
        "(assert (= x 1))": "1:12",
        "\n(assert": "2:",
        "(check-sat)": "Solver",
        "(assert (forall ((x Bool)) x))": "forall",
    }
    for text, hint in faults.items():
        with pytest.raises(ValueError, match=hint):
            parse(text)


def test_changing_terms():
    assert simplify(X + 0).same(X)
    assert substitute(X + Y, [(X, Y), (Y, 1)]).same(Y + 1)
    with pytest.raises(TypeError, match="replace"):
        substitute(X, [(X, P)])


def test_unknown_operators_are_refused():
    for name in ["bvfoo", "#sum", ""]:
        with pytest.raises(ValueError, match="no operator"):
            apply(name, X)


def test_arrays_are_read_and_written():
    byte = BitVecSort(8)
    memory = Array("memory", byte, BoolSort())
    assert memory.sort == ArraySort(byte, BoolSort())
    assert memory[X].same(apply("select", memory, X)) and memory[3].same(memory[BitVecVal(3, 8)])
    assert memory.store(3, True).same(apply("store", memory, BitVecVal(3, 8), BoolVal(True)))
    assert str(ConstArray(memory.sort, False)) == "((as const (Array (_ BitVec 8) Bool)) false)"
    with pytest.raises(TypeError, match=r"only arrays .* x\.extract"):
        X[0]
    with pytest.raises(TypeError, match="no parts"):
        list(memory)
    with pytest.raises(TypeError, match="isn't a sort of arrays"):
        ConstArray(byte, 0)
    with pytest.raises(TypeError):
        memory.store(P, True)
    with pytest.raises(ValueError, match="doesn't fit"):
        memory[256]
