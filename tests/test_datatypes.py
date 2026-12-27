"""Datatypes: how they are declared, and what a model says about them."""

import pytest
from zorn import (
    Array,
    BitVecSort,
    Bool,
    Const,
    Data,
    Datatype,
    DeclareSort,
    Distinct,
    FloatSort,
    Function,
    Int,
    IntSort,
    Solver,
)

LISTS = Datatype("List", {"nil": {}, "cons": {"head": IntSort(), "tail": "List"}})
COLORS = Datatype("Color", ["red", "green", "blue"])
first, second = (Const(name, LISTS.sort) for name in ("first", "second"))


def ask(*formulas):
    solver = Solver(seconds=20)
    solver.add(*formulas)
    return solver.check()


def test_a_model_has_values():
    answer = ask(LISTS.is_cons(first), LISTS.head(first) == 7, LISTS.tail(first) == LISTS.nil)
    value = answer.model[first]
    assert value == Data("cons", {"head": 7, "tail": Data("nil", {})})
    assert (value["head"], str(value), str(value["tail"])) == (7, "cons(7, nil)", "nil")
    assert {value: 1}[value] == 1


def test_no_list_is_inside_of_itself():
    assert ask(first == LISTS.cons(1, second), second == LISTS.cons(2, first)).unsat


def test_few_values():
    colors = [Const(f"color{number}", COLORS.sort) for number in range(4)]
    assert ask(Distinct(*colors)).unsat
    answer = ask(Distinct(*colors[:3]))
    assert {answer.model[color].constructor for color in colors[:3]} == {"red", "green", "blue"}


def test_datatypes_about_each_other():
    trees, woods = Datatype.together(
        {
            "Tree": {"leaf": {"mark": BitVecSort(8)}, "node": {"inside": "Wood"}},
            "Wood": {"bare": {}, "grow": {"tree": "Tree", "wood": "Wood"}},
        }
    )
    tree = Const("tree", trees.sort)
    wood = trees.inside(tree)
    answer = ask(trees.is_node(tree), woods.is_grow(wood), woods.tree(wood) == trees.leaf(3))
    assert answer.model[tree]["inside"]["tree"] == Data("leaf", {"mark": 3})
    assert ask(tree == trees.node(woods.grow(tree, woods.bare))).unsat


def test_functions_and_arrays_of_lists():
    length = Function("length", LISTS.sort, IntSort())
    store = Array("store", LISTS.sort, COLORS.sort)
    answer = ask(
        length(first) == 1,
        length(second) == 2,
        store[first] == COLORS.red,
        store[second] == COLORS.blue,
    )
    model = answer.model
    assert model[length][model[first]] == 1
    assert model[store][model[second]].constructor == "blue"


def test_values_with_elements_of_a_declared_sort():
    things = DeclareSort("Thing")
    pairs = Datatype("Things", {"pair": {"one": things, "two": things, "is_ready": Bool("b").sort}})
    pair = Const("pair", pairs.sort)
    value = ask(pairs.one(pair) != pairs.two(pair)).model[pair]
    assert value["one"] != value["two"]


def test_the_same_description_gives_the_same_sort():
    again = Datatype("Color", ["red", "green", "blue"])
    assert again.sort == COLORS.sort
    assert Datatype("Color", ["red", "green"]).sort != COLORS.sort
    assert COLORS["red"].same(again.red)
    assert COLORS.sort.name == repr(COLORS) == "Color"


@pytest.mark.parametrize(
    ("build", "message"),
    [
        (lambda: Datatype("Empty", {}), "needs a constructor"),
        (lambda: Datatype("Endless", {"more": {"rest": "Endless"}}), "no values"),
        (lambda: Datatype("Lost", {"one": {"rest": "Nowhere"}}), "no datatype Nowhere"),
        (lambda: Datatype("Twice", {"one": {"one": IntSort()}}), "more than once"),
        (lambda: Datatype("Floats", {"one": {"x": FloatSort(8, 24)}}), "floating-point"),
        (lambda: LISTS.cons(1), "cons takes"),
        (lambda: LISTS.length, "no constructor or field length"),
        (lambda: Int("i") == first, "sort"),
    ],
)
def test_refused(build, message):
    with pytest.raises((TypeError, ValueError, AttributeError), match=message):
        build()


def test_a_refused_datatype_does_no_harm():
    with pytest.raises(ValueError, match="no values"):
        Datatype("Broken", {"more": {"rest": "Broken"}})
    fine = Datatype("Fine", ["one"])
    assert ask(Const("fine", fine.sort) == fine.one).sat
