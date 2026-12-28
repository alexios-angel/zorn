#!/usr/bin/env -S uv run --script
"""Write random SMT-LIB scripts.

Every script is well sorted, and the same seed always gives the same script. To cover
another theory, add its sorts and its operations to THEORIES.
"""

from __future__ import annotations

import argparse
import random
import re
from collections import defaultdict
from collections.abc import Callable, Iterable, Iterator
from itertools import permutations, product
from typing import NamedTuple

BOOL = "Bool"
OPTIONS = ["(set-option :produce-models true)", "(set-option :produce-unsat-cores true)"]

# Operations on two bit-vectors of the same width. Products and quotients are apart,
# because wide ones are hard for every solver.
SUMS = ("bvadd", "bvsub", "bvand", "bvor", "bvxor", "bvnand", "bvnor", "bvxnor")
SHIFTS = ("bvshl", "bvlshr", "bvashr")
PRODUCTS = ("bvmul", "bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod")
ORDER = ("bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge")
OVERFLOWS = ("bvuaddo", "bvsaddo", "bvusubo", "bvssubo", "bvsdivo")
PRODUCT_OVERFLOWS = ("bvumulo", "bvsmulo")

ROUNDING = "RoundingMode"
ROUNDINGS = [
    ("RNE", "roundNearestTiesToEven"),
    ("RNA", "roundNearestTiesToAway"),
    ("RTP", "roundTowardPositive"),
    ("RTN", "roundTowardNegative"),
    ("RTZ", "roundTowardZero"),
]


class Operation(NamedTuple):
    """What a term can start with. Without parameters it is a whole term.

    The arguments come after the head, or take the place of each {} in it, or of each {0} and so on.
    """

    head: str
    params: tuple[str, ...]
    result: str

    def write(self, args: list[str]) -> str:
        """Write a term with these arguments."""
        if "{" in self.head:
            return self.head.format(*args)
        return f"({self.head} {' '.join(args)})"


class Theory(NamedTuple):
    """Functions that choose sorts, given those so far, and operations for all sorts."""

    sorts: Callable[[random.Random, list[str]], list[str]]
    operations: Callable[[random.Random, list[str]], Iterator[Operation]]


def core(rng: random.Random, sorts: list[str]) -> Iterator[Operation]:
    """Truth values, equality and choice."""
    yield from (Operation(head, (), BOOL) for head in ("true", "false"))
    yield Operation("not", (BOOL,), BOOL)
    for head in ("and", "or", "xor", "=>"):
        yield Operation(head, (BOOL,) * rng.choice([2, 2, 3]), BOOL)
    for sort in sorts:
        yield Operation("=", (sort,) * rng.choice([2, 2, 3]), BOOL)
        yield Operation("distinct", (sort,) * rng.choice([2, 3]), BOOL)
        yield Operation("ite", (BOOL, sort, sort), sort)


def bit_vector(width: int) -> str:
    """Give the sort of the bit-vectors of a width."""
    return f"(_ BitVec {width})"


def widths(sorts: list[str]) -> list[int]:
    """Give the widths of the bit-vector sorts among some sorts."""
    return [int(sort.split()[2][:-1]) for sort in sorts if sort.startswith("(_ BitVec")]


def bit_vector_sorts(rng: random.Random, _: list[str]) -> list[str]:
    """Choose widths that can be joined and cut into each other."""
    first = rng.choice([1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 12, 16, 32, 33, 64, 65])
    second = rng.choice([1, 2, 3, 4, 8, first])
    chosen = [first, second, first + second][: rng.randint(1, 3)]
    return [bit_vector(width) for width in dict.fromkeys(chosen)]


def bit_vectors(rng: random.Random, sorts: list[str]) -> Iterator[Operation]:
    """Give every operation of the logic QF_BV that fits the widths."""
    for width in widths(sorts):
        yield from one_width(rng, width)
    for wide, narrow in permutations(widths(sorts), 2):
        yield from two_widths(rng, wide, narrow, wide - narrow in widths(sorts))


def one_width(rng: random.Random, width: int) -> Iterator[Operation]:
    """Give literals and operations of one width."""
    sort, top = bit_vector(width), 1 << width
    for value in (0, 1, top - 1, top // 2, rng.randrange(top), rng.randrange(top)):
        yield Operation(f"(_ bv{value % top} {width})", (), sort)
    has_products = width <= 8 or rng.random() < 0.1
    for head in SUMS + SHIFTS + PRODUCTS * has_products:
        yield Operation(head, (sort, sort), sort)
    for head in ("bvadd", "bvand", "bvor", "bvxor"):
        yield Operation(head, (sort,) * 3, sort)
    for head in ("rotate_left", "rotate_right"):
        yield Operation(f"(_ {head} {rng.randrange(2 * width)})", (sort,), sort)
    for head in ("bvnot", "bvneg"):
        yield Operation(head, (sort,), sort)
    for head in ORDER + OVERFLOWS + PRODUCT_OVERFLOWS * has_products:
        yield Operation(head, (sort, sort), BOOL)
    yield Operation("bvnego", (sort,), BOOL)


def two_widths(rng: random.Random, wide: int, narrow: int, has_rest: bool) -> Iterator[Operation]:
    """Give the operations that go from one width to another."""
    long, short = bit_vector(wide), bit_vector(narrow)
    if narrow == 1:
        yield Operation("bvcomp", (long, long), short)
    if wide < narrow:
        return
    for _ in range(2):
        low = rng.randint(0, wide - narrow)
        yield Operation(f"(_ extract {low + narrow - 1} {low})", (long,), short)
    for head in ("zero_extend", "sign_extend"):
        yield Operation(f"(_ {head} {wide - narrow})", (short,), long)
    if wide % narrow == 0:
        yield Operation(f"(_ repeat {wide // narrow})", (short,), long)
    if has_rest:
        yield Operation("concat", (short, bit_vector(wide - narrow)), long)


def number_sorts(rng: random.Random, _: list[str]) -> list[str]:
    """Choose whole numbers, real ones or both."""
    return rng.choice([["Int"], ["Real"], ["Int", "Real"]])


def number(rng: random.Random, sort: str) -> str:
    """Write a number that isn't negative. Most are small, so that they meet."""
    value = rng.choice([0, 1, 2, 3, rng.randint(0, 12), rng.randint(0, 1 << 40)])
    if sort == "Int":
        return str(value)
    return rng.choice([f"{value}.0", f"{value}.{rng.randint(1, 99)}", f"(/ {value}.0 7.0)"])


def numbers(rng: random.Random, sorts: list[str]) -> Iterator[Operation]:
    """Give the operations of linear arithmetic: only constants are factors and divisors."""
    for sort in sorts:
        if sort not in ("Int", "Real"):
            continue
        for _ in range(3):
            yield Operation(number(rng, sort), (), sort)
        yield Operation(f"(- {number(rng, sort)})", (), sort)
        for head in ("+", "+", "-", "-"):
            yield Operation(head, (sort,) * rng.choice([2, 2, 3]), sort)
        yield Operation("-", (sort,), sort)
        for _ in range(2):
            yield Operation(f"* {number(rng, sort)}", (sort,), sort)
        yield Operation(f"(* {{}} (- {number(rng, sort)}))", (sort,), sort)
        for head in ("<", "<=", ">", ">="):
            yield from [Operation(head, (sort,) * rng.choice([2, 2, 2, 3]), BOOL)] * 2
    if "Int" in sorts:
        divisor = rng.choice([1, 2, 3, 7, 10, 256])
        yield Operation(f"(div {{}} {divisor})", ("Int",), "Int")
        yield Operation(f"(mod {{}} {divisor})", ("Int",), "Int")
        yield Operation(f"(div {{}} (- {divisor}))", ("Int",), "Int")
        yield Operation("abs", ("Int",), "Int")
        yield Operation(f"(_ divisible {divisor})", ("Int",), BOOL)
    if "Real" in sorts:
        yield Operation(f"(/ {{}} {rng.randint(1, 9)}.0)", ("Real",), "Real")
    if {"Int", "Real"} <= set(sorts):
        yield Operation("to_real", ("Int",), "Real")
        yield Operation("to_int", ("Real",), "Int")
        yield Operation("is_int", ("Real",), BOOL)


def float_sort(exponent: int, digits: int) -> str:
    """Give the sort of the floating-point numbers of a format."""
    return f"(_ FloatingPoint {exponent} {digits})"


def formats(sorts: list[str]) -> list[tuple[int, int]]:
    """Give the formats of the floating-point sorts among some sorts."""
    words = [sort[:-1].split() for sort in sorts if sort.startswith("(_ FloatingPoint")]
    return [(int(exponent), int(digits)) for _, _, exponent, digits in words]


def float_sorts(rng: random.Random, _: list[str]) -> list[str]:
    """Choose formats, mostly tiny ones, and sometimes the bit-vectors for one of them."""
    small = [(2, 2), (2, 3), (3, 2), (2, 5), (3, 3), (3, 5), (4, 4), (5, 3)]
    chosen = rng.sample(small, rng.choice([1, 1, 2]))
    if rng.random() < 0.15:
        chosen[-1] = rng.choice([(5, 11), (8, 24), (11, 53)])
    sorts = [float_sort(*format) for format in chosen]
    if rng.random() < 0.4:
        sorts.append(bit_vector(sum(chosen[0])))
    return [*sorts, ROUNDING]


def floats(rng: random.Random, sorts: list[str]) -> Iterator[Operation]:
    """Give the operations on floating-point numbers."""
    for short, long in ROUNDINGS:
        yield Operation(rng.choice([short, long]), (), ROUNDING)
    for exponent, digits in formats(sorts):
        yield from one_format(rng, exponent, digits)
        yield from float_conversions(rng, sorts, exponent, digits)


def one_format(rng: random.Random, exponent: int, digits: int) -> Iterator[Operation]:
    """Give literals and operations of one format."""
    sort = float_sort(exponent, digits)
    for name in ("+oo", "-oo", "+zero", "-zero", "NaN"):
        yield Operation(f"(_ {name} {exponent} {digits})", (), sort)
    for _ in range(4):
        bits = "".join(rng.choices("01", k=exponent + digits))
        parts = f"#b{bits[0]} #b{bits[1 : exponent + 1]} #b{bits[exponent + 1 :]}"
        yield Operation(f"(fp {parts})", (), sort)
    is_small = exponent + digits <= 9
    has_products = is_small or rng.random() < 0.2
    for head in ("fp.add", "fp.sub", *("fp.mul", "fp.div") * has_products):
        yield Operation(head, (ROUNDING, sort, sort), sort)
    if has_products:
        yield Operation("fp.fma", (ROUNDING, sort, sort, sort), sort)
        yield Operation("fp.sqrt", (ROUNDING, sort), sort)
    for head in ("fp.min", "fp.max", *("fp.rem",) * is_small):
        yield Operation(head, (sort, sort), sort)
    yield Operation("fp.roundToIntegral", (ROUNDING, sort), sort)
    yield from (Operation(head, (sort,), sort) for head in ("fp.abs", "fp.neg"))
    for head in ("fp.leq", "fp.lt", "fp.geq", "fp.gt", "fp.eq"):
        yield Operation(head, (sort,) * rng.choice([2, 2, 3]), BOOL)
    for kind in ("Normal", "Subnormal", "Zero", "Infinite", "NaN", "Negative", "Positive"):
        yield Operation(f"fp.is{kind}", (sort,), BOOL)


def float_conversions(
    rng: random.Random, sorts: list[str], exponent: int, digits: int
) -> Iterator[Operation]:
    """Give the operations that go to a format or away from it."""
    sort, head = float_sort(exponent, digits), f"(_ to_fp {exponent} {digits})"
    for other in formats(sorts):
        yield Operation(head, (ROUNDING, float_sort(*other)), sort)
    value = rng.choice([f"{rng.randint(0, 20)}.{rng.randint(0, 99)}", "(/ 1.0 3.0)", "(- 2.5)"])
    yield Operation(f"({head} {{}} {value})", (ROUNDING,), sort)
    for width in widths(sorts):
        word = bit_vector(width)
        if width == exponent + digits:
            yield from [Operation(head, (word,), sort)] * 2
        yield Operation(head, (ROUNDING, word), sort)
        yield Operation(f"(_ to_fp_unsigned {exponent} {digits})", (ROUNDING, word), sort)
        yield Operation(f"(_ fp.to_ubv {width})", (ROUNDING, sort), word)
        yield Operation(f"(_ fp.to_sbv {width})", (ROUNDING, sort), word)


class Datatype(NamedTuple):
    """A sort with constructors. A and B in a text stand for the sorts that it is about."""

    sort: str
    # The fields of each constructor, with their sorts.
    constructors: dict[str, dict[str, str]]


DATATYPES = [
    Datatype("Color", {"red": {}, "green": {}, "blue": {}}),
    Datatype("(Maybe A)", {"none": {}, "some": {"inner": "A"}}),
    Datatype("(Both A B)", {"both": {"one": "A", "two": "B"}}),
    Datatype("(Chain A)", {"empty": {}, "link": {"item": "A", "rest": "(Chain A)"}}),
    Datatype("Tree", {"leaf": {"mark": BOOL}, "node": {"left": "Tree", "others": "Wood"}}),
    Datatype("Wood", {"bare": {}, "grow": {"tree": "Tree", "wood": "Wood"}}),
]
MATCHES = [
    ("(match {} ((none {}) ((some y1) y1)))", "(Maybe A)", "A"),
    ("(match {} ((empty {}) ((link y1 y2) y1)))", "(Chain A)", "A"),
    ("(match {} (((link y1 y2) y2) (y3 {})))", "(Chain A)", "(Chain A)"),
    ("(match {} ((red {}) (y1 (= y1 blue))))", "Color", BOOL),
]


def with_sorts(text: str, sorts: Iterable[str]) -> str:
    """Put sorts in the place of A and B."""
    places = dict(zip("AB", sorts, strict=False))
    return re.sub(r"\b[AB]\b", lambda letter: places[letter[0]], text)


def declare_datatypes() -> str:
    """Declare all datatypes in one command, because some are about each other."""
    names, bodies = [], []
    for sort, constructors in DATATYPES:
        name, *params = sort.strip("()").split()
        names.append(f"({name} {len(params)})")
        rows = [
            f"({' '.join([head, *(f'({field} {of})' for field, of in fields.items())])})"
            for head, fields in constructors.items()
        ]
        body = f"({' '.join(rows)})"
        bodies.append(f"(par ({' '.join(params)}) {body})" if params else body)
    return f"(declare-datatypes ({' '.join(names)}) ({' '.join(bodies)}))"


def data_sorts(rng: random.Random, sorts: list[str]) -> list[str]:
    """Choose datatypes. Some hold values of the other sorts, or of an earlier datatype."""
    chosen: list[str] = []
    for datatype in rng.sample(DATATYPES, rng.choice([1, 2, 2, 3])):
        chosen.append(with_sorts(datatype.sort, rng.choices([*sorts, *chosen], k=2)))
    if "Tree" in chosen or "Wood" in chosen:
        chosen += ["Tree", "Wood"]
    return list(dict.fromkeys(chosen))


def datatypes(_: random.Random, sorts: list[str]) -> Iterator[Operation]:
    """Give constructors, fields, testers and choices by constructor."""
    for datatype, args in product(DATATYPES, product(sorts, repeat=2)):
        sort = with_sorts(datatype.sort, args)
        # A sort about fewer than two others comes up once for each choice of the unused ones.
        used = datatype.sort.count(" ")
        if sort in sorts and all(arg == sorts[0] for arg in args[used:]):
            yield from about_datatype(datatype, args)


def about_datatype(datatype: Datatype, args: tuple[str, ...]) -> Iterator[Operation]:
    """Give the operations on one datatype for these arguments."""
    sort = with_sorts(datatype.sort, args)
    for head, fields in datatype.constructors.items():
        params = {field: with_sorts(of, args) for field, of in fields.items()}
        is_open = " " in datatype.sort and not fields
        name = f"(as {head} {sort})" if is_open else head
        yield from [Operation(name, tuple(params.values()), sort)] * 2
        yield Operation(f"(_ is {head})", (sort,), BOOL)
        yield from (Operation(field, (sort,), of) for field, of in params.items())
    for text, of, result in MATCHES:
        if of == datatype.sort:
            result = with_sorts(result, args)
            yield Operation(text, (sort, result), result)


def is_data(sort: str) -> bool:
    """Say whether a sort is a datatype."""
    return sort.strip("()").split()[0] in {one.sort.strip("()").split()[0] for one in DATATYPES}


def declared_sorts(rng: random.Random, _: list[str]) -> list[str]:
    """Choose how many sorts the script declares."""
    return ["U", "V"][: rng.choice([0, 1, 1, 2])]


def array_sorts(rng: random.Random, sorts: list[str]) -> list[str]:
    """Choose what arrays hold, and by what their places are named."""
    count = rng.choice([1, 1, 2])
    chosen = [f"(Array {rng.choice(sorts)} {rng.choice(sorts)})" for _ in range(count)]
    if rng.random() < 0.2:
        chosen.append(f"(Array {rng.choice(sorts)} {chosen[0]})")
    if rng.random() < 0.1:
        chosen.append(f"(Array {chosen[0]} {rng.choice(sorts)})")
    if rng.random() < 0.1:
        chosen += ["(Array Bool Bool)", f"(Array (Array Bool Bool) {rng.choice(sorts)})"]
    return list(dict.fromkeys(chosen))


def parts_of(array: str, sorts: list[str]) -> tuple[str, str]:
    """Give the sorts of an array's places and of its elements."""
    pairs = ((place, element) for place in sorts for element in sorts)
    return next((a, b) for a, b in pairs if array == f"(Array {a} {b})")


def few_values(sort: str, sorts: list[str]) -> list[str]:
    """Write all values of a sort, or none if there are more than four."""
    known = {
        BOOL: ["true", "false"],
        "Color": ["red", "green", "blue"],
        bit_vector(1): ["#b0", "#b1"],
        bit_vector(2): ["#b00", "#b01", "#b10", "#b11"],
    }
    if not sort.startswith("(Array"):
        return known.get(sort, [])
    places, elements = (few_values(part, sorts) for part in parts_of(sort, sorts))
    if not places or not 0 < len(elements) ** len(places) <= 4:
        return []
    chosen = product(elements, repeat=len(places))
    return [write_all(f"((as const {sort}) {row[0]})", places, row) for row in chosen]


def write_all(array: str, places: Iterable[str], elements: Iterable[str]) -> str:
    """Write each of these elements to its place."""
    for place, element in zip(places, elements, strict=True):
        array = f"(store {array} {place} {element})"
    return array


def arrays(rng: random.Random, sorts: list[str]) -> Iterator[Operation]:
    """Give the operations on each array sort."""
    for sort in sorts:
        if not sort.startswith("(Array"):
            continue
        place, element = parts_of(sort, sorts)
        places = few_values(place, sorts)
        values = few_values(element, sorts)
        if places and values:
            # This is equal to its argument, but can look different.
            copied = [f"(select {{0}} {place})" for place in places]
            text = write_all(f"((as const {sort}) {rng.choice(values)})", places, copied)
            yield from [Operation(text, (sort,), sort)] * 2
        yield Operation("select", (sort, place), element)
        yield from [Operation("store", (sort, place, element), sort)] * 3
        # cvc5 only takes literals here, so terms that aren't are rare.
        known = {BOOL: "false", "Int": "1", "Real": "1.5", ROUNDING: "RTZ"}
        known |= {float_sort(*one): f"(_ -zero {one[0]} {one[1]})" for one in formats(sorts)}
        literal = known.get(element, element.replace("(_ BitVec", "(_ bv1"))
        if not (element in ("U", "V") or element.startswith("(Array") or is_data(element)):
            yield Operation(f"((as const {sort}) {literal})", (), sort)
        if rng.random() < 0.1:
            yield Operation(f"(as const {sort})", (element,), sort)


THEORIES = {
    "bv": Theory(bit_vector_sorts, bit_vectors),
    "numbers": Theory(number_sorts, numbers),
    "fp": Theory(float_sorts, floats),
    # Its functions are declared while the script is written.
    "uf": Theory(declared_sorts, lambda _rng, _sorts: iter(())),
    # Any sort can be that of a variable. See Writer.quantified.
    "quant": Theory(lambda _rng, _sorts: [], lambda _rng, _sorts: iter(())),
    # What datatypes hold, and what arrays hold after them, has the sorts so far.
    "data": Theory(data_sorts, datatypes),
    # This comes last, because its places and elements have the other sorts.
    "arrays": Theory(array_sorts, arrays),
}


class Scope:
    """Operations that can be used in a part of a script, by the sort of their result."""

    def __init__(self, operations: Iterable[Operation] = ()) -> None:
        """Start with some operations."""
        self.inner: defaultdict[str, list[Operation]] = defaultdict(list)
        self.leaves: defaultdict[str, list[Operation]] = defaultdict(list)
        for operation in operations:
            self.add(operation)

    def add(self, operation: Operation, weight: int = 1) -> None:
        """Make one more operation known. A weight makes it more likely than others."""
        table = self.inner if operation.params else self.leaves
        table[operation.result] += [operation] * weight


class Writer:
    """Writes one script, command by command."""

    LOGIC = "ALL"

    def __init__(self, seed: int, theories: Iterable[str]) -> None:
        """Choose what the script is about, and declare a constant of every sort."""
        self.rng = random.Random(seed)
        rng = self.rng
        names = [name for name in theories if rng.random() < 0.8]
        if rng.random() < 0.3:
            # Then datatypes can hold arrays, instead of the other way around.
            names.sort(key=lambda name: name == "data")
        self.has_functions = "uf" in names
        self.has_quantifiers = "quant" in names
        self.has_names = rng.random() < 0.5
        self.depth = rng.randint(1, 5)
        self.num_names = 0
        self.sorts = [BOOL]
        for name in names:
            self.sorts += THEORIES[name].sorts(rng, self.sorts)
            # Two theories can choose the same bit-vectors.
            self.sorts = list(dict.fromkeys(self.sorts))
        self.commands = [*OPTIONS[: 1 + self.has_names], f"(set-logic {self.LOGIC})"]
        self.commands += [f"(declare-sort {sort} 0)" for sort in self.sorts if sort in "UV"]
        self.commands += [declare_datatypes()] * ("data" in names)
        tables = [core, *(THEORIES[name].operations for name in names)]
        self.scopes = [Scope(table(rng, self.sorts)) for table in tables]
        self.scopes.append(Scope())
        self.num_fixed = len(self.scopes)
        self.declare_first()

    def declare_first(self) -> None:
        """Declare constants, so that there are terms of every sort."""
        for sort in self.sorts * 2:
            self.declare((), sort)

    def name(self, letter: str) -> str:
        """Give a name that is used nowhere else."""
        self.num_names += 1
        return f"{letter}{self.num_names}"

    def term(self, sort: str, depth: int) -> str:
        """Write a term. It is remembered, so that later terms can contain it."""
        if depth > 1 and self.rng.random() < 0.05:
            return self.let(sort, depth)
        if sort == BOOL and self.has_quantifiers and depth > 0 and self.rng.random() < 0.2:
            return self.quantified(depth)
        if depth == 0 or self.rng.random() < 0.15:
            return self.leaf(sort)
        fitting = [scope.inner[sort] for scope in self.scopes if scope.inner[sort]]
        operation = self.rng.choice(self.rng.choice(fitting))
        args = [self.term(param, depth - 1) for param in operation.params]
        text = operation.write(args)
        if len(text) < 200:
            self.scopes[-1].add(Operation(text, (), sort))
        return text

    def leaf(self, sort: str) -> str:
        """Choose a constant or an earlier term, and now and then a literal."""
        fixed, own = self.scopes[: self.num_fixed - 1], self.scopes[self.num_fixed - 1 :]
        for scopes in (fixed, own) if self.rng.random() < 0.15 else (own,):
            fitting = [scope.leaves[sort] for scope in scopes if scope.leaves[sort]]
            if fitting:
                break
        return self.rng.choice(self.rng.choice(fitting)).head

    def let(self, sort: str, depth: int) -> str:
        """Write a term that gives names to its parts."""
        sorts = self.rng.choices(self.sorts, k=self.rng.randint(1, 2))
        bound = [Operation(self.name("v"), (), sort) for sort in sorts]
        values = [f"({name.head} {self.term(name.result, depth - 1)})" for name in bound]
        body = self.inside(bound, sort, depth - 1)
        return f"(let ({' '.join(values)}) {body})"

    def quantified(self, depth: int) -> str:
        """Write a formula about all values, or about one that exists."""
        sorts = self.rng.choices(self.sorts, k=self.rng.choice([1, 1, 2]))
        bound = [Operation(self.name("q"), (), sort) for sort in sorts]
        # More copies of a name make it more likely, or most formulas wouldn't contain it.
        body = self.inside(bound * 4, BOOL, max(depth - 1, 1))
        listed = " ".join(f"({name.head} {name.result})" for name in bound)
        return f"({self.rng.choice(['forall', 'exists'])} ({listed}) {body})"

    def inside(self, names: list[Operation], sort: str, depth: int) -> str:
        """Write a term that can use some more names."""
        self.scopes.append(Scope(names))
        text = self.term(sort, depth)
        self.scopes.pop()
        return text

    def declare(self, params: tuple[str, ...], result: str) -> None:
        """Declare a constant or a function."""
        name = self.name("f" if params else "c")
        self.commands.append(f"(declare-fun {name} ({' '.join(params)}) {result})")
        self.scopes[-1].add(Operation(name, params, result), weight=5)

    def declare_any(self) -> None:
        """Declare something with random sorts."""
        num_params = self.rng.choice([0, 1, 1, 2, 3]) if self.has_functions else 0
        *params, result = self.rng.choices(self.sorts, k=num_params + 1)
        self.declare(tuple(params), result)

    def define(self) -> None:
        """Define a function."""
        *sorts, result = self.rng.choices(self.sorts, k=self.rng.randint(1, 3))
        params = [Operation(self.name("a"), (), sort) for sort in sorts]
        body = self.inside(params, result, self.depth)
        name = self.name("d")
        listed = " ".join(f"({param.head} {param.result})" for param in params)
        self.commands.append(f"(define-fun {name} ({listed}) {result} {body})")
        self.scopes[-1].add(Operation(name, tuple(sorts), result))

    def assertion(self) -> None:
        """Assert a formula, sometimes with a name."""
        formula = self.term(BOOL, self.depth)
        if self.has_names and self.rng.random() < 0.6:
            name = self.name("n")
            formula = f"(! {formula} :named {name})"
            self.scopes[-1].add(Operation(name, (), BOOL))
        self.commands.append(f"(assert {formula})")

    def push(self) -> None:
        """Open one level or two."""
        count = self.rng.choice([1, 1, 2])
        self.commands.append(f"(push {count})")
        self.scopes += [Scope() for _ in range(count)]

    def pop(self) -> None:
        """Close some levels, if any are open."""
        count = self.rng.randint(0, len(self.scopes) - self.num_fixed)
        self.commands.append(f"(pop {count})")
        del self.scopes[len(self.scopes) - count :]

    def check(self) -> None:
        """Ask whether the assertions can be true."""
        self.commands.append("(check-sat)")

    def check_assuming(self) -> None:
        """Ask it with some assumptions."""
        count = self.rng.randint(1, 3)
        formulas = [self.term(BOOL, self.rng.randint(0, self.depth)) for _ in range(count)]
        self.commands.append(f"(check-sat-assuming ({' '.join(formulas)}))")

    def write(self) -> list[str]:
        """Write all commands."""
        steps = {
            self.assertion: 10,
            self.push: 2,
            self.pop: 2,
            self.check: 3,
            self.check_assuming: 2,
            self.declare_any: 3,
            self.define: 1,
        }
        length = self.rng.choice([3, 6, 12, 25])
        for step in self.rng.choices(list(steps), list(steps.values()), k=length):
            step()
        self.assertion()
        self.check()
        return self.commands


class ClauseWriter(Writer):
    """Writes a script with Horn clauses about some predicates."""

    LOGIC = "HORN"

    def declare_first(self) -> None:
        """Declare the predicates. Only they may be unknown."""
        self.predicates: list[Operation] = []
        for _ in range(self.rng.randint(1, 4)):
            params = tuple(self.rng.choices(self.sorts, k=self.rng.choice([0, 1, 1, 2, 2, 3])))
            self.predicates.append(Operation(self.name("p"), params, BOOL))
            name = self.predicates[-1].head
            self.commands.append(f"(declare-fun {name} ({' '.join(params)}) Bool)")

    def atom(self) -> str:
        """Write a predicate with its arguments."""
        predicate = self.rng.choice(self.predicates)
        args = [self.term(sort, self.rng.choice([0, 0, 1, 2])) for sort in predicate.params]
        return predicate.write(args) if args else predicate.head

    def atoms(self, joined: str) -> str:
        """Write a predicate, or now and then two parts that are joined by `and` or by `or`."""
        if self.rng.random() < 0.85:
            return self.atom()
        other = self.atom() if self.rng.random() < 0.6 else self.term(BOOL, 1)
        return f"({joined} {self.atom()} {other})"

    def clause(self) -> None:
        """Assert that some predicates and formulas lead to a predicate, or to a contradiction."""
        # Every sort has a variable, because some have no other terms without arguments.
        sorts = [*self.sorts, *self.rng.choices(self.sorts, k=self.rng.randint(0, 2))]
        bound = [Operation(self.name("q"), (), sort) for sort in sorts]
        self.scopes.append(Scope(bound * 4))
        parts = [self.atoms("or") for _ in range(self.rng.choice([0, 1, 1, 1, 2]))]
        depths = self.rng.choices(range(self.depth + 1), k=self.rng.choice([0, 1, 1, 2]))
        parts += [self.term(BOOL, depth) for depth in depths]
        head = self.atoms("and") if self.rng.random() < 0.7 else "false"
        self.scopes.pop()
        listed = " ".join(f"({name.head} {name.result})" for name in bound)
        body = f"(=> {' '.join(['true', *parts])} {head})"
        self.commands.append(f"(assert (forall ({listed}) {body}))")

    def write(self) -> list[str]:
        """Write all commands."""
        for _ in range(self.rng.choice([1, 1, 2, 3])):
            for _ in range(self.rng.randint(2, 6)):
                self.clause()
            self.check()
            self.rng.choice([self.push, self.pop])()
        return self.commands


def write_script(seed: int, theories: Iterable[str]) -> list[str]:
    """Write a script about some theories. With `horn` among them, it has Horn clauses."""
    names = [name for name in theories if name != "horn"]
    writer = Writer if names == [*theories] else ClauseWriter
    return writer(seed, names).write()


def main() -> None:
    """Print one script."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--theories", default=",".join(THEORIES), help="such as bv,horn")
    options = parser.parse_args()
    print("\n".join(write_script(options.seed, options.theories.split(","))))


if __name__ == "__main__":
    main()
