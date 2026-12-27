"""Print terms, models and lists as Z3's Python module does.

The rules are ported from `z3printer.py` of Z3, Copyright (c) 2012 Microsoft Corporation, under
the MIT licence. The text is in `LICENSES/Z3.txt`.
"""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from contextlib import suppress
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, NamedTuple

if TYPE_CHECKING:
    from zorn.z3.terms import ExprRef

MAX_INDENT = 40

# What `set_option` can change.
options = {
    "max_depth": 20,
    "max_args": 128,
    "max_visited": 10_000,
    "max_lines": 200,
    "max_width": 60,
    "precision": 10,
    "rational_to_decimal": False,
}


class Infix(NamedTuple):
    """How an operator is written between its arguments."""

    symbol: str
    # The lower, the more it binds.
    level: int
    # `a + (b + c)` needs no brackets.
    joins: bool = False
    # Written without spaces.
    is_tight: bool = False


INFIX = {
    "bvmul": Infix("*", 2, joins=True, is_tight=True),
    "bvsdiv": Infix("/", 2, is_tight=True),
    "bvsmod": Infix("%", 2, is_tight=True),
    "bvadd": Infix("+", 3, joins=True),
    "bvsub": Infix("-", 3),
    "bvashr": Infix(">>", 4),
    "bvshl": Infix("<<", 4),
    "bvand": Infix("&", 5, joins=True),
    "bvxor": Infix("^", 6, joins=True),
    "bvor": Infix("|", 7, joins=True),
    "*": Infix("*", 2, joins=True, is_tight=True),
    "/": Infix("/", 2, is_tight=True),
    "div": Infix("/", 2, is_tight=True),
    "mod": Infix("%", 2, is_tight=True),
    "+": Infix("+", 3, joins=True),
    "-": Infix("-", 3),
    "=": Infix("==", 8),
    "<=": Infix("<=", 8),
    "<": Infix("<", 8),
    ">=": Infix(">=", 8),
    ">": Infix(">", 8),
    "bvsle": Infix("<=", 8),
    "bvslt": Infix("<", 8),
    "bvsge": Infix(">=", 8),
    "bvsgt": Infix(">", 8),
}
# SMT-LIB writes a sign and a difference with the same `-`. See `written`.
UNARY = {"negative": "-", "bvneg": "-", "bvnot": "~"}
UNARY_LEVEL = 1
SUMS = {"bvadd", "+"}
DIFFERENCES = {"bvsub", "-"}
PREFIX = {
    "true": "True",
    "false": "False",
    "distinct": "Distinct",
    "ite": "If",
    "and": "And",
    "or": "Or",
    "xor": "Xor",
    "not": "Not",
    "=>": "Implies",
    "bvudiv": "UDiv",
    "bvsrem": "SRem",
    "bvurem": "URem",
    "bvule": "ULE",
    "bvult": "ULT",
    "bvuge": "UGE",
    "bvugt": "UGT",
    "bvlshr": "LShR",
    "sign_extend": "SignExt",
    "zero_extend": "ZeroExt",
    "repeat": "RepeatBitVec",
    "rotate_left": "RotateLeft",
    "rotate_right": "RotateRight",
    "concat": "Concat",
    "extract": "Extract",
    "to_real": "ToReal",
    "to_int": "ToInt",
    "is_int": "IsInt",
    "select": "Select",
    "store": "Store",
    "const": "K",
}
# These put the numbers that belong to the operator in front of the argument.
NUMBERS_FIRST = {"sign_extend", "zero_extend", "repeat", "extract"}


def shown_name(op: str) -> str:
    """Return what Z3 calls an operator of SMT-LIB."""
    if op in INFIX:
        return INFIX[op].symbol
    return UNARY.get(op) or PREFIX.get(op, op)


def written(expr: ExprRef) -> str:
    """Return the operator's name, with one of its own for a `-` in front of one number."""
    op = expr.op()
    return "negative" if op == "-" and expr.num_args() == 1 else op


@dataclass
class Layout:
    """Text that may be broken into lines. `width` is its length on one line."""

    parts: Sequence[Layout | str] = ()
    indent: int = 0
    # Either all breaks of a group become new lines, or none.
    is_group: bool = False
    # What a break is when it doesn't become a new line.
    blank: str | None = None
    width: int = field(init=False)

    def __post_init__(self) -> None:
        """Measure it once, because every group around it asks for that."""
        sizes = (len(part) if isinstance(part, str) else part.width for part in self.parts)
        self.width = sum(sizes) + len(self.blank or "")


def text(*parts: Layout | str) -> Layout:
    """Put parts side by side."""
    return Layout(parts)


def row(items: Iterable[Layout], separator: str = ",", blank: str = " ") -> Layout:
    """Write items with a separator, and allow a break after each."""
    parts: list[Layout | str] = []
    for item in items:
        if parts:
            parts += [separator, Layout(blank=blank)]
        parts.append(item)
    return Layout(parts)


def call(name: str, args: Iterable[Layout]) -> Layout:
    """Write a function with its arguments."""
    return Layout([name, "(", Layout([row(args)], indent=len(name) + 1), ")"], is_group=True)


def brackets(items: Sequence[Layout], left: str = "[", right: str = "]") -> Layout:
    """Write a list."""
    return Layout([left, row(items), right], indent=1, is_group=True)


class _Full(Exception):
    """There are more lines than `max_lines`."""


class _Page:
    """The text so far."""

    def __init__(self) -> None:
        self.out: list[str] = []
        self.column = 0
        self.lines = 0

    def write(self, piece: str) -> None:
        self.out.append(piece)
        self.column += len(piece)

    def new_line(self, indent: int) -> None:
        self.lines += 1
        if self.lines >= options["max_lines"]:
            self.out.append("\n...")
            raise _Full
        self.out.append("\n" + " " * indent)
        self.column = indent

    def put(self, layout: Layout | str, indent: int, *, is_flat: bool) -> None:
        if isinstance(layout, str):
            self.write(layout)
            return
        if layout.blank is not None:
            if is_flat:
                self.write(layout.blank)
            else:
                self.new_line(indent)
        if layout.is_group and not is_flat:
            is_flat = layout.width <= options["max_width"] - self.column
        for part in layout.parts:
            self.put(part, min(indent + layout.indent, MAX_INDENT), is_flat=is_flat)


def render(layout: Layout) -> str:
    """Return the text, with lines that are short enough if possible."""
    page = _Page()
    with suppress(_Full):
        page.put(layout, 0, is_flat=False)
    return "".join(page.out)


class Shown:
    """Something that Z3 prints in its own way."""

    def layout(self) -> Layout:
        """Return the text and where it may be broken."""
        raise NotImplementedError

    def __repr__(self) -> str:
        """Return the text that Z3 would print."""
        return render(self.layout())


def shorten(items: Iterable[Layout]) -> list[Layout]:
    """Return the items, but only the first ones of a very long list."""
    kept: list[Layout] = []
    for item in items:
        kept.append(item)
        if len(kept) > options["max_args"]:
            return [*kept, text("...")]
    return kept


class TermPrinter:
    """Lays out one term. Parts that are too deep or too many become dots."""

    def __init__(self) -> None:
        """Start to count."""
        self.visited = 0

    def term(self, expr: ExprRef, depth: int = 0) -> Layout:
        """Return the layout of a term."""
        self.visited += 1
        if depth > options["max_depth"] or self.visited > options["max_visited"]:
            return text("...")
        op, args = written(expr), expr.children()
        if not args:
            return text(expr.leaf_name())
        if op in INFIX or (op == "distinct" and len(args) == 2):
            return self.infix(expr, depth)
        if op in UNARY:
            return self.unary(expr, depth)
        if op == "select":
            place = Layout(["[", self.term(args[1], depth + 1), "]"], indent=2)
            return text(self.term(args[0], depth + 1), place)
        return self.prefix(expr, depth)

    def prefix(self, expr: ExprRef, depth: int) -> Layout:
        """Write the operator in front of its arguments."""
        op = expr.op()
        args = shorten(self.term(arg, depth + 1) for arg in expr.children())
        if op == "const":
            args.insert(0, expr.sort().domain().layout())
        elif op != "apply":
            numbers = [text(str(number)) for number in expr.params()]
            args = numbers + args if op in NUMBERS_FIRST else args + numbers
        return call(expr.decl().shown_name(), args)

    def infix(self, expr: ExprRef, depth: int) -> Layout:
        """Write the operator between its arguments."""
        rule = INFIX.get(expr.op(), Infix("!=", 100_000))
        separator, blank = (rule.symbol, "") if rule.is_tight else (f" {rule.symbol}", " ")
        args = shorten(self.operands(expr, rule, depth))
        return Layout([row(args, separator, blank)], is_group=True)

    def operands(self, expr: ExprRef, rule: Infix, depth: int) -> Iterable[Layout]:
        """Give the arguments, and those of the same operator inside, with their brackets."""
        op = expr.op()
        for place, arg in enumerate(expr.children()):
            inner, is_first = written(arg), place == 0
            if inner == op and (rule.joins or (is_first and op in DIFFERENCES)):
                yield from self.operands(arg, rule, depth)
                continue
            is_plain = (op in SUMS and inner in DIFFERENCES) or (
                op in DIFFERENCES and is_first and inner in SUMS
            )
            shown = self.term(arg, depth + 1)
            is_loose = level(inner) is not None and rule.level <= (level(inner) or 0)
            yield text("(", shown, ")") if is_loose and not is_plain else shown

    def unary(self, expr: ExprRef, depth: int) -> Layout:
        """Write a sign in front of the only argument."""
        [arg] = expr.children()
        shown = self.term(arg, depth + 1)
        if written(arg) != written(expr) and level(written(arg)) is not None:
            shown = text("(", shown, ")")
        return text(UNARY[written(expr)], shown)


def level(op: str) -> int | None:
    """Return how loosely an operator binds, if it is written without a name."""
    if op in UNARY:
        return UNARY_LEVEL
    return INFIX[op].level if op in INFIX else None
