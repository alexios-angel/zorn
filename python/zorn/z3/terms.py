"""Sorts, declarations and terms with the names and the behaviour of Z3's Python module.

Each object holds a handle of `zorn` and adds nothing to it but Z3's manners: `<` compares with a
sign, a number that is too large loses its upper bits, and `==` gives a formula that can be used
as a truth value if it compares a term with itself.
"""

from __future__ import annotations

import math
import re
from collections.abc import Callable
from fractions import Fraction
from functools import reduce
from typing import Any, NoReturn, TypeVar

import zorn
from zorn.z3 import kinds
from zorn.z3.show import (
    Layout,
    Shown,
    TermPrinter,
    call,
    float_defaults,
    options,
    shown_name,
    text,
)

R = TypeVar("R")


class Z3Exception(Exception):
    """A question or a term that Zorn refuses, with the reason."""


def refuse(message: str) -> NoReturn:
    """Raise the exception that users of Z3 expect."""
    raise Z3Exception(message)


def guarded(work: Callable[..., R], *args: Any, **named: Any) -> R:
    """Call something of `zorn`, and turn its errors into the exception of Z3."""
    try:
        return work(*args, **named)
    except (TypeError, ValueError, ArithmeticError, RuntimeError) as error:
        raise Z3Exception(str(error)) from error


class Context:
    """Where terms live. Zorn has one place for all of them."""

    def ref(self) -> Context:
        """Return itself."""
        return self


_context = Context()


def main_ctx() -> Context:
    """Return the only context there is."""
    return _context


def Z3_get_ast_id(_context: Context, t: AstRef) -> int:
    """Return a number that no other term has."""
    return t.get_id()


class AstRef(Shown):
    """A sort, a declaration or a term."""

    handle: Any

    def eq(self, other: AstRef) -> bool:
        """Return whether both are the same one."""
        return type(self.handle) is type(other.handle) and self.handle == other.handle

    def __eq__(self, other: object) -> Any:
        """Compare, as `eq` does."""
        return isinstance(other, AstRef) and self.eq(other)

    def __ne__(self, other: object) -> Any:
        """Compare, as `eq` does."""
        return not self == other

    def __hash__(self) -> int:
        """Return a number that is the same for the same thing."""
        return hash(self.handle)

    def hash(self) -> int:
        """Return the same as `hash(self)`."""
        return hash(self)

    def get_id(self) -> int:
        """Return a number that no other term has."""
        return hash(self.handle)

    @property
    def ctx(self) -> Context:
        """Return the only context there is."""
        return _context

    def ctx_ref(self) -> Context:
        """Return what Z3's functions with a `Z3_` in front take first."""
        return _context

    def as_ast(self) -> AstRef:
        """Return what Z3's functions with a `Z3_` in front take for a term."""
        return self

    def sexpr(self) -> str:
        """Return the text in SMT-LIB."""
        return str(self.handle)

    def __copy__(self) -> AstRef:
        """Return the same object, because it never changes."""
        return self

    def __deepcopy__(self, memo: object) -> AstRef:
        """Return the same object, because it never changes."""
        return self


class SortRef(AstRef):
    """What a term can stand for."""

    def __init__(self, handle: zorn.Sort) -> None:
        """Hold a sort of `zorn`."""
        self.handle: zorn.Sort = handle

    def kind(self) -> int:
        """Return Z3's number for this kind of sort."""
        return kinds.Z3_UNINTERPRETED_SORT

    def name(self) -> str:
        """Return the name without parameters."""
        return str(self.handle)

    def layout(self) -> Layout:
        """Return how Z3 prints it."""
        return text(self.name())

    def subsort(self, other: SortRef) -> bool:  # noqa: ARG002
        """Return whether each value of this sort is one of the other sort, too."""
        return False

    def cast(self, value: Any) -> ExprRef:
        """Return a term of this sort for a Python value."""
        if not isinstance(value, ExprRef):
            refuse(f"{value!r} can't stand for a term of sort {self}")
        if not value.sort().eq(self):
            refuse(f"{value} has the sort {value.sort()} and not {self}")
        return value


class BoolSortRef(SortRef):
    """The sort of formulas."""

    def kind(self) -> int:
        """Return Z3's number for this kind of sort."""
        return kinds.Z3_BOOL_SORT

    def is_bool(self) -> bool:
        """Return that it is the sort of formulas."""
        return True

    def subsort(self, other: SortRef) -> bool:
        """Return whether a formula can stand for a value of the other sort: 1 or 0."""
        return isinstance(other, ArithSortRef)

    def cast(self, value: Any) -> ExprRef:
        """Return a formula for `True`, `False` or a formula."""
        if isinstance(value, bool):
            return BoolRef(zorn.BoolVal(value))
        if not isinstance(value, BoolRef):
            refuse(f"True, False or a formula is expected here, not {value!r}")
        return value


class ArithSortRef(SortRef):
    """The sort of integers, or of real numbers."""

    def kind(self) -> int:
        """Return Z3's number for this kind of sort."""
        return kinds.Z3_INT_SORT if self.is_int() else kinds.Z3_REAL_SORT

    def is_int(self) -> bool:
        """Return whether it is the sort of integers."""
        return self.handle == zorn.IntSort()

    def is_real(self) -> bool:
        """Return whether it is the sort of real numbers."""
        return not self.is_int()

    def is_bool(self) -> bool:
        """Return that it isn't the sort of formulas."""
        return False

    def subsort(self, other: SortRef) -> bool:
        """Return whether it has the integers and the other sort the real numbers."""
        return self.is_int() and isinstance(other, ArithSortRef) and other.is_real()

    def cast(self, value: Any) -> Any:
        """Return a term for a number, for text such as "1/3", or for a term that fits."""
        if isinstance(value, BoolRef):
            return apply("ite", value, self.cast(1), self.cast(0))
        if isinstance(value, ExprRef):
            is_integer = isinstance(value, ArithRef) and value.is_int()
            return apply("to_real", value) if self.is_real() and is_integer else super().cast(value)
        if self.is_int():
            return IntNumRef(zorn.IntVal(guarded(int, value)))
        # The text of a float has fewer digits than its value, and is what the user wrote.
        return RatNumRef(zorn.RealVal(guarded(Fraction, str(value))))


class BitVecSortRef(SortRef):
    """The sort of numbers with a width."""

    def kind(self) -> int:
        """Return Z3's number for this kind of sort."""
        return kinds.Z3_BV_SORT

    def name(self) -> str:
        """Return the name without the width."""
        return "bv"

    def layout(self) -> Layout:
        """Return how Z3 prints it."""
        return call("BitVec", [text(str(self.size()))])

    def size(self) -> int:
        """Return the number of bits."""
        width = self.handle.width
        assert width is not None
        return width

    def cast(self, value: Any) -> ExprRef:
        """Return a term for a number, of which only the lowest bits count."""
        if isinstance(value, (int, float)):
            return BitVecNumRef(zorn.BitVecVal(int(value) % 2 ** self.size(), self.size()))
        return super().cast(value)


class ArraySortRef(SortRef):
    """The sort of arrays."""

    def kind(self) -> int:
        """Return Z3's number for this kind of sort."""
        return kinds.Z3_ARRAY_SORT

    def name(self) -> str:
        """Return the name without the parts."""
        return "Array"

    def layout(self) -> Layout:
        """Return how Z3 prints it."""
        return call("Array", [self.domain().layout(), self.range().layout()])

    def _parts(self) -> tuple[zorn.Sort, zorn.Sort]:
        parts = self.handle.parts
        assert parts is not None
        return parts

    def domain(self) -> SortRef:
        """Return the sort of the index."""
        return wrap_sort(self._parts()[0])

    def range(self) -> SortRef:
        """Return the sort of the elements."""
        return wrap_sort(self._parts()[1])


# What Z3 takes for numbers that aren't fractions.
_SPECIAL = {"nan": math.nan, "oo": math.inf, "inf": math.inf, "0.0": 0.0}


def read_float(value: Any, exponent: int = 0) -> float | Fraction:
    """Return the exact number `value * 2**exponent`. `value` is a number, or text such as "0.1",
    "1/3", "1.5p3", "1.5*(2**3)" or "-oo".
    """
    if isinstance(value, str):
        digits = value.lstrip("+-")
        if digits.lower() in _SPECIAL:
            return math.copysign(_SPECIAL[digits.lower()], -1 if value[0] == "-" else 1)
        parts = re.fullmatch(r"(.*?)(?:\*\(2\*\*(-?\d+)\)|[pP](-?\d+))?", value)
        assert parts is not None
        value, exponent = parts[1], exponent + int(parts[2] or parts[3] or 0)
    elif isinstance(value, float) and (value == 0 or not math.isfinite(value)):
        return value
    return guarded(Fraction, value) * Fraction(2) ** exponent


class FPSortRef(SortRef):
    """The sort of floating-point numbers with some size."""

    def kind(self) -> int:
        """Return Z3's number for this kind of sort."""
        return kinds.Z3_FLOATING_POINT_SORT

    def name(self) -> str:
        """Return the name without the sizes."""
        return "FloatingPoint"

    def layout(self) -> Layout:
        """Return how Z3 prints it."""
        return text(f"FPSort({self.ebits()}, {self.sbits()})")

    def _format(self) -> tuple[int, int]:
        sizes = self.handle.format
        assert sizes is not None
        return sizes

    def ebits(self) -> int:
        """Return the number of bits of the exponent."""
        return self._format()[0]

    def sbits(self) -> int:
        """Return the number of digits. The first one isn't stored."""
        return self._format()[1]

    def cast(self, value: Any) -> ExprRef:
        """Return the number next to a Python number, or a term that fits."""
        if isinstance(value, ExprRef):
            return super().cast(value)
        return FPNumRef(guarded(zorn.FloatVal, read_float(value), self.handle))


class FPRMSortRef(SortRef):
    """The sort of the ways to round."""

    def kind(self) -> int:
        """Return Z3's number for this kind of sort."""
        return kinds.Z3_ROUNDING_MODE_SORT

    def cast(self, value: Any) -> ExprRef:
        """Return the way to round with this name in SMT-LIB, or a term that fits."""
        return apply(value) if isinstance(value, str) else super().cast(value)


class DatatypeSortRef(SortRef):
    """A datatype. Its constructors, fields and testers are attributes, such as `List.cons`."""

    def kind(self) -> int:
        """Return Z3's number for this kind of sort."""
        return kinds.Z3_DATATYPE_SORT

    def num_constructors(self) -> int:
        """Return how many constructors there are."""
        return len(self.handle.constructors)

    def constructor(self, idx: int) -> FuncDeclRef:
        """Return a constructor."""
        return wrap_function(self._at(idx)[0])

    def recognizer(self, idx: int) -> FuncDeclRef:
        """Return the function that tells whether a constructor built a value."""
        return wrap_function(self._at(idx)[2])

    def accessor(self, i: int, j: int) -> FuncDeclRef:
        """Return the function that gives back an argument of a constructor."""
        fields = self._at(i)[1]
        if not 0 <= j < len(fields):
            refuse(f"the constructor {i} of {self} has no field {j}")
        return wrap_function(fields[j])

    def _at(self, idx: int) -> tuple[zorn.Function, list[zorn.Function], zorn.Function]:
        if not 0 <= idx < self.num_constructors():
            refuse(f"{self} has no constructor {idx}")
        return self.handle.constructors[idx]

    def __getattr__(self, name: str) -> Any:
        """Return the constructor, the field or the tester with this name."""
        # Python asks for some names before there is a handle.
        for constructor, fields, tester in [] if name == "handle" else self.handle.constructors:
            if name == constructor.name:
                found = wrap_function(constructor)
                return found if fields else found()
            if name == f"is_{constructor.name}":
                return wrap_function(tester)
            if name in (names := [field.name for field in fields]):
                return wrap_function(fields[names.index(name)])
        message = f"{type(self).__name__!r} object has no attribute {name!r}"
        raise AttributeError(message)


def wrap_sort(handle: zorn.Sort) -> SortRef:
    """Return the class of Z3 that fits a sort."""
    if handle == zorn.BoolSort():
        return BoolSortRef(handle)
    if handle in (zorn.IntSort(), zorn.RealSort()):
        return ArithSortRef(handle)
    if handle.width is not None:
        return BitVecSortRef(handle)
    if handle.format is not None:
        return FPSortRef(handle)
    if handle == zorn.RoundingSort():
        return FPRMSortRef(handle)
    if handle.constructors:
        return DatatypeSortRef(handle)
    return ArraySortRef(handle) if handle.parts is not None else SortRef(handle)


def quoted(name: str) -> str:
    """Return a name as SMT-LIB writes it: between bars, if it has a space in it."""
    return str(zorn.Const(name, zorn.BoolSort()))


class FuncDeclRef(AstRef):
    """A declared function or constant, or an operator with its sorts."""

    def __init__(
        self,
        op: str,
        params: tuple[int, ...],
        sorts: tuple[zorn.Sort, ...],
        function: zorn.Function | None,
    ) -> None:
        """Hold all that tells one operator from another. The last sort is the result's."""
        self.op, self.numbers, self.sorts, self.function = op, params, sorts, function
        self.handle = function or (op, params, sorts)
        # What it is for a datatype, if it has to do with one.
        self.role = function.role if function is not None else None

    def shown_name(self) -> str:
        """Return the name that Z3 prints."""
        if self.role == "tester":
            return "is"
        return self.function.name if self.function is not None else shown_name(self.op)

    def layout(self) -> Layout:
        """Return how Z3 prints it."""
        name = self.shown_name()
        return call(name, [text(self.name_of_tested())]) if self.role == "tester" else text(name)

    def name_of_tested(self) -> str:
        """Return the name of the constructor that a tester is about."""
        assert self.function is not None
        return self.function.name

    def name(self) -> str:
        """Return the name in SMT-LIB."""
        if self.role == "tester":
            return "is"
        return self.function.name if self.function is not None else self.op

    def signature(self) -> str:
        """Return the name and the sorts of the arguments, as a declaration has them."""
        return f"{quoted(self.name())} ({' '.join(map(str, self.sorts[:-1]))})"

    def sexpr(self) -> str:
        """Return the declaration in SMT-LIB."""
        return f"(declare-fun {self.signature()} {self.sorts[-1]})"

    def kind(self) -> int:
        """Return Z3's number for the operator."""
        if self.op == "-" and self.arity() == 1:
            return kinds.Z3_OP_UMINUS
        if self.op == "value" and self.sorts[-1].width is None:
            return kinds.Z3_OP_ANUM
        return kinds.KINDS.get(self.role or self.op) or refuse(
            f"Z3 has no number for the operator {self.op}"
        )

    def arity(self) -> int:
        """Return how many arguments it takes."""
        return len(self.sorts) - 1

    def domain(self, place: int) -> SortRef:
        """Return the sort of an argument."""
        return wrap_sort(self.sorts[:-1][place])

    def range(self) -> SortRef:
        """Return the sort of the result."""
        return wrap_sort(self.sorts[-1])

    def params(self) -> list[Any]:
        """Return what belongs to the operator: numbers, or the sort of a constant array."""
        if self.role == "tester":
            constructors = [one[0] for one in self.sorts[0].constructors]
            return [wrap_function(one) for one in constructors if one.name == self.name_of_tested()]
        return [self.range()] if self.op == "const" else list(self.numbers)

    def __call__(self, *args: Any) -> ExprRef:
        """Apply it."""
        args = tuple(get_args(args))
        # `and` and its like take any number of arguments.
        if self.function is not None and len(args) != self.arity():
            refuse(f"{self} takes {self.arity()} arguments, not {len(args)}")
        sorts = [*self.sorts[:-1], *[self.sorts[0]] * len(args)]
        cast = [wrap_sort(sort).cast(arg) for sort, arg in zip(sorts, args, strict=False)]
        if self.function is not None:
            return wrap(self.function(*[arg.handle for arg in cast]))
        if self.op == "const":
            return wrap(guarded(zorn.ConstArray, self.sorts[-1], cast[0].handle))
        return apply(self.op, *cast, params=self.numbers)


def wrap_function(function: zorn.Function) -> FuncDeclRef:
    """Return the class of Z3 for a function of `zorn`."""
    return FuncDeclRef("apply", (), tuple(function.sorts), function)


class ExprRef(AstRef):
    """A term."""

    def __init__(self, handle: zorn.Term) -> None:
        """Hold a term of `zorn`."""
        self.handle: zorn.Term = handle

    def eq(self, other: AstRef) -> bool:
        """Return whether both are the same term."""
        return isinstance(other, ExprRef) and self.handle.same(other.handle)

    def op(self) -> str:
        """Return the operator's name in SMT-LIB."""
        return self.handle.op

    def leaf_name(self) -> str:
        """Return what is printed for a term without arguments."""
        return str(self.handle) if self.op() == "#var" else self.decl().shown_name()

    def free_index(self) -> int | None:
        """Return the number of a `Var`, or nothing for other terms."""
        return variable_index(self)

    def layout(self) -> Layout:
        """Return how Z3 prints it."""
        return TermPrinter().term(self)

    def sort(self) -> Any:
        """Return the sort."""
        return wrap_sort(self.handle.sort)

    def sort_kind(self) -> int:
        """Return Z3's number for the kind of the sort."""
        return self.sort().kind()

    def decl(self) -> FuncDeclRef:
        """Return the operator or the function."""
        sorts = (*(arg.sort for arg in self.handle.args), self.handle.sort)
        params = () if self.op() == "const" else self.handle.params
        return FuncDeclRef(self.op(), params, sorts, self.handle.function)

    def kind(self) -> int:
        """Return Z3's number for the operator."""
        return self.decl().kind()

    def params(self) -> list[int]:
        """Return the numbers that belong to the operator."""
        return self.decl().params()

    def num_args(self) -> int:
        """Return how many arguments there are."""
        return len(self.handle.args)

    def arg(self, place: int) -> ExprRef:
        """Return an argument."""
        if not 0 <= place < self.num_args():
            refuse(f"{self} has no argument {place}")
        return wrap(self.handle.args[place])

    def children(self) -> list[ExprRef]:
        """Return the arguments."""
        return [wrap(arg) for arg in self.handle.args]

    def update(self, *args: ExprRef) -> ExprRef:
        """Return the same operator with other arguments."""
        return self.decl()(*args)

    def __bool__(self) -> bool:
        """Return the truth value, if one look is enough."""
        if self.op() in ("true", "false"):
            return self.op() == "true"
        if self.op() == "=" and self.num_args() == 2:
            return self.arg(0).eq(self.arg(1))
        refuse("Symbolic expressions cannot be cast to concrete Boolean values.")

    def __eq__(self, other: object) -> Any:
        """Return the formula that says that both are equal."""
        return False if other is None else apply("=", *coerce(self, other))

    def __ne__(self, other: object) -> Any:
        """Return the formula that says that they differ."""
        return True if other is None else apply("distinct", *coerce(self, other))

    # A class with an `__eq__` of its own has no hash unless it says so.
    __hash__ = AstRef.__hash__


class BoolRef(ExprRef):
    """A formula. In a sum or a product it counts as 1 if it is true, and as 0 if not."""

    def __add__(self, other: Any) -> ExprRef:
        """Return the sum."""
        integers = ArithSortRef(zorn.IntSort())
        return integers.cast(self) + (integers.cast(other) if isinstance(other, BoolRef) else other)

    # Z3 puts the formula first here as well.
    __radd__ = __add__

    def __mul__(self, other: Any) -> ExprRef:
        """Return the other number if the formula is true, and 0 if not."""
        integers = ArithSortRef(zorn.IntSort())
        if isinstance(other, int) and other == 0:
            return integers.cast(0)
        if isinstance(other, BoolRef):
            other = integers.cast(other)
        return apply("ite", self, *coerce(other, 0))

    __rmul__ = __mul__

    def __and__(self, other: Any) -> ExprRef:
        """Return whether both are true."""
        return apply("and", *coerce(self, other))

    def __rand__(self, other: Any) -> ExprRef:
        """Return whether both are true."""
        return apply("and", *coerce(other, self))

    def __or__(self, other: Any) -> ExprRef:
        """Return whether at least one is true."""
        return apply("or", *coerce(self, other))

    def __ror__(self, other: Any) -> ExprRef:
        """Return whether at least one is true."""
        return apply("or", *coerce(other, self))

    def __xor__(self, other: Any) -> ExprRef:
        """Return whether exactly one is true."""
        return apply("xor", *coerce(self, other))

    def __rxor__(self, other: Any) -> ExprRef:
        """Return whether exactly one is true."""
        return apply("xor", *coerce(other, self))

    def __invert__(self) -> ExprRef:
        """Return whether it is false."""
        return apply("not", self)


def _binary(op: str, meaning: str) -> tuple[Any, Any]:
    """Return the methods for an operator with the term on the left, and on the right."""

    def left(self: ExprRef, other: Any) -> ExprRef:
        return apply(op, *coerce(self, other))

    def right(self: ExprRef, other: Any) -> ExprRef:
        return apply(op, *coerce(other, self))

    left.__doc__ = f"Return {meaning}."
    right.__doc__ = left.__doc__
    return left, right


class ArithRef(ExprRef):
    """An integer or a real number."""

    def is_int(self) -> bool:
        """Return whether it is an integer."""
        return self.sort().is_int()

    def is_real(self) -> bool:
        """Return whether it is a real number."""
        return self.sort().is_real()

    __add__, __radd__ = _binary("+", "the sum")
    __sub__, __rsub__ = _binary("-", "the difference")
    __lt__, _ = _binary("<", "whether it is less")
    __le__, _ = _binary("<=", "whether it isn't greater")
    __gt__, _ = _binary(">", "whether it is greater")
    __ge__, _ = _binary(">=", "whether it isn't less")
    __mod__, __rmod__ = _binary("mod", "the rest, which is never negative")
    _times, __rmul__ = _binary("*", "the product")

    def __mul__(self, other: Any) -> ExprRef:
        """Return the product."""
        return other * self if isinstance(other, BoolRef) else self._times(other)

    def __truediv__(self, other: Any) -> ExprRef:
        """Return the quotient, which is rounded for integers."""
        left, right = coerce(self, other)
        return apply("div" if left.is_int() else "/", left, right)

    def __rtruediv__(self, other: Any) -> ExprRef:
        """Return the quotient, which is rounded for integers."""
        left, right = coerce(other, self)
        return left / right

    def __pow__(self, other: Any) -> NoReturn:
        """Refuse powers."""
        refuse("powers aren't supported yet")

    __rpow__ = __pow__

    def __neg__(self) -> ExprRef:
        """Return the number with the other sign."""
        value = self.handle.value
        return apply("-", self) if value is None else self.sort().cast(-value)

    def __pos__(self) -> ExprRef:
        """Return the number itself."""
        return self

    def __abs__(self) -> ExprRef:
        """Return the number without its sign."""
        return apply("ite", self > 0, self, -self)


class IntNumRef(ArithRef):
    """An integer whose value is known."""

    def leaf_name(self) -> str:
        """Return what is printed."""
        return self.as_string()

    def as_long(self) -> int:
        """Return the number."""
        value = self.handle.value
        assert value is not None
        return int(value)

    def as_string(self) -> str:
        """Return the digits."""
        return str(self.as_long())

    def as_binary_string(self) -> str:
        """Return the number in base two."""
        return f"{self.as_long():b}"

    def py_value(self) -> int:
        """Return the number."""
        return self.as_long()


class RatNumRef(ArithRef):
    """A real number whose value is known. It is a fraction of two integers."""

    def leaf_name(self) -> str:
        """Return what is printed, which `set_option` can change."""
        if options["rational_to_decimal"]:
            return self.as_decimal(options["precision"])
        return self.as_string()

    def as_fraction(self) -> Fraction:
        """Return the number."""
        value = self.handle.value
        assert value is not None
        return Fraction(value)

    def numerator_as_long(self) -> int:
        """Return the number above the line."""
        return self.as_fraction().numerator

    def denominator_as_long(self) -> int:
        """Return the number below the line."""
        return self.as_fraction().denominator

    def numerator(self) -> ExprRef:
        """Return the number above the line as a term."""
        return ArithSortRef(zorn.IntSort()).cast(self.numerator_as_long())

    def denominator(self) -> ExprRef:
        """Return the number below the line as a term."""
        return ArithSortRef(zorn.IntSort()).cast(self.denominator_as_long())

    # As in Z3, these two ask for the sort, and `is_int_value` for the number.

    def is_int(self) -> bool:
        """Return that it isn't of the sort of integers."""
        return False

    def is_real(self) -> bool:
        """Return that it is of the sort of real numbers."""
        return True

    def is_int_value(self) -> bool:
        """Return whether nothing is behind the point."""
        return self.denominator_as_long() == 1

    def as_long(self) -> int:
        """Return the number, if nothing is behind the point."""
        if not self.is_int_value():
            refuse(f"{self.as_string()} isn't an integer")
        return self.numerator_as_long()

    def as_string(self) -> str:
        """Return the fraction."""
        return str(self.as_fraction())

    def as_decimal(self, prec: int) -> str:
        """Return the number with at most `prec` digits behind the point. A `?` at the end says
        that there are more.
        """
        value = self.as_fraction()
        digits, rest = divmod(abs(value.numerator) * 10**prec, value.denominator)
        whole, part = divmod(digits, 10**prec)
        behind = f"{part:0{prec}d}" if rest else f"{part:0{prec}d}".rstrip("0")
        sign, point = "-" * (value < 0), "." * bool(rest or part)
        return f"{sign}{whole}{point}{behind if point else ''}{'?' * bool(rest)}"

    def py_value(self) -> float:
        """Return the nearest `float`, as Z3 does. `as_fraction` is exact."""
        return float(self.as_fraction())


class BitVecRef(ExprRef):
    """A number with a width. Comparisons, `/`, `%` and `>>` read it with a sign."""

    def size(self) -> int:
        """Return the number of bits."""
        return self.sort().size()

    __add__, __radd__ = _binary("bvadd", "the sum")
    __sub__, __rsub__ = _binary("bvsub", "the difference")
    __mul__, __rmul__ = _binary("bvmul", "the product")
    __and__, __rand__ = _binary("bvand", "the bits that are in both")
    __or__, __ror__ = _binary("bvor", "the bits that are in one of them")
    __xor__, __rxor__ = _binary("bvxor", "the bits that differ")
    __truediv__, __rtruediv__ = _binary("bvsdiv", "the quotient, with a sign")
    __mod__, __rmod__ = _binary("bvsmod", "the rest, with the sign of the divisor")
    __lshift__, __rlshift__ = _binary("bvshl", "the bits moved to the left")
    __rshift__, __rrshift__ = _binary("bvashr", "the bits moved to the right, with a sign")
    __lt__, _ = _binary("bvslt", "whether it is less, with a sign")
    __le__, _ = _binary("bvsle", "whether it isn't greater, with a sign")
    __gt__, _ = _binary("bvsgt", "whether it is greater, with a sign")
    __ge__, _ = _binary("bvsge", "whether it isn't less, with a sign")

    def __neg__(self) -> ExprRef:
        """Return the number with the other sign."""
        return apply("bvneg", self)

    def __pos__(self) -> ExprRef:
        """Return the number itself."""
        return self

    def __invert__(self) -> ExprRef:
        """Return the number with all bits changed."""
        return apply("bvnot", self)


class BitVecNumRef(BitVecRef):
    """A number whose value is known."""

    def leaf_name(self) -> str:
        """Return what is printed."""
        return self.as_string()

    def params(self) -> list[int]:
        """Return the number and its width, as Z3 does."""
        return [self.as_long(), self.size()]

    def as_long(self) -> int:
        """Return the number without a sign."""
        value = self.handle.value
        assert value is not None
        return int(value)

    def as_signed_long(self) -> int:
        """Return the number with a sign."""
        value, size = self.as_long(), self.size()
        return value - 2**size if value >= 2 ** (size - 1) else value

    def as_string(self) -> str:
        """Return the digits of the number without a sign."""
        return str(self.as_long())

    def as_binary_string(self) -> str:
        """Return the number in base two, without zeros in front."""
        return f"{self.as_long():b}"

    def py_value(self) -> int:
        """Return the number without a sign."""
        return self.as_long()


class ArrayRef(ExprRef):
    """An array."""

    def domain(self) -> SortRef:
        """Return the sort of the index."""
        return self.sort().domain()

    def range(self) -> SortRef:
        """Return the sort of the elements."""
        return self.sort().range()

    def __getitem__(self, index: Any) -> ExprRef:
        """Return the element at an index."""
        if isinstance(index, (tuple, list)):
            if len(index) != 1:
                refuse("arrays with several indices aren't supported")
            [index] = index
        return apply("select", self, self.domain().cast(index))


def _rounded(op: str, meaning: str) -> tuple[Any, Any]:
    """Return the methods for an operator that rounds as `set_default_rounding_mode` says."""

    def left(self: ExprRef, other: Any) -> ExprRef:
        return apply(op, apply(str(float_defaults["rounding"])), *coerce(self, other))

    def right(self: ExprRef, other: Any) -> ExprRef:
        return apply(op, apply(str(float_defaults["rounding"])), *coerce(other, self))

    left.__doc__ = f"Return {meaning}, rounded."
    right.__doc__ = left.__doc__
    return left, right


class FPRef(ExprRef):
    """A floating-point number."""

    def ebits(self) -> int:
        """Return the number of bits of the exponent."""
        return self.sort().ebits()

    def sbits(self) -> int:
        """Return the number of digits. The first one isn't stored."""
        return self.sort().sbits()

    def as_string(self) -> str:
        """Return the text in SMT-LIB."""
        return self.sexpr()

    __add__, __radd__ = _rounded("fp.add", "the sum")
    __sub__, __rsub__ = _rounded("fp.sub", "the difference")
    __mul__, __rmul__ = _rounded("fp.mul", "the product")
    __truediv__, __rtruediv__ = _rounded("fp.div", "the quotient")
    __mod__, __rmod__ = _binary("fp.rem", "the rest after the nearest multiple")
    __lt__, _ = _binary("fp.lt", "whether it is less")
    __le__, _ = _binary("fp.leq", "whether it is less or the same number")
    __gt__, _ = _binary("fp.gt", "whether it is greater")
    __ge__, _ = _binary("fp.geq", "whether it is greater or the same number")

    def __neg__(self) -> ExprRef:
        """Return the number with the other sign."""
        return apply("fp.neg", self)

    def __pos__(self) -> ExprRef:
        """Return the number itself."""
        return self


def _decimal(value: Fraction) -> str:
    """Return all digits of a number that a power of two turns into an integer."""
    places = value.denominator.bit_length() - 1
    whole, part = divmod(value.numerator * 5**places, 10**places)
    return f"{whole}.{part:0{places}d}" if places else str(whole)


class FPNumRef(FPRef):
    """A floating-point number whose value is known."""

    def leaf_name(self) -> str:
        """Return what is printed: the digits and a power of two."""
        if self.isNaN():
            return "NaN"
        sign = "-" * self.sign()
        if self.isInf() or self.isZero():
            return (sign or "+") + ("oo" if self.isInf() else "0.0")
        power = self.exponent_as_long(False)
        return sign + self.significand() + (f"*(2**{power})" if power else "")

    def decl(self) -> FuncDeclRef:
        """Return the declaration, which tells the special numbers from the others."""
        special = {"NaN": "NaN", "+oo": "+oo", "-oo": "-oo", "+0.0": "+zero", "-0.0": "-zero"}
        op = special.get(self.leaf_name(), "fp.numeral")
        return FuncDeclRef(op, (), (self.handle.sort,), None)

    def _value(self) -> float | Fraction:
        value = self.handle.value
        assert value is not None
        return value

    def _parts(self) -> tuple[int, int, int]:
        """Return the sign, the exponent and the digits as they are stored."""
        if self.isNaN():
            refuse("NaN has no sign, exponent or digits")
        bits = zorn.simplify(self.handle.to_bits()).value
        assert isinstance(bits, int)
        rest, digits = divmod(bits, 2 ** (self.sbits() - 1))
        return (*divmod(rest, 2 ** self.ebits()), digits)

    def sign(self) -> bool:
        """Return whether there is a minus."""
        return self._parts()[0] == 1

    def sign_as_bv(self) -> ExprRef:
        """Return the bit of the sign."""
        return BitVecNumRef(zorn.BitVecVal(self._parts()[0], 1))

    def significand(self) -> str:
        """Return the digits as a number, which is less than 2."""
        _, exponent, digits = self._parts()
        # Z3 gives these two as well.
        if self.isInf() or self.isZero():
            return "0" if self.isInf() else "1"
        return _decimal((exponent > 0) + Fraction(digits, 2 ** (self.sbits() - 1)))

    def significand_as_long(self) -> int:
        """Return the digits that are stored, without the first one."""
        return self._parts()[2]

    def significand_as_bv(self) -> ExprRef:
        """Return the digits that are stored, without the first one."""
        return BitVecNumRef(zorn.BitVecVal(self._parts()[2], self.sbits() - 1))

    def exponent_as_long(self, biased: bool = True) -> int:
        """Return the exponent as it is stored, or as it is meant."""
        stored, bias = self._parts()[1], 2 ** (self.ebits() - 1) - 1
        # Z3 gives the same for these, whatever is asked.
        if self.isInf() or self.isZero():
            return bias + 1 if self.isInf() else 0
        return stored if biased else max(stored, 1) - bias

    def exponent(self, biased: bool = True) -> str:
        """Return the exponent as text."""
        return str(self.exponent_as_long(biased))

    def exponent_as_bv(self, biased: bool = True) -> ExprRef:
        """Return the exponent as a bit-vector."""
        value = self.exponent_as_long(biased) % 2 ** self.ebits()
        return BitVecNumRef(zorn.BitVecVal(value, self.ebits()))

    def isNaN(self) -> bool:
        """Return whether it isn't a number."""
        return math.isnan(self._value())

    def isInf(self) -> bool:
        """Return whether it is infinite."""
        return math.isinf(self._value())

    def isZero(self) -> bool:
        """Return whether it is 0 or -0."""
        return self._value() == 0

    def isNormal(self) -> bool:
        """Return whether it is finite and has all its digits."""
        return math.isfinite(self._value()) and self._parts()[1] > 0

    def isSubnormal(self) -> bool:
        """Return whether it is so small that it has fewer digits."""
        return not self.isNaN() and not self.isZero() and self._parts()[1] == 0

    def isPositive(self) -> bool:
        """Return whether it is a number without a minus."""
        return not self.isNaN() and not self.sign()

    def isNegative(self) -> bool:
        """Return whether it is a number with a minus."""
        return not self.isNaN() and self.sign()

    def as_string(self) -> str:
        """Return the call that builds it, with the exact value."""
        value = self._value()
        return f"FPVal({Fraction(value) if math.isfinite(value) else self}, {self.sort()})"

    def py_value(self) -> float:
        """Return the nearest `float`."""
        return float(self._value())


class PatternRef(ExprRef):
    """Terms that tell for which values a quantified formula is needed."""

    def layout(self) -> Layout:
        """Return the only term, or all of them as a `MultiPattern`."""
        shown = [arg.layout() for arg in self.children()]
        return shown[0] if len(shown) == 1 else call("MultiPattern", shown)


class QuantifierRef(BoolRef):
    """A formula about all values, or about some value that exists."""

    def _parts(self) -> tuple[list[zorn.Term], zorn.Term, list[zorn.Term]]:
        """Return the variables, the body and the patterns."""
        [count], args = self.handle.params, list(self.handle.args)
        return args[:count], args[count], args[count + 1 :]

    def _open(self, term: zorn.Term) -> ExprRef:
        """Return a part of the formula with a `Var` for each variable. The last one is `Var(0)`."""
        variables = self._parts()[0]
        places = range(len(variables) - 1, -1, -1)
        pairs = [
            (var, variable(place, var.sort)) for var, place in zip(variables, places, strict=True)
        ]
        return wrap(guarded(zorn.substitute, term, pairs))

    def is_forall(self) -> bool:
        """Return whether it is about all values."""
        return self.op() == "forall"

    def is_exists(self) -> bool:
        """Return whether it is about some value."""
        return self.op() == "exists"

    def is_lambda(self) -> bool:
        """Return `False`, because it is a formula."""
        return False

    def num_vars(self) -> int:
        """Return how many variables it binds."""
        return len(self._parts()[0])

    def var_name(self, idx: int) -> str:
        """Return the name of a variable."""
        return str(self._variable(idx))

    def var_sort(self, idx: int) -> Any:
        """Return the sort of a variable."""
        return wrap_sort(self._variable(idx).sort)

    def _variable(self, idx: int) -> zorn.Term:
        variables = self._parts()[0]
        if not 0 <= idx < len(variables):
            refuse(f"{self} has no variable {idx}")
        return variables[idx]

    def body(self) -> ExprRef:
        """Return the formula inside, with `Var(0)` for the last variable."""
        return self._open(self._parts()[1])

    def children(self) -> list[ExprRef]:
        """Return the body."""
        return [self.body()]

    def num_args(self) -> int:
        """Return how many children there are."""
        return 1

    def arg(self, place: int) -> ExprRef:
        """Return the body."""
        return self.body() if place == 0 else refuse(f"{self} has no argument {place}")

    def num_patterns(self) -> int:
        """Return how many patterns were given."""
        return len(self._parts()[2])

    def pattern(self, idx: int) -> ExprRef:
        """Return a pattern."""
        patterns = self._parts()[2]
        return self._open(patterns[idx]) if 0 <= idx < len(patterns) else refuse("no such pattern")

    def shown_parts(self) -> tuple[list[str], ExprRef]:
        """Return the names of the variables, and the body with these names."""
        variables, body, _ = self._parts()
        return [str(var) for var in variables], wrap(body)


VARIABLE = re.compile(r"\(:var (\d+)\)")


def variable(place: int, sort: zorn.Sort) -> zorn.Term:
    """Return the constant that stands for a variable without its quantifier."""
    return zorn.Const(f"(:var {place})", sort)


def variable_index(expr: ExprRef) -> int | None:
    """Return the number of such a variable, or nothing for other terms."""
    function = expr.handle.function
    found = VARIABLE.fullmatch(function.name) if function is not None else None
    return int(found[1]) if found else None


class FPRMRef(ExprRef):
    """A way to round."""

    def as_string(self) -> str:
        """Return the text in SMT-LIB."""
        return self.sexpr()


class DatatypeRef(ExprRef):
    """A term of a datatype."""

    def update_field(self, field_accessor: FuncDeclRef, new_value: Any) -> ExprRef:
        """Return the same value with another one in a field. A value without the field stays."""
        sort = self.sort()
        for place in range(sort.num_constructors()):
            build, is_it = sort.constructor(place), sort.recognizer(place)
            fields = [sort.accessor(place, number) for number in range(build.arity())]
            if any(field.eq(field_accessor) for field in fields):
                args = [new_value if one.eq(field_accessor) else one(self) for one in fields]
                return apply("ite", is_it(self), build(*args), self)
        refuse(f"{field_accessor} isn't a field of {sort}")


def wrap(handle: zorn.Term) -> ExprRef:
    """Return the class of Z3 that fits a term."""
    sort = handle.sort
    if handle.op == "#pattern":
        return PatternRef(handle)
    if sort == zorn.BoolSort():
        return QuantifierRef(handle) if handle.op in ("forall", "exists") else BoolRef(handle)
    if sort == zorn.IntSort():
        return IntNumRef(handle) if handle.op == "value" else ArithRef(handle)
    if sort == zorn.RealSort():
        return RatNumRef(handle) if handle.op == "value" else ArithRef(handle)
    if sort.width is not None:
        return BitVecNumRef(handle) if handle.op == "value" else BitVecRef(handle)
    if sort.format is not None:
        return FPNumRef(handle) if handle.op == "value" else FPRef(handle)
    if sort == zorn.RoundingSort():
        return FPRMRef(handle)
    if sort.constructors:
        return DatatypeRef(handle)
    return ArrayRef(handle) if sort.parts is not None else ExprRef(handle)


def apply(op: str, *args: ExprRef, params: tuple[int, ...] = ()) -> Any:
    """Apply an operator of SMT-LIB."""
    return wrap(guarded(zorn.apply, op, *[arg.handle for arg in args], params=params))


def get_args(args: Any) -> Any:
    """Return the items, whether they were given one by one or as one list."""
    if len(args) == 1 and not isinstance(args[0], (str, AstRef)) and hasattr(args[0], "__iter__"):
        return list(args[0])
    return args


def _literal(value: Any) -> ExprRef:
    """Return the term for a Python value of which nothing else tells the sort."""
    if isinstance(value, bool):
        return BoolRef(zorn.BoolVal(value))
    if isinstance(value, (int, float)):
        sort = zorn.IntSort() if isinstance(value, int) else zorn.RealSort()
        return ArithSortRef(sort).cast(value)
    return value if isinstance(value, ExprRef) else refuse(f"{value!r} isn't a term or a number")


def coerce(*args: Any) -> list[Any]:
    """Return terms of one sort. Python values get the sort of the terms, and an integer beside a
    real number becomes one.
    """
    terms = [arg for arg in args if isinstance(arg, ExprRef)]
    if not terms:
        args = tuple(map(_literal, args))
    elif any(isinstance(term, ArithRef) for term in terms):
        args = tuple(_literal(arg) if isinstance(arg, float) else arg for arg in args)
    sorts = [arg.sort() for arg in args if isinstance(arg, ExprRef)]
    widest = reduce(lambda most, sort: sort if most.subsort(sort) else most, sorts)
    return [widest.cast(arg) for arg in args]
