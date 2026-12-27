"""Sorts, declarations and terms with the names and the behaviour of Z3's Python module.

Each object holds a handle of `zorn` and adds nothing to it but Z3's manners: `<` compares with a
sign, a number that is too large loses its upper bits, and `==` gives a formula that can be used
as a truth value if it compares a term with itself.
"""

from __future__ import annotations

from collections.abc import Callable
from fractions import Fraction
from functools import reduce
from typing import Any, NoReturn, TypeVar

import zorn
from zorn.z3 import kinds
from zorn.z3.show import Layout, Shown, TermPrinter, call, options, shown_name, text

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

    def subsort(self, other: SortRef) -> bool:
        """Return whether each value of this sort is one of the other sort."""
        return self.eq(other)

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


def wrap_sort(handle: zorn.Sort) -> SortRef:
    """Return the class of Z3 that fits a sort."""
    if handle == zorn.BoolSort():
        return BoolSortRef(handle)
    if handle in (zorn.IntSort(), zorn.RealSort()):
        return ArithSortRef(handle)
    if handle.width is not None:
        return BitVecSortRef(handle)
    return ArraySortRef(handle) if handle.parts is not None else SortRef(handle)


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

    def shown_name(self) -> str:
        """Return the name that Z3 prints."""
        return self.function.name if self.function is not None else shown_name(self.op)

    def layout(self) -> Layout:
        """Return how Z3 prints it."""
        return text(self.shown_name())

    def name(self) -> str:
        """Return the name in SMT-LIB."""
        return self.function.name if self.function is not None else self.op

    def sexpr(self) -> str:
        """Return the declaration in SMT-LIB."""
        sorts = " ".join(map(str, self.sorts[:-1]))
        return f"(declare-fun {self.name()} ({sorts}) {self.sorts[-1]})"

    def kind(self) -> int:
        """Return Z3's number for the operator."""
        if self.op == "-" and self.arity() == 1:
            return kinds.Z3_OP_UMINUS
        if self.op == "value" and self.sorts[-1].width is None:
            return kinds.Z3_OP_ANUM
        return kinds.KINDS.get(self.op) or refuse(f"Z3 has no number for the operator {self.op}")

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
        return self.decl().shown_name()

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


def wrap(handle: zorn.Term) -> ExprRef:
    """Return the class of Z3 that fits a term."""
    sort = handle.sort
    if sort == zorn.BoolSort():
        return BoolRef(handle)
    if sort == zorn.IntSort():
        return IntNumRef(handle) if handle.op == "value" else ArithRef(handle)
    if sort == zorn.RealSort():
        return RatNumRef(handle) if handle.op == "value" else ArithRef(handle)
    if sort.width is not None:
        return BitVecNumRef(handle) if handle.op == "value" else BitVecRef(handle)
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
