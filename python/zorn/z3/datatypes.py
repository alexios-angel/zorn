"""The functions of Z3's Python module that declare datatypes such as lists and trees."""

from __future__ import annotations

from collections.abc import Sequence
from typing import Any

import zorn
from zorn.z3.terms import (
    DatatypeRef,
    DatatypeSortRef,
    FuncDeclRef,
    SortRef,
    get_args,
    guarded,
    quoted,
    refuse,
)


class Datatype:
    """A datatype that is still being described. `create` gives the sort."""

    def __init__(self, name: str) -> None:
        """Start without constructors."""
        self.name = name
        self.constructors: list[tuple[str, str, tuple[Any, ...]]] = []

    def declare_core(self, name: str, rec_name: str, *args: Any) -> None:
        """Add a constructor. The name of its tester is only kept."""
        self.constructors.append((name, rec_name, args))

    def declare(self, name: str, *args: Any) -> None:
        """Add a constructor. Each field is its name with a sort, or with a `Datatype` that is
        created at the same time.
        """
        if not name:
            refuse("a constructor needs a name")
        self.declare_core(name, f"is-{name}", *args)

    def __repr__(self) -> str:
        """Return the name and the constructors."""
        return f"Datatype({self.name}, {self.constructors})"

    def create(self) -> Any:
        """Return the sort."""
        return CreateDatatypes(self)[0]


def _field_sort(sort: Any, together: tuple[Datatype, ...]) -> Any:
    if isinstance(sort, Datatype):
        known = any(sort is other for other in together)
        return sort.name if known else refuse(f"{sort.name} has to be created at the same time")
    return sort.handle if isinstance(sort, SortRef) else refuse(f"{sort!r} isn't a sort")


def CreateDatatypes(*ds: Datatype) -> tuple[Any, ...]:
    """Return the sorts of datatypes that can be about each other."""
    ds = tuple(get_args(ds))
    described = {
        one.name: {
            name: {field: _field_sort(sort, ds) for field, sort in fields}
            for name, _, fields in one.constructors
        }
        for one in ds
    }
    if len(described) < len(ds):
        refuse("datatypes that are created together need different names")
    created = guarded(zorn.Datatype.together, described)
    return tuple(DatatypeSortRef(datatype.sort) for datatype in created)


def EnumSort(name: str, values: Any) -> tuple[Any, list[Any]]:
    """Return a sort with these values, and the values."""
    described = Datatype(name)
    for value in values:
        described.declare(value)
    sort = described.create()
    return sort, [sort.constructor(place)() for place in range(sort.num_constructors())]


def TupleSort(name: str, sorts: Any) -> tuple[Any, FuncDeclRef, list[FuncDeclRef]]:
    """Return a sort of tuples, the function that builds them, and those that take them apart."""
    described = Datatype(name)
    described.declare(name, *((f"project{place}", sort) for place, sort in enumerate(sorts)))
    sort = described.create()
    fields = [sort.accessor(0, place) for place in range(len(sorts))]
    return sort, sort.constructor(0), fields


def DisjointSum(name: str, sorts: Any) -> tuple[Any, list[tuple[FuncDeclRef, FuncDeclRef]]]:
    """Return a sort that has the values of all these sorts, and for each one the function that
    goes there and the one that goes back.
    """
    described = Datatype(name)
    for place, sort in enumerate(sorts):
        described.declare(f"inject{place}", (f"project{place}", sort))
    sum_sort = described.create()
    places = range(len(sorts))
    return sum_sort, [(sum_sort.constructor(i), sum_sort.accessor(i, 0)) for i in places]


def is_datatype(a: Any) -> bool:
    """Return whether it is a term of a datatype."""
    return isinstance(a, DatatypeRef)


def declare_datatypes(sorts: Sequence[SortRef]) -> str:
    """Return the command of SMT-LIB that declares some datatypes."""
    names, bodies = [], []
    for sort in sorts:
        rows = []
        for constructor, fields, _ in sort.handle.constructors:
            shown = [f"({quoted(field.name)} {field.sorts[-1]})" for field in fields]
            rows.append(f"({' '.join([quoted(constructor.name), *shown])})")
        names.append(f"({sort} 0)")
        bodies.append(f"({' '.join(rows)})")
    return f"(declare-datatypes ({' '.join(names)}) ({' '.join(bodies)}))"
