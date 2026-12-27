"""Datatypes: sorts whose values are built by constructors, such as lists and trees."""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from functools import cache
from typing import Any, Self, TypeAlias

from zorn._native import Sort, declare_datatypes
from zorn.table import Value

# The fields of each constructor with their sorts. A name stands for the sort of a datatype that
# is declared together with this one. For constructors without fields, their names are enough.
Constructors: TypeAlias = "Mapping[str, Mapping[str, Sort | Datatype | str]] | Iterable[str]"

# A function, or a term for a constructor without fields.
Part: TypeAlias = Any

# The description of constructors as tuples, which can be keys.
_Fields: TypeAlias = "tuple[tuple[str, Sort | str], ...]"
_Plain: TypeAlias = "tuple[tuple[str, _Fields], ...]"


@dataclass(frozen=True)
class Data:
    """A value of a datatype in a model: the name of its constructor, and what its fields hold.

    `value["head"]` is what the field `head` holds.
    """

    constructor: str
    fields: dict[str, Value]

    def __getitem__(self, field: str) -> Value:
        """Return what a field holds."""
        return self.fields[field]

    def __hash__(self) -> int:
        """Let a value be a key in a table."""
        return hash((self.constructor, tuple(self.fields.values())))

    def __str__(self) -> str:
        """Write it as a call of the constructor."""
        args = ", ".join(map(str, self.fields.values()))
        return f"{self.constructor}({args})" if args else self.constructor


class Datatype:
    """A sort with constructors.

    lists = Datatype("List", {"nil": {}, "cons": {"head": IntSort(), "tail": "List"}})
    x = Const("x", lists.sort)
    solver.add(lists.is_cons(x), lists.head(x) == 1, lists.tail(x) != lists.nil)

    A constructor with fields, a field, and `is_` before a constructor are functions. A
    constructor without fields is a term. The same description gives the same sort.
    """

    sort: Sort

    def __init__(self, name: str, constructors: Constructors) -> None:
        """Declare a datatype on its own."""
        self._fill(_declare(((name, _plain(constructors)),))[0])

    @classmethod
    def together(cls, datatypes: Mapping[str, Constructors]) -> list[Self]:
        """Declare datatypes that are about each other."""
        plain = tuple((name, _plain(constructors)) for name, constructors in datatypes.items())
        found = [cls.__new__(cls) for _ in plain]
        for datatype, sort in zip(found, _declare(plain), strict=True):
            datatype._fill(sort)
        return found

    def _fill(self, sort: Sort) -> None:
        self.sort = sort
        self._names: dict[str, Part] = {}
        for constructor, fields, tester in sort.constructors:
            self._names[constructor.name] = constructor if fields else constructor()
            self._names[f"is_{constructor.name}"] = tester
            self._names.update((field.name, field) for field in fields)

    def __getitem__(self, name: str) -> Part:
        """Return a constructor, a field or a tester. This finds names such as `sort`, too."""
        return self._names[name]

    def __getattr__(self, name: str) -> Part:
        """Return the same as `datatype[name]`."""
        if name in self.__dict__.get("_names", {}):
            return self._names[name]
        message = f"{self.__dict__.get('sort')} has no constructor or field {name}"
        raise AttributeError(message)

    def __repr__(self) -> str:
        """Return the name of the sort."""
        return str(self.sort)


def _plain(constructors: Constructors) -> _Plain:
    """Return a description that can be a key."""
    if not isinstance(constructors, Mapping):
        constructors = {name: {} for name in constructors}
    return tuple(
        (name, tuple((field, _sort(sort)) for field, sort in fields.items()))
        for name, fields in constructors.items()
    )


def _sort(sort: Sort | Datatype | str) -> Sort | str:
    return sort.sort if isinstance(sort, Datatype) else sort


@cache
def _declare(datatypes: tuple[tuple[str, _Plain], ...]) -> list[Sort]:
    """Declare datatypes once for each description. Names within one have to differ."""
    if len({name for name, _ in datatypes}) < len(datatypes):
        message = "datatypes that are declared together need different names"
        raise ValueError(message)
    for name, constructors in datatypes:
        names = [field for _, fields in constructors for field, _ in fields]
        for constructor, _ in constructors:
            names += [constructor, f"is_{constructor}"]
        if twice := [one for one in names if names.count(one) > 1]:
            message = f"the datatype {name} uses the name {twice[0]} more than once"
            raise ValueError(message)
    return declare_datatypes(datatypes)
