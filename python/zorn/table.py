"""What an answer says about a function or an array."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING, Any, TypeAlias

from zorn._native import Term, substitute

if TYPE_CHECKING:
    from zorn._native import TermLike

# What a model says about a term: an `int`, a `Fraction` for a real number, a `bool`, a `Table` for
# an array, a `Data` for a datatype, or the name of an element if nothing is known about the sort.
Value: TypeAlias = Any


@dataclass(frozen=True)
class Table:
    """The results of a function: `known` for some arguments, and `default` for all others.

    `table[1]` is the result for 1, and `table[1, 2]` the one for two arguments. For an array,
    it's the element at that index. Bit-vectors are without a sign.
    """

    known: dict[Value, Value]
    default: Value

    def __getitem__(self, args: Value) -> Value:
        """Return the result for these arguments."""
        return self.known.get(args, self.default)

    def __hash__(self) -> int:
        """Let an array be the argument of a function, and so a key in another table."""
        return hash((frozenset(self.known.items()), self.default))


@dataclass(frozen=True, eq=False)
class Definition:
    """What an unknown predicate of Horn clauses means: `body` is a formula about `params`.

    `definition(x, 3)` is the formula for these arguments.
    """

    params: tuple[Term, ...]
    body: Term

    def __call__(self, *args: TermLike) -> Term:
        """Return the formula for these arguments."""
        return substitute(self.body, list(zip(self.params, args, strict=True)))
