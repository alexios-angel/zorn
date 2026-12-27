"""Z3's Python module on top of Zorn: `from zorn.z3 import *` instead of `from z3 import *`.

It has formulas, integers, real numbers, floating-point numbers, bit-vectors, arrays, datatypes
and functions. Names and behaviour are Z3's, but not the order of a model or the form of a
simplified term. What isn't supported raises a `Z3Exception` or isn't there.
"""

from types import ModuleType

from zorn.z3 import build, datatypes, floats, horn, kinds, optimize, solver, terms
from zorn.z3.build import *  # noqa: F403
from zorn.z3.datatypes import *  # noqa: F403
from zorn.z3.floats import *  # noqa: F403
from zorn.z3.horn import *  # noqa: F403
from zorn.z3.kinds import *  # noqa: F403
from zorn.z3.optimize import *  # noqa: F403
from zorn.z3.solver import *  # noqa: F403
from zorn.z3.terms import *  # noqa: F403

_HELPERS = (
    *("KINDS", "LIMITS", "R", "apply", "coerce", "declarations", "declare_datatypes"),
    *("SEARCH_OPTIONS", "float_defaults", "get_args", "guarded", "wrap_function"),
    *("options", "read_float", "refuse", "declare_sorts", "find_declared", "quoted"),
)
# Everything that these files define themselves, and no helper that they only use.
__all__ = [
    name
    for module in (kinds, terms, build, datatypes, floats, solver, optimize, horn)
    for name, value in vars(module).items()
    if not name.startswith("_")
    and name not in _HELPERS
    and getattr(value, "__module__", module.__name__) == module.__name__
    and not isinstance(value, ModuleType)
]
