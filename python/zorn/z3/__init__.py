"""Z3's Python module on top of Zorn: `from zorn.z3 import *` instead of `from z3 import *`.

It has formulas, integers, real numbers, bit-vectors, arrays and functions. Names and behaviour
are Z3's, but not the order of a model or the form of a simplified term. What isn't supported
raises a `Z3Exception` or isn't there.
"""

from zorn.z3 import build, kinds, solver, terms
from zorn.z3.build import *  # noqa: F403
from zorn.z3.kinds import *  # noqa: F403
from zorn.z3.solver import *  # noqa: F403
from zorn.z3.terms import *  # noqa: F403

# Everything that these files define themselves, and no helper that they only use.
__all__ = [
    name
    for module in (kinds, terms, build, solver)
    for name, value in vars(module).items()
    if not name.startswith("_")
    and name not in ("KINDS", "LIMITS", "R", "apply", "coerce", "get_args", "guarded", "refuse")
    and getattr(value, "__module__", module.__name__) == module.__name__
    and not hasattr(value, "__path__")
]
