"""Solvers, answers and models with the names and the behaviour of Z3's Python module."""

from __future__ import annotations

import os
import re
from collections.abc import Iterable, Iterator, Sequence
from pathlib import Path
from typing import Any, ClassVar

import zorn
from zorn.z3.build import Bool, Const, Implies, K, Not, Or, Update, is_const, is_var, simplify
from zorn.z3.datatypes import declare_datatypes
from zorn.z3.show import Layout, Shown, TermPrinter, brackets, options, render, row, shorten, text
from zorn.z3.terms import (
    ArraySortRef,
    BoolSortRef,
    DatatypeSortRef,
    ExprRef,
    FPRMSortRef,
    FuncDeclRef,
    SortRef,
    get_args,
    guarded,
    refuse,
    wrap,
    wrap_function,
    wrap_sort,
)


class CheckSatResult:
    """One of `sat`, `unsat` and `unknown`."""

    def __init__(self, name: str) -> None:
        """Hold the name."""
        self.name = name

    def __eq__(self, other: object) -> bool:
        """Return whether both are the same answer."""
        return isinstance(other, CheckSatResult) and self.name == other.name

    def __hash__(self) -> int:
        """Return the hash of the name."""
        return hash(self.name)

    def __repr__(self) -> str:
        """Return the name."""
        return self.name


sat = CheckSatResult("sat")
unsat = CheckSatResult("unsat")
unknown = CheckSatResult("unknown")


class AstVector(list[Any], Shown):
    """A list of terms or sorts."""

    def layout(self) -> Layout:
        """Return how Z3 prints it."""
        printer = TermPrinter()
        items = (
            printer.term(item) if isinstance(item, ExprRef) else item.layout() for item in self
        )
        return brackets(shorten(items))

    __repr__ = Shown.__repr__

    def push(self, value: Any) -> None:
        """Add one at the end."""
        self.append(value)

    def size(self) -> int:
        """Return how many there are."""
        return len(self)


def _entry(place: Layout, value: Layout) -> Layout:
    return Layout([row([place, value], " ->")], is_group=True)


class FuncEntry:
    """What a function gives for some arguments."""

    def __init__(self, args: list[ExprRef], value: ExprRef) -> None:
        """Hold both."""
        self._args, self._value = args, value

    def num_args(self) -> int:
        """Return how many arguments there are."""
        return len(self._args)

    def arg_value(self, idx: int) -> ExprRef:
        """Return an argument."""
        return self._args[idx]

    def value(self) -> ExprRef:
        """Return the result."""
        return self._value

    def as_list(self) -> list[ExprRef]:
        """Return the arguments and the result."""
        return [*self._args, self._value]

    def __repr__(self) -> str:
        """Return the text that Z3 would print."""
        return repr(self.as_list())


class FuncInterp(Shown):
    """What a model says about a function."""

    def __init__(self, entries: list[FuncEntry], other: ExprRef, arity: int) -> None:
        """Hold the results for some arguments, and the one for all others."""
        self._entries, self._else, self._arity = entries, other, arity

    def else_value(self) -> ExprRef:
        """Return the result for all other arguments."""
        return self._else

    def num_entries(self) -> int:
        """Return for how many arguments the result is listed."""
        return len(self._entries)

    def arity(self) -> int:
        """Return how many arguments the function takes."""
        return self._arity

    def entry(self, idx: int) -> FuncEntry:
        """Return one of the listed results."""
        return self._entries[idx]

    def as_list(self) -> list[Any]:
        """Return all entries, and the result for all other arguments."""
        return [*(entry.as_list() for entry in self._entries), self._else]

    def layout(self) -> Layout:
        """Return how Z3 prints it."""
        rows = []
        for entry in self._entries:
            args = [arg.layout() for arg in entry.as_list()[:-1]]
            place = args[0] if len(args) == 1 else brackets(args, "(", ")")
            rows.append(_entry(place, entry.value().layout()))
        rows = shorten(rows)
        if len(self._entries) <= options["max_args"]:
            rows.append(_entry(text("else"), self._else.layout()))
        return brackets(rows)


class ModelRef(Shown):
    """Values that make the formulas true."""

    def __init__(self, model: zorn.Model) -> None:
        """Hold a model of `zorn`."""
        self._model = model
        self._known = set(model.functions)
        # The constants that stand for the elements of declared sorts, by sort and number.
        self._elements: dict[tuple[zorn.Sort, int], ExprRef] = {}

    def _element(self, sort: SortRef, number: int) -> ExprRef:
        """Return the constant for an element, and tell the model what it means."""
        key = (sort.handle, number)
        if key not in self._elements:
            name = f"{sort}!val!{number}"
            # A formula may use the name already, for an element of an earlier model.
            while (constant := Const(name, sort)).handle.function in self._known:
                name += "'"
            self._elements[key] = constant
            self._model = self._model.naming([(constant.handle.function, number)])
        return self._elements[key]

    def _value(self, sort: SortRef, value: Any) -> ExprRef:
        """Return the term for a value of `zorn`."""
        if isinstance(value, zorn.Table):
            assert isinstance(sort, ArraySortRef)
            index, element = sort.domain(), sort.range()
            array = K(index, self._value(element, value.default))
            for place, held in value.known.items():
                array = Update(array, self._value(index, place), self._value(element, held))
            return array
        if isinstance(value, zorn.Data):
            assert isinstance(sort, DatatypeSortRef)
            build = next(
                one for one, _, _ in sort.handle.constructors if one.name == value.constructor
            )
            decl = wrap_function(build)
            args = [
                self._value(decl.domain(place), held)
                for place, held in enumerate(value.fields.values())
            ]
            return decl(*args)
        if isinstance(value, str) and not isinstance(sort, FPRMSortRef):
            return self._element(sort, int(value.rpartition("_")[2]))
        return sort.cast(value)

    def eval(self, t: ExprRef, model_completion: bool = False) -> Any:
        """Return the value of a term. What the model leaves open stays as it is, unless
        `model_completion` asks for some value.
        """
        if not isinstance(t, ExprRef):
            refuse(f"a model has values for terms, not for {t!r}")
        if model_completion or not self._model.missing(t.handle):
            return self._value(t.sort(), self._model[t.handle])
        return simplify(self._partial(t, {}))

    evaluate = eval

    def _partial(self, t: ExprRef, done: dict[ExprRef, ExprRef]) -> ExprRef:
        """Return a term in which all parts with a value are replaced by it."""
        if t not in done:
            if not self._model.missing(t.handle):
                done[t] = self.eval(t)
            else:
                args = [self._partial(arg, done) for arg in t.children()]
                done[t] = t.decl()(*args) if args else t
        return done[t]

    def decls(self) -> list[FuncDeclRef]:
        """Return the constants and functions, in the order of their declaration."""
        found = [wrap_function(function) for function in self._model.functions]
        elements = {constant.handle.function for constant in self._elements.values()}
        found = [decl for decl in found if decl.function not in elements - self._known]
        return sorted(found, key=lambda decl: decl.arity() > 0)

    def __len__(self) -> int:
        """Return how many constants and functions have a meaning."""
        return len(self._known)

    def __iter__(self) -> Iterator[FuncDeclRef]:
        """Go through the constants and functions."""
        return iter(self.decls())

    def get_interp(self, decl: Any) -> Any:
        """Return the value of a constant, or the `FuncInterp` of a function."""
        if is_const(decl):
            decl = decl.decl()
        if not isinstance(decl, FuncDeclRef):
            refuse(f"a declaration or a constant is expected here, not {decl!r}")
        if decl.function not in self._known:
            return None
        return self._table(decl) if decl.arity() else self.eval(decl())

    def _table(self, decl: FuncDeclRef) -> FuncInterp:
        """Return the results of a function."""
        assert decl.function is not None
        table = self._model[decl.function]
        entries = []
        for args, result in table.known.items():
            args = args if decl.arity() > 1 else (args,)
            terms = [self._value(decl.domain(place), arg) for place, arg in enumerate(args)]
            entries.append(FuncEntry(terms, self._value(decl.range(), result)))
        return FuncInterp(entries, self._value(decl.range(), table.default), decl.arity())

    def __getitem__(self, idx: Any) -> Any:
        """Return the declaration at a place, or the meaning of a declaration, a constant or a
        declared sort.
        """
        if isinstance(idx, int):
            return self.decls()[idx]
        return self.get_universe(idx) if isinstance(idx, SortRef) else self.get_interp(idx)

    def _see_all(self) -> None:
        """Look at each value once, so that all elements have a name."""
        for decl in self.decls():
            self.get_interp(decl)

    def sorts(self) -> list[SortRef]:
        """Return the declared sorts whose elements the model lists."""
        self._see_all()
        return [wrap_sort(sort) for sort in dict.fromkeys(sort for sort, _ in self._elements)]

    def num_sorts(self) -> int:
        """Return how many declared sorts there are."""
        return len(self.sorts())

    def get_sort(self, idx: int) -> SortRef:
        """Return one of the declared sorts."""
        return self.sorts()[idx]

    def get_universe(self, s: SortRef) -> AstVector | None:
        """Return the elements of a declared sort."""
        if s not in self.sorts():
            return None
        # Some elements may have no name, and matter only for quantified formulas.
        seen = {number for sort, number in self._elements if sort == s.handle}
        numbers = sorted(seen.union(range(self._model.size(s.handle))))
        return AstVector([self._element(s, number) for number in numbers])

    def sexpr(self) -> str:
        """Return the definitions in SMT-LIB."""
        return str(self._model)

    def layout(self) -> Layout:
        """Return how Z3 prints it."""
        rows = []
        for decl in self.decls():
            name = decl.shown_name()
            value = Layout([self.get_interp(decl).layout()], indent=len(name) + 3)
            rows.append(text(name, " = ", value))
        return brackets(shorten(rows))


class Statistics:
    """Numbers about the work that was done."""

    def __init__(self, numbers: dict[str, int]) -> None:
        """Hold the numbers."""
        self._numbers = numbers

    def keys(self) -> list[str]:
        """Return the names of the numbers."""
        return list(self._numbers)

    def get_key_value(self, key: str) -> int:
        """Return one of the numbers."""
        return self._numbers[key] if key in self._numbers else refuse(f"there is no number {key!r}")

    def __len__(self) -> int:
        """Return how many numbers there are."""
        return len(self._numbers)

    def __getitem__(self, idx: int) -> tuple[str, int]:
        """Return a name with its number."""
        return list(self._numbers.items())[idx]

    def __repr__(self) -> str:
        """Return all numbers, one on a line."""
        lines = (f":{name.replace(' ', '-')} {number}" for name, number in self._numbers.items())
        return "(" + "\n ".join(lines) + ")"


# What Z3 calls a limit, with the name in `zorn` and how many of Z3's units make one of Zorn's.
LIMITS = {
    "timeout": ("seconds", 1000),
    "rlimit": ("steps", 1),
    "max_memory": ("megabytes", 1),
    "threads": ("threads", 1),
}

# What `set_option` said about threads. New solvers start with it.
_threads = {"threads": 1, "parallel.enable": 0, "parallel.threads.max": 10_000}


def _default_threads() -> int:
    if _threads["parallel.enable"]:
        return min(os.cpu_count() or 1, _threads["parallel.threads.max"])
    return _threads["threads"]


class Solver(Shown):
    """Formulas that have to be true together."""

    _options: ClassVar[dict[str, Any]] = {}

    def __init__(self) -> None:
        """Start without a formula."""
        self._limits: dict[str, Any] = {"threads": _default_threads()}
        self.reset()

    def reset(self) -> None:
        """Forget all formulas and levels."""
        self._solver = zorn.Solver(**self._options, **self._limits)
        self._answer: zorn.Answer | None = None
        # The names of the tracked formulas, and how many there were at each level.
        self._names: list[ExprRef] = []
        self._levels: list[int] = []

    def set(self, *args: Any, **keys: Any) -> None:
        """Change a limit: `timeout` in milliseconds, `rlimit` or `max_memory` in megabytes. With
        `threads`, that many work on a question that takes long.
        """
        settings = dict(zip(args[::2], args[1::2], strict=True)) | keys
        for name, value in settings.items():
            name = str(name).lstrip(":")
            if name == "unsat_core" and value:
                continue  # A tracked formula is always in the core.
            if name in ("auto_config", "mbqi"):
                continue  # How Z3 searches. Zorn always looks for models of quantified formulas.
            if name not in LIMITS:
                refuse(f"a solver has no option {name!r} here. There are: {', '.join(LIMITS)}")
            limit, units = LIMITS[name]
            self._limits[limit] = value / units if units > 1 else value
        guarded(self._solver.limit, **self._limits)

    def add(self, *args: Any) -> None:
        """Say that these are true."""
        formulas = [BoolSortRef(zorn.BoolSort()).cast(arg).handle for arg in get_args(args)]
        guarded(self._solver.add, *formulas)

    assert_exprs = add
    append = add
    insert = add

    def __iadd__(self, fml: Any) -> Solver:
        """Say that this is true."""
        self.add(fml)
        return self

    def assert_and_track(self, a: Any, p: Any) -> None:
        """Say that `a` is true, and let the core name it `p`."""
        name = Bool(p) if isinstance(p, str) else p
        if not is_const(name) or any(name.eq(known) for known in self._names):
            refuse(f"{name} can't name a formula: it has to be a constant that isn't in use")
        self.add(Implies(name, a))
        self._names.append(name)

    def push(self) -> None:
        """Open a level."""
        self._solver.push()
        self._levels.append(len(self._names))

    def pop(self, num: int = 1) -> None:
        """Close levels, and forget what was added since they were opened."""
        guarded(self._solver.pop, num)
        if num:
            del self._names[self._levels[-num] :]
            del self._levels[-num:]

    def num_scopes(self) -> int:
        """Return how many levels are open."""
        return len(self._levels)

    def __enter__(self) -> Solver:
        """Open a level."""
        self.push()
        return self

    def __exit__(self, *exc_info: object) -> None:
        """Close the level."""
        self.pop()

    def check(self, *assumptions: Any) -> CheckSatResult:
        """Look for a model in which the assumptions are true, too."""
        sort = BoolSortRef(zorn.BoolSort())
        terms = [*self._names, *(sort.cast(arg) for arg in get_args(assumptions))]
        self._answer = None
        self._answer = guarded(self._solver.check, *[term.handle for term in terms])
        if self._answer.unknown:
            return unknown
        return sat if self._answer.sat else unsat

    def model(self) -> ModelRef:
        """Return the model of the last answer."""
        if self._answer is None or not self._answer.sat:
            refuse("model is not available")
        return ModelRef(self._answer.model)

    def unsat_core(self) -> AstVector:
        """Return the assumptions and the names of formulas that can't be true together."""
        if self._answer is None or not self._answer.unsat:
            return AstVector()
        return AstVector(wrap(term) for term in self._answer.core)

    def reason_unknown(self) -> str:
        """Return why the last answer was `unknown`."""
        if self._answer is None or not self._answer.unknown:
            return "unknown"
        return self._answer.reason

    def interrupt(self) -> None:
        """Stop the question that another thread asks."""
        self._solver.cancel()

    def assertions(self) -> AstVector:
        """Return the formulas."""
        return AstVector(wrap(term) for term in self._solver.formulas)

    def statistics(self) -> Statistics:
        """Return numbers about the work so far."""
        return Statistics(self._solver.statistics)

    def from_string(self, s: str) -> None:
        """Add the formulas of a text in SMT-LIB."""
        self.add(*parse_smt2_string(s))

    def from_file(self, filename: str) -> None:
        """Add the formulas of a file in SMT-LIB."""
        self.add(*parse_smt2_file(filename))

    def solutions(self, t: Any) -> Iterator[Any]:
        """Give the values of a term, or of a list of terms, in one model after the other."""
        terms = list(t) if isinstance(t, (list, tuple)) else [t]
        search = Solver()
        search.add(*self.assertions(), *self._names)
        while search.check() == sat:
            model = search.model()
            values = [model.eval(term, model_completion=True) for term in terms]
            yield values if isinstance(t, (list, tuple)) else values[0]
            search.add(Or([term != value for term, value in zip(terms, values, strict=True)]))

    def layout(self) -> Layout:
        """Return how Z3 prints it."""
        return self.assertions().layout()

    def sexpr(self) -> str:
        """Return the declarations and formulas in SMT-LIB."""
        formulas = self.assertions()
        lines = declarations(formulas)
        lines += [f"(assert {formula.sexpr()})" for formula in formulas]
        return "\n".join(lines) + "\n"

    def to_smt2(self) -> str:
        """Return a script in SMT-LIB that asks the same question."""
        return self.sexpr() + "(check-sat)\n"


def declarations(formulas: Sequence[ExprRef]) -> list[str]:
    """Return the commands that declare what formulas use."""
    sorts, functions = find_declared(formulas)
    return declare_sorts(sorts) + [decl.sexpr() for decl in functions]


def declare_sorts(sorts: Sequence[SortRef]) -> list[str]:
    """Return the commands that declare sorts."""
    datatypes = [sort for sort in sorts if isinstance(sort, DatatypeSortRef)]
    lines = [f"(declare-sort {sort} 0)" for sort in sorts if sort not in datatypes]
    return lines + [declare_datatypes(datatypes)] * bool(datatypes)


def find_declared(formulas: Sequence[ExprRef]) -> tuple[list[SortRef], list[FuncDeclRef]]:
    """Return the declared sorts and functions that formulas use."""
    open_terms, seen = [*formulas], {formula.get_id() for formula in formulas}
    sorts: dict[SortRef, None] = {}
    functions: dict[FuncDeclRef, None] = {}
    while open_terms:
        decl = (term := open_terms.pop()).decl()
        if decl.function is not None and decl.role is None and not is_var(term):
            functions[decl] = None
        _add_parts(sorts, decl.sorts)
        new = [arg for arg in term.children() if arg.get_id() not in seen]
        seen.update(arg.get_id() for arg in new)
        open_terms += new
    return list(sorts), list(functions)


def _add_parts(found: dict[SortRef, None], sorts: Iterable[zorn.Sort]) -> None:
    """Add the sorts that need a declaration, and those that they are made of."""
    for sort in map(wrap_sort, sorts):
        if sort in found:
            continue
        if sort.handle.name is not None:
            found[sort] = None
        _add_parts(found, sort.handle.parts or ())
        for constructor, _, _ in sort.handle.constructors:
            _add_parts(found, constructor.sorts[:-1])


def SimpleSolver() -> Solver:
    """Return a solver. There is only one kind."""
    return Solver()


def parse_smt2_string(s: str, sorts: Any = None, decls: Any = None) -> AstVector:
    """Return the formulas of a text in SMT-LIB. It can use the sorts and the declarations."""
    for name, sort in (sorts or {}).items():
        if isinstance(sort, DatatypeSortRef):
            refuse(f"the text has to declare the datatype {name} itself")
    known = [f"(declare-sort {name} 0)" for name in sorts or {}]
    for name, decl in (decls or {}).items():
        decl = decl.decl() if isinstance(decl, ExprRef) else decl
        if decl.name() != name:
            refuse(f"{name} has to have its own name, not {decl.name()}")
        known.append(decl.sexpr())
    # Z3 skips the questions of a script, and so do we with those at its end.
    s = re.sub(r"(\s*\((check-sat|get-model|exit)\))+\s*$", "", s)
    # They go on the first line, so that an error still names the right line.
    return AstVector(wrap(term) for term in guarded(zorn.parse, " ".join([*known, s])))


def parse_smt2_file(f: str, sorts: Any = None, decls: Any = None) -> AstVector:
    """Return the formulas of a file in SMT-LIB."""
    return parse_smt2_string(Path(f).read_text(), sorts, decls)


def _ask(solver: Solver, keywords: dict[str, Any], formulas: tuple[Any, ...]) -> CheckSatResult:
    show = keywords.pop("show", False)
    solver.set(**keywords)
    solver.add(*formulas)
    if show:
        print(solver)
    return solver.check()


def solve_using(s: Solver, *args: Any, **keywords: Any) -> None:
    """Print values that make these true, together with what the solver knows."""
    answer = _ask(s, keywords, args)
    if answer == sat:
        print(s.model())
    else:
        print("no solution" if answer == unsat else "failed to solve")


def solve(*args: Any, **keywords: Any) -> None:
    """Print values that make these true."""
    solve_using(Solver(), *args, **keywords)


def prove(claim: Any, show: bool = False, **keywords: Any) -> None:
    """Print whether a formula is always true, and values for which it isn't."""
    solver = Solver()
    answer = _ask(solver, {**keywords, "show": show}, (Not(claim),))
    if answer == unsat:
        print("proved")
    elif answer == unknown:
        print("failed to prove")
    else:
        print("counterexample")
        print(solver.model())


def _laid_out(value: Any) -> Layout:
    if isinstance(value, (list, tuple)):
        return brackets(shorten(map(_laid_out, value)))
    return value.layout() if isinstance(value, Shown) else text(str(value))


def pp(a: Any) -> None:
    """Print a term, or lists of terms, in lines that are short enough."""
    print(render(_laid_out(a)))


def print_matrix(m: Any) -> None:
    """Print a list of lists."""
    if not isinstance(m, (list, tuple)):
        refuse(f"a list of rows is expected here, not {m!r}")
    pp(m)


def set_option(*args: Any, **kws: Any) -> None:
    """Change how much is printed, such as `max_depth`, or how many threads new solvers use."""
    for name, value in (dict(zip(args[::2], args[1::2], strict=True)) | kws).items():
        if name in ("verbose", "relevancy"):
            continue  # What Z3 says about its work, and how it searches.
        name = name.removeprefix("smt.").removeprefix("sat.")
        known = _threads if name in _threads else options
        if name not in known:
            names = ", ".join([*options, *_threads])
            refuse(f"there is no option {name!r} here. There are: {names}")
        known[name] = int(value)


set_param = set_option
