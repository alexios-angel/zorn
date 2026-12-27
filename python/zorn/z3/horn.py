"""Horn clauses: solvers and rules about unknown predicates, with the names and the behaviour of
Z3's Python module.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Iterator
from itertools import count
from string import ascii_uppercase
from typing import Any, ClassVar

import zorn
from zorn.z3.build import (
    And,
    Const,
    Exists,
    ForAll,
    Implies,
    Not,
    Or,
    Var,
    get_var_index,
    is_var,
    simplify,
    substitute_vars,
)
from zorn.z3.solver import (
    AstVector,
    CheckSatResult,
    FuncInterp,
    ModelRef,
    Solver,
    Statistics,
    declare_sorts,
    find_declared,
    sat,
    unknown,
    unsat,
)
from zorn.z3.terms import (
    ExprRef,
    FuncDeclRef,
    QuantifierRef,
    SortRef,
    get_args,
    guarded,
    quoted,
    refuse,
    wrap,
    wrap_function,
)


class _HornModel(ModelRef):
    """What unknown predicates mean, as formulas."""

    def __init__(self, definitions: dict[zorn.Function, zorn.Definition]) -> None:
        """Hold the definitions."""
        self._definitions, self._known, self._elements = definitions, set(definitions), {}

    def decls(self) -> list[FuncDeclRef]:
        """Return the predicates. Those without arguments come first."""
        return sorted(map(wrap_function, self._definitions), key=lambda decl: decl.arity() > 0)

    def meaning(self, decl: FuncDeclRef, args: list[ExprRef]) -> ExprRef:
        """Return the formula for a predicate with these arguments."""
        assert decl.function is not None
        return wrap(self._definitions[decl.function](*[arg.handle for arg in args]))

    def _table(self, decl: FuncDeclRef) -> FuncInterp:
        """Return a definition, with `Var(0)` for the first argument."""
        return FuncInterp([], self.meaning(decl, _places(decl)), decl.arity())

    def eval(self, t: ExprRef, model_completion: bool = False) -> Any:
        """Return a term in which the definitions of the predicates are put."""
        del model_completion  # The definitions leave nothing open.
        return simplify(self._opened(t, {}))

    evaluate = eval

    def _opened(self, t: ExprRef, done: dict[ExprRef, ExprRef]) -> ExprRef:
        if t not in done:
            args = [self._opened(arg, done) for arg in t.children()]
            if (decl := t.decl()).function in self._known:
                done[t] = self.meaning(decl, args)
            else:
                done[t] = decl(*args) if args else t
        return done[t]

    def sexpr(self) -> str:
        """Return the definitions in SMT-LIB."""
        lines = []
        for decl in self.decls():
            assert decl.function is not None
            definition = self._definitions[decl.function]
            params = " ".join(f"({param} {param.sort})" for param in definition.params)
            lines.append(f"(define-fun {quoted(decl.name())} ({params}) Bool\n  {definition.body})")
        return "\n".join(lines)


class _HornSolver(Solver):
    """Horn clauses that have to be true together."""

    _options: ClassVar[dict[str, Any]] = {"horn": True}

    def model(self) -> _HornModel:
        """Return what the predicates mean."""
        if self._answer is None or not self._answer.sat:
            refuse("model is not available")
        return _HornModel(guarded(self._answer.invariants))

    def unsat_core(self) -> AstVector:
        """Return an empty list, as Z3 does for Horn clauses."""
        return AstVector()

    def instances(self) -> AstVector:
        """Return instances of the clauses that contradict each other."""
        if self._answer is None:
            refuse("there is no answer yet")
        return AstVector(map(wrap, guarded(getattr, self._answer, "instances")))


# The parts that names of logics are made of, as in `QF_AUFBV`.
LOGIC = re.compile(r"ALL|HORN|(QF_)?(AX?|UF|BV|FP|DT|SEQ|S|[LN]I?R?AT?|[IR]DL)+")


def SolverFor(logic: str) -> Solver:
    """Return a solver. Only `HORN` changes how it works, and any other logic has to exist."""
    if not LOGIC.fullmatch(logic):
        refuse(f"logic '{logic}' is not recognized")
    return _HornSolver() if logic == "HORN" else Solver()


def _places(decl: FuncDeclRef) -> list[ExprRef]:
    """Return a `Var` for each argument."""
    return [Var(place, decl.domain(place)) for place in range(decl.arity())]


def _letters() -> Iterator[str]:
    """Return the names that Z3 gives to variables: A to Z, then A1 to Z1, and so on."""
    return (f"{letter}{number or ''}" for number in count() for letter in ascii_uppercase)


def _definition(model: _HornModel, decl: FuncDeclRef) -> ExprRef:
    """Return the formula that says what a relation means."""
    sorts = map(decl.domain, range(decl.arity()))
    names = [Const(letter, sort) for sort, letter in zip(sorts, _letters(), strict=False)]
    return ForAll(names, decl(*names) == model.meaning(decl, names))


def _closed(formula: ExprRef, quantify: Callable[..., Any] = ForAll) -> ExprRef:
    """Bind each `Var` that has no quantifier. The one with number 0 comes last."""
    open_terms, seen = [formula.handle], {hash(formula.handle): formula.handle}
    while open_terms:
        new = {hash(arg): arg for arg in open_terms.pop().args if hash(arg) not in seen}
        seen |= new
        open_terms += new.values()
    free = [term for term in map(wrap, seen.values()) if is_var(term)]
    return quantify(sorted(free, key=get_var_index, reverse=True), formula)


def _with_letters(rule: ExprRef, known: dict[str, SortRef], letters: Iterator[str]) -> ExprRef:
    """Return a rule without its quantifier. A letter that is known already is used again for a
    variable of the same sort.
    """
    rule, names = _closed(rule), list[str]()
    if not isinstance(rule, QuantifierRef):
        return rule
    for place in reversed(range(rule.num_vars())):
        sort = rule.var_sort(place)
        free = (name for name in known if known[name] == sort and name not in names)
        names.append(next(free, None) or next(letters))
        known[names[-1]] = sort
    return substitute_vars(rule.body(), *[Const(name, known[name]) for name in names])


# How Z3 searches, which changes no answer.
SEARCH_OPTIONS = ("engine", "datalog.", "spacer.", "xform.")


def _rule_line(name: str, body: ExprRef) -> str:
    return f"(rule (! {body.sexpr()} :named {quoted(name)}))" if name else f"(rule {body.sexpr()})"


class Fixedpoint:
    """Rules about relations. A question is whether something follows from them."""

    def __init__(self) -> None:
        """Start without a rule."""
        self.vars: list[ExprRef] = []
        self._relations: list[FuncDeclRef] = []
        self._rules: list[tuple[str, ExprRef]] = []
        self._assertions: list[ExprRef] = []
        self._solver, self._last = _HornSolver(), unknown

    def set(self, *args: Any, **keys: Any) -> None:
        """Change a limit, as for a `Solver`."""
        for name, value in [*zip(args[::2], args[1::2], strict=True), *keys.items()]:
            if not str(name).lstrip(":").startswith(SEARCH_OPTIONS):
                self._solver.set(name, value)

    def register_relation(self, *relations: Any) -> None:
        """Say which functions are relations: they hold only where the rules make them hold."""
        self._relations += get_args(relations)

    def declare_var(self, *vars: Any) -> None:
        """Say which constants stand for anything in each later rule and question."""
        self.vars += get_args(vars)

    def abstract(self, fml: Any, is_forall: bool = True) -> Any:
        """Bind the declared variables in a formula."""
        return (ForAll if is_forall else Exists)(self.vars, fml)

    def assert_exprs(self, *args: Any) -> None:
        """Say that these are true."""
        self._assertions += [self.abstract(arg) for arg in get_args(args)]

    add = assert_exprs
    append = assert_exprs
    insert = assert_exprs

    def __iadd__(self, fml: Any) -> Fixedpoint:
        """Say that this is true."""
        self.add(fml)
        return self

    def add_rule(self, head: Any, body: Any = None, name: str | None = None) -> None:
        """Say that the head follows from the body, or that it always holds."""
        if body is not None:
            head = Implies(And([body] if isinstance(body, ExprRef) else list(body)), head)
        self._rules.append((name or "", self.abstract(head)))

    rule = add_rule

    def fact(self, head: Any, name: str | None = None) -> None:
        """Say that this always holds."""
        self.add_rule(head, None, name)

    def query(self, *query: Any) -> CheckSatResult:
        """Return `sat` if the rules make this formula hold for some values of the variables. For
        relations, one of them has to hold for something.
        """
        parts = [
            part(*_places(part)) if isinstance(part, FuncDeclRef) else part
            for part in get_args(query)
        ]
        is_about_relations = any(isinstance(part, FuncDeclRef) for part in get_args(query))
        wanted = self.abstract((Or if is_about_relations else And)(parts), is_forall=False)
        formulas = [*self.get_rules(), *self._assertions, wanted]
        for decl in find_declared(formulas)[1]:
            if decl not in self._relations:
                refuse(f"{decl} is neither a registered relation nor a declared variable")
        self._solver.reset()
        self._solver.add([_closed(formula) for formula in formulas[:-1]])
        self._solver.add(Not(_closed(wanted, Exists)))
        # The solver looks for relations that fit all rules and for which the formula never holds.
        self._last = {sat: unsat, unsat: sat, unknown: unknown}[self._solver.check()]
        return self._last

    def get_answer(self) -> Any:
        """Return why the last answer was `sat` or `unsat`. For `sat`, these are instances of the
        rules, and one that says that the formula is false. They contradict each other. For
        `unsat`, it is a meaning of the relations that fits all rules, but never the formula.
        """
        if self._last == unknown:
            refuse("the last question has no answer")
        if self._last == sat:
            return And(self._solver.instances())
        model = self._solver.model()
        parts = [_definition(model, decl) for decl in model]
        return parts[0] if len(parts) == 1 else And(parts)

    def get_rules(self) -> AstVector:
        """Return the rules."""
        return AstVector(rule for _, rule in self._rules)

    def get_assertions(self) -> AstVector:
        """Return the other formulas."""
        return AstVector(self._assertions)

    def statistics(self) -> Statistics:
        """Return numbers about the last question."""
        return self._solver.statistics()

    def reason_unknown(self) -> str:
        """Return why the last answer was `unknown`."""
        reason = self._solver.reason_unknown()
        return "ok" if reason == "unknown" else reason

    def sexpr(self) -> str:
        """Return the declarations, formulas and rules in Z3's language for rules."""
        rules = self.get_rules()
        sorts, functions = find_declared([*rules, *self._assertions])
        others = [decl for decl in functions if decl not in self._relations]
        taken, known = {decl.name() for decl in functions}, dict[str, SortRef]()
        letters = (letter for letter in _letters() if letter not in taken)
        bodies = [_with_letters(rule, known, letters) for rule in rules]
        lines = [
            *declare_sorts(sorts),
            *(decl.sexpr() for decl in others),
            *(f"(declare-rel {decl.signature()})" for decl in self._relations),
            *(f"(declare-var {name} {sort.sexpr()})" for name, sort in known.items()),
            *(f"(assert {formula.sexpr()})" for formula in self._assertions),
            *(_rule_line(name, body) for (name, _), body in zip(self._rules, bodies, strict=True)),
        ]
        return "".join(f"{line}\n" for line in lines)

    __repr__ = sexpr
