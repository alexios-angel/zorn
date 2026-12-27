"""Looking for the best model, with the names and the behaviour of Z3's Python module."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Any, NamedTuple

import zorn
from zorn.z3.build import If, IntVal, Real, RealVal, Sum
from zorn.z3.solver import AstVector, Solver, declarations
from zorn.z3.terms import BoolSortRef, ExprRef, guarded, refuse


def _number(value: Fraction) -> ExprRef:
    return IntVal(int(value)) if value.denominator == 1 else RealVal(value)


def _decimal(weight: Fraction) -> str:
    """Return a weight as SMT-LIB writes it."""
    digits = next((places for places in range(20) if (weight * 10**places).denominator == 1), None)
    if digits is None:
        return f"(/ {weight.numerator} {weight.denominator})"
    whole, rest = divmod(abs(weight.numerator) * 10**digits // weight.denominator, 10**digits)
    return "-" * (weight < 0) + str(whole) + f".{rest:0{digits}}" * bool(digits)


class _Soft(NamedTuple):
    formula: ExprRef
    weight: Fraction
    group: str


class _Goal(NamedTuple):
    """A term to optimise, or the name of a group of soft formulas."""

    command: str
    term: Any = None
    group: str = ""


class OptimizeObjective:
    """What `maximize`, `minimize` and `add_soft` give back, to ask for the optimum."""

    def __init__(self, opt: Optimize, value: int, is_max: bool) -> None:
        """Remember the place of a goal."""
        self._opt, self._value, self._is_max = opt, value, is_max

    def lower(self) -> ExprRef:
        """Return the optimum. Zorn always finds it, so both bounds are the same."""
        return self._opt._optimum(self._value)

    upper = lower
    value = lower

    def lower_values(self) -> list[ExprRef]:
        """Return the optimum as three numbers: how often `oo`, a number, how often `epsilon`."""
        return [_number(Fraction(part)) for part in self._opt._parts(self._value)]

    upper_values = lower_values

    def __str__(self) -> str:
        """Return the place, and whether it's a maximum."""
        return f"{self._value}:{self._is_max}"


class Optimize(Solver):
    """Formulas that have to be true together, and goals for the model."""

    def reset(self) -> None:
        """Forget all formulas, goals and levels."""
        super().reset()
        self._goals: list[_Goal] = []
        self._softs: list[_Soft] = []
        self._goal_levels: list[tuple[int, int]] = []

    def set(self, *args: Any, **keys: Any) -> None:
        """Change a limit, or the `priority`: "lex", "box" or "pareto"."""
        settings = dict(zip(args[::2], args[1::2], strict=True)) | keys
        settings = {str(name).lstrip(":").removeprefix("opt."): settings[name] for name in settings}
        if "priority" in settings:
            guarded(self._solver.set_priority, str(settings.pop("priority")))
        super().set(**settings)

    def push(self) -> None:
        """Open a level."""
        super().push()
        self._goal_levels.append((len(self._goals), len(self._softs)))

    def pop(self, num: int = 1) -> None:
        """Close levels, and forget what was added since they were opened."""
        super().pop(num)
        if num:
            goals, softs = self._goal_levels[-num]
            del self._goals[goals:], self._softs[softs:], self._goal_levels[-num:]

    def maximize(self, arg: ExprRef) -> OptimizeObjective:
        """Look for a model in which this is as large as possible."""
        return self._add_goal("maximize", arg)

    def minimize(self, arg: ExprRef) -> OptimizeObjective:
        """Look for a model in which this is as small as possible."""
        return self._add_goal("minimize", arg)

    def _add_goal(self, command: str, arg: ExprRef) -> OptimizeObjective:
        if not isinstance(arg, ExprRef):
            refuse(f"a goal is a term, not {arg!r}")
        guarded(getattr(self._solver, command), arg.handle)
        self._goals.append(_Goal(command, arg))
        return OptimizeObjective(self, len(self._goals) - 1, command == "maximize")

    def add_soft(self, arg: Any, weight: Any = "1", id: str | None = None) -> Any:
        """Say that this should be true if possible, and what it costs if it isn't."""
        if isinstance(arg, (list, tuple)):
            return [self.add_soft(one, weight, id) for one in arg]
        try:
            weight = Fraction(str(weight))
        except ValueError:
            refuse("weight should be a string or an integer")
        soft = _Soft(BoolSortRef(zorn.BoolSort()).cast(arg), weight, id or "")
        guarded(self._solver.prefer, soft.formula.handle, weight=weight, group=soft.group)
        self._softs.append(soft)
        goal = _Goal("assert-soft", group=soft.group)
        if goal not in self._goals:
            self._goals.append(goal)
        return OptimizeObjective(self, self._goals.index(goal), False)

    def objectives(self) -> AstVector:
        """Return the goals as terms that should be small."""
        return AstVector(map(self._cost, self._goals))

    def _cost(self, goal: _Goal) -> Any:
        if goal.term is not None:
            return -goal.term if goal.command == "maximize" else goal.term
        softs = [soft for soft in self._softs if soft.group == goal.group]
        is_whole = all(soft.weight.denominator == 1 for soft in softs)
        number = IntVal if is_whole else RealVal
        return Sum([If(soft.formula, number(0), number(soft.weight)) for soft in softs])

    def _parts(self, place: int) -> tuple[int, Fraction, int]:
        """Return how often `oo` is in an optimum, a number, and how often `epsilon`."""
        if self._answer is None or not self._answer.sat:
            refuse("there is no optimum, because the last answer isn't sat")
        optimum = self._answer.optima[place]
        if isinstance(optimum.value, float):
            return int(math.copysign(1, optimum.value)), Fraction(0), 0
        step = -1 if self._goals[place].command == "maximize" else 1
        return 0, Fraction(optimum.value), 0 if optimum.reached else step

    def _optimum(self, place: int) -> Any:
        ends, number, step = self._parts(place)
        if not ends and not step:
            return _number(number)
        part = Real("oo" if ends else "epsilon")
        part = part if ends + step > 0 else -1 * part
        return RealVal(number) + part if number else part

    def lower(self, obj: Any) -> Any:
        """Return the optimum of a goal."""
        if not isinstance(obj, OptimizeObjective):
            refuse("Expecting objective handle returned by maximize/minimize")
        return obj.lower()

    upper = lower

    def _commands(self, goal: _Goal) -> list[str]:
        """Return the commands of SMT-LIB that set a goal."""
        if goal.term is not None:
            return [f"({goal.command} {goal.term.sexpr()})"]
        name = f" :id {goal.group}" * bool(goal.group)
        softs = [soft for soft in self._softs if soft.group == goal.group]
        pairs = [(soft.formula.sexpr(), _decimal(soft.weight)) for soft in softs]
        return [f"(assert-soft {formula} :weight {weight}{name})" for formula, weight in pairs]

    def sexpr(self) -> str:
        """Return the declarations, formulas and goals in SMT-LIB."""
        named = [goal.term for goal in self._goals if goal.term is not None]
        terms = [*self.assertions(), *named, *(soft.formula for soft in self._softs)]
        lines = [*declarations(terms)]
        lines += [f"(assert {formula.sexpr()})" for formula in self.assertions()]
        # The order says which goal counts first.
        lines += [line for goal in self._goals for line in self._commands(goal)]
        return "\n".join([*lines, "(check-sat)\n"])

    def to_smt2(self) -> str:
        """Return a script in SMT-LIB that asks the same question."""
        return self.sexpr()

    def __repr__(self) -> str:
        """Return the script, as Z3 does."""
        return self.sexpr()
