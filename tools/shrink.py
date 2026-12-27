"""Making a script smaller while it still shows a fault."""

from __future__ import annotations

import time
from collections.abc import Callable, Iterator

from solvers import Node, show

Script = list[Node]
Test = Callable[[Script], bool]


def shrink(script: Script, is_faulty: Test, seconds: float = 60) -> Script:
    """Remove commands and parts of terms, as long as the fault stays."""
    deadline = time.monotonic() + seconds
    size = len(script)
    while size > 1:
        size //= 2
        script = take(script, lambda now, size=size: without_groups(now, size), is_faulty, deadline)
    before = None
    while script != before and time.monotonic() < deadline:
        before = script
        script = take(script, with_smaller_terms, is_faulty, deadline)
        script = take(script, lambda now: without_groups(now, 1), is_faulty, deadline)
    return script


def take(
    script: Script,
    variants: Callable[[Script], Iterator[Script]],
    is_faulty: Test,
    deadline: float,
) -> Script:
    """Go to the first variant that is faulty too, again and again."""
    while time.monotonic() < deadline:
        found = next((smaller for smaller in variants(script) if is_faulty(smaller)), None)
        if found is None:
            break
        script = found
    return script


def without_groups(script: Script, size: int) -> Iterator[Script]:
    """Leave out some commands in a row, the last ones first."""
    for start in reversed(range(0, len(script), size)):
        yield script[:start] + script[start + size :]


def with_smaller_terms(script: Script) -> Iterator[Script]:
    """Put a part of a term, or a truth value, in its place."""
    for place, command in enumerate(script):
        if command[0] not in ("assert", "define-fun", "check-sat-assuming"):
            continue
        for smaller in smaller_terms(command[-1]):
            yield [*script[:place], [*command[:-1], smaller], *script[place + 1 :]]


def smaller_terms(node: Node) -> Iterator[Node]:
    """Give smaller terms, the smallest first."""
    if isinstance(node, str):
        return
    for part in ("true", "false", *sorted(node[1:], key=lambda part: len(show(part)))):
        yield part
    for place, part in enumerate(node):
        for smaller in smaller_terms(part):
            yield [*node[:place], smaller, *node[place + 1 :]]
