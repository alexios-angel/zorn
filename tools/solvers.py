"""Asking Zorn and other solvers, and reading what they reply."""

from __future__ import annotations

import re
import shutil
import subprocess
from pathlib import Path
from typing import NamedTuple

RELEASE = Path(__file__).resolve().parent.parent / "target/release"
ZORN = [str(RELEASE / "zorn"), "-in"]
JUDGES = {
    "z3": ["z3", "-in"],
    "cvc5": ["cvc5", "--incremental", "--arrays-exp", "--fp-exp", "--lang=smt2", "/dev/stdin"],
    "bitwuzla": ["bitwuzla"],
}
TOKEN = re.compile(r';[^\n]*|"(?:[^"]|"")*"|\|[^|]*\||[()]|[^\s()"|;]+')

Node = str | list["Node"]


class Reply(NamedTuple):
    """What a solver printed."""

    text: str
    # None when it was stopped because it took too long.
    code: int | None

    @property
    def answers(self) -> list[str]:
        """The answers to its questions."""
        return re.findall(r"^(sat|unsat|unknown)$", self.text, re.M)


def ask(command: list[str], script: str, seconds: float) -> Reply:
    """Run a solver on a script."""
    try:
        done = subprocess.run(
            command, input=script.encode(), capture_output=True, timeout=seconds, check=False
        )
    except subprocess.TimeoutExpired as late:
        return Reply((late.stdout or b"").decode(errors="replace"), None)
    return Reply((done.stdout + done.stderr).decode(errors="replace"), done.returncode)


def found_judges() -> list[str]:
    """Name the other solvers that are on the PATH."""
    return [name for name in JUDGES if shutil.which(name)]


def parse(text: str) -> list[Node]:
    """Read the lists and words of a script or a reply."""
    open_lists: list[list[Node]] = [[]]
    for token in TOKEN.findall(text):
        if token == "(":
            open_lists.append([])
        elif token == ")":
            done = open_lists.pop()
            open_lists[-1].append(done)
        elif not token.startswith(";"):
            open_lists[-1].append(token)
    return open_lists[0]


def split(text: str) -> list[str]:
    """Cut a reply into its outermost lists and words. A long proof stays one piece of text."""
    items, depth, start = [], 0, 0
    for token in TOKEN.finditer(text):
        word = token[0]
        if word.startswith(";"):
            continue
        if depth == 0:
            start = token.start()
        depth += (word == "(") - (word == ")")
        if depth == 0:
            items.append(text[start : token.end()])
    return items


def show(node: Node) -> str:
    """Write a list or a word."""
    return node if isinstance(node, str) else f"({' '.join(map(show, node))})"
