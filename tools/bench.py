#!/usr/bin/env python3
"""Measure solvers on the fixed samples of SMT-LIB files, and compare them.

The lists in bench/sample say which files. Unpack the archives of SMT-LIB 2026
(https://zenodo.org/records/24841428 and /24842360) into one folder to get them.

    tools/bench.py run zorn zorn.jsonl QF_BV QF_UF --files ~/smt-lib
    tools/bench.py run z3 z3.jsonl QF_BV QF_UF --files ~/smt-lib
    tools/bench.py table zorn.jsonl z3.jsonl

Every solver gets the same time and the same address space, but for Eldarica the limit
is on its heap: it reserves many times the addresses that it uses. A file counts as
solved when all of its questions are answered in time. PAR-2 is the mean time, where a
file that isn't solved counts as twice the limit.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import resource
import subprocess
import tempfile
import threading
import time
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LETTERS = {"sat": "s", "unsat": "u", "unknown": "?"}
# These limits are part of the measurement. Results with others can't be compared.
SECONDS, MEGABYTES, JOBS = 10, 600, 5
COMMANDS = {
    "zorn": [str(ROOT / "target/release/zorn")],
    "z3": ["z3"],
    "cvc5": ["cvc5", "--incremental", "--produce-models"],
    "bitwuzla": ["bitwuzla"],
    "golem": ["golem", "-l"],
    "eldarica": ["eldarica", f"-Xmx{MEGABYTES}m"],
}
QUESTION = re.compile(rb"^\s*\((?:check-sat|set-info\s+:status\s+(\w+))", re.MULTILINE)


def expected_answers(path: Path) -> str:
    """One letter for each question of a file: the answer that it notes, or "?"."""
    letters, noted = [], "?"
    with path.open("rb") as lines:
        found = [match for line in lines for match in QUESTION.finditer(line)]
    for match in found:
        if match[1]:
            noted = LETTERS.get(match[1].decode(), "?")
            continue
        letters.append(noted)
        noted = "?"
    return "".join(letters)


def limit_memory() -> None:
    """Runs in the new process, before the solver starts."""
    resource.setrlimit(resource.RLIMIT_AS, (MEGABYTES << 20, MEGABYTES << 20))


def command(solver: str, path: Path, logic: str) -> list[str]:
    """How to start a solver. Golem has to know which kind of numbers it will read, and cvc5
    solves more files with quantifiers when it is told not to give up early."""
    extra = []
    if solver == "golem":
        extra = ["QF_LRA" if "LRA" in logic else "QF_LIA"]
    elif solver == "cvc5" and not logic.startswith("QF_"):
        extra = ["--full-saturate-quant"]
    return [*COMMANDS[solver], *extra, str(path)]


def execute(solver: str, path: Path, logic: str) -> tuple[list[str], int, float, int]:
    """The lines that a solver prints, its exit code, its seconds and its megabytes."""
    with tempfile.TemporaryFile() as out:
        start = time.monotonic()
        process = subprocess.Popen(
            command(solver, path, logic),
            stdout=out,
            stderr=subprocess.STDOUT,
            stdin=subprocess.DEVNULL,
            preexec_fn=None if solver == "eldarica" else limit_memory,
        )
        timer = threading.Timer(SECONDS, process.kill)
        timer.start()
        _, status, usage = os.wait4(process.pid, 0)
        timer.cancel()
        process.returncode = os.waitstatus_to_exitcode(status)
        seconds = time.monotonic() - start
        out.seek(0)
        lines = out.read().decode(errors="replace").splitlines()
    return lines, process.returncode, seconds, usage.ru_maxrss // 1024


def outcome(answers: str, expected: str, code: int, *, is_late: bool) -> str:
    """What became of a file, in one word."""
    if is_late:
        return "timeout"
    if len(answers) < len(expected):
        return "crash" if code < 0 or code >= 101 else "error"
    return "unknown" if "?" in answers else "solved"


def measure(solver: str, folder: Path, name: str) -> dict[str, object]:
    """Run a solver on one file."""
    expected = expected_answers(folder / name)
    lines, code, seconds, megabytes = execute(solver, folder / name, name.split("/")[1])
    answers = "".join(LETTERS[line.strip()] for line in lines if line.strip() in LETTERS)
    pairs = zip(answers, expected, strict=False)
    return {
        "file": name,
        "solver": solver,
        "result": outcome(answers, expected, code, is_late=seconds >= SECONDS and code == -9),
        "answers": answers,
        "expected": expected,
        "wrong": sum(mine != noted and "?" not in (mine, noted) for mine, noted in pairs),
        "seconds": round(seconds, 3),
        "peak_mb": megabytes,
        "note": " ".join(line for line in lines if line.strip() not in LETTERS)[:300],
    }


def run(options: argparse.Namespace) -> None:
    """Measure one solver, and write a line of JSON for each file."""
    lists = [ROOT / f"bench/sample/{logic}.txt" for logic in options.logics]
    names = [name for path in lists for name in path.read_text().splitlines() if name]
    with ThreadPoolExecutor(JOBS) as pool, options.results.open("w") as out:
        for row in pool.map(lambda name: measure(options.solver, options.files, name), names):
            out.write(json.dumps(row) + "\n")
            out.flush()


def cells(rows: list[dict]) -> str:
    """The columns of one solver for one logic."""
    solved = [row["seconds"] for row in rows if row["result"] == "solved"]
    asked = sum(len(row["expected"]) for row in rows)
    answered = sum(len(row["answers"].replace("?", "")) for row in rows)
    par2 = (sum(solved) + 2 * SECONDS * (len(rows) - len(solved))) / max(1, len(rows))
    peak = max((row["peak_mb"] for row in rows), default=0)
    wrong = sum(row["wrong"] for row in rows)
    return f"{len(solved):>7}{answered:>7}/{asked:<6}{par2:>6.2f}{peak:>6}{wrong:>7}"


def table(options: argparse.Namespace) -> None:
    """Print a line for each logic."""
    groups: dict[str, dict[str, list[dict]]] = defaultdict(lambda: defaultdict(list))
    solvers: dict[str, None] = {}
    for row in (json.loads(line) for path in options.results for line in path.open()):
        kind, logic = row["file"].split("/")[:2]
        name = {"incremental": "sessions ", "HORN": "HORN "}.get(kind, "") + logic
        groups[name][row["solver"]].append(row)
        solvers[row["solver"]] = None
    print(f"{'':20}{'':>6}" + "".join(f"{name:>39}" for name in solvers))
    head = f"{'solved':>7}{'questions':>14}{'PAR-2':>6}{'MB':>6}{'wrong':>6}"
    print(f"{'':20}{'files':>6}" + head * len(solvers))
    for logic in sorted(groups, key=lambda name: (name.startswith("sessions"), name)):
        rows = groups[logic]
        files = max(map(len, rows.values()))
        print(f"{logic:20}{files:>6}" + "".join(cells(rows[name]) for name in solvers))


def main() -> None:
    """Read the command line."""
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    actions = parser.add_subparsers(required=True)
    runs = actions.add_parser("run", help="measure one solver")
    runs.add_argument("solver", choices=COMMANDS)
    runs.add_argument("results", type=Path)
    runs.add_argument("logics", nargs="+", help="names of lists in bench/sample")
    runs.add_argument("--files", type=Path, required=True, help="the folder with the archives")
    runs.set_defaults(action=run)
    tables = actions.add_parser("table", help="compare results")
    tables.add_argument("results", type=Path, nargs="+")
    tables.set_defaults(action=table)
    options = parser.parse_args()
    options.action(options)


if __name__ == "__main__":
    main()
