#!/usr/bin/env -S uv run --script
"""Compare zorn with z3, cvc5 and bitwuzla on random scripts.

Every model and every proof is checked by zorn-check, and every unsat core by asking
another solver again without the rest. A script that shows a fault is made small and kept.
"""

from __future__ import annotations

import argparse
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Iterable
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from pathlib import Path

from formulas import THEORIES, write_script
from shrink import shrink
from solvers import JUDGES, RELEASE, ZORN, Node, Reply, ask, found_judges, parse, show, split

SECONDS = 5
# Zorn has no limit here other than the time, so "unknown" is a fault too.
UNCHECKED = ["wrong model", "wrong proof", "wrong reply"]
FAULTS = ["wrong answer", *UNCHECKED, "wrong core", "crash", "refused", "unknown"]


def with_requests(script: list[Node]) -> tuple[str, int]:
    """Ask for a model, or a proof and a core, after each question. Returns their number."""
    requests = ["(get-model)", "(get-proof)", "(get-unsat-assumptions)"]
    if [":produce-unsat-cores", "true"] in [command[1:] for command in script]:
        requests.append("(get-unsat-core)")
    lines = []
    for command in script:
        lines.append(show(command))
        lines += requests if str(command[0]).startswith("check-sat") else []
    return "\n".join(lines), len(requests)


def check_replies(script: str, replies: str) -> Counter[str]:
    """Let zorn-check go through the models and proofs, and count the kinds of wrong ones.

    Models that it can't be certain about are counted too, and proofs that zorn refuses. These
    aren't faults.
    """
    with tempfile.TemporaryDirectory() as folder:
        files = [Path(folder, "script.smt2"), Path(folder, "replies")]
        files[0].write_text(script)
        files[1].write_text(replies)
        command = [RELEASE / "zorn-check", *files]
        result = subprocess.run(command, capture_output=True, text=True, check=False)
    if result.returncode == 0:
        kinds = {"open model": " open models", "refused proof": " proofs refused"}
        before = {kind: result.stdout.split(text)[0] for kind, text in kinds.items()}
        return Counter({kind: int(text.split()[-1]) for kind, text in before.items()})
    return Counter([kind for kind in UNCHECKED if kind in result.stdout][:1] or UNCHECKED[-1:])


def core_script(script: list[Node], cores: list[list[Node]], has_names: bool) -> str:
    """Ask each question again with nothing but the assumptions in its core."""
    lines = []
    cores = cores[::-1]
    for command in script:
        match command:
            case ["assert", ["!", formula, ":named", name]] if has_names:
                lines.append(f"(define-fun {name} () Bool {show(formula)})")
                lines.append(f"(declare-fun with-{name} () Bool)")
                lines.append(f"(assert (=> with-{name} {name}))")
            case ["check-sat"] | ["check-sat-assuming", _]:
                lines.append(f"(check-sat-assuming {show(cores.pop())})")
            case _:
                lines.append(show(command))
    return "\n".join(lines)


def cores_are_right(judges: Iterable[str], script: list[Node], replies: list[list[str]]) -> bool:
    """Ask a judge that can read the script whether what is in each core is enough."""
    cores, has_names = [], any(len(reply) > 4 for reply in replies)
    for answer, _, _, assumptions, *names in replies:
        named = [f"with-{name}" for name in parse(names[0])[0]] if names else []
        cores.append([*parse(assumptions)[0], *named] if answer == "unsat" else [])
    text = core_script(script, cores, has_names)
    for name in judges:
        judge = ask(JUDGES[name], text, SECONDS)
        if "error" not in judge.text:
            pairs = zip(replies, judge.answers, strict=False)
            return all(judged != "sat" for (answer, *_), judged in pairs if answer == "unsat")
    return True


def meaning_question(model: str, clauses: list[str]) -> list[str]:
    """Ask if a clause can be false when its predicates are what the model says."""
    if not model:
        return []
    wrong = f"(assert (not (and true {' '.join(clauses)})))"
    return ["(push 1)", *map(show, parse(model)[0]), wrong, "(check-sat)", "(pop 1)"]


def meanings_script(script: list[Node], models: list[str]) -> str:
    """Ask for each model whether it fits the clauses that hold at that point."""
    lines, clauses, levels = [], [], []
    models = models[::-1]
    for command in script:
        match command:
            case ["declare-fun", *_]:
                pass  # Each model has a definition.
            case ["assert", clause]:
                clauses.append(show(clause))
            case ["push", count]:
                levels += [len(clauses)] * int(str(count))
            case ["pop", count]:
                kept = len(levels) - int(str(count))
                del clauses[min([*levels[kept:], len(clauses)]) :], levels[kept:]
            case ["check-sat"]:
                lines += meaning_question(models.pop(), clauses)
            case ["set-logic", _]:
                lines.append("(set-logic ALL)")
            case _:
                lines.append(show(command))
    return "\n".join(lines)


def meanings_are_right(judges: Iterable[str], script: list[Node], replies: list[list[str]]) -> bool:
    """Ask another solver whether the predicates of each model make all clauses true."""
    models = [model if answer == "sat" else "" for answer, model, *_ in replies]
    text = meanings_script(script, models)
    answers = [ask(JUDGES[name], text, SECONDS) for name in judges]
    return all("sat" not in judge.answers for judge in answers if "error" not in judge.text)


def compare(judges: dict[str, Reply], mine: Reply) -> Counter[str]:
    """Count on how many questions the solvers agree, and on how many they don't."""
    counts = Counter(mine.answers)
    for name, reply in judges.items():
        pairs = list(zip(mine.answers, reply.answers, strict=False))
        counts[f"as {name}"] = sum(one == other != "unknown" for one, other in pairs)
        counts["wrong answer"] += sum({one, other} == {"sat", "unsat"} for one, other in pairs)
    return counts


def num_unsupported(script: list[Node]) -> int:
    """Count the questions that zorn leaves open because it can't do something, by name."""
    lines = []
    for command in script:
        lines.append(show(command))
        if str(command[0]).startswith("check-sat"):
            lines.append("(get-info :reason-unknown)")
    return ask(ZORN, "\n".join(lines), SECONDS).text.count("isn't supported")


def examine(names: list[str], script: list[Node]) -> Counter[str]:
    """Count the answers to a script, and the faults in them."""
    text, num_requests = with_requests(script)
    mine = ask(ZORN, text, SECONDS)
    if mine.code not in (0, 1):
        return Counter(["scripts", "timeout" if mine.code is None else "crash"])
    plain = "\n".join(map(show, script))
    judges = {name: ask(JUDGES[name], plain, SECONDS) for name in names}
    judges = {name: reply for name, reply in judges.items() if "error" not in reply.text}
    # When nobody can read a script, the script is at fault.
    if not judges:
        return Counter(["scripts", "not judged"])
    size, items = 1 + num_requests, split(mine.text)
    replies = [items[start : start + size] for start in range(0, len(items), size)]
    # One line more or less than expected is an error message, and then the other solvers
    # got another question.
    if len(items) != size * sum(str(command[0]).startswith("check-sat") for command in script):
        return Counter(["scripts", "refused"])
    counts = compare(judges, mine) + Counter(["scripts"])
    if counts["unknown"]:
        counts["unsupported"] = num_unsupported(script)
        counts["unknown"] -= counts["unsupported"]
    counts.update(check_replies(text, mine.text))
    if ["set-logic", "HORN"] in script:
        counts["wrong model"] += not meanings_are_right(judges, script, replies)
    else:
        counts["wrong core"] = int(not cores_are_right(judges, script, replies))
    return counts


def faults(counts: Counter[str]) -> list[str]:
    """Name what went wrong."""
    return [fault for fault in FAULTS if counts[fault]]


def read(theories: list[str], source: Path | int) -> list[Node]:
    """Read a script from a file, or write the random one that belongs to a number."""
    if isinstance(source, Path):
        script = parse(source.read_text())
        # The questions about models and cores are added later.
        return [one for one in script if not str(one[0]).startswith(("get-", "echo", "exit"))]
    return parse("\n".join(write_script(source, theories)))


def examine_source(theories: list[str], judges: list[str], source: Path | int) -> Counter[str]:
    """Examine one script."""
    return examine(judges, read(theories, source))


def keep(folder: Path, source: Path | int, script: list[Node], judges: list[str]) -> int:
    """Make a script small for each of its faults, and write that to a file."""
    found = faults(examine(judges, script))
    folder.mkdir(parents=True, exist_ok=True)
    for fault in found:
        small = shrink(
            script, lambda smaller, fault=fault: fault in faults(examine(judges, smaller))
        )
        name = source.stem if isinstance(source, Path) else source
        path = folder / f"{fault.replace(' ', '-')}-{name}.smt2"
        path.write_text("\n".join(map(show, small)) + "\n")
        print(f"{fault}: {path}", flush=True)
    return len(found)


def examine_all(options: argparse.Namespace, judges: list[str]) -> Counter[str]:
    """Examine every script, and keep those with a fault."""
    theories, total, num_faults = options.theories.split(","), Counter(), 0
    sources = options.files or range(options.seed, options.seed + options.count)
    pool = ProcessPoolExecutor(options.jobs)
    results = pool.map(partial(examine_source, theories, judges), sources, chunksize=10)
    for source, counts in zip(sources, results, strict=True):
        total += counts
        if faults(counts):
            num_faults += keep(options.keep, source, read(theories, source), judges)
        # These have to be mended first, and others often have the same cause.
        if num_faults >= 3:
            break
    pool.shutdown(cancel_futures=True)
    return total


def main() -> None:
    """Compare as many scripts as asked for, and print the counts."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="*", type=Path, help="scripts, instead of random ones")
    parser.add_argument("--count", type=int, default=1000)
    parser.add_argument("--seed", type=int, default=0, help="the first seed")
    parser.add_argument("--theories", default=",".join(THEORIES), help="such as bv,horn")
    parser.add_argument("--option", action="append", default=[], help="for zorn, like threads=3")
    parser.add_argument("--jobs", type=int, default=5)
    parser.add_argument("--keep", type=Path, default=RELEASE.parent / "fuzz")
    options = parser.parse_args()
    ZORN.extend(options.option)
    judges = found_judges()
    if not judges:
        sys.exit("none of the other solvers is on the PATH")
    total = examine_all(options, judges)
    print(", ".join(f"{count} {name}" for name, count in total.items()))
    sys.exit(bool(faults(total)))


if __name__ == "__main__":
    main()
