"""The benchmark tool counts what it should."""

from pathlib import Path

import pytest

import bench


def test_the_noted_answer_belongs_to_the_next_question(tmp_path: Path) -> None:
    script = tmp_path / "script.smt2"
    script.write_text(
        "(set-info :status sat)\n(check-sat)\n(check-sat)\n"
        "(set-info :status unsat)\n(check-sat-assuming (p))\n"
    )
    assert bench.expected_answers(script) == "s?u"


@pytest.mark.parametrize(
    ("answers", "code", "is_late", "word"),
    [
        ("su", 0, False, "solved"),
        ("s?", 0, False, "unknown"),
        ("s", 1, False, "error"),
        ("s", -6, False, "crash"),
        ("s", 101, False, "crash"),
        ("su", -9, True, "timeout"),
    ],
)
def test_one_missing_answer_spoils_a_file(
    answers: str, code: int, is_late: bool, word: str
) -> None:
    assert bench.outcome(answers, "su", code, is_late=is_late) == word


@pytest.mark.parametrize(("logic", "is_thorough"), [("UF", True), ("QF_UF", False)])
def test_cvc5_searches_thoroughly_for_quantifiers(logic: str, is_thorough: bool) -> None:
    command = bench.command("cvc5", Path("a.smt2"), logic)
    assert ("--full-saturate-quant" in command) == is_thorough


def test_a_file_that_is_not_solved_counts_twice_the_limit() -> None:
    row = {"answers": "s", "expected": "s", "peak_mb": 7, "wrong": 0}
    solved, late = row | {"result": "solved", "seconds": 2}, row | {"result": "timeout"}
    assert bench.cells([solved, late]).split() == ["1", "2/2", "11.00", "7", "0"]
