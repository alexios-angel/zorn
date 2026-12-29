"""What the package promises to its users."""

import ast
import re
import textwrap
from pathlib import Path

import zorn
from zorn import _native

ROOT = Path(__file__).resolve().parent.parent


def test_the_stub_names_everything():
    stub = ast.parse((ROOT / "python/zorn/_native.pyi").read_text())
    classes = {node.name: node for node in stub.body if isinstance(node, ast.ClassDef)}
    functions = {node.name for node in stub.body if isinstance(node, ast.FunctionDef)}
    assert classes.keys() | functions == {name for name in vars(_native) if name[0] != "_"}
    for name, node in classes.items():
        written = {member.name for member in node.body if isinstance(member, ast.FunctionDef)}
        # Every class has some of these, and an operator brings its mirror image.
        ignored = {*vars(object), "__module__", *(f"__r{member[2:]}" for member in written)}
        assert vars(getattr(_native, name)).keys() - ignored == written - ignored, name


def test_everything_is_exported_and_explained():
    names = {name for name in vars(_native) if name[0] != "_"}
    assert set(zorn.__all__) == (names - {"declare_datatypes"}) | {
        *("Data", "Datatype", "Definition", "Table"),
        *("RNA", "RNE", "RTN", "RTP", "RTZ"),
    }
    for name in zorn.__all__:
        assert getattr(zorn, name).__doc__, name


def is_as_shown(line, shown):
    """Which of many right models comes first depends on the build."""
    if shown.startswith("for example "):
        return re.fullmatch(r"\d+ \d+", line)
    return line == shown


def test_the_examples_run(capsys):
    readme = (ROOT / "README.md").read_text()
    examples = re.findall(r"```python\n(.*?)```", readme, re.DOTALL)
    for example in [textwrap.dedent(str(zorn.__doc__).split("\n\n", 1)[1]), *examples]:
        exec(example, {})
        expected = re.findall(r"(?:print|solve)\(.*#\s*(.*)", example)
        printed = capsys.readouterr().out.split("\n")[:-1]
        assert expected and len(printed) == len(expected), printed
        assert all(map(is_as_shown, printed, expected)), printed
