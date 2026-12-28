"""The rules for crates: which ones may know each other, and no C."""

import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# Which other crates of Zorn each one may use. A new arrow has to be added here.
USES = {
    "zorn-budget": "",
    "zorn-algebra": "budget",
    "zorn-term": "algebra",
    "zorn-sat": "budget",
    "zorn-smtlib": "term",
    "zorn-rewrite": "term",
    "zorn-arith": "sat term",
    "zorn-array": "term",
    "zorn-bv": "sat term",
    "zorn-data": "term",
    "zorn-euf": "sat term",
    "zorn-fp": "rewrite term",
    "zorn-quant": "term",
    "zorn-proof": "arith rewrite sat smtlib term",
    "zorn-opt": "sat solver term",
    "zorn-horn": "rewrite sat solver term",
    "zorn-solver": "arith array bv data euf fp proof quant rewrite sat term",
    "zorn-check": "proof rewrite smtlib term",
    "zorn-cli": "horn opt sat smtlib solver term",
    "zorn-py": "horn opt rewrite smtlib solver term",
}
THEORIES = ["zorn-arith", "zorn-array", "zorn-bv", "zorn-data", "zorn-euf", "zorn-fp", "zorn-quant"]

# Crates that run a program while they are built, and what it does. It has to be read before
# a crate is added here.
BUILD_SCRIPTS = {
    "num-traits": "asks the compiler what it can do",
    # These come with the macros of logos and clap.
    "proc-macro2": "tries out whether the compiler takes some lines of Rust",
    "quote": "asks the compiler for its version",
    # These only come with criterion, for benchmarks.
    "crunchy": "writes a macro",
    "serde": "writes a module, and asks the compiler for its version",
    "serde_core": "writes a module, and asks the compiler for its version",
    "serde_json": "writes a module",
    "zerocopy": "asks the compiler for its version",
    "zmij": "asks the compiler for its version",
}
C_BUILDERS = {"autotools", "bindgen", "cc", "cmake", "cxx-build", "nasm-rs", "pkg-config", "vcpkg"}


def metadata():
    command = ["cargo", "metadata", "--locked", "--format-version", "1"]
    return json.loads(subprocess.run(command, cwd=ROOT, check=True, stdout=subprocess.PIPE).stdout)


def users_of_c(data):
    """The crates that could bring in C, apart from PyO3 and what it needs."""
    nodes = {node["id"]: node["deps"] for node in data["resolve"]["nodes"]}
    todo = [package["id"] for package in data["packages"] if package["source"] is None]
    found, seen = set(), set()
    while todo:
        crate = todo.pop()
        if crate not in seen:
            seen.add(crate)
            todo += [dep["pkg"] for dep in nodes[crate] if dep["name"] != "pyo3"]
    for package in data["packages"]:
        has_script = any("custom-build" in target["kind"] for target in package["targets"])
        is_unread = has_script and package["name"] not in BUILD_SCRIPTS
        is_c = package["links"] or package["name"] in C_BUILDERS
        if package["id"] in seen and (is_c or is_unread):
            found.add(package["name"])
    return found


def test_nothing_builds_or_links_c():
    assert users_of_c(metadata()) == set()


def test_a_crate_with_c_is_noticed():
    links, builds, unread = (metadata() for _ in range(3))
    for data, change in [(links, {"links": "z"}), (builds, {"name": "cc"})]:
        next(p for p in data["packages"] if p["name"] == "hashbrown").update(change)
        assert users_of_c(data)
    package = next(p for p in unread["packages"] if p["name"] == "hashbrown")
    package["targets"].append({"kind": ["custom-build"]})
    assert users_of_c(unread) == {"hashbrown"}


def test_only_the_python_crate_uses_pyo3():
    own = [package for package in metadata()["packages"] if package["source"] is None]
    users = [p["name"] for p in own if any(d["name"] == "pyo3" for d in p["dependencies"])]
    assert users == ["zorn-py"]


def test_crates_use_only_what_they_may():
    for package in metadata()["packages"]:
        if package["source"] is None:
            uses = {
                dependency["name"].removeprefix("zorn-")
                for dependency in package["dependencies"]
                if dependency["name"].startswith("zorn-") and dependency["kind"] != "dev"
            }
            assert uses == set(USES[package["name"]].split()), package["name"]


def test_no_theory_knows_another():
    assert all(set(USES[theory].split()) <= {"rewrite", "sat", "term"} for theory in THEORIES)
