# Zorn

An SMT solver in pure Rust: give it formulas, and it finds values that make them true, or shows that
there are none. The name is Z for [Z3](https://github.com/Z3Prover/z3), and Zorn's lemma, because a
solver learns lemmas.

It reads [SMT-LIB](https://smt-lib.org) from a file, or from standard input with `-in`, and takes the
options of `z3`. Which number below 100 has a square of 49?

```smt2
(declare-const x (_ BitVec 32))
(assert (= (bvmul x x) #x00000031))
(assert (bvult x #x00000064))
(check-sat)
(get-value (x))
```

```sh
$ cargo run --release --bin zorn -- square.smt2
sat
((x #x00000007))
```

`zorn formula.cnf` solves a formula in the DIMACS format, and `-proof:FILE` writes an LRAT proof for
it. `zorn -h` lists the options.

## Use it from Python

```python
from zorn import BitVec, Solver

x = BitVec("x", 32)
solver = Solver(seconds=2)
solver.add(x * x == 49, x.ult(100))
answer = solver.check()
if answer.sat:
    print(answer.model[x])  # 7
```

`uv run python square.py` runs this here, and `uv build --wheel` makes a package for Python 3.11 and
later.

Operators build terms. For bit-vectors `<`, `>>`, `/` and `%` are refused, because they don't say
whether numbers have a sign: `x.ult(y)` compares without one, and `x.slt(y)` with one. `Int("n")` and
`Real("r")` have no such doubt, so `n < r / 3` is fine. In a model they are an `int` and a `Fraction`.
Beside those a Python `float` is refused, because it isn't exact.

`Float("x", 64)` is a floating-point number. `+`, `-`, `*`, `/` and `<` work as they do in Python, and
in a model it is a `float`:

```python
from zorn import Float, Solver

x = Float("x", 64)
solver = Solver()
solver.add(x + 0.1 == 0.3, x != 0.2)
print(solver.check().model[x])  # 0.19999999999999998
```

`==` asks for the same value, so NaN equals itself and 0 isn't -0; `x.same_number(y)` compares as
Python does. A number that the format can't hold is refused, and `FloatVal(0.1, 32)` rounds it.

`with solver.scope():` takes back what was added inside. Ctrl-C stops a question, and so does
`solver.cancel()` in another thread.

`memory[i]` reads from an array and `memory.store(i, x)` writes to it. `parse(text)` reads formulas
from SMT-LIB. `ForAll([x, y], formula)` and `Exists(x, formula)` speak of all values of constants,
and `patterns=[f(x)]` says which terms to look for. `help(zorn)` explains the rest.

A `Datatype` has constructors, and values that are built by them:

```python
from zorn import Const, Datatype, IntSort, Solver

lists = Datatype("List", {"nil": {}, "cons": {"head": IntSort(), "tail": "List"}})
x = Const("x", lists.sort)
solver = Solver()
solver.add(lists.is_cons(x), lists.head(x) == 3, lists.tail(x) == lists.nil)
print(solver.check().model[x])  # cons(3, nil)
```

`Datatype("Color", ["red", "green"])` has two values, and `Datatype.together` declares datatypes that
are about each other. In a model, `value.constructor` is a name and `value["head"]` a field.

A goal asks for the best model instead of any model:

```python
from zorn import Int, Solver

x, y = Int("x"), Int("y")
solver = Solver()
solver.add(x + y <= 10, x <= 7, y >= 1)
solver.maximize(2 * x + y)
solver.prefer(y > 5, weight=3)
answer = solver.check()
print(answer.model[x], [optimum.value for optimum in answer.optima])  # 7 [17, 3]
```

The first goal counts most. `priority="box"` looks at each goal alone, and with `priority="pareto"`
every `check()` gives another good compromise, until there are no more. `prefer` says what should be
true if possible, and its optimum is the weight of what isn't. The optimum of a goal without an end
is `math.inf`. If a real number only comes close to its optimum, as for `r < 5`, then `reached` is
false.

With `horn=True`, the formulas are Horn clauses about unknown predicates. They can say what a
program with loops or recursive functions does, and what must not happen. This loop adds 1 to `x` and
takes 1 from `y` until `x` is 10. Is `y` 0 then?

```python
from zorn import And, BoolSort, ForAll, Function, Implies, Int, IntSort, Solver, simplify

x, y = Int("x"), Int("y")
loop = Function("loop", IntSort(), IntSort(), BoolSort())
solver = Solver(horn=True)
solver.add(loop(0, 10))
solver.add(ForAll([x, y], Implies(And(loop(x, y), x < 10), loop(x + 1, y - 1))))
solver.add(ForAll([x, y], Implies(And(loop(x, y), x >= 10), y == 0)))
invariant = solver.check().invariants()[loop]
print(simplify(invariant(5, 5)), simplify(invariant(5, 4)))  # true false
```

The answer is `sat`, and `invariants()` has a definition for each predicate, which together make all
clauses true. When there are none, it is `unsat`, and `instances` has the steps to the contradiction.

### Use a program that was written for Z3

Change its import from `from z3 import *` to:

```python
from zorn.z3 import *

x, y = BitVecs("x y", 32)
solve(x + y == 2, x > 0, y > 0)  # [x = 1, y = 1]
```

Here `<`, `/` and `%` read numbers with a sign, as they do in Z3. Names and printed terms are Z3's
as well. The values in a model, its order and the form of a simplified term can be different. What
Zorn can't do yet, such as powers and tactics, isn't there or raises a `Z3Exception`.

## What it can do

Formulas about truth values, fixed-width integers (bit-vectors), integers, reals, floating-point
numbers, arrays, datatypes and unknown functions, with `push`, `pop`, assumptions, models, unsat
cores, proofs, and limits on steps, time and memory. `forall` and `exists` work for all of these but
floating-point numbers.

After `(set-logic HORN)`, `check-sat` looks for definitions of the unknown predicates that make all
clauses true, and `(get-model)` prints them. This is how programs with loops and recursive functions
are checked. There are no values of terms, unsat cores, assumptions or goals for these questions.

`maximize`, `minimize` and `assert-soft` set goals, and `(get-objectives)` prints how far they got. The
option `:opt.priority` is `lex`, `box` or `pareto`, as in Z3. If a goal has no end, those after it are
about models in which it's at least 2^40.

- An array can hold other arrays, but they can't be its indices yet.
- Unknown integers and reals can't be multiplied or divided by each other.
- Floating-point numbers can't be turned into reals or back unless they are known, and arrays of them
  can't be compared.
- Datatypes can't have floating-point numbers or arrays of themselves in them.
- For some questions with quantifiers there is no way to know when to stop, so set a limit. A model
  says how many elements each declared sort has, in a comment.

Anything else is refused by name, with the file and the line, and the answer is `unknown`. The same
goes for limits: `(get-info :reason-unknown)` tells which one it was. Every model is checked against
the formulas as you wrote them before the answer is `sat`.

## Check an answer

After `unsat`, `(get-proof)` prints a proof in the
[Alethe](https://verit.gitlabpages.uliege.be/alethe/specification.pdf) format. The few rules that
Zorn adds to it are described in [zorn-proof](crates/zorn-proof/src/lib.rs). One of them isn't
proved: that a circuit on bit-vectors does what an operator on floating-point numbers should do. The
checker tries each of these steps with exact numbers, for hundreds of values.

A second program goes through the proofs and models that `zorn` printed for a script, and works out
each one:

```sh
$ zorn script.smt2 > replies
$ zorn-check script.smt2 replies
2 sat, 3 unsat, 0 unknown
2 right models, 3 right proofs, 0 proofs refused by zorn
```

An answer counts as checked only if the script asks for a model or a proof after it.

## Work on it

You need [Rust](https://rustup.rs), [uv](https://docs.astral.sh/uv/) and
[pre-commit](https://pre-commit.com). Then:

```sh
pre-commit install
./check
```

| Crate | What is in it |
| --- | --- |
| `zorn-term` | terms, sorts, exact numbers, and the value of a term in a model |
| `zorn-smtlib` | reading and printing SMT-LIB |
| `zorn-rewrite` | simplifying terms with a table of rules |
| `zorn-sat` | the search: a SAT solver that theories can take part in |
| `zorn-bv` | circuits for truth values and bit-vectors |
| `zorn-euf` | equality and unknown functions |
| `zorn-arith` | sums of integers and reals, with bounds |
| `zorn-fp` | floating-point numbers, which become bit-vectors |
| `zorn-array` | lemmas for functions and arrays, added when a model needs them |
| `zorn-data` | lemmas for datatypes, and their values in a model |
| `zorn-proof` | proofs: a simpler way to clauses, with a reason for each |
| `zorn-solver` | sessions that bring all of these together |
| `zorn-opt` | the best model: goals, and formulas that should be true if possible |
| `zorn-horn` | Horn clauses: what unknown predicates, such as loop invariants, have to mean |
| `zorn-check` | checks models and proofs, with no code from the search |
| `zorn-cli` | the `zorn` command |
| `zorn-py` | the compiled half of the Python package |

No theory knows another, and nothing compiles or links C, apart from what the Python package needs.
[A test](tests/test_crates.py) sees to that.

### Add a rewrite rule

Add a line to the table in [rules.rs](crates/zorn-rewrite/src/rules.rs), with a name, a pattern, a
result, and a condition that can stay empty:

```rust
("bvand-same", "(bvand x x)", "x", ""),
```

`cargo test -p zorn-rewrite` tries it on every input at small widths. It fails if the rule is wrong,
or if it never applies.

### Add a theory

1. Make a crate for it that depends on `zorn-term` and `zorn-sat`, and on no other theory.
2. Implement [`Theory`](crates/zorn-sat/src/theory.rs). The search tells it which literals become
   true and which are taken back. It says what follows from them, and why.
   [`zorn-euf`](crates/zorn-euf/src/classes.rs) shows how. If the theory can only judge a finished
   model, let it return lemmas instead, as [`zorn-array`](crates/zorn-array/src/arrays.rs) does.
3. In [engine.rs](crates/zorn-solver/src/engine.rs), `meet` decides which terms go to which theory,
   and `model` collects the values.
4. Compare it with the slowest and simplest version that you can write, on random formulas, as
   [`zorn-euf`](crates/zorn-euf/tests/random.rs) does.
5. Add its sorts and operations to `THEORIES` in [formulas.py](tools/formulas.py), and compare Zorn
   with other solvers.

### Add a Python function

1. Write it in [build.rs](crates/zorn-py/src/build.rs), like the ones there. The comment above it
   becomes its documentation.
2. Name it in the list in [lib.rs](crates/zorn-py/src/lib.rs), with its types in
   [_native.pyi](python/zorn/_native.pyi), and in [\_\_init\_\_.py](python/zorn/__init__.py). A test
   fails if one of them is forgotten.
3. Try it in [test_terms.py](tests/test_terms.py). `uv run pytest` builds the package again when the
   Rust has changed.

### Compare with other solvers

You need at least one of `z3`, `cvc5` and `bitwuzla` on the `PATH`:

```sh
cargo build --release
tools/fuzz.py --count 1000
```

It writes random scripts, and compares the answers of all solvers. `zorn-check` checks the models and
the proofs, and another solver the unsat cores. A script that shows a fault is made small and kept
in `target/fuzz`. Give it files, and it examines these instead.

`tools/bench.py` measures how many files of SMT-LIB each solver answers in ten seconds. The
lists in `bench/sample` say which files, and `tools/bench.py --help` where to get them:

```sh
tools/bench.py run zorn zorn.jsonl QF_BV QF_UF --files ~/smt-lib
tools/bench.py table zorn.jsonl
```

`cargo bench` times the small parts: reading, rewriting, circuits, the search and one more question
in a session. Run it before and after a change to one of them.

## Licence

[Apache-2.0 WITH LLVM-exception](LICENSE). Zorn continues
[OxiZ](https://github.com/cool-japan/oxiz), whose history is in this repository. [NOTICE](NOTICE)
names the parts that come from other projects.
