<h1 align="center">
  <picture>
    <source media="(prefers-reduced-motion: reduce)" srcset="docs/banner.png">
    <img src="docs/banner.gif" width="100%" alt="Zorn: finds the input that breaks your claim, or proves that there is none. A mountain is all pairs with low &lt;= high. With mid = (low + high) / 2 its right half breaks, and with low + (high - low) / 2 no pair does.">
  </picture>
</h1>

**Ask whether something can go wrong. Zorn finds the input that does it, or proves that there is none.**

[![Release](https://img.shields.io/github/v/release/alexios-angel/zorn?color=2dd4bf&label=release)](https://github.com/alexios-angel/zorn/releases/latest)
[![Python 3.11 or later](https://img.shields.io/badge/Python-3.11%2B-2dd4bf)](#try-it)
[![Rust 1.95 or later](https://img.shields.io/badge/Rust-1.95%2B-f472b6)](#try-it)
[![No C or C++ in the solver](https://img.shields.io/badge/C%20and%20C%2B%2B-none-64748b)](#under-the-hood)
[![Licence: Apache-2.0 WITH LLVM-exception](https://img.shields.io/badge/licence-Apache--2.0%20WITH%20LLVM--exception-818cf8)](LICENSE)

A test tries one input. Zorn thinks about all of them at once. That helps where a rare mistake is expensive: in
arithmetic that can overflow, in compilers and drivers, in rules about who may do what. Zorn is an SMT solver in
pure Rust, for Python and for the command line. You can [try it in a minute](#try-it), and you don't have to know yet
what an SMT solver is.

[New here?](#new-here) · [Try it](#try-it) · [Take a tour](#take-a-tour) · [Under the hood](#under-the-hood) ·
[Why believe it?](#why-believe-it) · [How it compares](#how-it-compares) · [Not yet](#not-yet) · [Hack on it](#hack-on-it)

## A bug that hid for nine years

In 2006, Joshua Bloch
[wrote](https://research.google/blog/extra-extra-read-all-about-it-nearly-all-binary-searches-and-mergesorts-are-broken/)
that his binary search in Java's own library was broken, and that the bug had been "lying in wait for
nine years or so". This is the line:

```java
int mid = (low + high) / 2;
```

Looks fine, doesn't it? Ask Zorn whether the middle can end up outside of `low` to `high`. Then ask
the same about the line that Bloch recommends instead:

```python
from zorn import And, BitVec, Not, Solver

low, high = BitVec("low", 32), BitVec("high", 32)


def break_it(middle):
    solver = Solver()
    solver.add(low.sge(0), low.sle(high))  # what the caller promises
    solver.add(Not(And(low.sle(middle), middle.sle(high))))  # what must never happen
    return solver.check()


answer = break_it((low + high).sdiv(2))
print(answer.model[low], answer.model[high])  # for example 1073741825 1073741826
print(break_it(low + (high - low).sdiv(2)))  # unsat
```

The first line breaks. Those two numbers add up to more than an `int` can hold, so the sum wraps
around, and the middle of two large numbers is -1,073,741,822.

It isn't even a rare case. The mountain in the picture is all the pairs that a caller may pass, and half of
them break that line. But you only get there with an array of about a billion elements, so it took nine years
until it broke somebody's program.

The second line doesn't break, and `unsat` is a strong word: there is no such input. Tests can only try some.
This holds for all 2,305,843,010,287,435,776 pairs with `low <= high`, and Zorn knows it after about a hundredth
of a second.

## New here?

An SMT solver answers one question: *can all of this be true at once?* You write down facts about
things that you don't know yet. It says one of three words:

| Answer | What it means |
| --- | --- |
| `sat` | Yes, and here are values that do it. |
| `unsat` | No, whatever the values are. You can have a proof. |
| `unknown` | It ran into a limit, or into something that it can't do. It tells you which. |

So if you want to know that something always works, ask for the opposite. Describe the bug, and let
Zorn look for it. `sat` hands you a failing test. `unsat` means that the bug can't happen.

People use solvers like this to check compilers and drivers, to find security holes, to see whether a
cloud permission lets in more people than it should, and to win at puzzles. This one is from 1924.
Each letter is a different digit, and SEND + MORE = MONEY:

```python
from zorn import And, Distinct, Int, Solver

S, E, N, D, M, O, R, Y = letters = [Int(name) for name in "SENDMORY"]


def number(*digits):
    value = 0
    for digit in digits:
        value = 10 * value + digit
    return value


solver = Solver()
solver.add(Distinct(*letters), S > 0, M > 0)
solver.add(*[And(0 <= letter, letter <= 9) for letter in letters])
solver.add(number(S, E, N, D) + number(M, O, R, E) == number(M, O, N, E, Y))
model = solver.check().model
print(*[f"{letter}={model[letter]}" for letter in letters])  # S=9 E=5 N=6 D=7 M=1 O=0 R=8 Y=2
```

SMT is short for *satisfiability modulo theories*. Satisfiability asks whether something can be true,
and the theories are what the solver knows about numbers, memory and the rest. The name Zorn is Z for
[Z3](https://github.com/Z3Prover/z3), and Zorn's lemma, because a solver learns lemmas.

<a name="try-it-"></a>

## Try it

**In Python**, on Linux or Windows, with Python 3.11 or later:

```sh
pip install --no-index --find-links https://github.com/alexios-angel/zorn/releases/expanded_assets/v0.1.0 zorn
```

With [uv](https://docs.astral.sh/uv/), write `uv pip install` and the same words. Both take the right file for
your system from the [newest release](https://github.com/alexios-angel/zorn/releases/latest). There is no
package for macOS yet, and nobody has tested Zorn there.

Now ask which number below 100 has a square of 49:

```python
from zorn import BitVec, Solver

x = BitVec("x", 32)
solver = Solver(seconds=2)
solver.add(x * x == 49, x.ult(100))
answer = solver.check()
if answer.sat:
    print(answer.model[x])  # 7
```

**If you already have a program for Z3**, change its import from `from z3 import *` to this:

```python
from zorn.z3 import *

x, y = BitVecs("x y", 32)
solve(x + y == 2, x > 0, y > 0)  # [x = 1, y = 1]
```

Here `<`, `/` and `%` read numbers with a sign, as they do in Z3. Names and printed terms are Z3's as
well. The values in a model, its order and the form of a simplified term can be different. What Zorn
can't do yet, such as powers and tactics, isn't there or raises a `Z3Exception`.

**On the command line**, there are `zorn` and `zorn-check`, in one archive of the [newest
release](https://github.com/alexios-angel/zorn/releases/latest). Or build `zorn` yourself, with
[Rust](https://rustup.rs) 1.95 or later:

```sh
git clone https://github.com/alexios-angel/zorn
cd zorn
cargo install --path crates/zorn-cli
```

It reads [SMT-LIB](https://smt-lib.org), the language that most solvers share. This is the same question:

```smt2
(declare-const x (_ BitVec 32))
(assert (= (bvmul x x) #x00000031))
(assert (bvult x #x00000064))
(check-sat)
(get-value (x))
```

```sh
$ zorn square.smt2
sat
((x #x00000007))
```

`zorn` knows several options of `z3`, such as `-in` for standard input, `-T:5` for five seconds and
`-memory:500` for 500 megabytes. It lists all of its own with `-h`. `zorn formula.cnf` solves a formula in the
DIMACS format, and `-proof:FILE` writes an LRAT proof for it.

`zorn threads=4 script.smt2` lets four threads search together when a question takes long. The same number
of threads gives the same answer every time, however busy the computer is. Each of them needs memory of
its own. Don't expect wonders yet: on 19 benchmark files that one thread solves in 0.7 to 10.5 seconds, four
threads took 1.5 times fewer steps, but were only 1.1 times faster on average. The best file was 1.8 times
faster, and the worst one 1.5 times slower.

## Take a tour

Open what you're curious about.

<details>
<summary><b>What plus 0.1 is 0.3?</b> Floating-point numbers</summary>

You'd say 0.2, but `0.2 + 0.1` is 0.30000000000000004. `Float("x", 64)` is a number like Python's
`float`, so Zorn can find the right one:

```python
from zorn import Float, Solver

x = Float("x", 64)
solver = Solver()
solver.add(x + 0.1 == 0.3)
print(solver.check().model[x])  # 0.19999999999999998
```

`+`, `-`, `*`, `/` and `<` work as they do in Python. `==` asks for the same value, so NaN equals itself
and 0 isn't -0; `x.same_number(y)` compares as Python does. A number that the format can't hold is
refused, and `FloatVal(0.1, 32)` rounds it.

</details>

<details>
<summary><b>Can a compiler swap two writes to memory?</b> Arrays</summary>

Only if they go to different places. `memory.store(p, 1)` is the memory after a write, and `memory[p]`
reads from it:

```python
from zorn import Array, BitVec, BitVecSort, Solver

memory = Array("memory", BitVecSort(32), BitVecSort(8))
p, q = BitVec("p", 32), BitVec("q", 32)
solver = Solver()
solver.add(memory.store(p, 1).store(q, 2) != memory.store(q, 2).store(p, 1))
model = solver.check().model
print(model[p] == model[q])  # True
solver.add(p != q)
print(solver.check())  # unsat
```

</details>

<details>
<summary><b>What goes into the backpack?</b> The best answer instead of any answer</summary>

You can carry 9 kilos. Which things give you the most joy?

```python
from zorn import Bool, If, IntVal, Solver

things = {"tent": (4, 9), "stove": (2, 5), "guitar": (5, 8), "books": (3, 4)}
packed = {name: Bool(name) for name in things}
kilos = sum(If(packed[name], IntVal(weight), 0) for name, (weight, _) in things.items())
joy = sum(If(packed[name], IntVal(value), 0) for name, (_, value) in things.items())

solver = Solver()
solver.add(kilos <= 9)
solver.maximize(joy)
answer = solver.check()
print([name for name in things if answer.model[packed[name]]])  # ['tent', 'stove', 'books']
print(answer.optima[0].value)  # 18
```

With several goals, the first one counts most. `priority="box"` looks at each goal alone, and with
`priority="pareto"` every `check()` gives another good compromise, until there are no more.
`solver.prefer(formula, weight=3)` says what should be true if possible, and its optimum is the weight
of what isn't. The optimum of a goal without an end is `math.inf`. If a real number only comes close
to its optimum, as for `r < 5`, then `reached` is false.

</details>

<details>
<summary><b>Does this loop do what it should, however long it runs?</b> Loop invariants</summary>

This loop adds 1 to `x` and takes 1 from `y` until `x` is 10. Is `y` 0 then?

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

It is, and Zorn found out why without help: `x + y` stays 10. That is the invariant. With `horn=True`,
the formulas are Horn clauses about unknown predicates. They can say what a program with loops or
recursive functions does, and what must not happen. `sat` comes with a definition for each predicate,
which together make all clauses true. When there are none, the answer is `unsat`, and `instances` has
the steps to the contradiction.

</details>

<details>
<summary><b>Lists, trees and colours.</b> Datatypes</summary>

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

</details>

<details>
<summary><b>The rest of the Python package</b></summary>

Operators build terms. For bit-vectors `<`, `>>`, `/` and `%` are refused, because they don't say
whether numbers have a sign: `x.ult(y)` compares without one, and `x.slt(y)` with one. `Int("n")` and
`Real("r")` have no such doubt, so `n < r / 3` is fine. In a model they are an `int` and a `Fraction`.
Beside those a Python `float` is refused, because it isn't exact.

- `with solver.scope():` takes back what was added inside.
- `Solver(seconds=2, steps=10**6, megabytes=500)` sets limits. The same question with the same number of
  steps always gets the same answer.
- `Solver(threads=4)` lets four threads search together when a question takes long.
- Ctrl-C stops a question, and so does `solver.cancel()` in another thread.
- `ForAll([x, y], formula)` and `Exists(x, formula)` speak of all values of constants, and
  `patterns=[f(x)]` says which terms to look for.
- `parse(text)` reads formulas from SMT-LIB.
- `help(zorn)` explains the rest.

</details>

<details>
<summary><b>What it understands in SMT-LIB</b></summary>

Formulas about truth values, fixed-width integers (bit-vectors), integers, reals, floating-point
numbers, arrays, datatypes and unknown functions, with `push`, `pop`, assumptions, models, unsat
cores, proofs, and limits on steps, time and memory. `forall` and `exists` work for all of these but
floating-point numbers.

After `(set-logic HORN)`, `check-sat` looks for definitions of the unknown predicates that make all
clauses true, and `(get-model)` prints them. There are no values of terms, unsat cores, assumptions or
goals for these questions.

`maximize`, `minimize` and `assert-soft` set goals, and `(get-objectives)` prints how far they got. The
option `:opt.priority` is `lex`, `box` or `pareto`, as in Z3. If a goal has no end, those after it are
about models in which it's at least 2^40.

For some questions with quantifiers there is no way to know when to stop, so set a limit. A model says
how many elements each declared sort has, in a comment. `(get-info :reason-unknown)` tells what was in
the way after `unknown`.

</details>

## Under the hood

<p align="center">
  <img src="docs/how-it-works.svg" width="100%" alt="Your question is rewritten with a table of rules. Bit-vectors and floats become circuits, and theories know about equality and numbers. Both take part in the search. A contradiction means unsat, with a proof. If a model is wrong about arrays, datatypes or quantifiers, the search learns a lemma and goes on. If it's right, the answer is sat, with the model.">
</p>

Easy questions stay cheap, because facts about arrays, long products and quantifiers only come in once a
model gets them wrong.

| Part | How it works | After |
| --- | --- | --- |
| Search | Learns clauses from conflicts, simplifies the formula between restarts, and takes theories in through one small trait, close to IPASIR-UP | CaDiCaL 2.0, CAV 2024 |
| Bit-vectors | Strong rewriting, then circuits. Products of more than 32 bits stay open until a model gets them wrong | Bitwuzla, CAV 2023 |
| Equality and functions | Congruence closure that can explain its steps and take them back | Nieuwenhuis and Oliveras, 2007 |
| Memory | Lemmas on demand | Brummayer and Biere, JSAT 2009 |
| Integers and reals | Simplex with exact numbers, then cuts and branching for integers | Dutertre and de Moura, CAV 2006 |
| Floats | Each operator becomes a circuit that rounds once | Brain, Schanda and Sun, TACAS 2019 |
| Datatypes | Lemmas about classes of equal terms | Barrett, Shikanian and Tinelli, JSAT 2007 |
| Quantifiers | Triggers first, then the values that the model itself suggests | Ge and de Moura, CAV 2009 |
| Loops | Property-directed reachability over Horn clauses, and guessed invariants | Hoder and Bjørner, SAT 2012 |
| Goals | Simplex for sums, bit by bit for bit-vectors, cores for wishes | Narodytska and Bacchus, AAAI 2014 |

The code names the paper wherever it follows one. There is no unsafe code in the solver, and nothing in it
compiles or links C.

## Why believe it?

A wrong answer is the worst bug that a solver can have. So Zorn gives itself many chances to be caught:

- **It checks every model** against the formulas as you wrote them, before it says `sat`.
- **It can prove every `unsat`**, with few exceptions that it names. `(get-proof)` prints the proof, and
  `zorn-check` goes through each step. This is a program of its own. It shares the reader, the table of
  rules and the meaning of terms with Zorn, but nothing that searches.
- **It tries each rewrite rule on every input** at small widths. A wrong rule doesn't pass the tests.
- **It is compared with Z3, cvc5 and Bitwuzla** on random formulas. The largest run had 349,949 questions
  about bit-vectors, arrays and functions, and no wrong answer, model, unsat core or proof.
- **It never skips what it doesn't know.** An unknown feature is refused by name, with the file and the
  line, and the answer is `unknown`.

One wrong answer still got through. If the places of an array are tiny arrays themselves, such as the
four from `Bool` to `Bool`, two equal arrays could look different to Zorn, and it said `sat` where
`unsat` is right. The check of the model made the same mistake, and the random formulas hardly ever had
such arrays. Now all three are mended, and
[a small test](tests/fuzz/equal-arrays-that-look-different.smt2) keeps it that way. If you find another
one, please [send the script](https://github.com/alexios-angel/zorn/issues).

<details>
<summary><b>Check an answer yourself</b></summary>

`zorn-check` reads a script and what `zorn` printed for it, and works out each model and each proof:

```sh
$ cargo install --path crates/zorn-check
$ zorn script.smt2 > replies
$ zorn-check script.smt2 replies
2 sat, 3 unsat, 0 unknown
2 right models, 0 open models, 3 right proofs, 0 proofs refused by zorn
```

An answer counts as checked only if the script asks for a model or a proof after it.

Proofs are in the [Alethe](https://verit.gitlabpages.uliege.be/alethe/specification.pdf) format. The few
rules that Zorn adds to it are described in [zorn-proof](crates/zorn-proof/src/lib.rs). One of them isn't
proved: that a circuit on bit-vectors does what an operator on floating-point numbers should do. The
checker tries each of these steps with exact numbers, for hundreds of values.

</details>

## How it compares

Every solver got the same files on the same computer: ten seconds and 600 MB for each file, and five
files at a time. This is how many they solved:

| Questions about | Files | Zorn | Z3 | cvc5 | Bitwuzla |
| --- | ---: | ---: | ---: | ---: | ---: |
| Bit-vectors, with memory and functions | 180 | 150 | 131 | 128 | **154** |
| the same in long sessions | 80 | 67 | 60 | 58 | **68** |
| Functions, arrays and equality | 100 | **100** | **100** | 98 | – |
| Floating-point numbers | 70 | **70** | 65 | 65 | **70** |
| Integers and reals | 217 | 148 | **157** | 136 | – |
| Quantifiers over bit-vectors | 60 | **49** | 46 | 23 | 44 |
| Quantifiers over numbers and functions | 120 | 72 | **77** | **77** | – |
| Datatypes | 40 | **29** | 18 | 21 | – |
| Loops and recursion (Horn clauses) | 120 | **84** | 74 | – | – |

None of Zorn's answers was wrong. One file made it crash, and that bug is fixed by now. A dash means
that a solver doesn't take such files.

Zorn is at its best where programs are checked: fixed-width integers, memory, floating-point numbers,
data types and loops. Z3 is ahead on integers and reals, with quantifiers and without. On bit-vectors
without quantifiers, nobody here beats Bitwuzla.

How far can you trust these numbers? The files were picked at random before Zorn could solve questions
of their kind. They come from SMT-LIB 2026 ([single questions](https://zenodo.org/records/24841428) and
[sessions](https://zenodo.org/records/24842360)), and those about loops from
[CHC-COMP 2025](https://chc-comp.github.io/2025). But Zorn was improved while looking at them. So there
are 700 more that no change was made for: Zorn solves 532 of them, and Z3 531. With 20 to 60
files for each logic, one or two more or less don't mean much.

<details>
<summary><b>Each logic, with times</b></summary>

The number in brackets is the PAR-2 score: the mean time in seconds, where a file that wasn't solved
counts as 20. A session is one file with many related questions, and it's solved when all of them are
answered. [Golem](https://github.com/usi-verification-and-security/golem) and
[Eldarica](https://github.com/uuverifiers/eldarica) only take Horn clauses.

| Logic | Files | Zorn | Z3 | cvc5 | Bitwuzla | Golem | Eldarica |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| QF_BV | 60 | 58 (0.9) | 54 (2.3) | 57 (1.9) | **59** (0.6) | – | – |
| QF_ABV | 40 | **38** (1.1) | 37 (1.5) | 35 (2.6) | **38** (1.0) | – | – |
| QF_UFBV | 40 | 28 (6.4) | 19 (11.0) | 16 (12.4) | **30** (5.6) | – | – |
| QF_AUFBV | 40 | 26 (7.5) | 21 (9.8) | 20 (10.1) | **27** (7.0) | – | – |
| QF_BV sessions | 20 | **18** (2.3) | **18** (2.4) | **18** (2.2) | **18** (2.1) | – | – |
| QF_ABV sessions | 20 | **16** (4.3) | 12 (8.6) | 14 (6.8) | **16** (4.3) | – | – |
| QF_UFBV sessions | 20 | **20** (0.1) | **20** (0.3) | 19 (1.8) | **20** (0.1) | – | – |
| QF_AUFBV sessions | 20 | 13 (7.6) | 10 (11.0) | 7 (13.0) | **14** (7.1) | – | – |
| QF_UF | 40 | **40** (0.1) | **40** (0.1) | **40** (0.2) | – | – | – |
| QF_AX | 40 | **40** (0.0) | **40** (0.0) | 39 (0.9) | – | – | – |
| QF_UF sessions | 20 | **20** (0.2) | **20** (0.3) | 19 (1.3) | – | – | – |
| QF_FP | 20 | **20** (0.0) | **20** (0.0) | **20** (0.0) | **20** (0.0) | – | – |
| QF_BVFP | 20 | **20** (0.0) | **20** (0.1) | **20** (0.1) | **20** (0.0) | – | – |
| QF_ABVFP | 20 | **20** (0.0) | **20** (0.1) | 19 (1.0) | **20** (0.0) | – | – |
| QF_ABVFP sessions | 10 | **10** (0.3) | 5 (10.1) | 6 (8.5) | **10** (0.1) | – | – |
| QF_LIA | 20 | 13 (7.5) | **18** (2.8) | 12 (8.2) | – | – | – |
| QF_IDL | 20 | 9 (11.3) | **10** (10.1) | 9 (11.5) | – | – | – |
| QF_LRA | 20 | **18** (2.6) | **18** (3.0) | 15 (5.3) | – | – | – |
| QF_RDL | 20 | **12** (8.8) | 11 (10.1) | 7 (13.8) | – | – | – |
| QF_LIRA | 7 | **5** (5.9) | **5** (6.3) | **5** (7.8) | – | – | – |
| QF_UFLIA | 20 | **18** (2.4) | **18** (2.0) | **18** (2.3) | – | – | – |
| QF_UFIDL | 20 | 14 (7.1) | **16** (4.9) | 13 (8.2) | – | – | – |
| QF_UFLRA | 20 | **20** (0.1) | **20** (0.1) | **20** (0.0) | – | – | – |
| QF_ALIA | 20 | 11 (9.0) | **13** (7.8) | 10 (10.1) | – | – | – |
| QF_AUFLIA | 20 | **20** (0.1) | **20** (0.2) | 19 (1.2) | – | – | – |
| QF_LIA sessions | 10 | **2** (16.3) | **2** (16.1) | **2** (17.3) | – | – | – |
| QF_LRA sessions | 10 | **0** (20.0) | **0** (20.0) | **0** (20.0) | – | – | – |
| QF_UFLIA sessions | 10 | **6** (8.0) | **6** (8.0) | **6** (8.1) | – | – | – |
| BV | 20 | **19** (1.0) | 17 (3.2) | 16 (4.0) | **19** (1.1) | – | – |
| ABV | 20 | **18** (2.1) | 14 (6.0) | 2 (18.0) | 14 (6.1) | – | – |
| UFBV | 20 | 12 (8.2) | **15** (5.1) | 5 (15.0) | 11 (9.3) | – | – |
| LIA | 20 | **15** (5.0) | 14 (6.0) | **15** (5.1) | – | – | – |
| LRA | 20 | 11 (9.1) | **15** (5.4) | 13 (7.5) | – | – | – |
| UF | 20 | **6** (14.1) | 4 (16.0) | 5 (15.0) | – | – | – |
| UFLIA | 20 | 12 (8.1) | 14 (6.1) | **16** (4.4) | – | – | – |
| UFLRA | 20 | **14** (6.0) | 13 (7.0) | **14** (6.0) | – | – | – |
| AUFLIA | 20 | 14 (6.0) | **17** (3.1) | 14 (6.0) | – | – | – |
| QF_DT | 20 | **19** (1.0) | 18 (2.0) | **19** (1.3) | – | – | – |
| QF_UFDT | 20 | **10** (10.9) | 0 (20.0) | 2 (18.5) | – | – | – |
| HORN LIA-Lin | 20 | **19** (1.3) | 17 (3.2) | – | – | 17 (3.4) | 9 (12.1) |
| HORN LIA | 20 | **19** (1.6) | 15 (5.1) | – | – | 16 (4.1) | 9 (11.9) |
| HORN LIA-Arrays | 20 | **19** (1.5) | **19** (1.1) | – | – | – | 17 (3.1) |
| HORN BV | 20 | **13** (7.9) | 11 (9.1) | – | – | – | 7 (13.1) |
| HORN LRA-Lin | 20 | **7** (13.9) | 6 (14.5) | – | – | **7** (14.2) | 1 (19.2) |
| HORN ADT-LIA | 20 | **7** (13.4) | 6 (14.0) | – | – | – | 6 (14.0) |

These are Zorn at commit [`48635d6`](https://github.com/alexios-angel/zorn/commit/48635d6), Z3 5.3.3,
cvc5 1.5.0, Bitwuzla 0.11.1, Golem 0.10.0 and Eldarica 2.3. cvc5 gets `--full-saturate-quant` for
quantifiers, because it solves more files with it. No other option tunes a solver. Other programs kept
the computer busy while Zorn ran, so its times are too long rather than too short. The lists of files
are in [bench/sample](bench/sample), and those that start with `unseen-` are the 700. One of these,
`dillig/35.c-bv_000`, says that its answer is `unsat`. Zorn, Z3 and Eldarica say `sat`, and Z3 and cvc5 both
prove that the invariant that Zorn found is right.

</details>

## Not yet

- Strings, and products of unknown integers or reals. These come next.
- Several threads for Horn clauses.
- Tactics and propagators of your own.
- Floating-point numbers can't be turned into reals or back unless they are known. Arrays of them can't be
  compared, and quantifiers don't work for them.
- Datatypes can't have floating-point numbers or arrays of themselves in them.

## Hack on it

You need [Rust](https://rustup.rs), [uv](https://docs.astral.sh/uv/) and
[pre-commit](https://pre-commit.com). Then:

```sh
pre-commit install
./check
```

`uv run python square.py` runs a program with the package as it is now, `uv build --wheel` makes one to give
away, and `pip install .` builds and installs it.

<details>
<summary><b>The crates, and what is in each</b></summary>

| Crate | What is in it |
| --- | --- |
| `zorn-budget` | limits on steps, time and memory, and stopping from another thread |
| `zorn-algebra` | exact numbers, also irrational ones, and polynomials |
| `zorn-term` | terms, sorts, and the value of a term in a model |
| `zorn-smtlib` | reading and printing SMT-LIB |
| `zorn-rewrite` | simplifying terms with a table of rules |
| `zorn-sat` | the search: a SAT solver that theories can take part in |
| `zorn-bv` | circuits for truth values and bit-vectors |
| `zorn-euf` | equality and unknown functions |
| `zorn-arith` | sums of integers and reals, with bounds |
| `zorn-fp` | floating-point numbers, which become bit-vectors |
| `zorn-array` | lemmas for functions and arrays, added when a model needs them |
| `zorn-data` | lemmas for datatypes, and their values in a model |
| `zorn-quant` | which values a quantified formula has to be tried for |
| `zorn-proof` | proofs: a simpler way to clauses, with a reason for each |
| `zorn-solver` | sessions that bring all of these together |
| `zorn-opt` | the best model: goals, and formulas that should be true if possible |
| `zorn-horn` | Horn clauses: what unknown predicates, such as loop invariants, have to mean |
| `zorn-check` | checks models and proofs, with no code from the search |
| `zorn-cli` | the `zorn` command |
| `zorn-py` | the compiled half of the Python package |

No theory knows another, and nothing compiles or links C, apart from what the Python package needs.
[A test](tests/test_crates.py) sees to that.

</details>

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
[OxiZ](https://github.com/cool-japan/oxiz), whose history is in this repository. It owes a lot to Z3,
CaDiCaL, Bitwuzla and Carcara. [NOTICE](NOTICE) names the parts that come from other projects.
