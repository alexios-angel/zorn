# Bugs found in OxiZ 0.3.4

Commit `5d33041`, checked on 2026-12-26 on Linux x86-64. Each script states the
expected answer and what OxiZ gave. Z3 5.3.3 gives every expected answer. cvc5
1.5.0 agrees too, except on 08 and 09, which use commands that it refuses. To
run one:

    oxiz docs/oxiz-bugs/01-int-zero-times-sum.smt2

| Script | Kind | What happens | Known upstream |
|---|---|---|---|
| [01](01-int-zero-times-sum.smt2) | wrong `sat` | `3 < 0 * (x + y)` over integers | |
| [02](02-real-zero-times-sum.smt2) | wrong `sat` | The same over reals | |
| [03](03-int-even-sum-is-odd.smt2) | wrong `sat` | `2 * (x + y) = 3` over integers | |
| [04](04-int-false-model.smt2) | false model | The printed model breaks the assertion | |
| [05](05-bool-argument.smt2) | wrong `sat` | A Boolean argument takes a third value | #P2b-31 |
| [06](06-real-fraction.smt2) | `unknown` | `x > 1/3` | #P2b-80 |
| [07](07-large-decimal.smt2) | parse error | A decimal that doesn't fit in 64 bits | |
| [08](08-ignored-commands.smt2) | ignored input | An unknown command is skipped without a word | |
| [09](09-ignored-objective.smt2) | ignored input | `maximize` is skipped, so the model isn't the best one | |
| [10](10-no-proof.smt2) | missing feature | `get-proof` fails even with proofs switched on | U-Z16 |
| [11](11-float-sort-alias.smt2) | parse error | `Float32` and `(_ +zero 8 24)` count as different sorts | |
| [12](12-mul-distributes.smt2) | no answer | `x * (y + z) = x * y + x * z` at 32 bits | |
| [13](13-float-divide-multiply.smt2) | wrong `unsat` | `3 / 47 * 47 = 3` in Float32 | |
| [14](14-float-tiny-gap.smt2) | wrong `unsat` | Two bounds closer than 2.2e-16 count as equal | |

## Causes

- **01 to 04.** The parser of linear terms refuses a product when one factor has
  several variables (`encode/arith_atom_parse.rs`, `Work::Mul`). The guard that
  should then force `unknown` only counts the factors that aren't constant,
  finds one, and lets the question through (`encode_guards.rs`,
  `term_contains_unhandled_arith`). So the assertion is dropped. Multiplying the
  constant into the sum fixes the first half. The guard should flag whatever the
  parser refuses.
- **13.** The check for `(x / y) * y = x` in `check_fp.rs` (line 697) works in
  Float64, whatever the format and the rounding mode.
- **14.** `check_fp.rs` (line 109) treats two bounds as equal when they differ
  by less than `f64::EPSILON`. The same file does this in several other places.
