# The benchmark sample

Each list names the files of one SMT-LIB logic that Zorn is measured on. The
files come from the SMT-LIB 2026 release and aren't in this repository: single
questions from Zenodo record 24841428, and the sessions with many questions,
whose lists start with `incremental-`, from record 24842360.

They were picked once, at random, before Zorn ran on them. The seed is
`zorn-2026/<logic>`, or `zorn-2026/incremental/<logic>` for sessions.

SMT-LIB has few files with Horn clauses. Those come from the competition for
them in 2025, CHC-COMP, whose files are on GitHub in
[chc-comp25-benchmarks](https://github.com/chc-comp/chc-comp25-benchmarks). It
has a list for each group, such as `LIA-Lin`, and the seed is
`zorn-2026/HORN-<group>`. A file is in `HORN/<group>/` and then where the
repository has it. Its first line gives the status that the competition expects.

The lists that start with `unseen-` were picked in the same way from the files
that were left. Nobody looks at these while working on Zorn, so they show
whether a change helps more than the files it was made for.

| Logics | Files each |
|---|---|
| QF_BV | 60 |
| QF_ABV, QF_AUFBV, QF_UFBV, QF_UF, QF_AX | 40 |
| all others, and each group of Horn clauses | 20, but QF_LIRA has only 7 |
| sessions in QF_BV, QF_ABV, QF_AUFBV, QF_UFBV, QF_UF | 20 |
| sessions in all others | 10 |

The lists don't change afterwards, whatever a solver makes of them.

Every solver gets 10 seconds and 600 MB for a file, and five files run at a time.
Eldarica reserves far more addresses than it uses, so its 600 MB are for its heap.
A file with many questions counts as solved when all of them are answered.
