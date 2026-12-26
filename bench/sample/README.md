# The benchmark sample

Each list names the files of one SMT-LIB logic that Zorn is measured on. The
files come from the SMT-LIB 2026 release and aren't in this repository: single
questions from Zenodo record 24841428, and the sessions with many questions,
whose lists start with `incremental-`, from record 24842360.

They were picked once, at random, before Zorn ran on them. The seed is
`zorn-2026/<logic>`, or `zorn-2026/incremental/<logic>` for sessions.

| Logics | Files each |
|---|---|
| QF_BV | 60 |
| QF_ABV, QF_AUFBV, QF_UFBV, QF_UF, QF_AX | 40 |
| all others | 20, but QF_LIRA has only 7 |
| sessions in QF_BV, QF_ABV, QF_AUFBV, QF_UFBV, QF_UF | 20 |
| sessions in all others | 10 |

The lists don't change afterwards, whatever a solver makes of them.

Every solver gets 10 seconds and 600 MB for a file, and five files run at a time.
A file with many questions counts as solved when all of them are answered.
