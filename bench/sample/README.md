# The benchmark sample

Each list names the files of one SMT-LIB logic that Zorn is measured on. The
files come from the SMT-LIB 2026 release (Zenodo record 24841428) and aren't in
this repository.

They were picked once, at random, with the seed `zorn-2026/<logic>`: 60 files
of QF_BV, 40 each of QF_ABV, QF_AUFBV, QF_UF and QF_AX, and 20 of every other
logic. QF_LIRA has only 7 files. The lists don't change afterwards, whatever a
solver makes of them.
