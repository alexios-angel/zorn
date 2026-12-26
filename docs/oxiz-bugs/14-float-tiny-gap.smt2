; Two bounds closer than 2.2e-16 count as equal. The same file treats floats as equal within a fixed distance.
; expected: sat
; OxiZ 0.3.4: unsat
(set-logic QF_FP)
(declare-const z Float32)
(assert (fp.gt z ((_ to_fp 8 24) RNE 0.00000000000000001)))
(assert (fp.lt z ((_ to_fp 8 24) RNE 0.00000000000000002)))
(check-sat)
