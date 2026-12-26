; A decimal that does not fit in 64 bits is a parse error.
; expected: sat
; OxiZ 0.3.4: error
(set-logic QF_LRA)
(declare-const x Real)
(assert (> x 100000000000000000000.5))
(check-sat)
