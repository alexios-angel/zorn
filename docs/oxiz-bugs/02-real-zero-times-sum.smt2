; The same over the reals.
; expected: unsat
; OxiZ 0.3.4: sat
(set-logic QF_LRA)
(declare-const x Real)
(declare-const y Real)
(assert (< 3.0 (* 0.0 (+ x y))))
(check-sat)
