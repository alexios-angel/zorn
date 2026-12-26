; A fraction written as a constant is never decided. Upstream lists real division as open (#P2b-80).
; expected: sat
; OxiZ 0.3.4: unknown
(set-logic QF_LRA)
(declare-const x Real)
(assert (> x (/ 1.0 3.0)))
(check-sat)
