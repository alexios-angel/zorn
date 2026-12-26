; Twice an integer sum is never 3.
; expected: unsat
; OxiZ 0.3.4: sat
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (= (* 2 (+ x y)) 3))
(check-sat)
