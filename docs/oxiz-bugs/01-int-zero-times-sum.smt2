; A constant times a sum loses its meaning (integers).
; expected: unsat
; OxiZ 0.3.4: sat
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (< 3 (* 0 (+ x y))))
(check-sat)
