; The printed model makes the assertion false.
; expected: sat, with x + y negative
; OxiZ 0.3.4: sat, with a model where x + y is not negative
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (> 0 (* 6 (+ x y))))
(check-sat)
(get-model)
