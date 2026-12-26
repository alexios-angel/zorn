; maximize is accepted and ignored.
; expected: sat, x = 6
; OxiZ 0.3.4: sat, x = 0
(declare-const x Int)
(assert (< x 7))
(maximize x)
(check-sat)
(get-value (x))
