; Float32 and a zero written with its widths count as different sorts.
; expected: sat
; OxiZ 0.3.4: parse error
(set-logic QF_FP)
(declare-const x Float32)
(assert (= x (_ +zero 8 24)))
(check-sat)
