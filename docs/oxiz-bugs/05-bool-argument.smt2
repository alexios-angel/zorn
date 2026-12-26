; A Boolean argument is not limited to true and false. Upstream lists this one as open (#P2b-31).
; expected: unsat
; OxiZ 0.3.4: sat
(set-logic QF_UF)
(declare-fun P (Bool) Bool)
(declare-const p Bool)
(assert (P p))
(assert (not (P true)))
(assert (not (P false)))
(check-sat)
