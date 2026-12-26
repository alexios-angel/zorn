; get-proof always fails. Upstream lists it as open (U-Z16).
; expected: unsat and a proof
; OxiZ 0.3.4: unsat and an error that asks for the option already set
(set-option :produce-proofs true)
(set-logic QF_UF)
(declare-const p Bool)
(assert p)
(assert (not p))
(check-sat)
(get-proof)
