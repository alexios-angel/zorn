; Commands it does not know are skipped without a word.
; expected: an error or unsupported for frobnicate
; OxiZ 0.3.4: sat, exit 0, nothing said
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(frobnicate x)
(assert (= x #x01))
(check-sat)
