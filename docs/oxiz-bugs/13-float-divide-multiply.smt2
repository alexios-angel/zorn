; 3 / 47 * 47 is exactly 3 in Float32. A shortcut in check_fp.rs, written for the benchmark fp_10, works it out in Float64.
; expected: sat
; OxiZ 0.3.4: unsat
(set-logic QF_FP)
(declare-const x (_ FloatingPoint 8 24))
(declare-const y (_ FloatingPoint 8 24))
(declare-const z (_ FloatingPoint 8 24))
(declare-const p (_ FloatingPoint 8 24))
(assert (= x ((_ to_fp 8 24) RNE 3.0)))
(assert (= y ((_ to_fp 8 24) RNE 47.0)))
(assert (= z (fp.div RNE x y)))
(assert (= p (fp.mul RNE z y)))
(assert (= p x))
(check-sat)
