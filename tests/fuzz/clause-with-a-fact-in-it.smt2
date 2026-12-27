; The proof has an instance of the second formula, which has to be as it is here, although `p` is
; known to be true.
(set-logic HORN)
(declare-fun p () Bool)
(assert p)
(assert (forall ((x Int)) (=> p p (< x 1) false)))
(check-sat)
