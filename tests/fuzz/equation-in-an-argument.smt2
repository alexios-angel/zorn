; The first questions use the bounds that x = y stands for. Then the equation is part of an
; argument, and a lemma needs it. Nothing decided the bounds, so that x, y and z stayed equal.
(set-info :status sat)
(declare-fun f (Bool) Int)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun z () Int)
(assert (and (<= 0 x 1) (<= 0 y 1) (<= 0 z 1)))
(check-sat-assuming ((<= x y) (<= y z)))
(check-sat-assuming ((not (< x y)) (not (< y z))))
(assert (< (f true) (f (= x y))))
(assert (< (f true) (f (= y z))))
(check-sat)
