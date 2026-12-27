(declare-sort U 0)
(declare-fun f5 (Bool) Bool)
(assert (f5 (exists ((q9 U) (q10 Bool)) (distinct true q10))))
(check-sat)
