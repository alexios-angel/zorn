//! Right and wrong proofs.

use zorn_check::replay::check_replies;

/// Check a proof about these declarations and assertions.
fn check(script: &str, proof: &str) -> Result<(), String> {
    let script = format!("{script} (check-sat) (get-proof)");
    let checked = check_replies(&script, &format!("unsat ({proof})"))?;
    assert_eq!(checked.proofs, 1);
    Ok(())
}

const FORMULAS: &str = "
    (declare-fun p () Bool) (declare-fun q () Bool) (declare-fun r () Bool)
    (assert (or p q)) (assert (not p)) (assert (not q))";

const PROOF: &str = "
    (assume s0 (or p q))
    (assume s1 (not p))
    (assume s2 (not q))
    (step s3 (cl (not (or p q)) p q) :rule or_pos)
    (step s4 (cl q) :rule resolution :premises (s3 s0 s1))
    (step s5 (cl) :rule resolution :premises (s4 s2))";

#[test]
fn a_right_proof_is_accepted() {
    check(FORMULAS, PROOF).unwrap();
}

/// Each change makes the proof wrong, for the reason beside it.
#[test]
fn wrong_proofs_are_refused() {
    for (old, new, reason) in [
        ("(assume s2 (not q))", "(assume s2 (not r))", "nobody asserted this"),
        ("(cl (not (or p q)) p q)", "(cl (not (or p q)) p)", "this step is wrong"),
        ("(cl (not (or p q)) p q)", "(cl (or p q) p q)", "this step is wrong"),
        ("(cl q) :rule resolution", "(cl r) :rule resolution", "this step is wrong"),
        ("(s3 s0 s1)", "(s3 s0)", "this step is wrong"),
        ("(s3 s0 s1)", "(s5 s0 s1)", "a premise comes later"),
        ("(cl) :rule resolution", "(cl) :rule hole", "a premise isn't an equation"),
        ("(cl) :rule resolution :premises (s4 s2)", "(cl r) :rule hole", "isn't an equation"),
        ("(step s5 (cl) :rule resolution :premises (s4 s2))", "", "doesn't end"),
        ("(assume s1 (not p))", "(assume s1 (not s))", "s"),
        ("(assume s1 (not p))", "(suppose s1 (not p))", "isn't a step"),
    ] {
        assert!(PROOF.contains(old), "{old}");
        let error = check(FORMULAS, &PROOF.replace(old, new)).unwrap_err();
        assert!(error.contains("wrong proof") && error.contains(reason), "{new}: {error}");
    }
    let script = "(check-sat) (get-proof)";
    assert!(check_replies(script, "unsat (error \"no proof\")").is_err());
}

const TERMS: &str = "
    (declare-sort U 0) (declare-fun f (U U) U) (declare-fun h (U U) U)
    (declare-fun a () U) (declare-fun b () U) (declare-fun c () U)
    (declare-fun p () Bool) (declare-fun q () Bool) (declare-fun r () Bool)
    (declare-fun x () (_ BitVec 4)) (declare-fun y () (_ BitVec 4))
    (declare-fun z () (_ BitVec 4)) (declare-fun w () (_ BitVec 1))
    (declare-fun g ((_ BitVec 4)) (_ BitVec 4))
    (declare-fun m () (Array U U)) (declare-fun n () (Array U U)) (declare-fun d () U)
    (declare-fun i () Int) (declare-fun j () Int) (declare-fun k () Int)
    (declare-fun s () Real) (declare-fun t () Real)
    (assert false)";

/// Whether a step is right. It stands in a proof that has nothing else to do.
fn is_right(step: &str) -> bool {
    let rest = "(assume s8 false) (step s9 (cl) :rule resolution :premises (s8 s7))";
    let proof = format!("(step s7 (cl (not false)) :rule false) {step} {rest}");
    match check(TERMS, &proof) {
        Ok(()) => true,
        Err(error) if error.contains("this step is wrong") => false,
        Err(error) => panic!("{error}"),
    }
}

/// Each rule accepts the first step, and refuses the others.
fn check_rules(rules: &[(&str, &[&str])]) {
    for (rule, clauses) in rules {
        for (place, clause) in clauses.iter().enumerate() {
            let step = format!("(step s0 (cl {clause}) :rule {rule})");
            assert_eq!(is_right(&step), place == 0, "{step}");
        }
    }
}

/// Rules for clauses, for values and for terms.
const CLAUSES: &[(&str, &[&str])] = &[
    ("not_not", &["(not (not (not p))) p", "(not (not p)) p", "(not (not (not p))) q", "p"]),
    ("and_pos", &["(not (and p q)) q", "(not (and p q)) r", "(and p q) q", "p"]),
    ("and_neg", &["(and p q) (not p) (not q)", "(and p q) (not p)"]),
    ("or_neg", &["(or p q) (not q)", "(or p q) q", "(or p q) (not r)"]),
    ("xor_pos2", &["(not (xor p q)) (not p) (not q)", "(not (xor p q)) p (not q)"]),
    ("equiv_pos1", &["(not (= p q)) p (not q)", "(not (= p q)) p q"]),
    ("equiv_neg2", &["(= p q) p q", "(= x y) p q", "(= p q) p (not q)"]),
    ("ite_pos1", &["(not (ite p q r)) p r", "(not (ite p q r)) p q"]),
    ("ite_neg2", &["(ite p q r) (not p) (not q)", "(ite p q r) p (not q)"]),
    ("true", &["true", "false", "p"]),
    ("eq_reflexive", &["(= a a)", "(= a b)"]),
    ("eq_symmetric", &["(= (= a b) (= b a))", "(= (= a b) (= a b))", "(= a b)"]),
    (
        "eq_transitive",
        &[
            "(not (= a b)) (not (= c b)) (= a c)",
            "(not (= a b)) (= a c)",
            "(not (= a b)) (not (= c b)) (not (= a c))",
            "(not (= a b)) (not (= b c)) (= a b)",
        ],
    ),
    (
        "eq_congruent",
        &[
            "(not (= a b)) (not (= c c)) (= (f a c) (f b c))",
            "(not (= a b)) (= (f a c) (f b c))",
            "(not (= c c)) (not (= a b)) (= (f a c) (f b c))",
            "(not (= a b)) (not (= c c)) (= (f a c) a)",
        ],
    ),
    (
        "ite_then",
        &["(not p) (= (ite p a b) a)", "(not p) (= (ite p a b) b)", "p (= (ite p a b) a)"],
    ),
    ("ite_else", &["p (= (ite p a b) b)", "p (= (ite p a b) a)", "(not p) (= (ite p a b) b)"]),
    (
        "evaluate",
        &["(= (bvadd #x3 #x4) #x7)", "(= (bvadd #x3 #x4) #x8)", "(= x #x0)", "(= (g #x0) #x0)"],
    ),
    (
        "cong",
        &["(= (g x) (g x))", "(= ((_ extract 1 0) x) ((_ extract 2 1) x))", "(= (f a b) (h a b))"],
    ),
    (
        "define",
        &[
            "(= (or p q r) (not (and (not p) (not q) (not r))))",
            "(= (or p q r) (not (and (not p) (not q))))",
            "(= (or p q r) (not (and (not p) (not q) r)))",
            "(= (or p q r) p)",
            "(= (f a b) a)",
            "(= (f a b) (h a b))",
        ],
    ),
];

#[test]
fn clauses_have_to_be_true() {
    check_rules(CLAUSES);
}

/// Rules for arrays. All of the first steps are true for every array, and none of the others.
const ARRAYS: &[(&str, &[&str])] = &[
    (
        "array_ext",
        &[
            "(= m n) (not (= (select m (@array_deq_diff m n)) (select n (@array_deq_diff m n))))",
            "(= m n) (= (select m (@array_deq_diff m n)) (select n (@array_deq_diff m n)))",
            "(= m n) (not (= (select m (@array_deq_diff n m)) (select n (@array_deq_diff n m))))",
            "(= m n) (not (= (select m a) (select n a)))",
            "(= m n) (not (= (select m (@array_deq_diff m n)) (select m (@array_deq_diff m n))))",
            "(= m n) (not (= (select m (@array_deq_diff m n)) (select n a)))",
            "p (not (= (select m (@array_deq_diff m n)) (select n (@array_deq_diff m n))))",
        ],
    ),
    (
        "array_read",
        &[
            "(not (= a b)) (= (select (store m a c) b) c)",
            "(= a b) (= (select (store m a c) b) c)",
            "(= (select (store m a c) b) c)",
            "(not (= a b)) (= (select (store m a c) b) d)",
            "(not (= a b)) (not (= (select (store m a c) b) c))",
            "(not (= a d)) (= (select (store m a c) b) c)",
        ],
    ),
    (
        "array_read",
        &[
            "(= a b) (= (select (store m a c) b) (select m b))",
            "(not (= a b)) (= (select (store m a c) b) (select m b))",
            "(= a b) (= (select (store m a c) b) (select m a))",
            "(= a d) (= (select (store m a c) b) (select m b))",
            "(= a b) (= (select (store m a c) b) (select n b))",
        ],
    ),
    (
        "array_read",
        &[
            "(not p) (= (select (ite p m n) a) (select m a))",
            "p (= (select (ite p m n) a) (select m a))",
            "(not p) (= (select (ite p m n) a) (select n a))",
            "(= (select (ite p m n) a) (select m a))",
        ],
    ),
    (
        "array_read",
        &[
            "(= (select (ite (not p) m n) a) (select n a)) (not p)",
            "(= (select (ite (not p) m n) a) (select m a)) (not p)",
        ],
    ),
    (
        "array_read",
        &[
            "(not (= m n)) (= (select n a) (select m a))",
            "(= m n) (= (select n a) (select m a))",
            "(not (= m n)) (= (select n a) (select m b))",
        ],
    ),
    (
        "array_read",
        &[
            "(= (select ((as const (Array U U)) c) a) c)",
            "(= (select ((as const (Array U U)) c) a) d)",
            "(= (select m a) c)",
        ],
    ),
    (
        "array_read",
        &[
            "(not (= ((as const (Array U U)) c) (store ((as const (Array U U)) d) a a))) \
             (= b a) (= c d)",
            "(not (= ((as const (Array U U)) c) (store ((as const (Array U U)) d) a a))) \
             (= c d)",
        ],
    ),
    // The write is to another place than `b`, which is the place of the read by its other name.
    (
        "array_read",
        &[
            "(= b d) (not (= a b)) (= (select (store ((as const (Array U U)) c) d a) a) c)",
            "(not (= a b)) (= (select (store ((as const (Array U U)) c) d a) a) c)",
            "(= b d) (= (select (store ((as const (Array U U)) c) d a) a) c)",
            "(= b d) (not (= a c)) (= (select (store ((as const (Array U U)) c) d a) a) c)",
        ],
    ),
];

#[test]
fn elements_of_arrays_have_to_be_equal() {
    check_rules(ARRAYS);
}

/// Rules that say what an operator stands for.
const MEANINGS: &[(&str, &[&str])] = &[
    (
        "define",
        &[
            "(= (=> p q r) (not (and p q (not r))))",
            "(= (=> p q r) (not (and p q r)))",
            "(= (=> p q r) (not (and q q (not r))))",
        ],
    ),
    (
        "define",
        &[
            "(= (distinct a b c) (and (not (= a b)) (not (= a c)) (not (= b c))))",
            "(= (distinct a b c) (and (not (= a b)) (not (= b c))))",
            "(= (distinct a b c) (and (not (= a b)) (= a c) (not (= b c))))",
            "(= (distinct a b c) (and (not (= a b)) (not (= a c))))",
        ],
    ),
    (
        "define",
        &[
            "(= (= a b c) (and (= a b) (= b c)))",
            "(= (= a b c) (and (= a b) (= a b)))",
            "(= (= a b c) (= a b))",
        ],
    ),
    (
        "define",
        &[
            "(= (bvadd x y z) (bvadd (bvadd x y) z))",
            "(= (bvadd x y z) (bvadd (bvadd x y) y))",
            "(= (bvadd x y z) (bvadd (bvadd y y) z))",
        ],
    ),
    (
        "define",
        &[
            "(= (concat x y z) (concat x (concat y z)))",
            "(= (concat x y z) (concat y (concat x z)))",
        ],
    ),
    (
        "conjunction",
        &[
            "(= (and p (and q p) true) (and q p))",
            "(= (and p (and q p)) p)",
            "(= (and p q) false)",
            "(= (or p q) (or q p))",
        ],
    ),
    (
        "conjunction",
        &[
            "(= (and p (and q (not p))) false)",
            "(= (and p (not q)) false)",
            "(= (and p (not p)) q)",
        ],
    ),
    (
        "commute",
        &[
            "(= (bvadd x y) (bvadd y x))",
            "(= (bvudiv x y) (bvudiv y x))",
            "(= (bvadd x y) (bvadd x y))",
            "(= (bvadd x y) (bvadd z x))",
        ],
    ),
    (
        "bitblast_const",
        &[
            "(= #x1 (@bbterm true false false false))",
            "(= #x1 (@bbterm false false false true))",
            "(= #x3 (@bbterm true false false false))",
        ],
    ),
    (
        "bitblast_var",
        &[
            "(= w (@bbterm ((_ @bit_of 0) w)))",
            "(= w (@bbterm ((_ @bit_of 0) x)))",
            "(= w (@bbterm (bvnego w)))",
            "(= ((_ extract 1 0) x) (@bbterm ((_ @bit_of 0) ((_ extract 1 0) x)) ((_ @bit_of 0) ((_ extract 1 0) x))))",
        ],
    ),
    (
        "bitblast_ult",
        &[
            "(= (bvult (@bbterm p) (@bbterm q)) (and (not p) q))",
            "(= (bvult (@bbterm p) (@bbterm q)) (and p (not q)))",
            "(= (bvslt (@bbterm p) (@bbterm q)) (and p (not q)))",
            "(= (bvult w w) (and p (not q)))",
        ],
    ),
    (
        "bitblast_equal",
        &["(= (= (@bbterm p) (@bbterm q)) (= p q))", "(= (= (not p) (not q)) (= p q))"],
    ),
];

#[test]
fn operators_stand_for_others() {
    check_rules(MEANINGS);
}

/// Whether a clause follows by a rule from equations, such as `a b|b c`.
fn follows(rule: &str, premises: &str, clause: &str) -> bool {
    let (mut facts, mut assumed, mut names) = (String::new(), String::new(), String::new());
    for (id, sides) in premises.split('|').enumerate() {
        facts += &format!("(assert (= {sides}))");
        assumed += &format!("(assume s{id} (= {sides}))");
        names += &format!("s{id} ");
    }
    let proof = format!(
        "{assumed} (step s5 (cl {clause}) :rule {rule} :premises ({names}))
         (assume s6 false) (step s7 (cl (not false)) :rule false)
         (step s8 (cl) :rule resolution :premises (s6 s7))"
    );
    check(&format!("{TERMS} {facts}"), &proof).is_ok()
}

/// Only the first clause of each row follows.
#[test]
fn premises_have_to_fit() {
    let rows: &[(&str, &str, &[&str])] = &[
        ("equiv1", "p q", &["(not p) q", "p (not q)", "(not p) r", "(not r) q"]),
        ("contraction", "p q", &["(= p q)", "(= p q) r", "(not (not (= p q)))"]),
        ("equiv2", "p q", &["p (not q)", "(not p) q", "p (not r)"]),
        ("trans", "a b|b c", &["(= a c)", "(= a b)", "(= c a)"]),
        (
            "cong",
            "a b",
            &["(= (f a c) (f b c))", "(= (f a a) (f b b))", "(= (f a c) (f c c))", "(= (f a c) b)"],
        ),
    ];
    for (rule, premises, clauses) in rows {
        for (place, clause) in clauses.iter().enumerate() {
            assert_eq!(follows(rule, premises, clause), place == 0, "{rule}: {clause}");
        }
    }
}

/// `polynomial` accepts the first of each group, and refuses the others.
#[test]
fn sums_are_compared_by_what_they_mean() {
    for (left, right, others) in [
        ("(bvadd x y)", "(bvadd y x)", ["(bvadd x x)", "x"]),
        (
            "(bvmul x (bvadd y z))",
            "(bvadd (bvmul x y) (bvmul z x))",
            ["(bvmul x y)", "(bvmul y z)"],
        ),
        ("(bvnot x)", "(bvadd (bvmul x #xf) #xf)", ["(bvmul x #xf)", "x"]),
        (
            "(bvadd x x)",
            "(concat ((_ extract 2 0) x) #b0)",
            ["(concat ((_ extract 3 1) x) #b0)", "#x0"],
        ),
        ("(bvmul (bvmul x #x4) #x4)", "#x0", ["x", "#x1"]),
        ("(= (bvadd x y) (bvadd x z))", "(= y z)", ["(= x z)", "true"]),
        ("(= (bvadd x #x1) x)", "false", ["true", "(= x #x1)"]),
        ("(= (bvmul x #x2) #x3)", "false", ["true", "(= x #x1)"]),
        ("(= (bvmul x #x3) #x1)", "(= x #xb)", ["(= x #x3)", "false"]),
        (
            "(= (bvmul x #x6) #x2)",
            "(= ((_ extract 2 0) x) #b011)",
            ["(= x #x3)", "(= ((_ extract 2 0) x) #b001)"],
        ),
        (
            "(= (bvmul x #x4) #x4)",
            "(= ((_ extract 1 0) x) #b01)",
            ["(= ((_ extract 2 0) x) #b001)", "(= ((_ extract 2 1) x) #b01)"],
        ),
        ("(= x y)", "(= y x)", ["(= x z)", "(= (bvmul x #x2) (bvmul y #x2))"]),
    ] {
        let step = |right: &str| format!("(step s0 (cl (= {left} {right})) :rule polynomial)");
        assert!(is_right(&step(right)), "{}", step(right));
        for other in others {
            assert!(!is_right(&step(other)), "{}", step(other));
        }
    }
}

#[test]
fn a_conjunction_can_contradict_an_inner_one() {
    let is_false =
        |formula: &str| is_right(&format!("(step s0 (cl (= {formula} false)) :rule conjunction)"));
    assert!(is_false("(and (and p q) (and r (not (and p q))))"));
    assert!(!is_false("(and p (and r (not (and p q))))"));
}

/// The first step gives `c` or `(not (not c))`, and the second one `(not c)`, for the same `c`.
#[test]
fn a_premise_can_say_what_the_clause_denies() {
    let follows = |clause: &str| {
        is_right(&format!(
            "(step s0 (cl (ite p q (not p)) p (not (not p))) :rule ite_neg1)
             (step s1 (cl (ite p q (not p)) (not p) (not q)) :rule ite_neg2)
             (step s2 (cl {clause}) :rule resolution :premises (s0 s1))"
        ))
    };
    assert!(follows("(ite p q (not p)) (not q) (not (not p))"));
    assert!(follows("(ite p q (not p)) (not q)"));
    assert!(!follows("(ite p q (not p)) q"));
    assert!(!follows("(ite p q (not p)) r"));
}

/// The second step has to follow from the first one.
#[test]
fn a_step_that_only_looks_related_is_refused() {
    let follows = |rule: &str, clause: &str| {
        is_right(&format!(
            "(step s0 (cl (not (and p q)) q) :rule and_pos)
             (step s1 (cl {clause}) :rule {rule} :premises (s0))"
        ))
    };
    assert!(follows("contraction", "q (not (and p q)) q"));
    assert!(!follows("contraction", "q"));
    assert!(follows("resolution", "q (not (and p q))"));
    // This makes the first clause true, which says nothing about this one.
    assert!(!follows("resolution", "(and p q) (not q)"));
}

#[test]
fn every_part_of_a_rewrite_counts() {
    for (is_allowed, args, equation) in [
        (true, "\"bvand-0\" x", "(= (bvand x #x0) #x0)"),
        (false, "\"bvand-0\" x", "(= (bvor x #x0) #x0)"),
        (false, "\"bvand-0\" x y", "(= (bvand x #x0) #x0)"),
        (true, "\"bvand-ones\" x", "(= (bvand x #xf) x)"),
        (false, "\"bvand-ones\" x", "(= (bvand x #x7) x)"),
        (true, "\"bvult-1\" x", "(= (bvult x #x1) (= x #x0))"),
        (false, "\"bvult-1\" x", "(= (bvult x #x2) (= x #x0))"),
        (true, "\"bvult-0\" x", "(= (bvult x #x0) false)"),
        (false, "\"bvult-0\" x", "(= (bvult #x0 x) false)"),
        (true, "\"bvshl-far\" x #x4", "(= (bvshl x #x4) #x0)"),
        (false, "\"bvshl-far\" x #x3", "(= (bvshl x #x3) #x0)"),
        (true, "\"eq-bvnot-bit\" w w", "(= (= (bvnot w) w) (not (= w w)))"),
        (false, "\"eq-bvnot-bit\" x y", "(= (= (bvnot x) y) (not (= x y)))"),
    ] {
        let step = format!("(step s0 (cl {equation}) :rule rewrite :args ({args}))");
        assert_eq!(is_right(&step), is_allowed, "{step}");
    }
}

#[test]
fn rewriting_follows_the_table() {
    let is_rewrite = |args: &str, equation: &str| {
        is_right(&format!("(step s0 (cl {equation}) :rule rewrite :args ({args}))"))
    };
    let pair = "(concat x y)";
    let low = format!("(= ((_ extract 2 1) {pair}) ((_ extract 2 1) y))");
    assert!(is_rewrite("\"extract-concat-low\" x y", &low));
    assert!(!is_rewrite("\"extract-concat-low\" y x", &low));
    assert!(!is_rewrite("\"extract-concat-low\" x", &low));
    assert!(!is_rewrite("\"extract-concat-high\" x y", &low));
    assert!(!is_rewrite("\"no such rule\" x y", &low));
    // The condition is that the place is within `y`.
    let high = format!("(= ((_ extract 5 1) {pair}) ((_ extract 5 1) (concat z y)))");
    assert!(!is_rewrite("\"extract-concat-low\" x y", &high));
    // Arguments can come in either order, and numbers have to be right.
    assert!(is_rewrite("\"bvand-0\" x", "(= (bvand #x0 x) #x0)"));
    assert!(!is_rewrite("\"bvand-0\" x", "(= (bvand #x1 x) #x1)"));
    // Only values can stand for some letters.
    assert!(is_rewrite("\"eq-bvnot-value\" x #x3", "(= (= (bvnot x) #x3) (= x (bvnot #x3)))"));
    assert!(!is_rewrite("\"eq-bvnot-value\" x y", "(= (= (bvnot x) y) (= x (bvnot y)))"));
    let shift = "(= (bvshl x #x1) (concat ((_ extract 2 0) x) #b0))";
    assert!(is_rewrite("\"bvshl-value\" x #x1", shift));
    assert!(!is_rewrite("\"bvshl-value\" x #x2", &shift.replace("#x1", "#x2")));
    // These two sums can't be equal.
    let differ = "(= (= (ite p x y) (bvadd x #x1)) (and (not p) (= y (bvadd x #x1))))";
    assert!(is_rewrite("\"eq-ite-not-then\" p x y (bvadd x #x1)", differ));
    let equal = "(= (= (ite p x y) z) (and (not p) (= y z)))";
    assert!(!is_rewrite("\"eq-ite-not-then\" p x y z", equal));
}

/// Rules for numbers. All of the first steps are true for all numbers.
const NUMBERS: &[(&str, &[&str])] = &[
    (
        "number",
        &[
            "(= (+ i j (- i)) j)",
            "(= (+ i j) i)",
            "(= (* 2 i) (* 3 i))",
            "(= (<= i j) (<= j i))",
            "(= (<= i j) (< i j))",
        ],
    ),
    // Only whole numbers have a next one.
    ("number", &["(= (< i j) (<= (+ i 1) j))", "(= (< s t) (<= (+ s 1.0) t))"]),
    ("number", &["(= (<= (* 2 i) 5) (<= i 2))", "(= (<= (* 2.0 s) 5.0) (<= s 2.0))"]),
    ("number", &["(= (= (* 2 i) (* 2 j)) (= j i))", "(= (= (* 2 i) (* 2 j)) (= j k))"]),
    ("number", &["(= (= (* 2 i) (+ (* 4 j) 1)) false)", "(= (= (* 2 i) (* 4 j)) false)"]),
    ("number", &["(= (= (* 2 i) 3) false)", "(= (= (* 2.0 s) 3.0) false)"]),
    ("number", &["(= (not (<= s t)) (< t s))", "(= (not (<= s t)) (<= t s))"]),
    ("number", &["(= (mod i 3) (- i (* 3 (div i 3))))", "(= (mod i 3) (- i (div i 3)))"]),
    ("number", &["(= (div (+ i 3) 3) (+ (div i 3) 1))", "(= (div (+ i 1) 3) (+ (div i 3) 1))"]),
    ("number", &["(= (div i (- 3)) (- (div i 3)))", "(= (div i (- 3)) (div i 3))"]),
    ("number", &["(= (div (div i 2) 3) (div i 6))", "(= (div (div i 2) 3) (div i 5))"]),
    ("number", &["(= (* s (+ s t)) (+ (* s s) (* s t)))", "(= (* s (+ s t)) (* s t))"]),
    ("number", &["(= (abs i) (ite (< i 0) (- i) i))", "(= (abs i) (ite (< i 0) i (- i)))"]),
    ("number", &["(= (< i j k) (and (< i j) (< j k)))", "(= (< i j k) (and (< i j) (< i k)))"]),
    ("number", &["(= (is_int s) (= s (to_real (to_int s))))", "(= (is_int s) (= s t))"]),
    ("number", &["(= ((_ divisible 3) i) (= (mod i 3) 0))", "(= ((_ divisible 3) i) (= i 0))"]),
    ("number", &["(= (to_int (+ s 1.0)) (+ (to_int s) 1))", "(= (to_int (+ s 0.5)) (to_int s))"]),
    (
        "la_equality",
        &[
            "(= i j) (not (<= i j)) (not (<= j i))",
            "(= i j) (not (<= i j)) (not (<= i j))",
            "(= i j) (not (<= i j)) (<= j i)",
            "(= i j) (not (<= i j))",
        ],
    ),
    ("la_equality", &["(not (= i j)) (<= j i)", "(= i j) (<= j i)", "(not (= i j)) (<= j k)"]),
    (
        "la_definition",
        &[
            "(not p) (<= (ite p i j) i)",
            "p (<= (ite p i j) i)",
            "(not q) (<= (ite p i j) i)",
            "(not p) (<= (ite p i j) j)",
        ],
    ),
    ("la_definition", &["p (<= j (ite p i j))", "p (<= i (ite p i j))"]),
    (
        "la_definition",
        &["(<= (* 3 (div i 3)) i)", "(<= (* 2 (div i 3)) i)", "(<= (* (- 3) (div i (- 3))) i)"],
    ),
    (
        "la_definition",
        &[
            "(< i (+ (* 3 (div i 3)) 3))",
            "(< i (+ (* 3 (div i 3)) 2))",
            "(< i (* 3 (div i 3)))",
            "(< j (+ (* 3 (div i 3)) 3))",
        ],
    ),
    (
        "la_definition",
        &[
            "(< s (+ (to_real (to_int s)) 1.0))",
            "(< s (+ (to_real (to_int s)) 0.5))",
            "(< (to_real (to_int s)) s)",
        ],
    ),
    ("la_definition", &["(<= (to_real (to_int s)) s)", "(<= s (to_real (to_int s)))"]),
];

#[test]
fn steps_about_numbers_have_to_be_true() {
    check_rules(NUMBERS);
}

/// Each clause with the factors that show that its formulas can't all be false, and whether
/// they do.
#[test]
fn factors_have_to_give_a_contradiction() {
    let chain = "(not (<= s t)) (not (<= t 1.0)) (<= s 1.0)";
    for (clause, factors, is_expected) in [
        (chain, "1.0 1.0 1.0", true),
        (chain, "2.0 2.0 2.0", true),
        (chain, "1.0 1.0 0.0", false),
        (chain, "1.0 2.0 1.0", false),
        (chain, "1.0 1.0", false),
        (chain, "0.0 0.0 0.0", false),
        // The first bound says nothing that the second one contradicts.
        ("(not (<= s 1.0)) (not (<= s 2.0))", "1.0 (- 1.0)", false),
        ("(not (<= s (- 1.0)))", "1.0", false),
        // The sum is 0 <= 0, unless one of them is strict.
        ("(not (<= s t)) (not (<= t s))", "1.0 1.0", false),
        ("(not (<= s t)) (not (< t s))", "1.0 1.0", true),
        ("(not (<= i j)) (<= i j)", "1.0 1.0", true),
        ("(<= i 2) (not (< i 3))", "1.0 1.0", true),
        ("(<= s 2.0) (not (< s 3.0))", "1.0 1.0", false),
        ("(<= i 2) (<= 3 i)", "1.0 1.0", true),
        ("(not (<= (+ i j) 1)) (not (<= 1 i)) (not (<= 1 j))", "1.0 1.0 1.0", true),
        ("(not (<= (+ i j) 2)) (not (<= 1 i)) (not (<= 1 j))", "1.0 1.0 1.0", false),
        ("(not (= i j)) (<= i j)", "1.0 1.0", false),
    ] {
        let step = format!("(step s0 (cl {clause}) :rule la_generic :args ({factors}))");
        assert_eq!(is_right(&step), is_expected, "{step}");
    }
}

/// Whether steps are right in which `X` and `Y` stand for variables with the numbers 1 and 0.
fn is_right_inside(steps: &str) -> bool {
    let binders =
        steps.replace("ALL-X", "forall ((x@1 Int))").replace("ALL-Y", "forall ((y@0 Int))");
    is_right(&binders.replace('X', "(as x@1 Int)").replace('Y', "(as y@0 Int)"))
}

/// Whether `quantifier` may make this of a formula. `B` is a variable for formulas.
fn is_quantifier_step(left: &str, right: &str, args: &str) -> bool {
    let args = if args.is_empty() { String::new() } else { format!(":args ({args})") };
    let step = format!("(step s0 (cl (= {left} {right})) :rule quantifier {args})");
    is_right_inside(&step.replace("ALL-B", "forall ((b@1 Bool))").replace("B ", "(as b@1 Bool) "))
}

/// Each formula with what `quantifier` makes of it, the arguments, and whether that is right.
#[test]
fn quantifiers_keep_their_meaning() {
    for (left, right, args, is_expected) in [
        ("(exists ((x@1 Int)) (< X i))", "(not (ALL-X (not (< X i))))", "", true),
        ("(exists ((x@1 Int)) (< X i))", "(not (ALL-X (< X i)))", "", false),
        ("(exists ((x@1 Int)) (< X i))", "(ALL-X (not (< X i)))", "", false),
        ("(exists ((x@1 Int)) (< X i))", "(=> (ALL-X (not (< X i))) p)", "", false),
        ("(ALL-X p)", "p", "", true),
        ("(ALL-X (< X i))", "(< X i)", "", false),
        ("(forall ((x@1 Int) (z@2 Int)) (< X i))", "(ALL-X (< X i))", "", true),
        ("(ALL-X (! (< X i) :pattern ((+ X i))))", "(ALL-X (< X i))", "", true),
        ("(ALL-X (< X i))", "(ALL-X (< X j))", "", false),
        ("(ALL-X (and (< X i) p))", "(and (ALL-X (< X i)) (ALL-X p))", "", true),
        ("(ALL-X (and (< X i) p))", "(and (ALL-X (< X i)) p)", "", true),
        ("(ALL-X (and (< X i) p))", "(and (ALL-X (< X i)) q)", "", false),
        ("(ALL-X (ALL-Y (< X Y)))", "(forall ((x@1 Int) (y@0 Int)) (< X Y))", "", true),
        ("(ALL-X (ALL-Y (< X Y)))", "(ALL-Y (< X Y))", "", false),
    ] {
        assert_eq!(is_quantifier_step(left, right, args), is_expected, "{left} {right} {args}");
    }
}

/// The same for steps in which a variable disappears, because the body can only be false for one
/// value.
#[test]
fn known_variables_disappear() {
    for (left, right, args, is_expected) in [
        ("(ALL-X (not (and (= X i) (< X j))))", "(not (and (= i i) (< i j)))", "X i", true),
        ("(ALL-X (not (and (= X i) (< X j))))", "(not (and (= i i) (< i j)))", "", false),
        ("(ALL-X (not (and (= X i) (< X j))))", "(not (and (= j i) (< j j)))", "X j", false),
        ("(ALL-X (not (and (< X i) (< X j))))", "(not (and (< i i) (< i j)))", "X i", false),
        ("(ALL-B (not (and B p)))", "(not (and true p))", "B true", true),
        ("(ALL-B (not (and B p)))", "(not (and false p))", "B false", false),
        ("(ALL-B (not (and (not B ) p)))", "(not (and (not false) p))", "B false", true),
        ("(ALL-B (not (and (not B ) p)))", "(not (and (not true) p))", "B true", false),
        ("(ALL-X (not (= (+ X i) j)))", "(not (= (+ (- j i) i) j))", "X (- j i)", true),
        ("(ALL-X (not (= (* 2 X) j)))", "(not (= (* 2 j) j))", "X j", false),
        ("(ALL-X (not (= X (+ X i))))", "(not (= (+ X i) (+ (+ X i) i)))", "X (+ X i)", false),
        // The variable of the value would be another one inside.
        (
            "(ALL-X (not (and (= X Y) (ALL-Y (< X Y)))))",
            "(not (and (= Y Y) (ALL-Y (< Y Y))))",
            "X Y",
            false,
        ),
    ] {
        assert_eq!(is_quantifier_step(left, right, args), is_expected, "{left} {right} {args}");
    }
}

#[test]
fn equal_bodies_make_equal_quantifiers() {
    let inside = "(step s0 (cl (= (< (+ X 0) i) (< X i))) :rule number)";
    let around =
        "(step s1 (cl (= (ALL-X (< (+ X 0) i)) (ALL-X (< X i)))) :rule cong :premises (s0))";
    assert!(is_right_inside(&format!("{inside} {around}")));
    assert!(!is_right_inside(&around.replace(":premises (s0)", "")));
    assert!(!is_right_inside(&format!("{inside} {}", around.replace("(< X i)", "(< X j)"))));
    // The premise has to be about this body.
    let other = inside.replace(" i)", " j)");
    assert!(!is_right_inside(&format!("{other} {}", around.replace("(< X i)", "(< X j)"))));
    // Two formulas that agree for one value of a variable needn't agree for all.
    let step = "(step s0 (cl (not (= X X)) (not (= (< X i) (< X j)))
        (= (ALL-X (< X i)) (ALL-X (< X j)))) :rule eq_congruent)";
    assert!(!is_right_inside(step));
    let step = "(step s0 (cl (= (= (ALL-X (< X i)) (ALL-X (< X i))) true)) :rule evaluate)";
    assert!(!is_right_inside(step));
}

#[test]
fn instances_fit_their_quantifier() {
    for (clause, args, is_expected) in [
        ("(not (ALL-X (< X i))) (< j i)", "j", true),
        ("(not (ALL-X (< X i))) (< j i)", "i", false),
        ("(not (ALL-X (< X i))) (< j i)", "j j", false),
        ("(not (ALL-X p)) p", "j", true),
        ("(not (ALL-X p)) p", "p", false),
        ("(not (ALL-X (< X i))) (< j i)", "s", false),
        ("(ALL-X (< X i)) (< j i)", "j", false),
        ("(not (exists ((x@1 Int)) (< X i))) (< j i)", "j", false),
        ("(not (ALL-X (ALL-Y (< X Y)))) (ALL-Y (< Y Y))", "Y", false),
    ] {
        let step = format!("(step s0 (cl {clause}) :rule forall_inst :args ({args}))");
        assert_eq!(is_right_inside(&step), is_expected, "{step}");
    }
}

#[test]
fn examples_belong_to_one_formula() {
    let name = "(define-fun @e () Int (@quantifiers_skolemize (ALL-X (< X i)) 0))";
    // There is only one, whatever its names are.
    let other = name.replace("@e", "@d");
    let clause = "(cl (ALL-X (< X i)) (not (< @d i)))";
    let step = format!("(step s0 {clause} :rule forall_example :args (@e))");
    assert!(is_right_inside(&format!("{name} {other} {step}")));
    for (clause, args, is_expected) in [
        ("(ALL-X (< X i)) (not (< @e i))", "@e", true),
        ("(ALL-X (< X i)) (< @e i)", "@e", false),
        ("(ALL-X (< X i)) (not (< @e j))", "@e", false),
        ("(ALL-X (< X i)) (not (< j i))", "j", false),
        ("(ALL-X (< X j)) (not (< @e j))", "@e", false),
        ("(not (ALL-X (< X i))) (not (< @e i))", "@e", false),
    ] {
        let step = format!("{name} (step s0 (cl {clause}) :rule forall_example :args ({args}))");
        assert_eq!(is_right_inside(&step), is_expected, "{step}");
    }
    for formula in ["(ALL-X (< X Y))", "(exists ((x@1 Int)) (< X i))", "p"] {
        let name = name.replace("(ALL-X (< X i))", formula);
        let error = std::panic::catch_unwind(|| is_right_inside(&name)).is_err();
        assert!(error, "{formula}");
    }
    let name = name.replace(" 0))", " 1))");
    assert!(std::panic::catch_unwind(|| is_right_inside(&name)).is_err());
}

/// Each side of an equation with `x`, and a value that `X` needs to have for that.
#[test]
fn operations_on_bits_are_undone() {
    for (whole, value, is_expected) in [
        ("X", "x", true),
        ("(bvnot X)", "(bvnot x)", true),
        ("(bvneg X)", "(bvneg x)", true),
        ("(bvneg X)", "(bvnot x)", false),
        ("(bvxor y X z)", "(bvxor x y z)", true),
        ("(bvxor y X z)", "(bvxor x y y)", false),
        ("(bvadd y X z)", "(bvadd x (bvneg y) (bvneg z))", true),
        ("(bvadd y X z)", "(bvadd x (bvneg y))", false),
        ("(bvadd y X)", "(bvadd x y)", false),
        ("(bvsub X y)", "(bvadd x y)", true),
        ("(bvsub X y)", "(bvsub y x)", false),
        ("(bvsub X y)", "(bvadd x z)", false),
        ("(bvsub y X)", "(bvsub y x)", true),
        ("(bvsub y X)", "(bvsub x y)", false),
        ("(bvsub y X)", "(bvsub z x)", false),
        ("(bvmul #x3 X)", "(bvmul #xb x)", true),
        ("(bvmul #x3 X)", "(bvmul #x5 x)", false),
        ("(bvmul y X)", "(bvmul y x)", false),
        ("(bvand y X)", "(bvand x y)", false),
        ("(bvneg (bvxor X y))", "(bvxor (bvneg x) y)", true),
        ("(bvneg (bvxor X y))", "(bvneg (bvxor x y))", false),
        ("(bvadd X X)", "(bvadd x (bvneg X))", false),
        ("(bvadd X (bvand X y))", "(bvadd x (bvneg (bvand X y)))", false),
    ] {
        for equation in [format!("(= {whole} x)"), format!("(= x {whole})")] {
            let all = format!("(forall ((v@0 (_ BitVec 4))) (not {equation}))");
            let one = format!("(not {})", equation.replace('X', value));
            let step = format!("(step s0 (cl (= {all} {one})) :rule quantifier :args (X {value}))");
            let step = step.replace('X', "(as v@0 (_ BitVec 4))");
            assert_eq!(is_right(&step), is_expected, "{step}");
        }
    }
}

const FLOATS: &str =
    "(define-sort H () Float16) (declare-fun h () H) (declare-fun m () RoundingMode)
        (declare-fun f (H) Bool) (declare-fun a () (Array H H)) (declare-fun i () (_ BitVec 16))
        (declare-fun n () Int) (assert false)";

/// Check a proof whose only interesting part is one step with floating-point numbers.
fn check_bits(declare: &str, equation: &str) -> Result<(), String> {
    let step = format!("(step s1 (cl (= {equation})) :rule fp_bits)");
    let rest = "(assume s2 false) (step s3 (cl (not false)) :rule false)
        (step s4 (cl) :rule resolution :premises (s2 s3))";
    check(FLOATS, &format!("{declare} {step} {rest}"))
}

/// Which bits stand for a number is tried out, for many values.
#[test]
fn bits_have_to_give_the_number() {
    let nan = "(or (= B #x7e00) (not (= ((_ extract 14 10) B) #b11111))
        (= ((_ extract 9 0) B) #b0000000000))";
    let declare = "(declare-fun @fp.bits.h () (_ BitVec 16))
        (declare-fun @fp.bits.m () (_ BitVec 3))
        (declare-fun @fp.bits.f ((_ BitVec 16)) Bool)
        (declare-fun @fp.bits.a () (Array (_ BitVec 16) (_ BitVec 16)))";
    for (term, bits, is_expected) in [
        ("h", "((_ to_fp 5 11) B)", true),
        ("h", "((_ to_fp 5 11) (bvadd B #x0001))", false),
        ("(fp.neg h)", "((_ to_fp 5 11) (bvxor B #x8000))", true),
        ("(fp.neg h)", "((_ to_fp 5 11) (bvor B #x8000))", false),
        ("(fp.isNegative h)", "(bvugt B #x8000)", false),
        ("(= m RTZ)", "(bvuge @fp.bits.m #b100)", true),
        ("(= m RTZ)", "(= @fp.bits.m #b100)", false),
        // As an argument, NaN has only one form.
        ("(f h)", &format!("(ite {nan} (@fp.bits.f B) (@fp.bits.f #x7e00))"), true),
        ("(f h)", "(@fp.bits.f B)", false),
        (
            "(select a h)",
            &format!("((_ to_fp 5 11) (select @fp.bits.a (ite {nan} B #x7e00)))"),
            true,
        ),
        ("(select a h)", "((_ to_fp 5 11) (select @fp.bits.a B))", false),
        ("(= ((_ to_fp 5 11) i) h)", "(= i B)", false),
        ("(< n 100)", "true", true),
        ("(< n 5)", "true", false),
    ] {
        let bits = bits.replace("B)", "@fp.bits.h)").replace("B ", "@fp.bits.h ");
        let error = check_bits(declare, &format!("{term} {bits}")).err();
        assert_eq!(error.is_none(), is_expected, "{term} {bits} {error:?}");
        assert!(error.is_none_or(|error| error.contains("fp_bits is wrong")), "{term} {bits}");
    }
}

#[test]
fn only_known_numbers_have_bits() {
    for (declare, step, reason) in [
        ("(declare-fun @fp.bits.h () (_ BitVec 15))", "h ((_ to_fp 5 10) @fp.bits.h)", ""),
        (
            "(declare-fun @fp.bits.h () (_ BitVec 15))",
            "(= h h) (= @fp.bits.h #b000000000000000)",
            "nothing",
        ),
        ("(declare-fun @fp.bits.x () (_ BitVec 16))", "(= h h) (= @fp.bits.x i)", "nothing"),
        ("(declare-fun @fp.bits.m () (_ BitVec 4))", "(= m m) (= @fp.bits.m #x0)", "nothing"),
        ("(declare-fun x () (_ BitVec 16))", "(= h h) (= x i)", "can't declare"),
        ("", "(forall ((x@0 Int)) (= (as x@0 Int) 0)) true", "fp_bits is wrong"),
    ] {
        let error = check_bits(declare, step).unwrap_err();
        assert!(error.contains(reason), "{step} {error}");
    }
}
