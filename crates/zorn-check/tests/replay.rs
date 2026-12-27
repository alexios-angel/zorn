//! Right and wrong replies to small scripts.

use zorn_check::replay::check_replies;

const SCRIPT: &str = "
    (declare-sort U 0)
    (declare-const a U) (declare-const b U)
    (declare-fun f (U) (_ BitVec 8))
    (declare-const |odd name| (_ BitVec 8))
    (define-fun next ((x (_ BitVec 8))) (_ BitVec 8) (bvadd x #x01))
    (assert (distinct a b))
    (push)
    (assert (= (f a) (next (f b))))
    (check-sat-assuming ((= |odd name| (f b))))
    (get-model)
    (pop)
    (check-sat)
    (get-model)";

/// A model with these values for `(f a)`, `b` and `|odd name|`. `a` is the element 0.
fn model(f_of_a: &str, b: usize, odd: &str) -> String {
    format!(
        "((define-fun a () U (as @U_0 U))
          (define-fun b () U (as @U_{b} U))
          (define-fun f ((x U)) (_ BitVec 8) (ite (= x (as @U_0 U)) {f_of_a} #x03))
          (define-fun |odd name| () (_ BitVec 8) {odd}))"
    )
}

/// Replies that give the same model to both questions.
fn replies(f_of_a: &str, b: usize, odd: &str) -> String {
    let model = model(f_of_a, b, odd);
    format!("sat {model} sat {model}")
}

fn error(replies: &str) -> String {
    check_replies(SCRIPT, replies).unwrap_err()
}

#[test]
fn a_right_model_is_accepted() {
    let checked = check_replies(SCRIPT, &replies("#x04", 1, "#x03")).unwrap();
    assert_eq!((checked.answers, checked.models), ([2, 0, 0], 2));
}

#[test]
fn a_wrong_model_is_refused() {
    // The assertions about `f` and about `a` and `b`, and the assumption.
    for (replies, line) in [
        (replies("#x05", 1, "#x03"), 9),
        (replies("#x04", 0, "#x03"), 7),
        (replies("#x04", 1, "#x02"), 10),
    ] {
        let error = error(&replies);
        assert!(error.contains(&format!("line {line}")), "{error}");
        assert!(error.contains("false in the model"), "{error}");
    }
}

#[test]
fn a_question_counts_only_its_own_formulas() {
    let (first, second) = (model("#x04", 1, "#x03"), model("#xff", 1, "#xff"));
    let checked = check_replies(SCRIPT, &format!("sat {first} sat {second}")).unwrap();
    assert_eq!(checked.models, 2);
    assert!(error(&format!("sat {second} sat {first}")).contains("line 9"));
}

#[test]
fn an_assumption_counts_only_for_its_question() {
    let script =
        "(declare-const p Bool) (check-sat-assuming (p)) (get-model) (check-sat) (get-model)";
    let replies = "sat ((define-fun p () Bool true)) sat ((define-fun p () Bool false))";
    assert_eq!(check_replies(script, replies).unwrap().models, 2);
}

#[test]
fn incomplete_replies_are_refused() {
    let right = replies("#x04", 1, "#x03");
    let without_b = right.replacen("(define-fun b () U (as @U_1 U))", "", 1);
    for (replies, reason) in [
        (without_b.as_str(), "b"),
        ("sat", "missing"),
        ("sat () sat ()", "a"),
        (&format!("{right} sat"), "sat"),
        ("maybe", "maybe"),
    ] {
        let error = error(replies);
        assert!(error.contains(reason), "{error}");
    }
}

#[test]
fn other_replies_are_skipped() {
    let script = "(declare-const p Bool) (assert p) (check-sat) (get-value (p)) (get-model)
        (assert (not p)) (check-sat) (get-model) (get-unsat-core)";
    let model = "((define-fun p () Bool true))";
    let replies = format!("sat ((p true)) {model} unsat (error \"there is (none\") ()");
    let checked = check_replies(script, &replies).unwrap();
    assert_eq!((checked.answers, checked.models, checked.proofs), ([1, 1, 0], 1, 0));
    // This text looks like an answer.
    assert!(check_replies("(echo \"sat\") (check-sat)", "sat unsat").is_err());
}

/// SMT-LIB leaves open what these operators give, so the model has to say it.
#[test]
fn open_cases_of_floats_are_part_of_the_model() {
    let script = "(declare-const p (_ FloatingPoint 2 5)) (declare-const q (_ FloatingPoint 2 5))
        (assert (= (fp.max p q) p))
        (assert (= ((_ fp.to_ubv 7) RTP ((_ to_fp 2 5) RNE 3.875)) #b0000100))
        (assert (= ((_ fp.to_sbv 2) RTP ((_ to_fp 2 5) RNE 3.875)) #b01))
        (check-sat) (get-model)";
    let reply = |is_negative: bool, word: &str| {
        format!(
            "sat ((define-fun p () (_ FloatingPoint 2 5) (_ -zero 2 5))
             (define-fun q () (_ FloatingPoint 2 5) (_ +zero 2 5))
             (define-fun @fp.max0_2_5 ((x (_ FloatingPoint 2 5))) Bool {is_negative})
             (define-fun @fp.to_ubv7_2_5 ((r RoundingMode) (x (_ FloatingPoint 2 5)))
                (_ BitVec 7) #b1111111)
             (define-fun @fp.to_sbv2_2_5 ((r RoundingMode) (x (_ FloatingPoint 2 5)))
                (_ BitVec 2) {word}))"
        )
    };
    assert_eq!(check_replies(script, &reply(true, "#b01")).unwrap().models, 1);
    for (reply, line) in [(reply(false, "#b01"), 2), (reply(true, "#b11"), 4)] {
        let error = check_replies(script, &reply).unwrap_err();
        assert!(error.contains(&format!("line {line} is false in the model")), "{error}");
    }
}

/// Few values are all tried. Of many, a few can only show that a model is wrong.
#[test]
fn quantifiers_are_tried_for_values() {
    let check = |sort: &str, formula: &str, value: &str| {
        let script = format!("(declare-sort U 0) (declare-const a {sort}) (assert {formula})");
        let reply = format!("sat (\n ; cardinality of U is 2\n (define-fun a () {sort} {value}))");
        check_replies(&format!("{script} (check-sat) (get-model)"), &reply)
            .map(|checked| (checked.models, checked.open_models))
            .map_err(|error| assert!(error.contains("false in the model"), "{error}"))
    };
    let word = "(_ BitVec 3)";
    let least = "(forall ((x (_ BitVec 3))) (bvule a x))";
    assert_eq!(check(word, least, "#b000"), Ok((1, 0)));
    assert_eq!(check(word, least, "#b111"), Err(()));
    let next = "(forall ((x (_ BitVec 3))) (exists ((y (_ BitVec 3))) (= (bvadd x a) y)))";
    assert_eq!(check(word, next, "#b101"), Ok((1, 0)));
    // The second element has no name in the model.
    assert_eq!(check("U", "(forall ((x U)) (= x a))", "(as @U_0 U)"), Err(()));
    assert_eq!(check("U", "(exists ((x U)) (distinct x a))", "(as @U_0 U)"), Ok((1, 0)));
    assert_eq!(check("Int", "(forall ((x Int)) (< x a))", "5"), Err(()));
    assert_eq!(check("Int", "(forall ((x Int)) (< (* 2 x) (+ a (* 2 x))))", "5"), Ok((0, 1)));
    assert_eq!(check("Int", "(exists ((x Int)) (= (* 3 x) a))", "3000"), Ok((1, 0)));
    // It doesn't matter whether there is such a number.
    let either = "(or (exists ((x Int)) (= (* 3 x) a)) (= a 5000))";
    assert_eq!(check("Int", either, "5000"), Ok((1, 0)));
    assert_eq!(check("Int", either, "5001"), Ok((0, 1)));
}
