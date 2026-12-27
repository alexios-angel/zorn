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
