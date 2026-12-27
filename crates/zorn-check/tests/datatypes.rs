//! Right and wrong steps about datatypes.

use zorn_check::replay::check_replies;

const TERMS: &str = "
    (declare-datatype List ((nil) (cons (head Int) (tail List)) (skip (rest List))
        (twice (other List) (last List))))
    (declare-datatype Pair ((pair (one Int) (two Int))))
    (declare-datatype Color ((red) (green)))
    (declare-fun x () List) (declare-fun y () List) (declare-fun z () List)
    (declare-fun p () Pair) (declare-fun c () Color) (declare-fun i () Int) (declare-fun j () Int)
    (assert false)";

/// Whether a step is right. It stands in a proof that has nothing else to do.
fn is_right(rule: &str, clause: &str) -> bool {
    let script = format!("{TERMS} (check-sat) (get-proof)");
    let proof = format!(
        "unsat ((step s0 (cl {clause}) :rule {rule}) (step s1 (cl (not false)) :rule false)
         (assume s2 false) (step s3 (cl) :rule resolution :premises (s2 s1)))"
    );
    match check_replies(&script, &proof) {
        Ok(_) => true,
        Err(error) if error.contains("this step is wrong") => false,
        Err(error) => panic!("{clause}: {error}"),
    }
}

/// Look at clauses that a rule allows, and at others that it doesn't.
fn check(rule: &str, right: &[&str], wrong: &[&str]) {
    for (clauses, is_expected) in [(right, true), (wrong, false)] {
        for clause in clauses {
            assert_eq!(is_right(rule, clause), is_expected, "{rule} {clause}");
        }
    }
}

#[test]
fn terms_are_simplified_to_what_they_mean() {
    let right = [
        "(= (head (cons i x)) i)",
        "(= (tail (cons i x)) x)",
        "(= ((_ is cons) (cons i x)) true)",
        "(= ((_ is nil) (cons i x)) false)",
        "(= ((_ is pair) p) true)",
        "(= ((_ is red) c) (= c red))",
        "(= (= (cons i x) (cons j y)) (and (= i j) (= x y)))",
        "(= (= (skip x) (skip y)) (= x y))",
        "(= (= (cons i x) nil) false)",
        "(= (= x (cons i (skip x))) false)",
        "(= (= (cons i (skip x)) x) false)",
    ];
    let wrong = [
        "(= (head (cons i x)) j)",
        "(= (tail (cons i x)) y)",
        "(= (tail (skip x)) x)",
        "(= (rest (cons i x)) x)",
        "(= ((_ is cons) (cons i x)) false)",
        "(= ((_ is nil) (cons i x)) true)",
        "(= ((_ is cons) x) true)",
        "(= ((_ is pair) p) false)",
        "(= ((_ is red) c) (= c green))",
        "(= (= (cons i x) (cons j y)) (= i j))",
        "(= (= (cons i x) (cons j y)) (or (= i j) (= x y)))",
        "(= (= (cons i x) (cons j y)) (and (= i j) (= x z)))",
        "(= (= (cons i x) (cons j y)) (and (= i j) (= x y) (= x z)))",
        "(= (= (cons i x) (cons j y)) (or (= i j) (= x y) (= x z)))",
        "(= (= (cons i x) (cons j y)) false)",
        "(= (= (skip x) (skip y)) (= x z))",
        "(= (= (cons i x) nil) true)",
        "(= (= red green) true)",
        "(= (= x (cons i (skip y))) false)",
        "(= (= x x) false)",
        "(= (= x (tail x)) false)",
    ];
    check("dt_simplify", &right, &wrong);
}

#[test]
fn fields_and_tests_follow_from_the_constructor() {
    let right = [
        "(= (head (cons i x)) i)",
        "(not (= y (cons i x))) (= (head y) i)",
        "(not (= (cons i x) y)) (= (tail y) x)",
        "(not (= y (cons i x))) ((_ is cons) y)",
        "(not (= y (cons i x))) (not ((_ is skip) y))",
        "(not (= y (cons i x))) (not (= y nil))",
    ];
    let wrong = [
        "(= (head (cons i x)) j)",
        "(= (head y) i)",
        "(= y (cons i x)) (= (head y) i)",
        "(= i j) (= (head (cons i x)) i)",
        "(not (= y (cons i x))) (= (head z) i)",
        "(not (= y (cons i x))) (= (head y) j)",
        "(not (= y (skip x))) (= (tail y) x)",
        "(= (other (skip x)) x)",
        "(not (= y (cons i x))) (not ((_ is cons) y))",
        "(not (= y (cons i x))) ((_ is skip) y)",
        "(not (= y (cons i x))) ((_ is cons) z)",
        "(not (= y (cons i x))) (= y nil)",
        "(not (= y z)) ((_ is cons) y)",
    ];
    check("dt_collapse", &right, &wrong);
}

#[test]
fn each_term_has_one_constructor() {
    let right = ["(not (= (cons i x) (skip y)))", "(not (= nil (cons i x)))"];
    let wrong = [
        "(not (= (cons i x) (cons j y)))",
        "(not (= x nil))",
        "(= nil (cons i x))",
        "(not (= x y))",
    ];
    check("dt_distinct", &right, &wrong);
    let right = [
        "((_ is nil) x) ((_ is cons) x) ((_ is skip) x) ((_ is twice) x)",
        "(= x nil) ((_ is cons) x) ((_ is skip) x) ((_ is twice) x)",
        "(= c red) (= c green)",
        "((_ is pair) p)",
    ];
    let wrong = [
        "((_ is nil) x) ((_ is cons) x)",
        "((_ is nil) x) ((_ is cons) x) ((_ is skip) x) ((_ is twice) y)",
        "((_ is nil) x) ((_ is cons) x) ((_ is skip) x) (not ((_ is twice) x))",
        "(= c red)",
    ];
    check("dt_split", &right, &wrong);
    let right = [
        "(not ((_ is nil) x)) (not ((_ is cons) x))",
        "(not (= x nil)) (not ((_ is cons) x))",
        "(not (= c red)) (not (= c green))",
    ];
    let wrong = [
        "(not ((_ is nil) x)) (not ((_ is nil) x))",
        "(not ((_ is nil) x)) (not ((_ is cons) y))",
        "(not ((_ is nil) x)) ((_ is cons) x)",
        "(not (= x y)) (not ((_ is cons) x))",
    ];
    check("dt_unique", &right, &wrong);
}

#[test]
fn a_term_is_made_of_its_fields() {
    let right =
        ["(not (= (cons i x) (cons j y))) (= i j)", "(not (= (cons i x) (cons j y))) (= x y)"];
    let wrong = [
        "(not (= (cons i x) (cons j y))) (= x z)",
        "(= (cons i x) (cons j y)) (= i j)",
        "(not (= (cons i x) (skip y))) (= x y)",
        "(not (= (skip x) (twice y z))) (= x y)",
        "(not (= (pair i j) (pair j i))) (= i i)",
        "(not (= x y)) (= i j)",
    ];
    check("dt_injective", &right, &wrong);
    let right = [
        "(not ((_ is cons) x)) (= x (cons (head x) (tail x)))",
        "(not (= x nil)) (= x nil)",
        "(not ((_ is pair) p)) (= p (pair (one p) (two p)))",
    ];
    let wrong = [
        "((_ is cons) x) (= x (cons (head x) (tail x)))",
        "(not ((_ is skip) x)) (= x (cons (head x) (tail x)))",
        "(not ((_ is cons) y)) (= x (cons (head x) (tail x)))",
        "(not ((_ is cons) x)) (= x (cons (head y) (tail x)))",
        "(not ((_ is cons) x)) (= x (cons i (tail x)))",
        "(not ((_ is pair) p)) (= p (pair (two p) (one p)))",
        "(not ((_ is cons) x)) (= y (cons (head x) (tail x)))",
    ];
    check("dt_inst", &right, &wrong);
}

#[test]
fn nothing_is_inside_of_itself() {
    let right = [
        "(not (= x (cons i x)))",
        "(not (= x (cons i (skip x))))",
        "(not (= x (cons i y))) (not (= y (skip x)))",
        "(not (= y (skip x))) (not (= x (cons i y)))",
    ];
    let wrong = [
        "(not (= x (cons i y)))",
        "(not (= x y))",
        "(not (= x (tail x)))",
        "(not (= x (cons i y))) (not (= y (skip z)))",
        "(not (= x (cons i y))) (not (= z (skip x)))",
        "(not (= x (cons i y))) (not (= y (skip z))) (not (= z (skip y)))",
        "(= x (cons i x))",
    ];
    check("dt_cycle", &right, &wrong);
}
