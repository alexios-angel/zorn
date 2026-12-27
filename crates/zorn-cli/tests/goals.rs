//! Scripts with goals. The expected replies are those of Z3 5.3.3, unless a comment says why not.

use std::io::Write;
use std::process::{Command, Stdio};

const DECLARATIONS: &str = "
    (declare-const x Int) (declare-const y Int) (declare-const r Real)
    (declare-const b (_ BitVec 8)) (declare-const p Bool) (declare-const q Bool)
    (declare-fun f (Int) Int) (declare-const a (Array Int Int))
    (declare-const s Real) (declare-const h (Array Real Int))
    ";

/// What the program prints for a script about the unknowns above, on one line.
fn ask(script: &str) -> String {
    let mut program = Command::new(env!("CARGO_BIN_EXE_zorn"))
        .args(["-in", "-T:20"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let input = [DECLARATIONS, script].concat();
    program.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
    let output = program.wait_with_output().unwrap();
    let text = String::from_utf8(output.stdout).unwrap();
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn check(cases: &[(&str, &str)]) {
    for (script, reply) in cases {
        assert_eq!(ask(script), *reply, "{script}");
    }
}

#[test]
fn numbers_have_optima() {
    check(&[
        (
            "(assert (< x 5)) (assert (< (+ x y) 7)) (assert (> y 0)) (maximize x)
             (minimize (- y x)) (check-sat) (get-objectives) (get-value (x y))",
            "sat (objectives (x 4) ((- y x) (- 3)) ) ((x 4) (y 1))",
        ),
        ("(assert (> x 5)) (maximize x) (check-sat) (get-objectives)", "sat (objectives (x oo) )"),
        // One of the choices has no whole solution, and no bound that would end the search there.
        (
            "(assert (> x (div y 2))) (assert (not (<= (* 2 y) (mod (f 0) 3))))
             (maximize (mod (ite (<= r x) x (f 0)) 3)) (check-sat)",
            "sat",
        ),
        (
            "(assert (< x 5)) (minimize x) (check-sat) (get-objectives)",
            "sat (objectives (x (* (- 1) oo)) )",
        ),
        (
            "(assert (<= (* 3 x) 10)) (maximize x) (check-sat) (get-objectives)",
            "sat (objectives (x 3) )",
        ),
        (
            "(assert (<= (* 2.0 r) 7.0)) (maximize r) (check-sat) (get-objectives)",
            "sat (objectives (r (/ 7.0 2.0)) )",
        ),
        (
            "(assert (bvult b #x20)) (maximize b) (check-sat) (get-objectives) (get-value (b))",
            "sat (objectives (b 31) ) ((b #x1f))",
        ),
        (
            "(assert (= (bvmul b #x03) #x07)) (minimize b) (check-sat) (get-objectives)",
            "sat (objectives (b 173) )",
        ),
    ]);
}

#[test]
fn an_optimum_can_be_out_of_reach() {
    check(&[
        (
            "(assert (< r 5.0)) (maximize r) (check-sat) (get-objectives) (get-value (r))",
            "sat (objectives (r (+ 5.0 (* (- 1.0) epsilon))) ) ((r (/ 9.0 2.0)))",
        ),
        (
            "(assert (> r (- 5.5))) (minimize r) (check-sat) (get-objectives)",
            "sat (objectives (r (+ (- (/ 11.0 2.0)) epsilon)) )",
        ),
        (
            "(assert (> r 0.0)) (minimize r) (check-sat) (get-objectives)",
            "sat (objectives (r epsilon) )",
        ),
        // Whole numbers decide here how far the real one can go.
        (
            "(assert (< r (+ 0.5 (to_real x)))) (assert (<= (* 2 x) 7)) (maximize r)
             (check-sat) (get-objectives)",
            "sat (objectives (r (+ (/ 7.0 2.0) (* (- 1.0) epsilon))) )",
        ),
        (
            "(assert (<= (+ (* 2 x) (* 3 y)) 7)) (assert (>= y 0)) (assert (< r (to_real x)))
             (maximize (+ r 4.0)) (check-sat) (get-objectives)",
            "sat (objectives ((+ r 4.0) (+ 7.0 (* (- 1.0) epsilon))) )",
        ),
    ]);
}

/// The first goal can only go on forever where the second one is small.
#[test]
fn later_goals_are_about_models_where_the_first_goes_far() {
    check(&[
        (
            "(assert (<= x 9)) (assert (=> (> x 0) (< y 100))) (maximize y) (maximize x) (check-sat)
             (get-objectives)",
            "sat (objectives (y oo) (x 0) )",
        ),
        (
            "(assert (<= x 9)) (assert (< r 5.0)) (assert (=> (> x 0) (< r 4.9999))) (maximize r)
             (maximize x) (check-sat) (get-objectives)",
            "sat (objectives (r (+ 5.0 (* (- 1.0) epsilon))) (x 0) )",
        ),
    ]);
}

/// Functions and arrays say something about numbers that are equal, so a number can't always go
/// as far as the comparisons allow.
#[test]
fn functions_and_arrays_limit_numbers() {
    check(&[
        (
            "(assert (= (f 3) 1)) (assert (= (f x) 2)) (assert (<= x 3)) (maximize x)
             (check-sat) (get-objectives)",
            "sat (objectives (x 2) )",
        ),
        (
            "(assert (= (select a x) 7)) (assert (= (select (store a 4 6) x) 7)) (assert (<= x 4))
             (maximize x) (check-sat) (get-objectives)",
            "sat (objectives (x 3) )",
        ),
        (
            "(assert (= (f x) y)) (assert (= (f y) 1)) (maximize (+ x y)) (check-sat)
             (get-objectives)",
            "sat (objectives ((+ x y) oo) )",
        ),
        // The first model may have the right index only by luck.
        (
            "(assert (>= x 0)) (assert (= (select (store a x 7) 0) 7)) (assert (= (select a 0) 5))
             (maximize x) (check-sat) (get-objectives)",
            "sat (objectives (x 0) )",
        ),
        (
            "(assert (< r 1.0)) (assert (<= s 0.0)) (assert (= (select (store h r 7) s) 7))
             (assert (= (select h s) 5)) (maximize r) (check-sat) (get-objectives)",
            "sat (objectives (r 0) )",
        ),
        // No number is the largest here, but `x` and `y` have to stay equal all the way.
        (
            "(assert (not (= (f x) (f 0)))) (assert (= x y)) (assert (= (f y) (+ x 1)))
             (maximize (f x)) (check-sat) (get-objectives)",
            "sat (objectives ((f x) oo) )",
        ),
    ]);
}

#[test]
fn one_right_step_does_not_make_a_goal_endless() {
    check(&[
        // On the way to larger numbers, one step is right by luck, and those after it aren't.
        (
            "(assert (= (select a 1) 5)) (assert (= (select (store a x 7) 1) (+ 5 (* 2 x))))
             (maximize x) (check-sat) (get-objectives)",
            "sat (objectives (x 1) )",
        ),
        (
            "(declare-const g (Array Int Bool)) (maximize x) (assert (select g x)) (assert (= g
              (store (store ((as const (Array Int Bool)) false) 0 true) 1 true))) (check-sat)
             (get-objectives)",
            "sat (objectives (x 1) )",
        ),
        // The same close to an end that isn't reached.
        (
            "(assert (<= 0.5 r)) (assert (< r 1.0)) (assert (= (select (store h r 7) 0.5) 7))
             (assert (= (select h 0.5) 5)) (maximize r) (check-sat) (get-objectives)",
            "sat (objectives (r (/ 1.0 2.0)) )",
        ),
    ]);
}

#[test]
fn a_goal_with_quantifiers_around_can_be_bounded() {
    check(&[
        (
            "(assert (forall ((n Int)) (=> (and (<= 0 n) (<= n 3)) (<= x (+ n 5))))) (maximize x)
             (check-sat) (get-objectives)",
            "sat (objectives (x 5) )",
        ),
        (
            "(assert (forall ((n Int)) (=> (> n 1000) (< x n)))) (maximize x) (check-sat)
             (get-objectives)",
            "sat (objectives (x 1000) )",
        ),
        // Here only the function connects the goal with the quantifier.
        (
            "(assert (forall ((n Int)) (=> (> n 1000) (= (f n) 1)))) (assert (= (f x) 0))
             (maximize x) (check-sat) (get-objectives)",
            "sat (objectives (x 1000) )",
        ),
        // Z3 says `oo`. That is right, but Zorn has no proof for it.
        (
            "(assert (forall ((n Int)) (=> (and (<= 0 n) (<= n 3)) (> x n)))) (maximize x) (check-sat)
             (get-info :reason-unknown)",
            "unknown (:reason-unknown \"finding out whether this goal has an end isn't supported\")",
        ),
    ]);
}

#[test]
fn soft_formulas_have_a_price() {
    check(&[
        (
            "(assert (or (not p) (not q))) (assert-soft p :weight 2 :id g)
             (assert-soft q :weight 1.5 :id g) (assert-soft q) (check-sat) (get-objectives)
             (get-value (p q))",
            "sat (objectives (g (/ 3.0 2.0)) ( 1) ) ((p true) (q false))",
        ),
        (
            "(assert-soft p :weight -2) (check-sat) (get-objectives) (get-value (p))",
            "sat (objectives ( (- 2)) ) ((p false))",
        ),
        (
            "(assert-soft p :weight 5) (assert-soft q :weight 1)
             (check-sat-assuming ((= x 0) (= y 0) (not p)))
             (get-objectives) (get-value (q))",
            "sat (objectives ( 5) ) ((q true))",
        ),
        // Z3 takes only decimals.
        (
            "(assert (not p)) (assert-soft p :weight (/ 1 3)) (assert-soft p :weight (- 2))
             (check-sat) (get-objectives)",
            "sat (objectives ( (- (/ 5.0 3.0))) )",
        ),
    ]);
}

#[test]
fn priorities_say_what_counts() {
    let room = "(assert (<= 0 x 2)) (assert (<= 0 y 2)) (assert (<= (+ x y) 3))
        (maximize x) (maximize y) ";
    let question = " (check-sat) (get-objectives) ";
    assert_eq!(ask(&[room, question].concat()), "sat (objectives (x 2) (y 1) )");
    // The model is the best one for the first goal.
    let alone = ["(set-option :opt.priority box)", room, question, "(get-value (x))"].concat();
    assert_eq!(ask(&alone), "sat (objectives (x 2) (y 2) ) ((x 2))");
    let script = ["(set-option :opt.priority pareto)", room, question, question].concat();
    let mut found =
        ["sat (objectives (x 1) (y 2) )".to_string(), "sat (objectives (x 2) (y 1) )".to_string()];
    let reply = ask(&script);
    found.sort_by_key(|part| reply.find(part.as_str()));
    assert_eq!(reply, found.join(" "));
    // No core or proof could say why there are no more, since there are models.
    let reply = ask(&[&script, "(check-sat) (get-proof) (check-sat)"].concat());
    let end = &reply[found.join(" ").len()..];
    assert!(end.starts_with(" unsat (error"), "{end}");
    assert!(end.ends_with("the last answer isn't unsat\") sat"), "{end}");
}

#[test]
fn compromises_are_between_groups_and_for_one_question() {
    check(&[
        (
            "(set-option :opt.priority pareto) (assert (= p q)) (assert-soft p :weight 2 :id g)
             (assert-soft (not q) :weight 3 :id h) (check-sat-assuming (p)) (get-objectives)
             (check-sat-assuming ((not p))) (get-objectives) (check-sat-assuming ((not p)))",
            "sat (objectives (g 0) (h 3) ) sat (objectives (g 2) (h 0) ) unsat",
        ),
        // The first answer doesn't count for other assumptions.
        (
            "(set-option :opt.priority pareto) (assert (< x 5)) (maximize x)
             (check-sat-assuming (p)) (check-sat-assuming (q)) (get-objectives)",
            "sat sat (objectives (x 4) )",
        ),
    ]);
}

#[test]
fn goals_come_and_go_with_their_level() {
    check(&[
        (
            "(assert (< x 5)) (push) (maximize x) (check-sat) (get-objectives) (pop) (minimize x)
             (assert (> x 1)) (check-sat) (get-objectives)
             (check-sat-assuming ((> x 3))) (get-objectives)",
            "sat (objectives (x 4) ) sat (objectives (x 2) ) sat (objectives (x 4) )",
        ),
        (
            "(maximize x) (assert (< x 5)) (assert (> x 5)) (check-sat) (reset-assertions)
             (check-sat) (get-objectives)",
            "unsat sat (objectives )",
        ),
        (
            "(assert (not p)) (push) (assert-soft p :weight 2) (pop) (assert-soft p :weight 3)
             (check-sat) (get-objectives)",
            "sat (objectives ( 3) )",
        ),
    ]);
}

#[test]
fn wrong_goals_are_refused() {
    for (script, message) in [
        ("(maximize p)", "only numbers and bit-vectors have an optimum, not Bool"),
        ("(maximize (ite (forall ((n Int)) (> n x)) 1 2))", "a quantifier in a goal"),
        ("(assert-soft x)", "x is not a formula"),
        ("(assert-soft (forall ((n Int)) (> n x)))", "a quantifier in a goal"),
        ("(assert-soft p :weight heavy)", "heavy is not a weight"),
        ("(assert-soft p :weight (/ 1 0))", "(/ 1 0) is not a weight"),
        ("(assert-soft p :color red)", "the attribute :color"),
        ("(set-option :opt.priority best)", "opt.priority is lex, box or pareto, not best"),
        ("(maximize x) (get-objectives)", "the last answer isn't sat"),
        ("(assert false) (maximize x) (check-sat) (get-objectives)", "the last answer isn't sat"),
    ] {
        let reply = ask(script);
        assert!(reply.contains("(error") && reply.contains(message), "{script}: {reply}");
    }
}
