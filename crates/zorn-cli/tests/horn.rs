//! Questions about Horn clauses. The answers are known, and Z3 5.3.3 gives them too.

mod program;

use zorn_check::replay::check_replies;

/// The replies to a script.
fn run(script: &str) -> String {
    program::run(&["-in", "-T:20"], script).0
}

/// Clauses about some predicates.
struct Question<'a> {
    /// Commands that declare sorts.
    sorts: &'a str,
    /// The predicates, as in `(p (Int Bool))`.
    predicates: &'a [&'a str],
    clauses: &'a [&'a str],
}

impl Question<'_> {
    /// Check an answer, with the proof or the definitions that come with it.
    fn check(&self, answer: &str) {
        let mut script = format!("(set-logic HORN) {}", self.sorts);
        for predicate in self.predicates {
            script += &format!("(declare-fun {} Bool)", &predicate[1..predicate.len() - 1]);
        }
        script.extend(self.clauses.iter().map(|clause| format!("(assert {clause})\n")));
        script += "(check-sat) (get-model) (get-proof)";
        let reply = run(&script);
        assert_eq!(reply.lines().next(), Some(answer), "{script}\n{reply}");
        if let Err(error) = check_replies(&script, &reply) {
            panic!("{error}\n{script}\n{reply}");
        }
        if answer == "sat" {
            self.check_definitions(&reply);
        }
    }

    /// Ask whether a clause is false for some values, if the predicates are what the reply says.
    fn check_definitions(&self, reply: &str) {
        let lines = reply.lines().skip_while(|&line| line != "(").skip(1);
        let definitions = lines.take_while(|&line| line != ")").collect::<Vec<_>>().join("\n");
        let clauses = self.clauses.join("\n");
        let script = format!(
            "{}\n{definitions}\n(assert (not (and true {clauses})))(check-sat)",
            self.sorts
        );
        assert_eq!(run(&script), "unsat\n", "{script}");
    }
}

/// Check the answer to a question without other sorts.
fn check(answer: &str, predicates: &[&str], clauses: &[&str]) {
    Question { sorts: "", predicates, clauses }.check(answer);
}

#[test]
fn loops_about_whole_numbers_have_invariants() {
    let (start, step) =
        ("(p 0 10)", "(forall ((x Int) (y Int)) (=> (and (p x y) (< x 10)) (p (+ x 1) (- y 1))))");
    let end = "(forall ((x Int) (y Int)) (=> (and (p x y) (>= x 10)) (= y 0)))";
    check("sat", &["(p (Int Int))"], &[start, step, end]);
    let wrong_end = "(forall ((x Int) (y Int)) (=> (and (p x y) (>= x 10)) (= y 1)))";
    check("unsat", &["(p (Int Int))"], &[start, step, wrong_end]);
    // One loop after another.
    let second = [
        "(forall ((x Int) (y Int)) (=> (and (p x y) (>= x 10)) (q (+ x y) 0)))",
        "(forall ((x Int) (y Int)) (=> (and (q x y) (> x 0)) (q (- x 1) (+ y 2))))",
    ];
    let predicates = ["(p (Int Int))", "(q (Int Int))"];
    let end = "(forall ((x Int) (y Int)) (=> (and (q x y) (<= x 0)) (= y 20)))";
    check("sat", &predicates, &[start, step, second[0], second[1], end]);
    let end = "(forall ((x Int) (y Int)) (=> (q x y) (distinct y 20)))";
    check("unsat", &predicates, &[start, step, second[0], second[1], end]);
}

#[test]
fn a_function_can_call_itself_twice() {
    // McCarthy's function, "Properties of programs and partial function logic", 1970.
    let clauses = [
        "(forall ((n Int)) (=> (> n 100) (f n (- n 10))))",
        "(forall ((n Int) (m Int) (r Int))
             (=> (and (<= n 100) (f (+ n 11) m) (f m r)) (f n r)))",
    ];
    let is_91 = "(forall ((n Int) (r Int)) (=> (and (f n r) (<= n 101)) (= r 91)))";
    check("sat", &["(f (Int Int))"], &[clauses[0], clauses[1], is_91]);
    let is_91 = "(forall ((n Int) (r Int)) (=> (and (f n r) (<= n 102)) (= r 91)))";
    check("unsat", &["(f (Int Int))"], &[clauses[0], clauses[1], is_91]);
    let sums = [
        "(f 0 0)",
        "(f 1 1)",
        "(forall ((n Int) (a Int) (b Int)) (=> (> n 1) (f (- n 1) a) (f (- n 2) b) (f n (+ a b))))",
    ];
    let wrong = "(not (exists ((r Int)) (and (f 9 r) (> r 33))))";
    check("unsat", &["(f (Int Int))"], &[sums[0], sums[1], sums[2], wrong]);
    let right = "(not (exists ((n Int) (r Int)) (and (f n r) (< r 0))))";
    check("sat", &["(f (Int Int))"], &[sums[0], sums[1], sums[2], right]);
}

#[test]
fn predicates_can_be_about_other_sorts() {
    let halves =
        ["(p 1.0 0.0)", "(forall ((x Real) (y Real)) (=> (p x y) (p (/ x 2.0) (+ y (/ x 2.0)))))"];
    let below = "(forall ((x Real) (y Real)) (=> (p x y) (< y 1.0)))";
    check("sat", &["(p (Real Real))"], &[halves[0], halves[1], below]);
    let below = "(forall ((x Real) (y Real)) (=> (p x y) (< y 0.9)))";
    check("unsat", &["(p (Real Real))"], &[halves[0], halves[1], below]);
    // Both kinds of numbers, in a sum that only has whole factors after multiplying.
    let line = ["(p 0 0.0)", "(forall ((x Int) (y Real)) (=> (p x y) (p (+ x 2) (+ y 3.0))))"];
    let same = "(forall ((x Int) (y Real)) (=> (p x y) (= (* 3.0 (to_real x)) (* 2.0 y))))";
    check("sat", &["(p (Int Real))"], &[line[0], line[1], same]);
    let line = ["(p 0 0)", "(forall ((x Int) (y Int)) (=> (p x y) (p (+ x 2) (+ y 3))))"];
    let same = "(forall ((x Int) (y Int)) (=> (p x y) (= (* 3 x) (* 2 y))))";
    check("sat", &["(p (Int Int))"], &[line[0], line[1], same]);

    let words = [
        "(p #x00 false)",
        "(forall ((x (_ BitVec 8)) (b Bool)) (=> (p x b) (p (bvadd x #x06) (not b))))",
    ];
    let is_even = "(forall ((x (_ BitVec 8)) (b Bool)) (=> (p x b) (= ((_ extract 0 0) x) #b0)))";
    check("sat", &["(p ((_ BitVec 8) Bool))"], &[words[0], words[1], is_even]);
    let no_overflow = "(forall ((x (_ BitVec 8)) (b Bool)) (=> (p x b) (distinct x #x02)))";
    check("unsat", &["(p ((_ BitVec 8) Bool))"], &[words[0], words[1], no_overflow]);

    let memory = [
        "(forall ((a (Array Int Int))) (p a 0))",
        "(forall ((a (Array Int Int)) (i Int)) (=> (and (p a i) (< i 5)) (p (store a i i) (+ i 1))))",
    ];
    let holds =
        "(forall ((a (Array Int Int)) (i Int)) (=> (and (p a i) (> i 3)) (= (select a 3) 3)))";
    check("sat", &["(p ((Array Int Int) Int))"], &[memory[0], memory[1], holds]);
    let holds =
        "(forall ((a (Array Int Int)) (i Int)) (=> (and (p a i) (> i 2)) (= (select a 3) 3)))";
    check("unsat", &["(p ((Array Int Int) Int))"], &[memory[0], memory[1], holds]);
}

/// There is no way to write the elements of such a sort.
#[test]
fn an_argument_that_nobody_uses_can_be_of_an_unknown_sort() {
    let clauses = &[
        "(forall ((u U)) (p 0 u))",
        "(forall ((x Int) (u U)) (=> (p x u) (q (+ x 1) u)))",
        "(forall ((x Int) (u U)) (=> (q x u) (p (+ x 1) u)))",
        "(forall ((x Int) (u U)) (=> (p x u) (>= x 0)))",
    ];
    let predicates = &["(p (Int U))", "(q (Int U))"];
    Question { sorts: "(declare-sort U 0)", predicates, clauses }.check("sat");
}

#[test]
fn predicates_can_be_about_datatypes() {
    let sorts = "(declare-datatype List ((nil) (cons (head Int) (tail List))))";
    let length = [
        "(len nil 0)",
        "(forall ((l List) (n Int) (x Int)) (=> (len l n) (len (cons x l) (+ n 1))))",
    ];
    let ask = |answer, last| {
        let clauses = &[length[0], length[1], last];
        Question { sorts, predicates: &["(len (List Int))"], clauses }.check(answer);
    };
    ask("sat", "(forall ((l List) (n Int)) (=> (len l n) (>= n 0)))");
    ask("sat", "(forall ((l List) (n Int)) (=> (len l n) (= (= n 0) (= l nil))))");
    ask("unsat", "(forall ((l List) (n Int)) (=> (len l n) (< n 4)))");
}

/// A clause can be written in many ways.
#[test]
fn clauses_have_many_forms() {
    let first = [
        "(p 0)",
        "(forall ((x Int)) (=> (= x 0) (p x)))",
        "(forall ((x Int)) (or (p x) (not (= x 0))))",
    ];
    let steps = [
        "(forall ((x Int)) (=> (p x) (p (+ x 2))))",
        "(forall ((x Int) (y Int)) (=> (p x) (= y (+ x 2)) (p y)))",
        "(forall ((x Int)) (or (not (p x)) (p (+ x 2))))",
        "(forall ((x Int)) (=> (exists ((y Int)) (and (p y) (= x (+ y 2)))) (p x)))",
        "(forall ((x Int)) (forall ((y Int)) (=> (p x) (let ((z (+ y 2))) (=> (= x y) (p z))))))",
        "(and true (forall ((x Int)) (not (and (p x) (not (p (+ x 2)))))))",
    ];
    let ends = [
        "(forall ((x Int)) (=> (p x) (distinct x 5)))",
        "(forall ((x Int)) (=> (and (p x) (= x 5)) false))",
        "(not (exists ((x Int)) (and (p x) (= x 5))))",
        "(not (p 5))",
    ];
    for (number, step) in steps.iter().enumerate() {
        check("sat", &["(p (Int))"], &[first[number % 3], step, ends[number % 4]]);
        check("unsat", &["(p (Int))"], &[first[number % 3], step, "(not (p 4))"]);
    }
}

/// Each choice between predicates gives more clauses, and so does each of several heads.
#[test]
fn a_formula_can_be_several_clauses() {
    let predicates = ["(p (Int))", "(q (Int))"];
    let steps = "(forall ((x Int)) (=> (or (p x) (and (q x) (> x 3)))
        (and (p (+ x 2)) (q (+ x 1)) (> x 0))))";
    check("sat", &predicates, &["(p 2)", steps, "(not (or (p 5) (p 3)))"]);
    check("unsat", &predicates, &["(p 2)", steps, "(not (or (p 5) (p 7)))"]);
    check("unsat", &predicates, &["(p (- 5))", steps]);
    let many = "(or (p 0) (q 0))".repeat(17);
    let script =
        format!("(declare-fun p (Int) Bool) (declare-fun q (Int) Bool) (assert (=> {many} false))");
    let reason = "a formula that is more than 100000 Horn clauses isn't supported";
    assert_eq!(why(&script), format!("unknown (:reason-unknown \"{reason}\")"));
    // A choice between constraints stays inside of one clause.
    let many = "(or (< x 0) (> x 9))".repeat(17);
    check(
        "sat",
        &["(p (Int))"],
        &["(p 5)", &format!("(forall ((x Int)) (=> (p x) {many} false))")],
    );
}

#[test]
fn small_questions_have_answers_too() {
    check("sat", &[], &[]);
    check("sat", &["(p (Int))"], &[]);
    check("sat", &["(a ())", "(b ())"], &["a", "(=> a b)"]);
    check("unsat", &["(a ())", "(b ())"], &["a", "(=> a b)", "(=> b false)"]);
    check("sat", &[], &["(forall ((x Int)) (< x (+ x 1)))"]);
    check("unsat", &[], &["(forall ((x Int)) (< x 7))"]);
    check("unsat", &["(p (Int))"], &["(forall ((x Int)) (p x))", "(not (p 3))"]);
    check("unsat", &["(p (Int Int))"], &["(forall ((x Int)) (p x x))", "(not (p 3 3))"]);
    // Nothing says what `y` is.
    check("unsat", &["(p (Int))"], &["(forall ((x Int) (y Int)) (p x))", "(not (p 3))"]);
    let next = "(forall ((x Int)) (=> (p (+ x 1)) (q x)))";
    let predicates = ["(p (Int))", "(q (Int))"];
    check("unsat", &predicates, &["(forall ((x Int)) (p x))", next, "(not (q 3))"]);
    // The name of a predicate can need bars, and a parameter can look like a variable.
    check("sat", &["(|a b| (Int))", "(x!0 (Int))"], &["(|a b| 1)", "(x!0 2)", "(not (|a b| 2))"]);
}

/// A model can choose what SMT-LIB leaves open. A contradiction has to be one for each choice.
#[test]
fn an_open_value_can_be_anything() {
    let list = "(declare-datatype List ((nil) (cons (head Int) (tail List))))
        (declare-fun p (Int) Bool)";
    let float = "(declare-fun p ((_ BitVec 4)) Bool)";
    for (declarations, clause, end) in [
        ("(declare-fun p (Int) Bool)", "(p (div 5 0))", "(p 0)"),
        ("(declare-fun p (Int) Bool)", "(p (div 5 0))", "(p 1)"),
        ("(declare-fun p (Real) Bool)", "(forall ((x Real)) (p (/ x 0.0)))", "(p 0.0)"),
        (list, "(forall ((l List)) (=> (= l nil) (p (head l))))", "(p 0)"),
        (float, "(forall ((x (_ FloatingPoint 3 5))) (p ((_ fp.to_ubv 4) RNE x)))", "(p #x0)"),
    ] {
        let reply = why(&format!("{declarations} (assert {clause}) (assert (not {end}))"));
        let expected = "unknown (:reason-unknown \"a contradiction that depends on an open value, \
            such as (div x 0), isn't supported\")";
        assert_eq!(reply, expected, "{clause}");
    }
}

#[test]
fn an_open_value_can_make_no_difference() {
    let sorts = "(declare-datatype List ((nil) (cons (head Int) (tail List))))";
    let starts = ["(q nil)", "(forall ((l List)) (=> (q l) (q (cons 4 l))))"];
    let ask = |answer, last| {
        let clauses = &[starts[0], starts[1], last];
        Question { sorts, predicates: &["(q (List))"], clauses }.check(answer);
    };
    ask("sat", "(forall ((l List)) (=> (and (q l) (distinct l nil)) (= (head l) 4)))");
    ask("unsat", "(forall ((l List)) (=> (and (q l) ((_ is cons) l)) (= (head l) 5)))");
}

/// Variables of the same sort were taken for one once.
#[test]
fn predicates_can_be_about_floats() {
    let sorts = "(define-sort F () (_ FloatingPoint 2 3)) (declare-fun p (F RoundingMode) Bool)";
    let steps = "(assert (forall ((x F) (m RoundingMode)) (=> (fp.isNaN x) (p x m))))
        (assert (forall ((x F) (y F) (m RoundingMode)) (=> (p x m) (p (fp.add m x y) RTZ))))";
    for (answer, end) in [
        ("sat", "(forall ((x F) (y F) (m RoundingMode)) (=> (p x m) (fp.eq x y) false))"),
        ("unsat", "(forall ((x F)) (=> (p x RTZ) false))"),
        ("unsat", "(forall ((x F) (y F)) (=> (fp.gt x y) false))"),
    ] {
        let script = format!("(set-logic HORN) {sorts} {steps} (assert {end}) (check-sat)");
        assert_eq!(run(&script), format!("{answer}\n"), "{end}");
    }
}

#[test]
fn a_proof_about_floats_is_refused_by_name() {
    let reply = run("(set-logic HORN) (declare-fun p (Float16) Bool)
        (assert (forall ((x Float16)) (=> (fp.lt x x) (p x))))
        (assert (forall ((x Float16)) (=> (fp.leq x x) (p x))))
        (assert (not (exists ((x Float16)) (and (p x) (fp.isZero x)))))
        (check-sat) (get-proof)");
    let reason = "a proof about a quantifier between floating-point numbers isn't supported";
    assert_eq!(reply, format!("unsat\n(error \"stdin:5:21: {reason}\")\n"));
    // The ways to round are bits too in the proof.
    let reply = run("(set-logic HORN) (declare-fun p (RoundingMode) Bool)
        (assert (forall ((m RoundingMode)) (p m))) (assert (not (p RTZ)))
        (check-sat) (get-proof)");
    assert_eq!(reply, format!("unsat\n(error \"stdin:3:21: {reason}\")\n"));
}

/// The answer to a question and its reason, on one line.
fn why(script: &str) -> String {
    let reply = run(&format!("(set-logic HORN) {script} (check-sat) (get-info :reason-unknown)"));
    reply.split_whitespace().collect::<Vec<_>>().join(" ")
}

#[test]
fn what_isnt_a_clause_is_refused_by_name() {
    let predicates = "(declare-fun p (Int) Bool) (declare-fun q (Int) Bool)";
    for (clause, reason) in [
        ("(or (p x) (q x))", "a clause with two predicates that follow isn't a Horn clause"),
        ("(= (p x) (q x))", "the predicate p inside of a constraint of a Horn clause"),
        ("(p (ite (q x) 0 1))", "the predicate q inside of a constraint of a Horn clause"),
        // The engine has constants with this name.
        ("(=> (> x variable) (p x))", "the unknown variable in a Horn clause, which isn't a"),
        ("(p (f x))", "the unknown f in a Horn clause, which isn't a predicate"),
        ("(=> (= (> x 0) (forall ((y Int)) (> y x))) (p x))", "a quantifier inside"),
    ] {
        let script = format!(
            "{predicates} (declare-const variable Int) (declare-fun f (Int) Int)
             (assert (forall ((x Int)) {clause}))"
        );
        let reply = why(&script);
        let expected = format!("unknown (:reason-unknown \"{reason}");
        assert!(reply.starts_with(&expected), "{clause}: {reply}");
    }
}

/// The step says what the number was before it. A search that doesn't solve that equation goes
/// through all numbers.
#[test]
fn equations_of_bit_vectors_are_solved() {
    let start = "(forall ((n Word)) (loop #x00000000 n))";
    let inside = "(forall ((k Word) (n Word))
        (=> (and (loop k n) (bvsgt (bvsub n k) #x00000000)) (inside k n)))";
    let step = "(forall ((k Word) (n Word) (next Word))
        (=> (and (inside k n) (= k (bvsub next #x00000001))) (loop next n)))";
    let after = "(forall ((k Word) (n Word))
        (=> (and (loop k n) (bvsle (bvsub n k) #x00000000) (bvsgt n #x00000000)) (after k n)))";
    for (answer, end) in [("sat", "(= n k)"), ("unsat", "(distinct n #x00000003)")] {
        let end = format!("(forall ((k Word) (n Word)) (=> (after k n) {end}))");
        let question = Question {
            sorts: "(define-sort Word () (_ BitVec 32))",
            predicates: &["(loop (Word Word))", "(inside (Word Word))", "(after (Word Word))"],
            clauses: &[start, inside, step, after, &end],
        };
        question.check(answer);
    }
}

#[test]
fn what_horn_clauses_cant_do_is_refused_by_name() {
    let script = "(set-logic HORN) (set-option :produce-unsat-cores true)
        (declare-fun p (Int) Bool)
        (assert (! (p 1) :named first))
        (check-sat)
        (eval (p 1))
        (get-value ((p 1)))
        (check-sat-assuming ((p 2)))
        (get-info :reason-unknown)
        (assert (! (not (p 1)) :named second)) (get-model)
        (check-sat)
        (get-model)
        (get-unsat-core)
        (minimize 1)
        (check-sat)
        (get-info :reason-unknown)";
    let reply = run(script);
    let expected = [
        "sat",
        "(error \"stdin:5:9: the values of terms aren't supported for Horn clauses\")",
        "(error \"stdin:6:9: the values of terms aren't supported for Horn clauses\")",
        "unknown",
        "(:reason-unknown \"a question about Horn clauses with assumptions or goals isn't supported\")",
        "(error \"stdin:9:48: there is no model, because the last answer isn't sat\")",
        "unsat",
        "(error \"stdin:11:9: there is no model, because the last answer isn't sat\")",
        "(error \"stdin:12:9: an unsat core of Horn clauses isn't supported\")",
        "unknown",
        "(:reason-unknown \"a question about Horn clauses with assumptions or goals isn't supported\")",
    ];
    assert_eq!(reply.lines().collect::<Vec<_>>(), expected);
}

#[test]
fn clauses_come_and_go_with_their_level() {
    let script = "(set-logic HORN) (declare-fun p (Int) Bool)
        (assert (p 0)) (assert (forall ((x Int)) (=> (p x) (p (+ x 3)))))
        (check-sat)
        (push) (assert (not (p 9))) (check-sat) (get-proof) (pop)
        (push) (assert (not (p 10))) (check-sat) (get-model) (pop)
        (check-sat)
        (reset)
        (declare-const x Int) (assert (> x 4)) (check-sat) (get-value ((> x 3)))";
    let reply = run(script);
    let answers = reply.lines().filter(|line| ["sat", "unsat", "unknown"].contains(line));
    assert_eq!(answers.collect::<Vec<_>>(), ["sat", "unsat", "sat", "sat", "sat"], "{reply}");
    assert!(reply.ends_with("(((> x 3) true))\n"), "{reply}");
}

/// Only the last logic counts.
#[test]
fn another_logic_is_about_other_questions() {
    let reply = run("(set-logic HORN) (set-logic QF_LIA) (declare-const x Int)
        (assert (= x 4)) (check-sat) (get-value (x))");
    assert_eq!(reply, "sat\n((x 4))\n");
}

/// The first loop makes squares, and the second one takes them apart again. Each definition has
/// to say that `y` is the square of `x`, and no formula of linear arithmetic can.
const ENDLESS: &str = "(declare-fun p (Int Int Int) Bool) (declare-fun q (Int Int Int) Bool)
    (assert (p 0 0 1))
    (assert (forall ((x Int) (y Int) (z Int)) (=> (p x y z) (p (+ x 1) (+ y z) (+ z 2)))))
    (assert (forall ((x Int) (y Int) (z Int)) (=> (p x y z) (q x y z))))
    (assert (forall ((x Int) (y Int) (z Int))
        (=> (and (q x y z) (> x 0)) (q (- x 1) (- y (- z 2)) (- z 2)))))
    (assert (forall ((x Int) (y Int) (z Int)) (=> (and (q x y z) (<= x 0)) (= y 0))))";

#[test]
fn a_limit_gives_its_reason() {
    let reply = why(&format!("(set-option :rlimit 20000) {ENDLESS}"));
    assert_eq!(reply, "unknown (:reason-unknown \"the step limit was reached\")");
    let reply = why(&format!("(set-option :timeout 200) {ENDLESS}"));
    assert_eq!(reply, "unknown (:reason-unknown \"timeout\")");
}
