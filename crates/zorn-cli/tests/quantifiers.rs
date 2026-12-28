//! Questions with quantifiers whose answers are known.

mod program;

use zorn_check::replay::check_replies;

/// The replies to a script.
fn run(script: &str) -> String {
    program::run(&["-in", "-T:20"], script).0
}

/// Ask a question after each part of a script, with one thread and with several. Check the
/// models and the proofs too.
fn check(name: &str, parts: &[(&str, &str)]) {
    let question =
        |(part, _): &(&str, &str)| format!("{part}\n(check-sat)\n(get-model) (get-proof)\n");
    let script: String = parts.iter().map(question).collect();
    let expected: Vec<&str> = parts.iter().map(|(_, answer)| *answer).collect();
    for threads in ["threads=1", "threads=3"] {
        let reply = program::run(&["-in", "-T:20", threads], &script).0;
        if let Err(error) = check_replies(&script, &reply) {
            panic!("{name}, {threads}: {error}\n{reply}");
        }
        let answers = reply.lines().filter(|line| ["sat", "unsat", "unknown"].contains(line));
        assert_eq!(answers.collect::<Vec<&str>>(), expected, "{name}, {threads}");
    }
}

#[test]
fn triggers_find_instances() {
    let question = "(declare-sort U 0) (declare-fun f (U) U) (declare-fun g (U) U)
        (declare-const a U) (declare-const b U)
        (assert (forall ((x U)) (! (= (g (f x)) x) :pattern ((f x)))))
        (assert (= (f a) (f b))) (assert (distinct a b))";
    check("a function with an inverse", &[(question, "unsat")]);
    check(
        "an order",
        &[
            (
                "(declare-fun below (Int Int) Bool) (declare-const n Int)
                 (assert (forall ((x Int) (y Int) (z Int))
                     (=> (and (below x y) (below y z)) (below x z))))
                 (assert (and (below 1 n) (below n 7) (below 7 9)))",
                "sat",
            ),
            ("(assert (not (below 1 9)))", "unsat"),
        ],
    );
}

#[test]
fn models_find_instances() {
    check(
        "a quotient that is larger in one case only",
        &[(
            "(declare-const a (_ BitVec 6))
             (assert (forall ((x (_ BitVec 6)) (y (_ BitVec 6)))
                 (= (bvult a (bvudiv x y)) (= y a))))",
            "unsat",
        )],
    );
    check(
        "bit-vectors",
        &[
            (
                "(declare-const a (_ BitVec 32))
                 (assert (forall ((x (_ BitVec 32)))
                     (exists ((y (_ BitVec 32))) (= (bvadd x y) a))))",
                "sat",
            ),
            ("(assert (forall ((x (_ BitVec 32))) (bvule x a)))", "sat"),
            ("(assert (bvslt #x00000000 a))", "unsat"),
        ],
    );
    check(
        "numbers",
        &[
            (
                "(declare-const a Real) (declare-const n Int)
                 (assert (forall ((x Real)) (exists ((y Real)) (and (< x y) (< y (+ x a))))))
                 (assert (exists ((k Int)) (= n (+ (* 2 k) 1))))",
                "sat",
            ),
            ("(push) (assert (exists ((k Int)) (= n (* 2 k))))", "unsat"),
            ("(pop) (assert (<= a 0.0))", "unsat"),
        ],
    );
}

#[test]
fn a_sort_can_be_too_small() {
    let parts = [
        ("(declare-sort U 0) (assert (forall ((x U) (y U)) (= x y)))", "sat"),
        ("(declare-const a U) (declare-const b U) (push) (assert (distinct a b))", "unsat"),
        ("(pop)", "sat"),
    ];
    check("one element", &parts);
    let reply = run(&format!("{} (check-sat) (get-model)", parts[0].0));
    assert!(reply.contains("; cardinality of U is 1"), "{reply}");
}

/// The search writes three elements as numbers of two bits, and the fourth number is none of them.
#[test]
fn a_model_has_no_elements_but_its_own() {
    let start = "(push) (assert (distinct a b c))
        (assert (forall ((x U)) (or (= x a) (= x b) (= x c))))
        (assert (forall ((x U)) (exists ((y U)) (and (distinct y (g x)) ";
    check(
        "three elements",
        &[
            ("(declare-sort U 0) (declare-fun g (U) U) (declare-fun a () U)", "sat"),
            ("(declare-fun b () U) (declare-fun c () U)", "sat"),
            (&format!("{start} (distinct y a b))))) (assert (= (g a) c))"), "unsat"),
            (&format!("(pop) {start} (distinct y x)))))"), "sat"),
        ],
    );
}

/// A division by zero can have any result, but always the same one.
#[test]
fn a_quantifier_knows_what_a_division_by_zero_gives() {
    let all = "(push) (assert (forall ((x Int)) (or (< x 5) (> x 5) (= (div x 0)";
    check(
        "division by zero",
        &[
            ("(assert (= (div 5 0) 7))", "sat"),
            (&format!("{all} 8))))"), "unsat"),
            (&format!("(pop) {all} 7))))"), "sat"),
        ],
    );
}

/// The instances of a quantifier only count as long as it's there.
#[test]
fn quantifiers_come_and_go() {
    check(
        "levels",
        &[
            (
                "(declare-fun p ((_ BitVec 8)) Bool) (declare-const a (_ BitVec 8))
                 (assert (not (p a)))",
                "sat",
            ),
            ("(push) (assert (forall ((x (_ BitVec 8))) (p x)))", "unsat"),
            ("(pop)", "sat"),
            ("(assert (not (forall ((x (_ BitVec 8))) (not (p x)))))", "sat"),
            ("(assert (forall ((x (_ BitVec 8))) (= (p x) (bvult x #x05))))", "sat"),
            ("(assert (forall ((x (_ BitVec 8))) (not (p (bvadd x a)))))", "unsat"),
        ],
    );
}

#[test]
fn a_core_names_quantified_formulas() {
    let reply = run("
        (set-option :produce-unsat-cores true)
        (declare-fun f (Int) Int) (declare-const c Int)
        (assert (! (forall ((x Int)) (< (f x) 10)) :named small))
        (assert (! (forall ((x Int)) (< x (+ x 1))) :named trivial))
        (assert (! (= (f 3) c) :named result))
        (assert (! (< 10 c) :named large))
        (check-sat) (get-unsat-core)");
    assert_eq!(reply, "unsat\n(small result large)\n");
}

/// A quantified argument gets into a quantified definition, and both name their variables `x`.
#[test]
fn a_definition_keeps_variables_apart() {
    check(
        "a definition in itself",
        &[
            (
                "(define-fun all ((a Bool)) Bool (forall ((x Bool)) (distinct x a)))
                 (declare-const p Bool) (assert (not (all p)))",
                "sat",
            ),
            ("(assert (all (all p)))", "unsat"),
        ],
    );
}

#[test]
fn what_isnt_supported_has_a_name() {
    for (script, hint) in [
        ("(assert (forall ((x Float32)) (fp.leq x x)))", "floating-point"),
        (
            "(declare-sort U 0) (declare-const a U) (declare-const b U)
             (declare-const m (Array U Int)) (declare-const n (Array U Int))
             (assert (forall ((x U)) (or (= x a) (= x b)))) (assert (distinct m n))",
            "arrays",
        ),
        (
            "(declare-sort U 0) (declare-const a U) (assert (forall ((x U)) (= x a)))
             (assert (forall ((m (Array Int U))) (= (select m 0) a)))",
            "arrays",
        ),
        (
            "(declare-sort U 0) (declare-datatype Box ((none) (box (thing U)))) (declare-const a U)
             (assert (forall ((b Box)) (= (thing b) a)))",
            "datatypes with elements",
        ),
    ] {
        let reply = run(&format!("{script} (check-sat) (get-info :reason-unknown)"));
        assert!(reply.starts_with("unknown") && reply.contains(hint), "{reply}");
    }
}
