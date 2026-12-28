//! Runs the program as a person would.

mod program;

use std::fs;
use std::path::Path;
use std::thread;

use program::run;

/// Two large primes, multiplied. To find them takes very long.
const HARD: &str = "
    (declare-const x (_ BitVec 40)) (declare-const y (_ BitVec 40))
    (assert (= (bvmul ((_ zero_extend 40) x) ((_ zero_extend 40) y))
               (bvmul (_ bv655136624683 80) (_ bv821626242989 80))))
    (assert (distinct x #x0000000001)) (assert (distinct y #x0000000001))
    (check-sat)";

#[test]
fn every_command_has_its_reply() {
    let script = r#"
        (set-option :print-success true)
        (set-option :produce-unsat-cores true)
        (set-option :print-success false)
        (set-logic QF_UFBV)
        (declare-const x (_ BitVec 8))
        (declare-fun f ((_ BitVec 8)) Bool)
        (define-fun next ((y (_ BitVec 8))) (_ BitVec 8) (bvadd y #x01))
        (assert (! (f (next x)) :named |the first|))
        (assert (= x #x0f))
        (check-sat)
        (get-value (x (next x) (f #x10)))
        (get-assignment)
        (eval (bvmul x #x02))
        (get-model)
        (push)
        (assert (! (not (f #x10)) :named second))
        (assert (! (bvult x #x20) :named third))
        (check-sat)
        (get-unsat-core)
        (get-info :assertion-stack-levels)
        (pop)
        (check-sat-assuming ((f #x10) (not (f #x10)) (f x)))
        (get-unsat-assumptions)
        (simplify (next (next x)))
        (get-assertions)
        (echo "say ""yes""")
        (reset-assertions)
        (check-sat)
        (reset)
        (get-option :produce-unsat-cores)
        (exit)
        (check-sat)
    "#;
    let expected = r#"success
success
sat
((x #x0f)
 ((next x) #x10)
 ((f #x10) true))
((|the first| true))
#x1e
(
  (define-fun x () (_ BitVec 8)
    #x0f)
  (define-fun f ((x!0 (_ BitVec 8))) Bool
    (ite (= x!0 #x10) true
    false))
)
unsat
(|the first| second)
(:assertion-stack-levels 1)
unsat
((not (f #x10)))
(bvadd x #x02)
((f (bvadd x #x01))
 (= x #x0f))
say "yes"
sat
false
"#;
    assert_eq!(run(&["-in"], script), (expected.into(), 0));
}

#[test]
fn a_refused_command_makes_the_answer_unknown() {
    let script = "
        (declare-const x (_ BitVec 8))
        (push)
        (assert (= x y))
        (check-sat)
        (get-info :reason-unknown)
        (get-model)
        (pop)
        (check-sat)";
    let expected = r#"(error "stdin:4:22: unknown or unsupported function y")
unknown
(:reason-unknown "stdin:4:22: unknown or unsupported function y")
(error "stdin:7:9: there is no model, because the last answer isn't sat")
sat
"#;
    assert_eq!(run(&["-in"], script), (expected.into(), 1));
}

#[test]
fn a_proof_can_be_checked() {
    let script = "
        (declare-fun f ((_ BitVec 8)) (_ BitVec 8))
        (declare-const x (_ BitVec 8))
        (declare-const y (_ BitVec 8))
        (assert (= (bvadd x #x01) (bvadd #x01 y)))
        (get-proof)
        (check-sat-assuming ((distinct (f x) (f y))))
        (get-proof)
        (check-sat)
        (get-proof)";
    let (reply, code) = run(&["-in"], script);
    let mut missing = reply.lines().filter(|line| line.starts_with("(error"));
    for line in [6, 10] {
        let error =
            format!("stdin:{line}:9: there is no proof, because the last answer isn't unsat");
        assert_eq!(missing.next(), Some(&*format!("(error \"{error}\")")));
    }
    assert_eq!((missing.next(), code), (None, 1));
    let checked = zorn_check::replay::check_replies(script, &reply).unwrap();
    assert_eq!((checked.answers, checked.proofs), ([1, 1, 0], 1));
}

#[test]
fn a_limit_gives_its_reason() {
    let script = format!("{HARD} (get-info :reason-unknown)");
    for (option, reason) in [
        ("-t:100", "timeout"),
        ("rlimit=5000", "the step limit was reached"),
        ("-memory:1", "the memory limit was reached"),
    ] {
        let expected = format!("unknown\n(:reason-unknown \"{reason}\")\n");
        assert_eq!(run(&["-in", option], &script), (expected, 0), "{option}");
    }
    assert_eq!(run(&["-in", "-T:0.1"], &script), ("timeout\n".into(), 0));
}

#[test]
fn several_threads_can_work_on_a_question() {
    let script = format!("(set-option :rlimit 20000) {HARD}");
    for (option, copies) in [
        ("threads=1", 0..=0),
        ("threads=3", 3..=3),
        ("smt.threads=2", 2..=2),
        ("sat.threads=2", 2..=2),
        ("parallel.threads.max=2", 0..=0),
        ("parallel.enable=true", 0..=10_000),
    ] {
        let (reply, code) = run(&["-in", "-st", option], &script);
        let words: Vec<&str> = reply.split_whitespace().collect();
        let place = words.iter().position(|word| *word == ":copies").expect("a count");
        let found = words[place + 1].trim_end_matches(')').parse::<u32>().unwrap();
        assert!(copies.contains(&found), "{option}: {found}");
        assert_eq!((words[0], code), ("unknown", 0), "{option}");
    }
    let script = "(set-option :parallel.threads.max 1) (set-option :parallel.enable true)
        (get-option :parallel.enable) (get-option :parallel.threads.max) (get-option :threads)";
    assert_eq!(run(&["-in"], script), ("true\n1\n1\n".into(), 0));
}

#[test]
fn wrong_arguments_are_refused() {
    // This is more than a pipe holds, so somebody would have to read it.
    let unread = "\n".repeat(1 << 17);
    for args in ["-foo", "foo=1", "timeout=soon", "-T:-1", "threads=0", "a"] {
        assert_eq!(run(&["-in", args], &unread), (String::new(), 2), "{args}");
    }
    for args in [&["a", "b"][..], &["timeout=1"], &[]] {
        assert_eq!(run(args, ""), (String::new(), 2), "{args:?}");
    }
    for args in [&["no such file"][..], &["-in", "-dimacs", "threads=2"]] {
        assert_eq!(run(args, "p cnf 0 0"), (String::new(), 1), "{args:?}");
    }
}

#[test]
fn options_can_be_written_in_two_ways() {
    for args in [["-in", "-t:20000", "-memory:900"], ["--in", "-t=20000", "--memory=900"]] {
        assert_eq!(run(&args, "(check-sat)"), ("sat\n".into(), 0));
    }
    let version = format!("Zorn version {}\n", env!("CARGO_PKG_VERSION"));
    for (option, start) in [("-version", &*version), ("-?", "Solves"), ("-h", "Solves")] {
        let (reply, code) = run(&[option], "");
        assert!(reply.starts_with(start) && code == 0, "{option}: {reply}");
    }
}

#[test]
fn a_dimacs_formula_gets_a_model_or_a_proof() {
    let (reply, code) = run(&["-in", "-dimacs"], "p cnf 2 2\n1 2 0\n-1 0\n");
    assert!(reply.ends_with("s SATISFIABLE\nv -1 2 0\n"), "{reply}");
    assert_eq!(code, 10);

    let proof = Path::new(env!("CARGO_TARGET_TMPDIR")).join("proof:1.lrat");
    let option = format!("--proof={}", proof.display());
    let (reply, code) =
        run(&["-in", "-dimacs", &option], "p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n");
    assert!(reply.ends_with("s UNSATISFIABLE\n"), "{reply}");
    assert_eq!(code, 20);
    let clauses = [[1, 2], [-1, 2], [1, -2], [-1, -2]].map(Vec::from);
    let proof = fs::read_to_string(proof).unwrap();
    assert_eq!(zorn_check::lrat::check_lrat(&clauses, &proof), Ok(vec![]));
}

#[test]
fn the_name_of_a_file_tells_its_format() {
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("one.cnf");
    fs::write(&file, "p cnf 1 1\n1 0\n").unwrap();
    let file = file.to_str().unwrap();
    assert_eq!(run(&[file], "").1, 10);
    assert_eq!(run(&["-smt2", file], "").1, 1);
}

/// A line of a script, and after a question what shows that the answer is right.
fn with_requests(line: &str) -> String {
    let is_question = line.starts_with("(check-sat");
    format!("{line}\n{}", if is_question { "(get-model) (get-proof)\n" } else { "" })
}

/// Each of these scripts showed a fault once. Every answer has to be right, which the
/// models and proofs tell.
#[test]
fn faults_dont_come_back() {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fuzz");
    let mut num_scripts = 0;
    for file in fs::read_dir(folder).unwrap() {
        let path = file.unwrap().path();
        let script = fs::read_to_string(&path).unwrap();
        let script: String = script.lines().map(with_requests).collect();
        let (reply, _) = run(&["-in", "-T:120"], &script);
        let checked = zorn_check::replay::check_replies(&script, &reply)
            .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        // Not every quantifier can be tried for all values.
        let num_checked = [checked.models + checked.open_models, checked.proofs];
        assert_eq!(checked.answers[..2], num_checked, "{}", path.display());
        assert_eq!(checked.answers[2], 0, "{}", path.display());
        num_scripts += 1;
    }
    assert!(num_scripts > 0, "there are no scripts");
}

/// A mistake in an operator could stay hidden if a proof only spoke about whole formulas.
#[test]
fn a_proof_says_what_each_operator_on_floats_does() {
    let script = "(declare-const x Float16) (declare-const m RoundingMode)
        (assert (fp.isZero (fp.sqrt m (fp.add m x x))))
        (assert (fp.isInfinite (fp.sqrt m (fp.add m x x))))
        (check-sat) (get-proof)";
    let (reply, _) = run(&["-in"], script);
    let steps: Vec<&str> = reply.lines().filter(|line| line.contains(":rule fp_bits")).collect();
    // Both operators give a number, and both formulas use that of the second one.
    assert_eq!(steps.len(), 4, "{reply}");
    assert_eq!(steps.iter().filter(|step| step.contains("((_ to_fp 5 11)")).count(), 2);
    assert_eq!(steps.iter().filter(|step| step.contains(":premises")).count(), 3);
}

/// The first model has elements in its boxes that no term stands for.
#[test]
fn a_quantifier_has_a_value_in_a_model() {
    let script = "(declare-sort U 0) (declare-datatype Box ((box (inside U))))
        (declare-const a Box) (declare-const b Box) (declare-const c Box)
        (assert (distinct a b c)) (check-sat)
        (get-value ((exists ((x U) (y U) (z U)) (distinct x y z))))
        (declare-const n Int) (assert (! (> n 3) :named large))
        (assert (or (! (forall ((m Int)) (> m n)) :named least) (! (< n 5) :named small)))
        (check-sat) (get-assignment)
        (get-value (n (and (> n 3) (forall ((m Int)) (=> (> m n) (> m 4))))))
        (get-value ((forall ((x Float16)) (fp.leq x x))))";
    let (reply, _) = run(&["-in"], script);
    let expected = "sat
(((exists ((x U) (y U) (z U)) (distinct x y z)) true))
sat
((large true) (least false) (small true))
((n 4)
 ((and (> n 3) (forall ((m Int)) (=> (> m n) (> m 4)))) true))
(error \"stdin:9:9: a quantifier about floating-point numbers isn't supported\")
";
    assert_eq!(reply, expected);
}

/// `width=9.smt2` looks like an option with a value.
#[test]
fn a_file_can_have_an_equals_sign_in_its_name() {
    let file = std::env::temp_dir().join(format!("zorn-test={}.smt2", std::process::id()));
    fs::write(&file, "(check-sat)").unwrap();
    let (reply, _) = run(&[file.to_str().unwrap()], "");
    fs::remove_file(file).unwrap();
    assert_eq!(reply, "sat\n");
}

/// The first arrays are only equal if `U` has no elements but `a` and `b`, and nothing in a model
/// can say so. The others are only equal if there is a single array of the sort `Row`.
#[test]
fn an_array_that_needs_a_small_sort_is_refused_by_name() {
    for question in [
        "(assert (distinct a b)) (define-fun all ((x U)) (Array U U) ((as const (Array U U)) x))
         (assert (= (store (store (all a) a b) b b) (all b)))",
        "(define-sort Row () (Array Bool U)) (declare-const row Row)
         (define-fun all ((n Int)) (Array Row Int) ((as const (Array Row Int)) n))
         (assert (= (store (all 0) row 1) (all 1)))",
    ] {
        let script = format!(
            "(declare-sort U 0) (declare-const a U) (declare-const b U) {question}
             (check-sat) (get-info :reason-unknown)"
        );
        let (reply, _) = run(&["-in"], &script);
        assert!(reply.starts_with("unknown") && reply.contains("a constant array that"), "{reply}");
    }
}

/// The value of a datatype has its own fields in it. The model only has to say what a field gives
/// for the values of other constructors.
#[test]
fn a_model_says_what_is_open_about_fields() {
    let script = "
        (declare-datatype Box ((full (item Int)) (none)))
        (declare-const b Box) (assert ((_ is full) b)) (assert (= (item b) 5))
        (check-sat) (get-model)
        (assert (= (item (as none Box)) 7)) (check-sat) (get-model)";
    let (reply, _) = run(&["-in"], script);
    let b = "  (define-fun b () Box\n    (full 5))\n";
    let item = "  (define-fun @field.item ((x!0 Box)) Int\n    (ite (= x!0 none) 7\n    0))\n";
    assert_eq!(reply, format!("sat\n(\n{b})\nsat\n(\n{b}{item})\n"));
}

/// The answers to these scripts come from other solvers. Those about sorts that aren't
/// supported have to be refused, and none may be wrong.
#[test]
fn scripts_from_oxiz_are_never_answered_wrongly() {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/oxiz");
    let list = fs::read_to_string(folder.join("expected.txt")).unwrap();
    let scripts: Vec<&str> = list.lines().filter(|line| !line.starts_with('#')).collect();
    let count = |part: &[&str]| part.iter().filter(|line| is_answered(&folder, line)).count();
    let num_right: usize = thread::scope(|scope| {
        let parts = scripts.chunks(scripts.len().div_ceil(4));
        let threads: Vec<_> = parts.map(|part| scope.spawn(move || count(part))).collect();
        threads.into_iter().map(|thread| thread.join().unwrap()).sum()
    });
    // A few of the others need a model that Zorn can't find, so the time ends them.
    assert_eq!((num_right, scripts.len() - num_right), (177, 40), "right answers, and no answers");
}

/// Whether the answers to a script are what its line in the list says. None may be wrong.
fn is_answered(folder: &Path, line: &str) -> bool {
    let (script, expected) = line.split_once(' ').unwrap();
    let path = folder.join(script);
    let (reply, _) = run(&["-T:10", path.to_str().unwrap()], "");
    let is_answer = |line: &&str| ["sat", "unsat", "unknown", "timeout"].contains(line);
    let answers: Vec<&str> = reply.lines().filter(is_answer).collect();
    let is_right = answers.join(" ") == expected;
    let is_open = answers.iter().all(|answer| ["unknown", "timeout"].contains(answer));
    assert!(is_right || is_open, "{script}: {answers:?}");
    is_right
}
