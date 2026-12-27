//! Scripts are read, and what was read is printed again.

use zorn_smtlib::{Command, Reader, Script, show_model, show_term, show_value};
use zorn_term::{Bits, Evaluator, Float, Format, Model, Op, Rational, Sort, Terms, Value};

/// A script that is read piece by piece.
#[derive(Default)]
struct Session {
    terms: Terms,
    script: Script,
}

impl Session {
    /// Read some commands. Each one gives its result, or an error as text.
    fn read(&mut self, text: &str) -> Vec<Result<Command, String>> {
        let mut reader = Reader::new(text.as_bytes());
        let mut results = Vec::new();
        while let Some(chunk) = reader.next_chunk().unwrap() {
            let result = self.script.command(&mut self.terms, &chunk);
            results.push(result.map_err(|error| error.to_string()));
        }
        results
    }

    /// The assertions in some commands, printed.
    fn assertions(&mut self, text: &str) -> Vec<String> {
        let results = self.read(text).into_iter().map(|result| result.expect(text));
        let formulas = results.filter_map(|command| match command {
            Command::Assert { formula, .. } => Some(formula),
            _ => None,
        });
        formulas.map(|formula| show_term(&self.terms, formula)).collect()
    }

    /// The message of the first error.
    fn error(&mut self, text: &str) -> String {
        self.read(text).into_iter().find_map(Result::err).expect("there is no error")
    }
}

const DECLARATIONS: &str = "
    (declare-const a Bool) (declare-const b Bool)
    (declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
    (declare-sort S 0) (declare-const s S)
    (declare-fun f (S (_ BitVec 8)) S)
    (declare-const |strange name| Bool)
    (declare-const m (Array (_ BitVec 8) (_ BitVec 4)))
";

#[test]
fn terms_survive_printing_and_reading() {
    let formulas = [
        "(=> a b (not a))",
        "(= (bvadd x y #x01) (bvmul x y))",
        "(= ((_ extract 3 0) x) (select m y))",
        "(= ((_ zero_extend 8) x) (concat x y))",
        "(= s (f (f s x) y))",
        "(distinct a b |strange name|)",
        "(= m (store m x #x5))",
        "(= m ((as const (Array (_ BitVec 8) (_ BitVec 4))) #x5))",
        "(ite a (bvslt x y) (bvumulo x y))",
        "true",
    ];
    let mut session = Session::default();
    session.read(DECLARATIONS);
    for formula in formulas {
        let first = session.assertions(&format!("(assert {formula})"));
        assert_eq!(first, [formula]);
    }
    // The same number can be written in several ways.
    let numbers = "(assert (= x #b00001111 (_ bv15 8) #x0F))";
    assert_eq!(session.assertions(numbers), ["(= x #x0f #x0f #x0f)"]);
    for name in ["bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod"] {
        let printed_by_z3 = format!("(assert (= x ({name}_i x y)))");
        assert_eq!(session.assertions(&printed_by_z3), [format!("(= x ({name} x y))")]);
    }
    assert!(session.error("(assert (= x (bvadd_i x y)))").contains("unknown"));
}

#[test]
fn shared_parts_are_printed_once() {
    let mut session = Session::default();
    session.read(DECLARATIONS);
    let text = "(assert (let ((s (bvadd x y))) (let ((t (bvmul s s))) (bvult t (bvor t s)))))";
    let printed = session.assertions(text);
    let expected = "(let ((.1 (bvadd x y))) (let ((.2 (bvmul .1 .1))) (bvult .2 (bvor .2 .1))))";
    assert_eq!(printed, [expected]);
    assert_eq!(session.assertions(&format!("(assert {expected})")), printed);
}

/// The second column is what the terms are printed as. A whole number becomes a real one
/// where a real is needed.
#[test]
fn numbers_are_whole_or_real() {
    let mut session = Session::default();
    session.read(
        "(declare-const n Int) (declare-const r Real) (declare-fun g (Real Int) Real)
         (declare-const t (Array Int Real)) (define-fun twice ((q Real)) Real (* 2 q))
         (define-const third Real (/ 1 3))",
    );
    for (text, expected) in [
        ("(< n 10 (- 3))", "(< n 10 (- 3))"),
        ("(= r 1.50)", "(= r (/ 3.0 2.0))"),
        ("(= r (- 0.25))", "(= r (- (/ 1.0 4.0)))"),
        ("(<= r 7)", "(<= r 7.0)"),
        ("(= (+ n 1) r)", "(= (to_real (+ n 1)) r)"),
        ("(> (/ n 2) third)", "(> (/ (to_real n) 2.0) (/ 1.0 3.0))"),
        ("(= (g 1 2) (twice n))", "(= (g 1.0 2) (* 2.0 (to_real n)))"),
        ("(= t (store t 3 4))", "(= t (store t 3 4.0))"),
        ("(= t ((as const (Array Int Real)) 0))", "(= t ((as const (Array Int Real)) 0.0))"),
        ("(= (select t n) (ite (= n 0) 1 r))", "(= (select t n) (ite (= n 0) 1.0 r))"),
        ("((_ divisible 3) (mod (div n 2) (abs n)))", "((_ divisible 3) (mod (div n 2) (abs n)))"),
        ("(is_int (to_real (to_int r)))", "(is_int (to_real (to_int r)))"),
    ] {
        assert_eq!(session.assertions(&format!("(assert {text})")), [expected], "{text}");
    }
    let show = |sort, numer: i64, denom: i64| {
        let value = Value::Number(Rational::new(numer.into(), denom.into()));
        show_value(&session.terms, sort, &value)
    };
    assert_eq!(show(Sort::INT, -3, 1), "(- 3)");
    assert_eq!(show(Sort::REAL, -3, 1), "(- 3.0)");
    assert_eq!(show(Sort::REAL, 3, -7), "(- (/ 3.0 7.0))");
}

/// A model that says so is read back with the same meaning.
#[test]
fn models_say_what_a_division_by_zero_gives() {
    let mut session = Session::default();
    session.read("(declare-const n Int)");
    let mut model = Model::default();
    assert_eq!(
        show_model(&session.terms, &model, session.script.functions()),
        "(\n  (define-fun n () Int\n    0)\n)"
    );
    let function = session.terms.by_zero(Op::Mod);
    model.set(&session.terms, function, vec![Value::Number(4.into())], Value::Number(9.into()));
    let shown = show_model(&session.terms, &model, session.script.functions());
    let definition = "(define-fun @mod0 ((x!0 Int)) Int\n    (ite (= x!0 4) 9\n    0))";
    assert!(shown.contains(definition), "{shown}");

    let mut session = Session { script: Script::with_model(), ..Session::default() };
    let results =
        session.read(&format!("{definition} (eval (mod 4 0)) (eval (mod 5 0)) (eval (mod 4 3))"));
    let values = results[1..].iter().map(|result| {
        let Ok(Command::Eval(term)) = result else { panic!("{result:?}") };
        Evaluator::new(&session.terms, &Model::default()).value(*term)
    });
    assert_eq!(values.collect::<Vec<_>>(), [9, 0, 1].map(|number| Value::Number(number.into())));
}

/// The second column is what the terms are printed as.
#[test]
fn floats_survive_printing_and_reading() {
    let mut session = Session::default();
    session.read(
        "(declare-const p (_ FloatingPoint 2 3)) (declare-const x Float32)
         (declare-const r RoundingMode) (declare-const w (_ BitVec 32))",
    );
    for (text, expected) in [
        ("(= p (fp #b1 #b01 #b10))", "(= p (fp #b1 #b01 #b10))"),
        ("(= p (_ -zero 2 3))", "(= p (fp #b1 #b00 #b00))"),
        ("(= p (_ +oo 2 3))", "(= p (fp #b0 #b11 #b00))"),
        ("(= r RTZ roundTowardPositive)", "(= r roundTowardZero roundTowardPositive)"),
        (
            "(fp.lt x ((_ to_fp 8 24) RNE 1))",
            "(fp.lt x ((_ to_fp 8 24) roundNearestTiesToEven 1.0))",
        ),
        ("(= w ((_ fp.to_sbv 32) r (fp.abs x)))", "(= w ((_ fp.to_sbv 32) r (fp.abs x)))"),
    ] {
        assert_eq!(session.assertions(&format!("(assert {text})")), [expected], "{text}");
    }
    let format = Format { exponent: 2, digits: 3 };
    let show = |bits| {
        let float = Float::from_bits(format, &Bits::new(5, bits));
        show_value(&session.terms, Sort::BOOL, &Value::Float(float))
    };
    let shown = [0b00000, 0b10000, 0b01100, 0b11100, 0b11110, 0b10110].map(show);
    let names = ["+zero", "-zero", "+oo", "-oo", "NaN"].map(|name| format!("(_ {name} 2 3)"));
    assert_eq!(shown[..5], names);
    assert_eq!(shown[5], "(fp #b1 #b01 #b10)");
    for (text, message) in [
        ("(declare-const q (_ FloatingPoint 1 5))", "at least 2 bits"),
        ("(declare-const q (_ FloatingPoint 21 5))", "aren't supported"),
        ("(declare-const q (_ FloatingPoint 3))", "expected"),
        ("(declare-const @fp.min0_2_3 Bool)", "belongs to the solver"),
        ("(assert (fp.lt x p))", ""),
    ] {
        let error = session.error(text);
        assert!(error.contains(message), "{error}");
    }
}

#[test]
fn let_binds_all_names_at_once() {
    let mut session = Session::default();
    session.read(DECLARATIONS);
    let swapped = "(assert (let ((a b) (b a)) (and a (let ((a true)) a) (not b))))";
    assert_eq!(session.assertions(swapped), ["(and b true (not a))"]);
    assert_eq!(session.assertions("(assert (and a b))"), ["(and a b)"]);
}

#[test]
fn definitions_are_expanded() {
    let mut session = Session::default();
    session.read(DECLARATIONS);
    let text = "
        (define-sort Byte () (_ BitVec 8))
        (define-sort Table (T) (Array Byte T))
        (define-fun twice ((x Byte)) Byte (bvadd x x))
        (define-fun both ((p Bool) (q Bool)) Bool (and p q (= x #x00)))
        (define-const ten Byte #x0a)
        (declare-const t (Table (Table Bool)))
        (assert (= (twice (twice y)) ten))
        (assert (both b a))
        (assert (select (select t x) (twice x)))";
    let expected = [
        "(let ((.1 (bvadd y y))) (= (bvadd .1 .1) #x0a))",
        "(and b a (= x #x00))",
        "(select (select t x) (bvadd x x))",
    ];
    assert_eq!(session.assertions(text), expected);
}

#[test]
fn pop_takes_names_back() {
    let mut session = Session::default();
    let results = session.read(
        "(push 2) (declare-const a Bool) (declare-sort S 1) (assert (! a :named n)) (pop 2)
         (declare-const a (_ BitVec 1)) (declare-const s (S Bool)) (assert n) (pop)",
    );
    let errors: Vec<String> = results.into_iter().filter_map(Result::err).collect();
    let expected = [
        "2:58: unknown or unsupported sort S",
        "2:77: unknown or unsupported function n",
        "2:84: there are only 0 levels to pop",
    ];
    assert_eq!(errors.len(), 3);
    for (error, expected) in errors.iter().zip(expected) {
        assert_eq!(error.split_once(": ").unwrap().1, expected.split_once(": ").unwrap().1);
    }

    let mut session = Session::default();
    let global = "(set-option :global-declarations true) (push) (declare-const a Bool) (pop)
        (assert a) (reset-assertions) (assert a)";
    assert_eq!(session.assertions(global), ["a", "a"]);
}

#[test]
fn names_are_known_for_cores_and_assignments() {
    let mut session = Session::default();
    session.read(DECLARATIONS);
    let results = session
        .read("(assert (! (and a (! b :named inner)) :pattern (a) :named outer)) (assert outer)");
    let Ok(Command::Assert { name, formula }) = &results[0] else { panic!("{results:?}") };
    assert_eq!(name.as_deref(), Some("outer"));
    assert_eq!(results[1], Ok(Command::Assert { formula: *formula, name: None }));
    let names: Vec<&str> = session.script.named().iter().map(|(name, _)| &name[..]).collect();
    assert_eq!(names, ["inner", "outer"]);
    assert!(session.error("(assert (! a :named outer))").contains("has a meaning already"));
    assert!(session.error("(get-value ((! a :named new)))").contains("only be given in an"));
}

#[test]
fn errors_say_where_and_what() {
    for (text, expected) in [
        (
            "(assert\n  (bvadd x a))",
            "2:3: bvadd needs arguments of one sort, not (_ BitVec 8) and Bool",
        ),
        ("(assert (= x 5))", "1:9: = needs arguments of one sort, not (_ BitVec 8) and Int"),
        ("(assert (= \"x\" 5))", "1:12: strings aren't supported yet"),
        (
            "(define-fun @div0 ((x Real)) Real x)",
            "1:13: @div0 is a name that belongs to the solver",
        ),
        ("(assert (= x z))", "1:14: unknown or unsupported function z"),
        ("(assert (match s ((q a))))", "1:18: match needs a term of a datatype"),
        ("(assert (forall () a))", "1:18: expected an opening parenthesis"),
        ("(assert (forall ((q S)) q))", "1:26: the body of forall is a formula, not S"),
        ("(assert (forall ((q S)) (= q s)) q)", "1:34: expected a closing parenthesis"),
        (
            "(assert (exists ((q S)) (! (= q s) :named n)))",
            "1:45: a term with a name can't contain variables of a quantifier",
        ),
        ("(assert x)", "1:9: only a formula can be asserted, not a term of sort (_ BitVec 8)"),
        ("(declare-const r RegLan)", "1:18: the sort RegLan isn't supported yet"),
        ("(check-allsat x)", "1:2: the command check-allsat isn't supported"),
        ("(declare-const x Bool)", "1:16: x has a meaning already"),
        ("(define-fun g () Bool x)", "1:23: the definition has the sort (_ BitVec 8), not Bool"),
        ("(assert (f s))", "1:9: f takes (S (_ BitVec 8)), not (S)"),
        ("(assert ((_ extract 8 0) x))", "1:9: extract can't take the bits 8 to 0 of 8"),
        ("(assert (= x (_ bv256 8)))", "1:23: 256 doesn't fit into 8 bits"),
        ("(assert a", "1:10: the text ends too early"),
        ("(assert a b)", "1:11: expected a closing parenthesis"),
        ("(declare-const s2 (S Bool))", "1:19: S takes another number of sorts"),
    ] {
        let mut session = Session::default();
        session.read(DECLARATIONS);
        assert_eq!(session.error(text), expected);
    }
}

#[test]
fn quantifiers_survive_printing_and_reading() {
    let formulas = [
        "(forall ((q S)) (= q s))",
        "(exists ((q S) (n (_ BitVec 8))) (and (= n x) (= (f q n) s)))",
        "(forall ((q S)) (exists ((r S)) (distinct q r)))",
        "(forall ((n (_ BitVec 8))) (! (= (f s n) s) :pattern ((f s n)) :pattern (n (f s x))))",
        "(and (forall ((q S)) (= q s)) (exists ((q Bool)) q))",
        // Shared parts get their names inside of the quantifier, unless they are outside too.
        "(forall ((q S)) (let ((.2 (f q x))) (= .2 (f .2 y))))",
        "(let ((.1 (f s x))) (and (= .1 (f .1 y)) (forall ((q S)) (= q .1))))",
    ];
    let mut session = Session::default();
    session.read(DECLARATIONS);
    for formula in formulas {
        assert_eq!(session.assertions(&format!("(assert {formula})")), [formula]);
    }
}

#[test]
fn names_of_variables_stay_apart() {
    let mut session = Session::default();
    session.read(DECLARATIONS);
    // Inside of the quantifier, `x` is another number than the one outside.
    for (text, expected) in [
        (
            "(let ((outer x)) (forall ((x (_ BitVec 8))) (= x outer)))",
            "(forall ((x!1 (_ BitVec 8))) (= x!1 x))",
        ),
        (
            "(forall ((n S)) (let ((outer n)) (exists ((n S)) (= n outer))))",
            "(forall ((n S)) (exists ((n!1 S)) (= n!1 n)))",
        ),
    ] {
        assert_eq!(session.assertions(&format!("(assert {text})")), [expected]);
        let again = session.assertions(&format!("(assert {expected})"));
        assert_eq!(again, [expected]);
    }
    // After the quantifier, the name has its old meaning.
    assert_eq!(session.assertions("(assert (and (forall ((a S)) (= a s)) a))").len(), 1);
}

#[test]
fn a_refused_assertion_is_remembered() {
    let mut session = Session::default();
    session.read(DECLARATIONS);
    session.read("(get-value (z)) (set-option 5) (push)");
    assert_eq!(session.script.refused(), None);
    session.read("(assert z) (check-allsat x)");
    assert!(session.script.refused().unwrap().message.contains("function z"));
    session.read("(pop)");
    assert_eq!(session.script.refused(), None);
}

#[test]
fn deep_terms_dont_overflow_the_stack() {
    let mut session = Session::default();
    session.read(DECLARATIONS);
    let depth = 200_000;
    let text = format!("{}a{}", "(not ".repeat(depth), ")".repeat(depth));
    assert_eq!(session.assertions(&format!("(assert {text})")), [text]);
}

#[test]
fn values_and_models_are_printed() {
    let mut session = Session::default();
    session.read(DECLARATIONS);
    let results = session.read("(get-value (x m s (f s x)))");
    let Ok(Command::GetValue(written)) = &results[0] else { panic!("{results:?}") };
    let functions: Vec<_> = session.script.functions().collect();
    let terms = &session.terms;
    let mut model = Model::default();
    let (byte, bits) = (|n| Value::Bits(Bits::new(8, n)), |n| Value::Bits(Bits::new(4, n)));
    let [x, s, f, m] = [2, 4, 5, 7].map(|place| functions[place]);
    let zeros = zorn_term::default_value(terms, terms.signature(m).result);
    let array = zeros.as_array().store(byte(1), bits(2)).store(byte(3), bits(4));
    model.set(terms, x, vec![], byte(7));
    model.set(terms, s, vec![], Value::Element(1));
    model.set(terms, m, vec![], Value::Array(array.into()));
    model.set(terms, f, vec![Value::Element(1), byte(7)], Value::Element(2));
    let mut evaluator = Evaluator::new(terms, &model);
    let values: Vec<String> = written
        .iter()
        .map(|written| {
            let value = evaluator.value(written.term);
            format!("{} {}", written.text, show_value(terms, terms.sort(written.term), &value))
        })
        .collect();
    let array =
        "(store (store ((as const (Array (_ BitVec 8) (_ BitVec 4))) #x0) #x01 #x2) #x03 #x4)";
    let expected = ["x #x07", &format!("m {array}"), "s (as @S_1 S)", "(f s x) (as @S_2 S)"];
    assert_eq!(values, expected);

    let shown = show_model(terms, &model, [x, f].into_iter());
    let expected = "(
  (define-fun x () (_ BitVec 8)
    #x07)
  (define-fun f ((x!0 S) (x!1 (_ BitVec 8))) S
    (ite (and (= x!0 (as @S_1 S)) (= x!1 #x07)) (as @S_2 S)
    (as @S_0 S)))
)";
    assert_eq!(shown, expected);
}

#[test]
fn only_proofs_speak_about_single_bits() {
    let mut session = Session::default();
    session.read("(declare-const x (_ BitVec 2))");
    let bits = "(@bbterm ((_ @bit_of 0) x) ((_ @bit_of 1) x))";
    let expected = "1:15: unknown or unsupported function @bbterm";
    assert_eq!(session.error(&format!("(assert (= x {bits}))")), expected);

    let term = session.script.proof_term(&mut session.terms, bits).unwrap();
    session.script.name_term("@t1", term);
    let same = session.script.proof_term(&mut session.terms, "(= x @t1)").unwrap();
    assert_eq!(show_term(&session.terms, same), format!("(= x {bits})"));
}
