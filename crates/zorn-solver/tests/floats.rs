//! Questions about floating-point numbers.

use zorn_smtlib::{Command, Reader, Script};
use zorn_solver::{Answer, Limits, Reason, Solver};
use zorn_term::{Format, Op};

/// Ask whether formulas can be true together. The model is checked on the way.
fn answer(formulas: &str) -> Answer {
    let declarations = "(declare-const a Bool) (declare-const x Float32) (declare-const y Float32)
        (declare-const z Float32) (declare-const r RoundingMode) (declare-const s RoundingMode)
        (declare-const w (_ BitVec 32)) (declare-fun f (Float32) RoundingMode)
        (declare-const p (_ FloatingPoint 2 5)) (declare-const q (_ FloatingPoint 2 5))
        (declare-const t (Array Float32 Float32)) (declare-const u (Array Float32 Float32))";
    let text = format!("{declarations} {formulas}");
    let (mut solver, mut script) = (Solver::new(), Script::new());
    let mut reader = Reader::new(text.as_bytes());
    while let Some(chunk) = reader.next_chunk().unwrap() {
        let command = script.command(solver.terms_mut(), &chunk).unwrap();
        if let Command::Assert { formula, .. } = command {
            solver.assert(formula);
        }
    }
    solver.check(&[], &Limits::default())
}

#[test]
fn floats_with_a_model() {
    for formulas in [
        "(assert (fp.isNaN (ite a p (_ +oo 2 5))))",
        "(assert (distinct p ((_ to_fp 2 5) (ite a r s) 2.5)))",
        "(assert (not (= (fp.add r x y) (fp.add s x y)))) (assert (fp.lt x y))",
        "(assert (= x y)) (assert (not (fp.eq x y)))",
        "(assert (fp.eq x y)) (assert (not (= x y)))",
        "(assert (= (fp.min p q) q)) (assert (fp.isZero p)) (assert (distinct p q))",
        "(assert (= ((_ fp.to_ubv 8) r x) #x07)) (assert (fp.isNaN x))",
        "(assert (= ((_ fp.to_ubv 32) RTP x) w)) (assert (= x ((_ to_fp 8 24) r w)))
         (assert (bvugt w #x01000001))",
        "(assert (distinct (f x) (f y) (f z) r))",
        "(assert (fp.lt (select t x) (select t y) (select (store t x z) x)))",
        "(assert (not (= (fp.add r (fp.add r x y) z) (fp.add r x (fp.add r y z)))))
         (assert (not (fp.isNaN (fp.add r (fp.add r x y) z))))",
    ] {
        assert_eq!(answer(formulas), Answer::Sat, "{formulas}");
    }
}

#[test]
fn floats_without_a_model() {
    for formulas in [
        "(assert (not (= (fp.add r x y) (fp.add r y x))))",
        "(assert (fp.lt x y)) (assert (fp.leq y x))",
        "(assert (fp.isNaN x)) (assert (fp.isNaN y)) (assert (distinct x y))",
        "(assert (= x y)) (assert (distinct (f x) (f y)))",
        "(assert (fp.isNaN x)) (assert (= y (fp.neg x))) (assert (distinct (f x) (f y)))",
        "(assert (fp.isNaN x)) (assert (distinct (select t x) (select t (fp.neg x))))",
        "(assert (distinct RNE RNA RTP RTN RTZ r))",
        "(assert (fp.gt ((_ to_fp 8 24) RTZ 0.1) ((_ to_fp 8 24) RTP 0.1)))",
        "(assert (fp.isNaN x)) (assert (fp.isNaN y))
         (assert (distinct ((_ fp.to_ubv 8) r x) ((_ fp.to_ubv 8) r y)))",
        "(assert (= (fp.min p q) ((_ to_fp 2 5) RNE 1))) (assert (fp.isZero p))",
    ] {
        assert_eq!(answer(formulas), Answer::Unsat, "{formulas}");
    }
}

#[test]
fn what_is_missing_has_a_name() {
    for (formulas, name) in [
        ("(assert (< (fp.to_real x) 1.0))", "fp.to_real of an unknown number"),
        (
            "(declare-const n Real) (assert (= x ((_ to_fp 8 24) r n)))
             (assert (< 0 n)) (assert (not (fp.isZero x)))",
            "to_fp of an unknown real number",
        ),
        (
            "(assert (not (= (store t x y) (store u x y))))",
            "an equation between arrays with floating-point numbers",
        ),
    ] {
        assert_eq!(answer(formulas), Answer::Unknown(Reason::Unsupported(name.into())));
    }
}

/// Constants from [`zorn_term::Terms::fresh`] can have the same name, and so do their bits.
#[test]
fn floats_with_the_same_name_can_differ() {
    let mut solver = Solver::new();
    let terms = solver.terms_mut();
    let sort = terms.float_sort(Format { exponent: 3, digits: 3 });
    let [x, y] = [terms.fresh("x", sort), terms.fresh("x", sort)];
    let differ = terms.make(Op::FpLt, &[x, y]);
    assert_eq!(solver.check(&[differ], &Limits::default()), Answer::Sat);
}
