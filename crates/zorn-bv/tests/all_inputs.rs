//! Every circuit is compared with the evaluator, which knows nothing about gates,
//! for all inputs of a few small widths.

use zorn_bv::{Circuits, Wire};
use zorn_sat::{Budget, Lit, NoTheory, Outcome, Solver};
use zorn_term::{Bits, Evaluator, Model, Op, Sort, Term, Terms, Value};

/// Terms over `x`, `y`, which have this width, and `a`, which is a formula.
fn examples(terms: &mut Terms, width: u32) -> (Vec<Term>, [Term; 3]) {
    let sort = terms.bit_vec_sort(width);
    let (x, y) = (terms.constant("x", sort), terms.constant("y", sort));
    let a = terms.constant("a", Sort::BOOL);
    let mut examples = Vec::new();
    use Op::*;
    for op in [
        BvAnd, BvXor, BvAdd, BvMul, BvUdiv, BvUrem, BvShl, BvLshr, BvAshr, Concat, Eq, BvUlt, BvSlt,
    ] {
        examples.extend([terms.make(op, &[x, y]), terms.make(op, &[y, x])]);
        examples.push(terms.make(op, &[x, x]));
        for value in 0..1 << width {
            let value = terms.bits(&Bits::new(width, value));
            examples.push(terms.make(op, &[x, value]));
        }
    }
    let minus_one = terms.bits(&Bits::ones(width));
    let [minus_x, minus_y] = [x, y].map(|term| terms.make(BvMul, &[term, minus_one]));
    for pair in [[x, minus_y], [minus_x, y], [minus_x, minus_y], [minus_x, x]] {
        examples.push(terms.make(BvAdd, &pair));
    }
    examples.extend([terms.make(BvNot, &[x]), terms.make(Ite, &[a, x, y])]);
    examples.push(terms.make_indexed(SignExtend, &[2], &[x]));
    for high in 0..width {
        examples.extend((0..=high).map(|low| terms.make_indexed(Extract, &[high, low], &[x])));
    }
    let (equal, less) = (terms.make(Eq, &[x, y]), terms.make(BvUlt, &[x, y]));
    let not_a = terms.make(Not, &[a]);
    let (yes, no) = (terms.bool(true), terms.bool(false));
    examples.extend([
        terms.make(And, &[a, equal, less]),
        terms.make(And, &[not_a, yes, less]),
        terms.make(Eq, &[a, less]),
        terms.make(Ite, &[less, not_a, equal]),
        terms.make(And, &[no, a]),
    ]);
    (examples, [x, y, a])
}

/// Every way to give the three inputs a value.
fn all_values(width: u32) -> impl Iterator<Item = [Value; 3]> {
    (0..1u64 << (2 * width + 1)).map(move |row| {
        [
            Value::Bits(Bits::new(width, row)),
            Value::Bits(Bits::new(width, row >> width)),
            Value::Bool(row >> (2 * width) & 1 == 1),
        ]
    })
}

fn model(terms: &Terms, inputs: &[Term], values: &[Value]) -> Model {
    let mut model = Model::default();
    for (&input, value) in inputs.iter().zip(values) {
        model.set(terms, terms.function(input).unwrap(), Vec::new(), value.clone());
    }
    model
}

/// The literals that say that the input has this value.
fn assumptions(
    circuits: &mut Circuits,
    solver: &mut Solver,
    terms: &Terms,
    input: Term,
    value: &Value,
) -> Vec<Lit> {
    let wires: Vec<Wire> = circuits.wires(terms, input).unwrap().to_vec();
    let is_true = |place: usize| match value {
        Value::Bool(value) => *value,
        value => value.as_bits().bit(place as u32),
    };
    let lits = wires.iter().enumerate().map(|(place, &wire)| {
        let lit = circuits.literal(solver, wire);
        if is_true(place) { lit } else { !lit }
    });
    lits.collect()
}

fn check_width(width: u32) {
    let mut terms = Terms::new();
    let (examples, inputs) = examples(&mut terms, width);
    let (mut circuits, mut solver) = (Circuits::with_products(), Solver::new());
    for &example in examples.iter().chain(&inputs) {
        circuits.build(&terms, example, &mut Budget::unlimited()).unwrap();
        for wire in circuits.wires(&terms, example).unwrap().to_vec() {
            circuits.literal(&mut solver, wire);
        }
    }
    assert_eq!(circuits.take_leaves().len(), 3);
    for values in all_values(width) {
        let assumptions: Vec<Lit> = (inputs.iter().zip(&values))
            .flat_map(|(&input, value)| {
                assumptions(&mut circuits, &mut solver, &terms, input, value)
            })
            .collect();
        let outcome = solver.solve(&assumptions, &mut NoTheory, &mut Budget::unlimited());
        assert_eq!(outcome, Outcome::Sat);
        let model = model(&terms, &inputs, &values);
        let mut evaluator = Evaluator::new(&terms, &model);
        for &example in &examples {
            let found = circuits.value(&terms, example, &solver).unwrap();
            let args = terms.args(example);
            assert_eq!(
                found,
                evaluator.value(example),
                "{} {args:?} {values:?}",
                terms.op(example).name()
            );
        }
    }
}

#[test]
fn circuits_agree_with_the_evaluator_at_width_1() {
    check_width(1);
}

#[test]
fn circuits_agree_with_the_evaluator_at_width_2() {
    check_width(2);
}

#[test]
fn circuits_agree_with_the_evaluator_at_width_3() {
    check_width(3);
}

/// Asserting a formula leaves exactly the inputs for which it is true, and only when
/// the condition holds.
#[test]
fn an_asserted_formula_is_true() {
    let mut terms = Terms::new();
    let (examples, inputs) = examples(&mut terms, 2);
    let formulas: Vec<Term> = examples.into_iter().filter(|&term| terms.is_bool(term)).collect();
    let [_, _, a] = inputs;
    for formula in formulas {
        let (not, and) = (terms.make(Op::Not, &[formula]), terms.make(Op::And, &[a, formula]));
        for asserted in [formula, not, and, terms.make(Op::Not, &[and])] {
            check_assertion(&terms, &inputs, asserted);
        }
    }
}

fn check_assertion(terms: &Terms, inputs: &[Term; 3], asserted: Term) {
    let (mut circuits, mut solver) = (Circuits::with_products(), Solver::new());
    let mut budget = Budget::unlimited();
    for &input in inputs {
        circuits.build(terms, input, &mut budget).unwrap();
    }
    let wire = circuits.formula(terms, asserted, &mut budget).unwrap();
    let condition = solver.new_var().positive();
    circuits.assert(&mut solver, wire, Some(condition));

    // Only variables that the formula depends on get a value, and that is enough.
    let (mut seen, mut vars) = (std::collections::HashSet::new(), vec![condition.var()]);
    circuits.visit_vars(&[wire], |gate| seen.insert(gate), |var| vars.push(var));
    solver.set_relevant(vars);
    if solver.solve(&[condition], &mut NoTheory, &mut budget) == Outcome::Sat {
        let values = inputs.map(|input| circuits.value(terms, input, &solver).unwrap());
        let model = model(terms, inputs, &values);
        assert_eq!(Evaluator::new(terms, &model).value(asserted), Value::Bool(true));
    }

    for values in all_values(2) {
        let mut assumptions: Vec<Lit> = (inputs.iter().zip(&values))
            .flat_map(|(&input, value)| {
                assumptions(&mut circuits, &mut solver, terms, input, value)
            })
            .collect();
        let model = model(terms, inputs, &values);
        let expected = Evaluator::new(terms, &model).value(asserted).as_bool();
        assert_eq!(solver.solve(&assumptions, &mut NoTheory, &mut budget), Outcome::Sat);
        assumptions.push(condition);
        let outcome = solver.solve(&assumptions, &mut NoTheory, &mut budget);
        assert_eq!(outcome == Outcome::Sat, expected, "{}", terms.op(asserted).name());
    }
}

/// Not a power of two, so that shifts have amounts that are only just too large.
#[test]
fn circuits_agree_with_the_evaluator_at_width_5() {
    check_width(5);
}
