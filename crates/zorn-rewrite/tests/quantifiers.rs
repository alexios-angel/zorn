//! Quantified formulas keep their value when they are rewritten. The sorts are so small that
//! each formula can be worked out by trying all values.

use zorn_rewrite::Rewriter;
use zorn_term::{Bits, Evaluator, Model, Op, Sort, Term, Terms, Value};

/// Constants and formulas over them. `random` always gives the same numbers.
struct World {
    terms: Terms,
    numbers: [Term; 3],
    letters: [Term; 2],
    random: u64,
}

impl World {
    fn new() -> World {
        let mut terms = Terms::new();
        let sort = terms.bit_vec_sort(2);
        let numbers = ["x", "y", "z"].map(|name| terms.constant(name, sort));
        let letters = ["p", "q"].map(|name| terms.constant(name, Sort::BOOL));
        World { terms, numbers, letters, random: 7 }
    }

    fn below(&mut self, end: usize) -> usize {
        self.random ^= self.random << 13;
        self.random ^= self.random >> 7;
        self.random ^= self.random << 17;
        (self.random % end as u64) as usize
    }

    fn number(&mut self) -> Term {
        let letter = self.numbers[self.below(3)];
        let value = self.terms.bits(&Bits::new(2, self.random >> 8));
        match self.below(4) {
            0 => value,
            1 => self.terms.make(Op::BvAdd, &[letter, value]),
            _ => letter,
        }
    }

    fn formula(&mut self, depth: usize) -> Term {
        if depth == 0 {
            return self.letters[self.below(2)];
        }
        let numbers = [self.number(), self.number()];
        let parts = [self.formula(depth - 1), self.formula(depth - 1)];
        match self.below(9) {
            0..3 => self.terms.make(Op::Eq, &numbers),
            3 => self.terms.make(Op::BvUlt, &numbers),
            4 => self.terms.make(Op::Not, &parts[..1]),
            5 => self.terms.make(Op::Or, &parts),
            6 => self.terms.make(Op::And, &parts),
            _ => self.quantified(parts[0]),
        }
    }

    /// Bind one or two of the constants.
    fn quantified(&mut self, body: Term) -> Term {
        let mut vars = vec![self.numbers[self.below(3)], self.letters[self.below(2)]];
        vars.truncate(1 + self.below(2));
        let op = [Op::Forall, Op::Exists][self.below(2)];
        self.terms.quantify(op, &vars, body, &[]).unwrap()
    }

    /// The formula without quantifiers: one part for each value of their variables.
    fn expand(&mut self, formula: Term) -> Term {
        if !self.terms.is_quantifier(formula) {
            let args = self.terms.args(formula).to_vec();
            let args: Vec<Term> = args.into_iter().map(|arg| self.expand(arg)).collect();
            return self.terms.with_args(formula, &args);
        }
        let mut cases = vec![Vec::new()];
        for var in self.terms.quantifier(formula).0.to_vec() {
            let values: Vec<Term> = match self.terms.sort(var) {
                Sort::BOOL => [false, true].map(|value| self.terms.bool(value)).to_vec(),
                _ => (0..4).map(|number| self.terms.bits(&Bits::new(2, number))).collect(),
            };
            let longer = |case: Vec<Term>| {
                values.iter().map(move |&value| [&case[..], &[value]].concat()).collect::<Vec<_>>()
            };
            cases = cases.into_iter().flat_map(longer).collect();
        }
        let mut parts = Vec::new();
        for case in cases {
            let part = self.terms.instantiate(formula, &case);
            parts.push(self.expand(part));
        }
        let op = if self.terms.op(formula) == Op::Forall { Op::And } else { Op::Or };
        self.terms.make(op, &parts)
    }

    /// The value of a formula without quantifiers in each of the 256 cases.
    fn values(&self, formula: Term) -> Vec<bool> {
        let model = Model::default();
        let value = |case: u64| {
            let mut values = Evaluator::new(&self.terms, &model);
            for (place, &letter) in self.letters.iter().enumerate() {
                values.set(letter, Value::Bool(case >> place & 1 == 1));
            }
            for (place, &number) in self.numbers.iter().enumerate() {
                values.set(number, Value::Bits(Bits::new(2, case >> (2 + 2 * place))));
            }
            values.value(formula).as_bool()
        };
        (0..256).map(value).collect()
    }
}

/// Whether a simplified formula has a quantifier. It can't be `exists`.
fn has_quantifier(terms: &Terms, formula: Term) -> bool {
    let mut inside = Vec::new();
    let mut seen = std::collections::HashSet::new();
    terms.visit_all(&[formula], |term| seen.insert(term), |term| inside.push(terms.op(term)));
    assert!(!inside.contains(&Op::Exists));
    inside.contains(&Op::Forall)
}

#[test]
fn rewriting_keeps_the_value() {
    let mut world = World::new();
    let mut rewriter = Rewriter::new();
    let mut counts = [0, 0];
    for round in 0..1500 {
        let body = world.formula(4);
        let formula = world.quantified(body);
        let result = rewriter.rewrite(&mut world.terms, formula);
        let [before, after] = [formula, result].map(|formula| world.expand(formula));
        assert_eq!(world.values(before), world.values(after), "round {round}");
        counts[usize::from(has_quantifier(&world.terms, result))] += 1;
    }
    assert!(counts.iter().all(|&count| count > 200), "without and with quantifiers: {counts:?}");
}
