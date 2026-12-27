//! Whether a formula with quantifiers is true in a model.
//!
//! This tries the values one by one, and knows nothing of how the solver decides it. When
//! there are too many values it tries a few. They can show that a `forall` is false, but not
//! that it's true, and then the answer is that nobody knows.

use rustc_hash::FxHashSet;
use zorn_term::{Bits, Evaluator, Model, Op, Rational, Sort, SortKind, Term, Terms, Value};

/// How many instances are tried for one model.
const MAX_INSTANCES: usize = 20_000;
/// How many formulas that nobody knows can be left open, to see if they matter.
const MAX_OPEN: usize = 4;
/// How many values of a datatype are tried. If there are fewer, these are all.
const NUM_DATA: usize = 64;

pub(crate) struct Trial<'a> {
    terms: &'a mut Terms,
    /// The elements of the sorts that a script declares.
    elements: &'a Model,
    /// Their names.
    names: &'a [Term],
    num_instances: usize,
}

impl<'a> Trial<'a> {
    pub(crate) fn new(terms: &'a mut Terms, elements: &'a Model, names: &'a [Term]) -> Trial<'a> {
        Trial { terms, elements, names, num_instances: 0 }
    }

    /// Whether a formula is true, if that can be found out.
    pub(crate) fn is_true(&mut self, formula: Term) -> Option<bool> {
        let (mut known, mut open) = (Vec::new(), Vec::new());
        for quantifier in self.quantifiers_in(formula) {
            match self.is_quantifier_true(quantifier) {
                Some(value) => known.push((quantifier, value)),
                None => open.push(quantifier),
            }
        }
        if open.len() > MAX_OPEN {
            return None;
        }
        let mut answers = (0..1u32 << open.len()).map(|choice| {
            let mut values = Evaluator::new(self.terms, self.elements);
            known.iter().for_each(|&(term, value)| values.set(term, Value::Bool(value)));
            for (place, &term) in open.iter().enumerate() {
                values.set(term, Value::Bool(choice >> place & 1 == 1));
            }
            values.value(formula).as_bool()
        });
        let first = answers.next()?;
        answers.all(|answer| answer == first).then_some(first)
    }

    /// The outermost quantifiers of a formula.
    fn quantifiers_in(&self, formula: Term) -> Vec<Term> {
        let (mut seen, mut found) = (FxHashSet::default(), Vec::new());
        let is_new = |term| seen.insert(term);
        self.terms.visit(&[formula], is_new, |term| {
            found.extend(self.terms.is_quantifier(term).then_some(term));
        });
        found
    }

    fn is_quantifier_true(&mut self, quantifier: Term) -> Option<bool> {
        let (choices, are_all) = self.choices(quantifier);
        // One instance like this is enough to know the answer.
        let decisive = self.terms.op(quantifier) == Op::Exists;
        let mut is_open = !are_all;
        let count = choices.iter().try_fold(1usize, |count, one| count.checked_mul(one.len()));
        for number in 0..count.unwrap_or(usize::MAX) {
            self.num_instances += 1;
            if self.num_instances > MAX_INSTANCES {
                return None;
            }
            let instance = self.terms.instantiate(quantifier, &pick(&choices, number));
            match self.is_true(instance) {
                Some(answer) if answer == decisive => return Some(decisive),
                Some(_) => {}
                None => is_open = true,
            }
        }
        (!is_open).then_some(!decisive)
    }

    /// Terms to try for each variable, and whether these are all.
    fn choices(&mut self, quantifier: Term) -> (Vec<Vec<Term>>, bool) {
        let vars = self.terms.quantifier(quantifier).0.to_vec();
        let values = vars.into_iter().map(|var| self.values(self.terms.sort(var)));
        let (choices, are_all): (Vec<_>, Vec<bool>) = values.unzip();
        (choices, !are_all.contains(&false))
    }

    /// Terms for values of a sort, and whether these are all.
    fn values(&mut self, sort: Sort) -> (Vec<Term>, bool) {
        match *self.terms.sort_kind(sort) {
            SortKind::Bool => {
                ([Op::True, Op::False].map(|op| self.terms.make(op, &[])).into(), true)
            }
            SortKind::BitVec(width) if width <= 8 => {
                let all = (0..1u64 << width).map(|value| Bits::new(width, value));
                (all.map(|bits| self.terms.bits(&bits)).collect(), true)
            }
            SortKind::BitVec(width) => {
                let some = [0, 1, 2, 5].map(|value| Bits::new(width, value));
                let some = some.iter().flat_map(|bits| [bits.clone(), bits.not()]);
                (some.map(|bits| self.terms.bits(&bits)).collect(), false)
            }
            SortKind::Int | SortKind::Real => {
                let some = [0, 1, -1, 2, -2, 7, -7, 1000, -1000].map(Rational::from);
                (some.map(|value| self.terms.number(sort, &value)).into(), false)
            }
            SortKind::Uninterpreted { .. } => {
                let has_sort = |&name: &Term| self.terms.sort(name) == sort;
                let elements: Vec<Term> = self.names.iter().copied().filter(has_sort).collect();
                // No sort is empty, so without names the model says nothing about it.
                let are_all = !elements.is_empty();
                (elements, are_all)
            }
            SortKind::Datatype { .. } => {
                // Arrays and declared sorts can have more values than these.
                let is_open = |&sort: &Sort| {
                    let kind = self.terms.sort_kind(sort);
                    matches!(kind, SortKind::Array { .. } | SortKind::Uninterpreted { .. })
                };
                let is_open = self.terms.sorts_inside(sort).iter().any(is_open);
                let some = self.terms.some_values(sort, NUM_DATA);
                let are_all = some.len() < NUM_DATA && !is_open;
                let some = some.iter().filter_map(|value| self.terms.value_term(sort, value));
                (some.collect(), are_all)
            }
            _ => (Vec::new(), false),
        }
    }
}

/// The combination with this number.
fn pick(choices: &[Vec<Term>], mut number: usize) -> Vec<Term> {
    let mut picked = Vec::new();
    for values in choices {
        picked.push(values[number % values.len()]);
        number /= values.len();
    }
    picked
}
