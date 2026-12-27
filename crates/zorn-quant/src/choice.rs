//! Choosing terms for the values that make a quantified formula false.
//!
//! An instance for the number 7 says nothing about 8. An instance for a term that is 7 in
//! this model says something about many others. So this looks at the comparisons with the
//! variable, and takes a bound, or a place between two of them. There are only so many of
//! these, and that is why the search ends (Reynolds, King and Kuncak, "Solving Quantified
//! Linear Arithmetic by Counterexample-Guided Instantiation", FMSD 51, 2017). The terms for
//! bit-vectors are those next to a side of a comparison, a small part of what Niemetz and
//! others do in "Solving Quantified Bit-Vectors Using Invertibility Conditions", CAV 2018.

use num_bigint::BigInt;
use num_integer::Integer;
use rustc_hash::{FxHashMap, FxHashSet};
use zorn_term::{Bits, Evaluator, Linear, Model, Op, Rational, Sort, SortKind, Term, Terms, Value};

/// A term that `factor * variable` is compared with. For real numbers the factor is 1.
struct Bound {
    term: Term,
    factor: Rational,
    /// How far the variable is above the term now.
    distance: Rational,
    /// Whether the comparison isn't what it is now if both are equal.
    is_open: bool,
}

/// The bounds that hold for the value of a variable.
#[derive(Default)]
struct Bounds {
    low: Vec<Bound>,
    high: Vec<Bound>,
    equal: Vec<Bound>,
    /// Common multiple of the factors of a whole number.
    period: BigInt,
}

/// Terms with these values in the model, one for each variable. A variable without a good term
/// keeps `None`, and the terms of others can contain it.
/// `known` has the values that only the search knows, such as those of quantifiers.
pub fn choose(
    terms: &mut Terms,
    model: &Model,
    body: Term,
    vars: &[Term],
    values: &[Value],
    known: &[(Term, Value)],
) -> Vec<Option<Term>> {
    let mut chosen: Vec<Option<Term>> = vec![None; vars.len()];
    let mut body = body;
    let own = vars.iter().copied().zip(values.iter().cloned());
    let known = known.iter().cloned().chain(own).collect();
    for (place, &var) in vars.iter().enumerate() {
        let choice = Choice { model, known: &known, var, value: &values[place] };
        let Some(term) = choice.find(terms, body) else { continue };
        body = terms.substitute(body, &[(var, term)].into_iter().collect());
        chosen[place] = Some(term);
    }
    // A term may have variables that got their own terms later.
    let mut later = FxHashMap::default();
    for (place, &var) in vars.iter().enumerate().rev() {
        chosen[place] = chosen[place].map(|term| terms.substitute(term, &later));
        later.extend(chosen[place].map(|term| (var, term)));
    }
    chosen
}

struct Choice<'a> {
    model: &'a Model,
    known: &'a FxHashMap<Term, Value>,
    var: Term,
    value: &'a Value,
}

impl Choice<'_> {
    fn find(&self, terms: &mut Terms, body: Term) -> Option<Term> {
        let comparisons = self.comparisons(terms, body);
        match *terms.sort_kind(terms.sort(self.var)) {
            SortKind::Int | SortKind::Real => self.find_number(terms, &comparisons),
            SortKind::BitVec(_) => self.find_bits(terms, &comparisons),
            _ => None,
        }
    }

    /// The comparisons in a formula that have the variable, but no variable of a quantifier
    /// further in.
    fn comparisons(&self, terms: &Terms, body: Term) -> Vec<Term> {
        let (mut seen, mut found) = (FxHashSet::default(), Vec::new());
        let is_new = |term| seen.insert(term);
        terms.visit(&[body], is_new, |term| {
            use Op::*;
            if matches!(terms.op(term), Eq | Le | Lt | BvUlt | BvSlt) && self.is_known(terms, term)
            {
                found.push(term);
            }
        });
        found
    }

    /// Whether a term has the variable, and its value can be worked out.
    fn is_known(&self, terms: &Terms, term: Term) -> bool {
        let (mut seen, mut open) = (FxHashSet::default(), false);
        let is_open = |term| terms.is_quantifier(term) && !self.known.contains_key(&term);
        terms.visit(&[term], |term| seen.insert(term), |term| open |= is_open(term));
        !open && self.has_var(terms, term)
    }

    fn has_var(&self, terms: &Terms, term: Term) -> bool {
        let (mut seen, mut found) = (FxHashSet::default(), false);
        terms.visit(&[term], |term| seen.insert(term), |term| found |= term == self.var);
        found
    }

    fn work_out(&self, terms: &Terms, term: Term) -> Value {
        let mut evaluator = Evaluator::new(terms, self.model);
        for (&var, value) in self.known {
            evaluator.set(var, value.clone());
        }
        evaluator.value(term)
    }

    fn find_number(&self, terms: &mut Terms, comparisons: &[Term]) -> Option<Term> {
        let mut bounds = Bounds { period: 1.into(), ..Bounds::default() };
        for &comparison in comparisons {
            self.add_bound(terms, comparison, &mut bounds);
        }
        let sort = terms.sort(self.var);
        if sort == Sort::INT { whole(terms, &bounds) } else { real(terms, &bounds) }
    }

    /// Add what a comparison says about the variable, if that is linear.
    fn add_bound(&self, terms: &mut Terms, comparison: Term, bounds: &mut Bounds) {
        let Some((term, factor)) = self.other_side(terms, comparison) else { return };
        let value = self.work_out(terms, term).as_number().clone();
        let distance = &(&factor * self.value.as_number()) - &value;
        bounds.period = bounds.period.lcm(&factor.numer());
        let list = match (distance.is_zero(), distance.is_negative()) {
            (true, _) => &mut bounds.equal,
            (_, true) => &mut bounds.high,
            _ => &mut bounds.low,
        };
        let is_true = self.work_out(terms, comparison).as_bool();
        let is_open = is_true == (terms.op(comparison) == Op::Lt);
        list.push(Bound { term, factor, distance, is_open });
    }

    /// The term that a comparison compares `factor * variable` with, and the factor.
    fn other_side(&self, terms: &mut Terms, comparison: Term) -> Option<(Term, Rational)> {
        let &[a, b] = terms.args(comparison) else { return None };
        let sort = terms.sort(self.var);
        if terms.sort(a) != sort {
            return None;
        }
        let mut sum = Linear::of(terms, a);
        sum.add(terms, b, &Rational::from(-1));
        sum.tidy();
        let place = sum.parts.iter().position(|&(term, _)| term == self.var)?;
        let (_, factor) = sum.parts.remove(place);
        if sum.parts.iter().any(|&(term, _)| self.has_var(terms, term)) {
            return None;
        }
        // Now it's `factor * x + sum` compared with 0. For real numbers, the factor goes away.
        let scale = if sort == Sort::REAL { Rational::ONE } else { factor.abs() };
        let by = &-&scale / &factor;
        sum.scale(&by);
        Some((sum.build(terms, sort), scale))
    }

    /// What the variable is if both sides of a comparison are equal, or if one of them is
    /// larger by one. It has to have this value.
    fn find_bits(&self, terms: &mut Terms, comparisons: &[Term]) -> Option<Term> {
        let mut sides = Vec::new();
        for &comparison in comparisons {
            if let &[a, b] = terms.args(comparison)
                && matches!(terms.sort_kind(terms.sort(a)), SortKind::BitVec(_))
            {
                sides.extend([(a, b), (b, a)]);
            }
        }
        let steps = [None, Some(Op::BvSub), Some(Op::BvAdd)];
        let mut all =
            steps.into_iter().flat_map(|step| sides.iter().map(move |&side| (step, side)));
        all.find_map(|(step, (side, other))| {
            let one = terms.bits(&Bits::one(terms.width(side)));
            let target = step.map_or(other, |op| terms.make(op, &[other, one]));
            let term = terms.undo(side, target, self.var)?;
            (self.work_out(terms, term) == *self.value).then_some(term)
        })
    }
}

/// The closest bound, a lower one if there is any, moved up to the next number that fits all divisors.
fn whole(terms: &mut Terms, bounds: &Bounds) -> Option<Term> {
    let bound = bounds.equal.first().or(closest(&bounds.low)).or(closest(&bounds.high))?;
    let period = Rational::from(&bounds.period * bound.factor.numer());
    let distance = bound.distance.abs();
    let rest = &distance - &(&distance.euclidean_div(&period) * &period);
    let rest = if rest.is_zero() && bound.is_open { period } else { rest };
    // An upper bound is moved down.
    let rest = if bound.distance.is_negative() { -&rest } else { rest };
    let rest = terms.number(Sort::INT, &rest);
    let moved = terms.make(Op::Add, &[bound.term, rest]);
    if bound.factor == Rational::ONE {
        return Some(moved);
    }
    let factor = terms.number(Sort::INT, &bound.factor);
    Some(terms.make(Op::IntDiv, &[moved, factor]))
}

/// The bound that the variable is closest to.
fn closest(bounds: &[Bound]) -> Option<&Bound> {
    let distance = |bound: &Bound| &bound.distance.abs() / &bound.factor;
    let key = |bound: &Bound| (distance(bound), !bound.is_open);
    bounds.iter().min_by(|a, b| key(a).cmp(&key(b)))
}

/// A place between the closest bounds.
fn real(terms: &mut Terms, bounds: &Bounds) -> Option<Term> {
    if let Some(bound) = bounds.equal.first() {
        return Some(bound.term);
    }
    let [one, half] =
        [1, 2].map(|denom| terms.number(Sort::REAL, &Rational::new(1.into(), i64::into(denom))));
    match (closest(&bounds.low), closest(&bounds.high)) {
        (Some(low), Some(high)) => {
            let sum = terms.make(Op::Add, &[low.term, high.term]);
            Some(terms.make(Op::Mul, &[half, sum]))
        }
        (Some(low), None) => Some(terms.make(Op::Add, &[low.term, one])),
        (None, Some(high)) => Some(terms.make(Op::Sub, &[high.term, one])),
        (None, None) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Numbers that are always the same.
    struct Random(u64);

    impl Random {
        fn below(&mut self, end: i64) -> i64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 % end as u64) as i64
        }
    }

    fn number(number: i64) -> Value {
        Value::Number(Rational::from(number))
    }

    /// `f * x + g * a <= n`, or `<`, or `=`
    fn comparison(terms: &mut Terms, random: &mut Random, sort: Sort, letters: [Term; 2]) -> Term {
        let parts = letters.map(|letter| {
            let factor = Rational::from(random.below(9) - 4);
            let factor = terms.number(sort, &factor);
            terms.make(Op::Mul, &[factor, letter])
        });
        let sum = terms.make(Op::Add, &parts);
        let limit = terms.number(sort, &Rational::from(random.below(40) - 20));
        terms.make([Op::Le, Op::Lt, Op::Eq][random.below(3) as usize], &[sum, limit])
    }

    /// A model in which a constant has this value.
    fn model(terms: &Terms, constant: Term, value: Value) -> Model {
        let mut model = Model::default();
        model.set(terms, terms.function(constant).unwrap(), vec![], value);
        model
    }

    /// Choose a term for `x` in random comparisons, and see that it changes none of them.
    /// Returns whether there was a term.
    fn try_random(random: &mut Random, sort: Sort) -> bool {
        let mut terms = Terms::new();
        let [x, a] = ["x", "a"].map(|name| terms.constant(name, sort));
        let parts: Vec<Term> =
            (0..=random.below(4)).map(|_| comparison(&mut terms, random, sort, [x, a])).collect();
        let body = terms.make(Op::And, &parts);
        let model = model(&terms, a, number(random.below(30) - 15));
        let value = [number(random.below(60) - 30)];
        let Some(term) = choose(&mut terms, &model, body, &[x], &value, &[])[0] else {
            return false;
        };
        let new = terms.substitute_all(&parts, &[(x, term)].into_iter().collect());
        let mut values = Evaluator::new(&terms, &model);
        values.set(x, value[0].clone());
        parts.into_iter().zip(new).for_each(|pair| {
            assert_eq!(values.value(pair.0), values.value(pair.1));
        });
        true
    }

    #[test]
    fn all_comparisons_stay_as_they_are() {
        let mut random = Random(7);
        let sorts = [Sort::INT, Sort::REAL].into_iter().cycle().take(4000);
        let found = sorts.filter(|&sort| try_random(&mut random, sort)).count();
        assert!(found > 3000, "only {found} terms were chosen");
    }

    #[test]
    fn numbers_of_bits_are_next_to_a_side() {
        let mut terms = Terms::new();
        let sort = terms.bit_vec_sort(8);
        let [x, a] = ["x", "a"].map(|name| terms.constant(name, sort));
        let bits = |number| Value::Bits(Bits::new(8, number));
        let model = model(&terms, a, bits(10));
        let less = terms.make(Op::BvUlt, &[x, a]);
        let chosen = (9..13).map(|value| {
            let chosen = choose(&mut terms, &model, less, &[x], &[bits(value)], &[])[0];
            chosen.map(|term| terms.op(term))
        });
        // `a - 1`, `a` and `a + 1`
        let expected = [Some(Op::BvSub), Some(Op::Apply), Some(Op::BvAdd), None];
        assert_eq!(chosen.collect::<Vec<_>>(), expected);
    }
}
