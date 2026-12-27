//! Checking steps about whole numbers and real numbers, with sums of its own.
//!
//! Nothing here uses the sums that the solver works with, so a fault in those shows.

use std::collections::BTreeMap;

use zorn_term::{Op, Rational, Sort, Term, Terms};

/// What a product is made of.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Atom {
    /// A term that can be any number.
    Term(Term),
    /// The largest whole number that isn't above a sum divided by a positive number.
    Floor(Box<Sum>, Rational),
}

/// A sum of products with factors. The empty product stands for 1, and no factor is zero.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
struct Sum(BTreeMap<Vec<Atom>, Rational>);

/// More products than this are too many to check.
const MAX_PRODUCTS: usize = 10_000;

impl Sum {
    fn number(value: Rational) -> Sum {
        let mut sum = Sum::default();
        sum.add(Vec::new(), value);
        sum
    }

    fn atom(atom: Atom) -> Sum {
        let mut sum = Sum::default();
        sum.add(vec![atom], Rational::ONE);
        sum
    }

    fn add(&mut self, product: Vec<Atom>, factor: Rational) {
        let old = self.0.remove(&product).unwrap_or(Rational::ZERO);
        let new = &old + &factor;
        if !new.is_zero() {
            self.0.insert(product, new);
        }
    }

    /// `self + other * factor`
    fn plus(mut self, other: &Sum, factor: &Rational) -> Sum {
        other.0.iter().for_each(|(product, by)| self.add(product.clone(), by * factor));
        self
    }

    fn scaled(&self, factor: &Rational) -> Sum {
        Sum::default().plus(self, factor)
    }

    fn times(&self, other: &Sum) -> Result<Sum, String> {
        if self.0.len() * other.0.len() > MAX_PRODUCTS {
            return Err("this sum is too large to check".into());
        }
        let mut result = Sum::default();
        for (left, by) in &self.0 {
            for (right, factor) in &other.0 {
                let mut product = [&left[..], right].concat();
                product.sort_unstable();
                result.add(product, by * factor);
            }
        }
        Ok(result)
    }

    /// The value of a sum without unknowns.
    fn constant(mut self) -> Option<Rational> {
        let constant = self.take_constant();
        self.0.is_empty().then_some(constant)
    }

    /// Take the constant out.
    fn take_constant(&mut self) -> Rational {
        self.0.remove(&Vec::new()).unwrap_or(Rational::ZERO)
    }

    /// The largest whole number that isn't above this sum divided by a positive number. What is
    /// whole in any case comes out.
    fn floor(mut self, terms: &Terms, by: &Rational) -> Sum {
        let constant = &self.take_constant() / by;
        let is_whole = |product: &[Atom], factor: &Rational| {
            (factor / by).is_integer() && product.iter().all(|atom| atom.is_whole(terms))
        };
        let (outside, mut inside): (BTreeMap<_, _>, BTreeMap<_, _>) =
            self.0.into_iter().partition(|(product, factor)| is_whole(product, factor));
        let result = Sum(outside).scaled(&(&Rational::ONE / by));
        let result = result.plus(&Sum::number(constant.floor()), &Rational::ONE);
        if inside.is_empty() {
            return result;
        }
        let rest = &(&constant - &constant.floor()) * by;
        if !rest.is_zero() {
            inside.insert(Vec::new(), rest);
        }
        let atom = Atom::floor(Sum(inside), by);
        result.plus(&Sum::atom(atom), &Rational::ONE)
    }

    /// Scale the sum so that its factors are whole numbers without a common divisor, and the
    /// first one is positive. Returns what it was multiplied with.
    fn make_primitive(&mut self) -> Rational {
        let mut scale = Rational::ONE;
        // Each step makes one more factor whole.
        for factor in self.0.values() {
            let denominator = Rational::from((factor * &scale).denom().clone());
            scale = &scale * &denominator;
        }
        let mut divisor = Rational::ZERO;
        for factor in self.0.values() {
            divisor = common_divisor(divisor, (factor * &scale).abs());
        }
        if !divisor.is_zero() {
            scale = &scale / &divisor;
        }
        if self.0.values().next().is_some_and(Rational::is_negative) {
            scale = -&scale;
        }
        *self = self.scaled(&scale);
        scale
    }
}

/// Euclid's algorithm.
fn common_divisor(mut a: Rational, mut b: Rational) -> Rational {
    while !b.is_zero() {
        let rest = &a - &(&(&a / &b).floor() * &b);
        (a, b) = (b, rest);
    }
    a
}

impl Atom {
    fn floor(sum: Sum, by: &Rational) -> Atom {
        // Dividing twice is like dividing once by the product.
        let mut products = sum.0.iter();
        if let (Some((product, factor)), None) = (products.next(), products.next())
            && let [Atom::Floor(inner, first)] = &product[..]
            && *factor == Rational::ONE
            && by.is_integer()
        {
            return Atom::Floor(inner.clone(), first * by);
        }
        Atom::Floor(Box::new(sum), by.clone())
    }

    fn is_whole(&self, terms: &Terms) -> bool {
        match self {
            Atom::Term(term) => terms.sort(*term) == Sort::INT,
            Atom::Floor(..) => true,
        }
    }
}

/// The sum that a term stands for. A whole number is the same number as a real one.
fn sum(terms: &Terms, term: Term) -> Result<Sum, String> {
    let args = terms.args(term);
    let own = || Ok(Sum::atom(Atom::Term(term)));
    match (terms.op(term), args) {
        (Op::NumValue, _) => Ok(Sum::number(terms.number_of(term).expect("a value"))),
        (Op::ToReal, &[a]) => sum(terms, a),
        (Op::ToInt, &[a]) => Ok(sum(terms, a)?.floor(terms, &Rational::ONE)),
        (Op::Sub, &[a]) => Ok(sum(terms, a)?.scaled(&Rational::from(-1))),
        (Op::Add, _) => args.iter().try_fold(Sum::default(), |total, &arg| {
            Ok(total.plus(&sum(terms, arg)?, &Rational::ONE))
        }),
        (Op::Sub, &[a, ref others @ ..]) => {
            others.iter().try_fold(sum(terms, a)?, |total, &arg| {
                Ok(total.plus(&sum(terms, arg)?, &Rational::from(-1)))
            })
        }
        (Op::Mul, _) => args
            .iter()
            .try_fold(Sum::number(Rational::ONE), |total, &arg| total.times(&sum(terms, arg)?)),
        (op @ (Op::Div | Op::IntDiv | Op::Mod), &[a, b]) => {
            // SMT-LIB writes a negative number as `(- 3)`, which isn't a value but a term.
            match sum(terms, b)?.constant().filter(|by| !by.is_zero()) {
                Some(by) => Ok(divided(terms, op, sum(terms, a)?, &by)),
                None => own(),
            }
        }
        _ => own(),
    }
}

/// A sum after `/`, `div` or `mod` by a number that isn't zero.
fn divided(terms: &Terms, op: Op, sum: Sum, by: &Rational) -> Sum {
    if op == Op::Div {
        return sum.scaled(&(&Rational::ONE / by));
    }
    let sign = Rational::from(if by.is_negative() { -1 } else { 1 });
    let quotient = sum.clone().floor(terms, &by.abs()).scaled(&sign);
    if op == Op::IntDiv { quotient } else { sum.plus(&quotient, &-by) }
}

/// What a formula says about a sum without a constant, whose factors are primitive.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Fact {
    Known(bool),
    AtMost(Sum, Limit),
    AtLeast(Sum, Limit),
    Equal(Sum, Rational),
    Different(Sum, Rational),
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct Limit {
    number: Rational,
    /// Whether the limit itself is ruled out.
    is_strict: bool,
}

impl Fact {
    /// What a comparison or an equation of numbers says, or its negation.
    fn of(terms: &Terms, mut formula: Term) -> Result<Fact, String> {
        let mut is_true = true;
        while terms.op(formula) == Op::Not {
            (formula, is_true) = (terms.args(formula)[0], !is_true);
        }
        let (op, args) = (terms.op(formula), terms.args(formula));
        let (a, b) = match (op, args) {
            (Op::True | Op::False, _) => return Ok(Fact::Known((op == Op::True) == is_true)),
            (Op::Le | Op::Lt | Op::Eq, &[a, b]) => (a, b),
            (Op::Ge | Op::Gt, &[a, b]) => (b, a),
            _ => return Err("this isn't a comparison of two numbers".into()),
        };
        if !matches!(terms.sort(a), Sort::INT | Sort::REAL) {
            return Err("this isn't about numbers".into());
        }
        let difference = sum(terms, a)?.plus(&sum(terms, b)?, &Rational::from(-1));
        Ok(match op {
            Op::Eq => Fact::equation(terms, difference, is_true),
            // `not (a <= b)` is `b - a < 0`.
            _ if is_true => Fact::limit(terms, difference, matches!(op, Op::Lt | Op::Gt)),
            _ => {
                let turned = difference.scaled(&Rational::from(-1));
                Fact::limit(terms, turned, matches!(op, Op::Le | Op::Ge))
            }
        })
    }

    /// `sum <= 0`, or `sum < 0`.
    fn limit(terms: &Terms, mut sum: Sum, is_strict: bool) -> Fact {
        let constant = sum.take_constant();
        if sum.0.is_empty() {
            return Fact::Known(constant.is_negative() || constant.is_zero() && !is_strict);
        }
        let scale = sum.make_primitive();
        let mut limit = Limit { number: -&(&constant * &scale), is_strict };
        let is_upper = !scale.is_negative();
        if sum.is_whole(terms) {
            // The next whole number that is allowed.
            let number = &limit.number;
            limit.number = match (is_upper, is_strict) {
                (true, false) => number.floor(),
                (true, true) => &number.ceil() - &Rational::ONE,
                (false, false) => number.ceil(),
                (false, true) => &number.floor() + &Rational::ONE,
            };
            limit.is_strict = false;
        }
        if is_upper { Fact::AtMost(sum, limit) } else { Fact::AtLeast(sum, limit) }
    }

    /// `sum = 0`, or its negation.
    fn equation(terms: &Terms, mut sum: Sum, is_true: bool) -> Fact {
        let constant = sum.take_constant();
        if sum.0.is_empty() {
            return Fact::Known(constant.is_zero() == is_true);
        }
        let value = -&(&constant * &sum.make_primitive());
        match is_true {
            _ if sum.is_whole(terms) && !value.is_integer() => Fact::Known(!is_true),
            true => Fact::Equal(sum, value),
            false => Fact::Different(sum, value),
        }
    }
}

impl Sum {
    /// Whether the value is whole, whatever the unknowns are. All factors have to be whole.
    fn is_whole(&self, terms: &Terms) -> bool {
        self.0.keys().flatten().all(|atom| atom.is_whole(terms))
    }
}

/// Whether two terms about numbers have the same meaning, by one step of rewriting.
pub(crate) fn is_same(terms: &mut Terms, a: Term, b: Term) -> Result<bool, String> {
    if let Some(meaning) = other_meaning(terms, a) {
        return Ok(meaning == b);
    }
    match terms.sort(a) {
        Sort::INT | Sort::REAL => Ok(sum(terms, a)? == sum(terms, b)?),
        _ => Ok(Fact::of(terms, a)? == Fact::of(terms, b)?),
    }
}

/// What an operator stands for that is defined by others.
fn other_meaning(terms: &mut Terms, term: Term) -> Option<Term> {
    use Op::{Abs, Div, Divisible, Ge, Gt, IntDiv, IsInt, Le, Lt, Mod};
    let (op, args) = (terms.op(term), terms.args(term).to_vec());
    match (op, &args[..]) {
        (Div | IntDiv | Mod, &[a, b]) if terms.number_of(b)?.is_zero() => {
            let function = terms.by_zero(op);
            terms.apply(function, &[a]).ok()
        }
        (Div | IntDiv, &[a, ref others @ ..]) if others.len() > 1 => {
            Some(others.iter().fold(a, |quotient, &by| terms.make(op, &[quotient, by])))
        }
        (Le | Lt | Ge | Gt, _) if args.len() > 2 => {
            let args: Vec<Term> = args.windows(2).map(|pair| terms.make(op, pair)).collect();
            Some(terms.make(Op::And, &args))
        }
        (Abs, &[a]) => {
            let zero = terms.number(terms.sort(a), &Rational::ZERO);
            let choice = [terms.make(Lt, &[a, zero]), terms.make(Op::Sub, &[a]), a];
            Some(terms.make(Op::Ite, &choice))
        }
        (IsInt, &[a]) => {
            let whole = terms.make(Op::ToInt, &[a]);
            let real = terms.make(Op::ToReal, &[whole]);
            Some(terms.make(Op::Eq, &[a, real]))
        }
        (Divisible, &[a]) => Some(is_multiple(terms, a, terms.param(term, 0))),
        _ => None,
    }
}

/// `(= (mod a by) 0)`. Only zero is a multiple of zero.
fn is_multiple(terms: &mut Terms, a: Term, by: u32) -> Term {
    let zero = terms.number(Sort::INT, &Rational::ZERO);
    let divisor = terms.number(Sort::INT, &i64::from(by).into());
    let rest = if by == 0 { a } else { terms.make(Op::Mod, &[a, divisor]) };
    terms.make(Op::Eq, &[rest, zero])
}

/// Whether these multiples of what the clause rules out add up to a contradiction, such as
/// `0 < 0`. That is Farkas' lemma.
pub(crate) fn is_contradiction(
    terms: &mut Terms,
    clause: &[Term],
    factors: &[Rational],
) -> Result<bool, String> {
    let (mut total, mut is_strict) = (Sum::default(), false);
    if clause.len() != factors.len() || factors.iter().any(Rational::is_negative) {
        return Ok(false);
    }
    for (&formula, factor) in clause.iter().zip(factors).filter(|(_, by)| !by.is_zero()) {
        let negation = terms.make(Op::Not, &[formula]);
        // In both cases, `sum - limit`, times the sign, is at most zero.
        let (sum, limit, sign) = match Fact::of(terms, negation)? {
            Fact::AtMost(sum, limit) => (sum, limit, factor.clone()),
            Fact::AtLeast(sum, limit) => (sum, limit, -factor),
            Fact::Known(value) => return Ok(!value),
            _ => return Ok(false),
        };
        total = total.plus(&sum, &sign).plus(&Sum::number(limit.number), &-&sign);
        is_strict |= limit.is_strict;
    }
    let constant = total.take_constant();
    Ok(total.0.is_empty() && (constant.is_positive() || constant.is_zero() && is_strict))
}

/// Whether the clause says that two numbers are equal exactly if neither is larger.
pub(crate) fn is_equality(terms: &Terms, clause: &[Term]) -> bool {
    let inner = |not: Term| (terms.op(not) == Op::Not).then(|| terms.args(not)[0]);
    match *clause {
        [not_equal, less] => {
            let Some(pair) = inner(not_equal).and_then(|equal| sides(terms, Op::Eq, equal)) else {
                return false;
            };
            sides(terms, Op::Le, less).is_some_and(|[a, b]| pair == [a, b] || pair == [b, a])
        }
        [equal, not_low, not_high] => {
            let limit = |not| inner(not).and_then(|formula| sides(terms, Op::Le, formula));
            let turned = sides(terms, Op::Eq, equal).map(|[a, b]| [b, a]);
            turned.is_some()
                && limit(not_low) == sides(terms, Op::Eq, equal)
                && limit(not_high) == turned
        }
        _ => false,
    }
}

/// The two numbers that an operator compares.
fn sides(terms: &Terms, op: Op, formula: Term) -> Option<[Term; 2]> {
    let pair: [Term; 2] = terms.args(formula).try_into().ok()?;
    let is_right = terms.op(formula) == op && matches!(terms.sort(pair[0]), Sort::INT | Sort::REAL);
    is_right.then_some(pair)
}

/// Whether the clause says what a choice, a quotient or a whole part is.
pub(crate) fn is_definition(terms: &Terms, clause: &[Term]) -> bool {
    match *clause {
        [unless, limit] => is_choice(terms, unless, limit),
        [limit] => is_step_around(terms, limit),
        _ => false,
    }
}

/// `(cl (not c) (<= (ite c a b) a))`, and the same for the other side and the other number.
fn is_choice(terms: &Terms, unless: Term, limit: Term) -> bool {
    let (Op::Le, &[left, right]) = (terms.op(limit), terms.args(limit)) else { return false };
    [(left, right), (right, left)].into_iter().any(|(choice, value)| {
        let (Op::Ite, &[condition, then, other]) = (terms.op(choice), terms.args(choice)) else {
            return false;
        };
        let is_negation = terms.op(unless) == Op::Not && terms.args(unless)[0] == condition;
        is_negation && value == then || unless == condition && value == other
    })
}

/// `low <= a` or `a < low + step`, where `low` is `(* step (div a step))`, or the whole part of
/// `a` with a step of 1.
fn is_step_around(terms: &Terms, limit: Term) -> bool {
    let &[left, right] = terms.args(limit) else { return false };
    match (terms.op(limit), terms.op(right), terms.args(right)) {
        (Op::Le, ..) => step_below(terms, left, right).is_some(),
        (Op::Lt, Op::Add, &[low, step]) => {
            step_below(terms, low, left).is_some_and(|by| terms.number_of(step) == Some(by))
        }
        _ => false,
    }
}

/// The step, if `low` is the next one at or below `a`.
fn step_below(terms: &Terms, low: Term, a: Term) -> Option<Rational> {
    match (terms.op(low), terms.args(low)) {
        (Op::Mul, &[by, quotient]) => {
            let is_quotient = terms.op(quotient) == Op::IntDiv && terms.args(quotient) == [a, by];
            terms.number_of(by).filter(|by| is_quotient && by.is_positive())
        }
        (Op::ToReal, &[whole]) => {
            let is_whole_part = terms.op(whole) == Op::ToInt && terms.args(whole) == [a];
            is_whole_part.then_some(Rational::ONE)
        }
        _ => None,
    }
}
