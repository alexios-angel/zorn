//! Whole numbers and real numbers.
//!
//! Two sums with the same parts must become the same term, and so must two comparisons that
//! say the same. So sums keep their parts in order, and a comparison has all unknowns on the
//! left, with whole factors that have no common divisor, of which the first is positive.
//! Then `2x + 4y <= 7` and `-x - 2y >= -3` are both `x + 2y <= 3` for whole numbers.
//!
//! After this, only `+`, products with a constant in front, `<=`, `<` and `=` are left, with
//! `to_real` right around an unknown, `div` by a positive number, and `to_int`. Products of
//! unknowns stay too, and divisions by them.

use zorn_term::{Linear, Op, Rational, Sort, Term, Terms};

/// Whether [`simplify_number`] knows a term: an operator on numbers, or an equation of them.
pub(crate) fn is_about_numbers(terms: &Terms, term: Term) -> bool {
    use Op::*;
    match terms.op(term) {
        Add | Sub | Mul | Div | IntDiv | Mod | Abs | Le | Lt | Ge | Gt | ToReal | ToInt | IsInt
        | Divisible => true,
        Eq => {
            let args = terms.args(term);
            args.len() == 2 && is_number(terms.sort(args[0]))
        }
        _ => false,
    }
}

fn is_number(sort: Sort) -> bool {
    sort == Sort::INT || sort == Sort::REAL
}

/// Whether a term divides by the constant zero. No evaluation can tell what that gives.
pub(crate) fn divides_by_zero(terms: &Terms, term: Term) -> bool {
    let is_zero = |&arg: &Term| terms.number_of(arg).is_some_and(|number| number.is_zero());
    matches!(terms.op(term), Op::Div | Op::IntDiv | Op::Mod)
        && terms.args(term)[1..].iter().any(is_zero)
}

/// One step for a term about numbers whose arguments are as simple as they get.
pub(crate) fn simplify_number(terms: &mut Terms, term: Term) -> Option<Term> {
    let args = terms.args(term).to_vec();
    let result = match (terms.op(term), &args[..]) {
        (Op::Add | Op::Sub | Op::Mul | Op::ToReal, _) => sum(terms, term),
        (op @ (Op::Div | Op::IntDiv | Op::Mod), &[a, b]) => match terms.number_of(b) {
            Some(by) => divide(terms, op, a, &by),
            None => term,
        },
        // These group from the left.
        (op @ (Op::Div | Op::IntDiv), _) => {
            let group = |quotient, by: &Term| terms.make(op, &[quotient, *by]);
            args[1..].iter().fold(args[0], group)
        }
        (Op::Le | Op::Lt, &[a, b]) => compare(terms, a, b, terms.op(term) == Op::Lt),
        (Op::Ge | Op::Gt, &[a, b]) => compare(terms, b, a, terms.op(term) == Op::Gt),
        (op @ (Op::Le | Op::Lt | Op::Ge | Op::Gt), _) => {
            let pairs: Vec<Term> = args.windows(2).map(|pair| terms.make(op, pair)).collect();
            terms.make(Op::And, &pairs)
        }
        (Op::Eq, &[a, b]) => equate(terms, a, b),
        (Op::ToInt, &[a]) => whole_part(terms, a),
        (_, &[a]) => expand(terms, term, a),
        (op, _) => unreachable!("{} isn't about numbers", op.name()),
    };
    (result != term).then_some(result)
}

/// The meaning of `abs`, `is_int` and `divisible` in other operators.
fn expand(terms: &mut Terms, term: Term, a: Term) -> Term {
    let zero = terms.number(terms.sort(a), &Rational::ZERO);
    match terms.op(term) {
        Op::Abs => {
            let is_negative = terms.make(Op::Lt, &[a, zero]);
            let negative = terms.make(Op::Sub, &[a]);
            terms.make(Op::Ite, &[is_negative, negative, a])
        }
        Op::IsInt => {
            let whole = terms.make(Op::ToInt, &[a]);
            let real = terms.make(Op::ToReal, &[whole]);
            terms.make(Op::Eq, &[a, real])
        }
        Op::Divisible => {
            let by = terms.number(Sort::INT, &i64::from(terms.param(term, 0)).into());
            // Only zero is a multiple of zero.
            let rest = if by == zero { a } else { terms.make(Op::Mod, &[a, by]) };
            terms.make(Op::Eq, &[rest, zero])
        }
        op => unreachable!("{} isn't about numbers", op.name()),
    }
}

/// A sum, a difference, a product or a conversion as one sum.
fn sum(terms: &mut Terms, term: Term) -> Term {
    let (op, args) = (terms.op(term), terms.args(term).to_vec());
    let minus = Rational::from(-1);
    let mut sum = Linear::default();
    match op {
        Op::Add => args.iter().for_each(|&arg| sum.add(terms, arg, &Rational::ONE)),
        Op::Sub if args.len() == 1 => sum.add(terms, args[0], &minus),
        Op::Sub => {
            sum.add(terms, args[0], &Rational::ONE);
            args[1..].iter().for_each(|&arg| sum.add(terms, arg, &minus));
        }
        Op::Mul => sum = product(terms, &args),
        _ => {
            sum = Linear::of(terms, args[0]);
            sum.parts.iter_mut().for_each(|(part, _)| *part = terms.make(Op::ToReal, &[*part]));
        }
    }
    sum.tidy();
    sum.build(terms, terms.sort(term))
}

/// A product with all constants in front. Sums are only multiplied out with constants.
fn product(terms: &mut Terms, args: &[Term]) -> Linear {
    let (mut constant, mut factors) = (Rational::ONE, Vec::new());
    for &arg in args {
        let sum = Linear::of(terms, arg);
        match &sum.parts[..] {
            [] => constant = &constant * &sum.constant,
            [(inner, factor)] if sum.constant.is_zero() => {
                constant = &constant * factor;
                match terms.op(*inner) {
                    Op::Mul => factors.extend(terms.args(*inner)),
                    _ => factors.push(*inner),
                }
            }
            _ => factors.push(arg),
        }
    }
    let mut sum = Linear::default();
    match factors[..] {
        [] => sum.constant = constant,
        [only] => sum.add(terms, only, &constant),
        _ => {
            factors.sort_unstable();
            sum.parts.push((terms.make(Op::Mul, &factors), constant));
        }
    }
    sum
}

/// `/`, `div` or `mod` by a constant.
fn divide(terms: &mut Terms, op: Op, a: Term, by: &Rational) -> Term {
    if by.is_zero() {
        let function = terms.by_zero(op);
        return terms.apply(function, &[a]).expect("the sorts fit");
    }
    let mut sum = Linear::of(terms, a);
    match op {
        Op::Div => sum.scale(&(&Rational::ONE / by)),
        Op::Mod => {
            let divisor = terms.number(Sort::INT, by);
            let quotient = terms.make(Op::IntDiv, &[a, divisor]);
            sum.parts.push((quotient, -by));
            sum.tidy();
        }
        _ if by.is_negative() => {
            let divisor = terms.number(Sort::INT, &by.abs());
            let quotient = terms.make(Op::IntDiv, &[a, divisor]);
            return terms.make(Op::Sub, &[quotient]);
        }
        _ => return quotient(terms, sum, by),
    }
    sum.build(terms, terms.sort(a))
}

/// A sum divided by a positive whole number, without what is left over. All parts that are
/// multiples of the divisor come out of the division.
fn quotient(terms: &mut Terms, mut sum: Linear, by: &Rational) -> Term {
    let is_multiple = |(_, factor): &(Term, Rational)| (factor / by).is_integer();
    let (outside, inside) = sum.parts.into_iter().partition(is_multiple);
    let constant = sum.constant.euclidean_div(by);
    let rest = Linear { parts: inside, constant: &sum.constant - &(&constant * by) };
    sum = Linear { parts: outside, constant: &constant * by };
    sum.scale(&(&Rational::ONE / by));
    if !rest.parts.is_empty() {
        let quotient = match rest.parts[..] {
            // Divide twice, or once by the product.
            [(inner, ref factor)]
                if *factor == Rational::ONE
                    && rest.constant.is_zero()
                    && terms.op(inner) == Op::IntDiv
                    && terms.number_of(terms.args(inner)[1]).is_some() =>
            {
                let &[inner, first] = terms.args(inner) else { unreachable!("it has two") };
                let first = terms.number_of(first).expect("it is a number");
                let both = terms.number(Sort::INT, &(&first * by));
                terms.make(Op::IntDiv, &[inner, both])
            }
            _ => {
                let rest = rest.build(terms, Sort::INT);
                let by = terms.number(Sort::INT, by);
                terms.make(Op::IntDiv, &[rest, by])
            }
        };
        sum.parts.push((quotient, Rational::ONE));
        sum.tidy();
    }
    sum.build(terms, Sort::INT)
}

/// The largest whole number that isn't above a sum. Whole parts come out.
fn whole_part(terms: &mut Terms, a: Term) -> Term {
    let sum = Linear::of(terms, a);
    let is_whole =
        |(part, factor): &(Term, Rational)| terms.op(*part) == Op::ToReal && factor.is_integer();
    let (mut outside, inside): (Vec<_>, Vec<_>) = sum.parts.into_iter().partition(is_whole);
    outside.iter_mut().for_each(|(part, _)| *part = terms.args(*part)[0]);
    let mut result = Linear { parts: outside, constant: sum.constant.floor() };
    if !inside.is_empty() {
        let rest = Linear { parts: inside, constant: &sum.constant - &result.constant };
        let rest = rest.build(terms, Sort::REAL);
        result.parts.push((terms.make(Op::ToInt, &[rest]), Rational::ONE));
    }
    result.tidy();
    result.build(terms, Sort::INT)
}

/// The difference of two terms, with whole factors that have no common divisor, of which the
/// first is positive. Also returns the sort, and whether the signs were turned around.
fn difference(terms: &Terms, a: Term, b: Term) -> (Linear, Sort, bool) {
    let mut sum = Linear::of(terms, a);
    sum.add(terms, b, &Rational::from(-1));
    sum.tidy();
    let mut sort = terms.sort(a);
    if sum.parts.is_empty() {
        return (sum, sort, false);
    }
    let is_converted = |&(part, _): &(Term, Rational)| terms.op(part) == Op::ToReal;
    if sort == Sort::REAL && sum.parts.iter().all(is_converted) {
        // With whole factors, this is a sum of whole numbers.
        sort = Sort::INT;
        sum.parts.iter_mut().for_each(|(part, _)| *part = terms.args(*part)[0]);
    }
    let is_turned = sum.parts[0].1.is_negative();
    let scale = sum.common_scale();
    sum.scale(&if is_turned { -&scale } else { scale });
    (sum, sort, is_turned)
}

/// `a <= b`, or `a < b`.
fn compare(terms: &mut Terms, a: Term, b: Term, is_strict: bool) -> Term {
    let (mut sum, sort, is_turned) = difference(terms, a, b);
    let mut limit = -&std::mem::take(&mut sum.constant);
    if sum.parts.is_empty() {
        return terms.bool(if is_strict { limit.is_positive() } else { !limit.is_negative() });
    }
    // `a >= 5` is `not (a < 5)`.
    let mut is_strict = is_strict != is_turned;
    if sort == Sort::INT {
        limit = if is_strict { &limit.ceil() - &Rational::ONE } else { limit.floor() };
        is_strict = false;
    }
    let sides = [sum.build(terms, sort), terms.number(sort, &limit)];
    let result = terms.make(if is_strict { Op::Lt } else { Op::Le }, &sides);
    if is_turned { terms.make(Op::Not, &[result]) } else { result }
}

fn equate(terms: &mut Terms, a: Term, b: Term) -> Term {
    let (mut sum, sort, _) = difference(terms, a, b);
    let value = -&std::mem::take(&mut sum.constant);
    if sum.parts.is_empty() {
        return terms.bool(value.is_zero());
    }
    if sort == Sort::INT && !value.is_integer() {
        return terms.bool(false);
    }
    let sides = [sum.build(terms, sort), terms.number(sort, &value)];
    terms.make(Op::Eq, &sides)
}

/// A long sum would make every sum longer that the unknown occurs in.
const MAX_PARTS: usize = 12;

/// Solve an equation of numbers for each of its unknowns. For whole numbers, the result has
/// to be whole for all values of the others.
pub fn solve_equation(
    terms: &mut Terms,
    a: Term,
    b: Term,
    is_unknown: impl Fn(&Terms, Term) -> bool,
) -> Vec<(Term, Term)> {
    let sort = terms.sort(a);
    let mut sum = Linear::of(terms, a);
    sum.add(terms, b, &Rational::from(-1));
    sum.tidy();
    let mut found = Vec::new();
    if sum.parts.len() > MAX_PARTS {
        return found;
    }
    for place in 0..sum.parts.len() {
        let mut rest = sum.clone();
        let (unknown, factor) = rest.parts.remove(place);
        if !is_unknown(terms, unknown) {
            continue;
        }
        // The factors of whole numbers have no common divisor, so all others aren't whole then.
        if sort == Sort::REAL || factor.abs() == Rational::ONE {
            rest.scale(&-&(&Rational::ONE / &factor));
            found.push((unknown, rest.build(terms, sort)));
        }
    }
    found
}
