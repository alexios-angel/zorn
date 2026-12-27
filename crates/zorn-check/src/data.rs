//! Checking steps about datatypes.

use std::collections::HashSet;

use zorn_term::{Op, Role, Term, Terms};

/// Whether a step of the rewriter, from the first term to the second one, follows from what
/// constructors, fields and testers are.
pub(crate) fn is_simplified(terms: &Terms, a: Term, b: Term) -> bool {
    let args = terms.args(a);
    if let (Op::Eq, &[left, right]) = (terms.op(a), args) {
        return is_same_equation(terms, [left, right], b);
    }
    let Some(&subject) = args.first() else { return false };
    let is_true = terms.op(b) == Op::True;
    let is_false = terms.op(b) == Op::False;
    match (terms.role_of(a), built(terms, subject)) {
        (Some(Role::Field(place, number)), Some(made)) => {
            place == made && terms.args(subject)[number] == b
        }
        (Some(Role::Tester(place)), Some(made)) => {
            if place == made {
                is_true
            } else {
                is_false
            }
        }
        (Some(Role::Tester(place)), None) => {
            let is_only = terms.constructors(terms.sort(subject)).len() == 1;
            is_only && is_true || tests(terms, b).contains(&(subject, place))
        }
        _ => false,
    }
}

/// Whether an equation between terms of a datatype says the same as another formula.
fn is_same_equation(terms: &Terms, [a, b]: [Term; 2], result: Term) -> bool {
    if terms.op(result) == Op::False && (is_inside(terms, a, b) || is_inside(terms, b, a)) {
        return true;
    }
    let (Some(left), Some(right)) = (built(terms, a), built(terms, b)) else { return false };
    if left != right {
        return terms.op(result) == Op::False;
    }
    let pairs = terms.args(a).iter().zip(terms.args(b));
    let is_pair = |(&formula, (&a, &b)): (&Term, (&Term, &Term))| {
        terms.op(formula) == Op::Eq && terms.args(formula) == [a, b]
    };
    match terms.args(a).len() {
        0 => terms.op(result) == Op::True,
        1 => [result].iter().zip(pairs).all(is_pair),
        count => {
            let parts = terms.args(result);
            terms.op(result) == Op::And
                && parts.len() == count
                && parts.iter().zip(pairs).all(is_pair)
        }
    }
}

/// The place of the constructor that made a term.
fn built(terms: &Terms, term: Term) -> Option<usize> {
    match terms.role_of(term) {
        Some(Role::Constructor(place)) => Some(place),
        _ => None,
    }
}

/// Whether constructors made a term from another one.
fn is_inside(terms: &Terms, inner: Term, outer: Term) -> bool {
    let (mut open, mut seen) = (vec![outer], HashSet::new());
    while let Some(term) = open.pop() {
        if built(terms, term).is_none() || !seen.insert(term) {
            continue;
        }
        if terms.args(term).contains(&inner) {
            return true;
        }
        open.extend(terms.args(term));
    }
    false
}

/// What a formula tests, if it does: a term, and the place of a constructor. For a constructor
/// without arguments, an equation does that too, and it can be read from both sides.
fn tests(terms: &Terms, formula: Term) -> Vec<(Term, usize)> {
    match (terms.role_of(formula), terms.args(formula)) {
        (Some(Role::Tester(place)), &[subject]) => vec![(subject, place)],
        (None, &[a, b]) if terms.op(formula) == Op::Eq => {
            let is_value = |term: Term| terms.args(term).is_empty();
            let value = |term| built(terms, term).filter(|_| is_value(term));
            let sides = [(a, value(b)), (b, value(a))];
            sides.into_iter().filter_map(|(term, place)| Some((term, place?))).collect()
        }
        _ => Vec::new(),
    }
}

fn inner(terms: &Terms, formula: Term) -> Option<Term> {
    (terms.op(formula) == Op::Not).then(|| terms.args(formula)[0])
}

/// Whether a rule for lemmas about datatypes allows this clause. There is no answer for other
/// rules.
pub(crate) fn is_lemma(terms: &Terms, rule: &str, clause: &[Term]) -> Option<bool> {
    Some(match rule {
        "dt_collapse" => is_collapse(terms, clause),
        "dt_distinct" => {
            let &[not] = clause else { return Some(false) };
            let made = differing(terms, not).map(|sides| sides.map(|side| built(terms, side)));
            matches!(made, Some([Some(a), Some(b)]) if a != b)
        }
        "dt_injective" => is_injective(terms, clause),
        "dt_split" => is_split(terms, clause),
        "dt_unique" => {
            let &[a, b] = clause else { return Some(false) };
            let tested =
                |not| inner(terms, not).map_or(Vec::new(), |formula| tests(terms, formula));
            let others = tested(b);
            let is_other = |&(term, place): &(Term, usize)| {
                others.iter().any(|&(other, another)| term == other && place != another)
            };
            tested(a).iter().any(is_other)
        }
        "dt_inst" => is_expansion(terms, clause),
        "dt_cycle" => is_cycle(terms, clause),
        _ => return None,
    })
}

/// The two terms that a formula says are different.
fn differing(terms: &Terms, formula: Term) -> Option<[Term; 2]> {
    let equation = inner(terms, formula)?;
    let args = terms.args(equation).try_into().ok()?;
    (terms.op(equation) == Op::Eq).then_some(args)
}

/// `(cl (not (= z (cons x y))) (= (head z) x))`, or the same with a test of `z`. If `z` is the
/// term that the constructor made, the first formula can be missing.
fn is_collapse(terms: &Terms, clause: &[Term]) -> bool {
    let (made, formula) = match *clause {
        [formula] => (None, formula),
        [not, formula] => match differing(terms, not) {
            Some(sides) => (Some(sides), formula),
            None => return false,
        },
        _ => return false,
    };
    // What the argument of the field or the test was made as.
    let made_as = |subject: Term| match made {
        Some([a, b]) if a == subject => b,
        Some([a, b]) if b == subject => a,
        _ => subject,
    };
    let (atom, is_true) = match inner(terms, formula) {
        Some(atom) => (atom, false),
        None => (formula, true),
    };
    let is_right = |&(subject, place): &(Term, usize)| {
        built(terms, made_as(subject)).is_some_and(|made| (made == place) == is_true)
    };
    is_field_of(terms, formula, made_as) || tests(terms, atom).iter().any(is_right)
}

/// Whether a formula says that a field gives back what was put in, if its argument was made as
/// this says.
fn is_field_of(terms: &Terms, formula: Term, made_as: impl Fn(Term) -> Term) -> bool {
    let (Op::Eq, &[field, arg]) = (terms.op(formula), terms.args(formula)) else { return false };
    let Some(Role::Field(place, number)) = terms.role_of(field) else { return false };
    let made = made_as(terms.args(field)[0]);
    built(terms, made) == Some(place) && terms.args(made)[number] == arg
}

/// `(cl (not (= (cons x y) (cons z w))) (= x z))`
fn is_injective(terms: &Terms, clause: &[Term]) -> bool {
    let &[not, equation] = clause else { return false };
    let (Some([a, b]), Op::Eq, &[x, y]) =
        (differing(terms, not), terms.op(equation), terms.args(equation))
    else {
        return false;
    };
    let mut pairs = terms.args(a).iter().zip(terms.args(b));
    built(terms, a).is_some()
        && built(terms, a) == built(terms, b)
        && pairs.any(|pair| pair == (&x, &y))
}

/// Whether some term is tested for each constructor.
fn is_split(terms: &Terms, clause: &[Term]) -> bool {
    let all: Vec<(Term, usize)> =
        clause.iter().flat_map(|&formula| tests(terms, formula)).collect();
    all.iter().any(|&(term, _)| {
        let count = terms.constructors(terms.sort(term)).len();
        (0..count).all(|place| all.contains(&(term, place)))
    })
}

/// `(cl (not ((_ is cons) x)) (= x (cons (head x) (tail x))))`
fn is_expansion(terms: &Terms, clause: &[Term]) -> bool {
    let &[not, equation] = clause else { return false };
    let (Some(test), Op::Eq, &[term, made]) =
        (inner(terms, not), terms.op(equation), terms.args(equation))
    else {
        return false;
    };
    let Some(place) = built(terms, made) else { return false };
    let is_field = |(number, &arg): (usize, &Term)| {
        terms.role_of(arg) == Some(Role::Field(place, number)) && terms.args(arg) == [term]
    };
    tests(terms, test).contains(&(term, place)) && terms.args(made).iter().enumerate().all(is_field)
}

/// Whether the clause says that an equation is false in a circle of them: the left side of each
/// one is inside of the right side of the one before.
fn is_cycle(terms: &Terms, clause: &[Term]) -> bool {
    let sides = |&not: &Term| differing(terms, not);
    let Some(pairs) = clause.iter().map(sides).collect::<Option<Vec<[Term; 2]>>>() else {
        return false;
    };
    let Some(last) = pairs.last() else { return false };
    let before = [last].into_iter().chain(&pairs);
    before.zip(&pairs).all(|(&[_, outer], &[part, _])| is_inside(terms, part, outer))
}
