//! What constructors, fields and testers of datatypes say about each other.

use rustc_hash::FxHashSet;
use zorn_term::{Op, Role, Term, Terms};

/// How many terms are looked at to see whether one is inside of another.
const MAX_INSIDE: usize = 1000;

/// One step for a term about a datatype.
pub(crate) fn simplify_data(terms: &mut Terms, term: Term) -> Option<Term> {
    if !terms.has_datatypes() {
        return None;
    }
    let args = terms.args(term);
    if let (Op::Eq, &[a, b]) = (terms.op(term), args) {
        return simplify_equation(terms, a, b);
    }
    let subject = *args.first()?;
    match (terms.role_of(term)?, terms.role_of(subject)) {
        (Role::Field(place, number), Some(Role::Constructor(built))) if place == built => {
            Some(terms.args(subject)[number])
        }
        (Role::Tester(place), Some(Role::Constructor(built))) => Some(terms.bool(place == built)),
        (Role::Tester(place), _) => simplify_test(terms, subject, place),
        _ => None,
    }
}

/// Whether a constructor built a term of which nothing is known.
fn simplify_test(terms: &mut Terms, subject: Term, place: usize) -> Option<Term> {
    let constructors = terms.constructors(terms.sort(subject));
    if constructors.len() == 1 {
        return Some(terms.bool(true));
    }
    // Then there is only one way to say this.
    let constructor = constructors[place].function;
    let is_value = terms.signature(constructor).params.is_empty();
    is_value.then(|| {
        let value = terms.apply(constructor, &[]).expect("it takes nothing");
        terms.make(Op::Eq, &[subject, value])
    })
}

fn simplify_equation(terms: &mut Terms, a: Term, b: Term) -> Option<Term> {
    let is_built = |&term: &Term| matches!(terms.role_of(term), Some(Role::Constructor(_)));
    if [a, b].iter().all(is_built) {
        if terms.function(a) != terms.function(b) {
            return Some(terms.bool(false));
        }
        let pairs = terms.args(a).iter().copied().zip(terms.args(b).iter().copied());
        let pairs: Vec<(Term, Term)> = pairs.collect();
        let equations = pairs.into_iter().map(|(a, b)| terms.make(Op::Eq, &[a, b]));
        let equations: Vec<Term> = equations.collect();
        return Some(match equations[..] {
            [] => terms.bool(true),
            [one] => one,
            _ => terms.make(Op::And, &equations),
        });
    }
    let is_smaller = a != b && (is_inside(terms, a, b) || is_inside(terms, b, a));
    is_smaller.then(|| terms.bool(false))
}

/// Whether constructors made the second term from the first one, among other things.
fn is_inside(terms: &Terms, inner: Term, outer: Term) -> bool {
    let (mut open, mut seen) = (vec![outer], FxHashSet::default());
    while let Some(term) = open.pop() {
        let is_built = matches!(terms.role_of(term), Some(Role::Constructor(_)));
        if !is_built || !seen.insert(term) {
            continue;
        }
        if terms.args(term).contains(&inner) {
            return true;
        }
        if seen.len() == MAX_INSIDE {
            return false;
        }
        open.extend(terms.args(term));
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Rewriter;
    use zorn_term::Sort;

    /// Lists of whole numbers, or red, or blue.
    struct World {
        terms: Terms,
        sort: Sort,
    }

    impl World {
        fn new() -> World {
            let mut terms = Terms::new();
            let sort = terms.new_datatype("D", &[]);
            let cons = vec![("head".to_string(), Sort::INT), ("tail".to_string(), sort)];
            let all = [("cons", cons), ("red", vec![]), ("blue", vec![])];
            terms.set_constructors(sort, &all.map(|(name, fields)| (name.to_string(), fields)));
            terms.finish_datatypes().unwrap();
            World { terms, sort }
        }

        fn build(&mut self, place: usize, args: &[Term]) -> Term {
            let function = self.terms.constructors(self.sort)[place].function;
            self.terms.apply(function, args).unwrap()
        }

        fn test(&mut self, place: usize, term: Term) -> Term {
            let tester = self.terms.constructors(self.sort)[place].tester;
            self.terms.apply(tester, &[term]).unwrap()
        }

        fn becomes(&mut self, term: Term, expected: Term) {
            // An equation has its sides in an order of its own.
            let results = [term, expected].map(|one| Rewriter::new().rewrite(&mut self.terms, one));
            assert_eq!(results[0], results[1]);
        }
    }

    /// A list of two elements and what they are made of, and two values.
    struct Parts {
        i: Term,
        x: Term,
        first: Term,
        red: Term,
    }

    fn parts(world: &mut World) -> Parts {
        let i = world.terms.constant("i", Sort::INT);
        let x = world.terms.constant("x", world.sort);
        let first = world.build(0, &[i, x]);
        Parts { i, x, first, red: world.build(1, &[]) }
    }

    #[test]
    fn a_field_gives_back_what_was_put_in() {
        let mut world = World::new();
        let Parts { x, first, red, .. } = parts(&mut world);
        let tail = world.terms.constructors(world.sort)[0].fields[1];
        let known = world.terms.apply(tail, &[first]).unwrap();
        world.becomes(known, x);
        // Nobody knows what this is.
        let open = world.terms.apply(tail, &[red]).unwrap();
        world.becomes(open, open);
    }

    #[test]
    fn a_test_knows_the_constructor() {
        let mut world = World::new();
        let Parts { first, red, .. } = parts(&mut world);
        for (place, term, expected) in [(0, first, true), (0, red, false), (2, first, false)] {
            let test = world.test(place, term);
            let expected = world.terms.bool(expected);
            world.becomes(test, expected);
        }
    }

    #[test]
    fn a_test_for_a_value_is_an_equation() {
        let mut world = World::new();
        let Parts { x, red, .. } = parts(&mut world);
        let [is_cons, is_red] = [0, 1].map(|place| world.test(place, x));
        let is_equal = world.terms.make(Op::Eq, &[x, red]);
        world.becomes(is_red, is_equal);
        world.becomes(is_cons, is_cons);
    }

    #[test]
    fn equal_terms_have_equal_parts() {
        let mut world = World::new();
        let Parts { i, x, first, .. } = parts(&mut world);
        let y = world.terms.constant("y", world.sort);
        let second = world.build(0, &[i, y]);
        let same_tail = world.terms.make(Op::Eq, &[x, y]);
        let equation = world.terms.make(Op::Eq, &[first, second]);
        world.becomes(equation, same_tail);
    }

    #[test]
    fn different_constructors_and_terms_inside_of_others_are_never_equal() {
        let mut world = World::new();
        let Parts { i, x, first, red } = parts(&mut world);
        let blue = world.build(2, &[]);
        let longer = world.build(0, &[i, first]);
        for sides in [[red, blue], [red, first], [x, longer], [longer, x]] {
            let equation = world.terms.make(Op::Eq, &sides);
            let no = world.terms.bool(false);
            world.becomes(equation, no);
        }
    }
}
