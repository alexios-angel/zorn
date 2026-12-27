//! Finding values for which the terms of a trigger occur in a question.

use rustc_hash::{FxHashMap, FxHashSet};
use zorn_term::{Evaluator, Op, Term, Terms, Value};

use crate::triggers::can_match;

/// A function, or reading from arrays of one sort.
type Head = (Op, u32);

/// An argument of an application in a question, with its value in a model.
type Known = (Term, Value);

/// Values for the variables of a trigger, and the arguments in the question that have them.
pub struct Match {
    /// A value for each variable.
    pub values: Vec<Value>,
    /// A term for each variable.
    pub args: Vec<Term>,
}

/// The applications in a question, with their values in a model.
#[derive(Default)]
pub struct Ground {
    /// The arguments of each application. Of several with the same values, only the first is here.
    applications: FxHashMap<Head, Vec<Vec<Known>>>,
    /// The places in these lists by the results.
    places: FxHashMap<(Head, Value), Vec<usize>>,
    seen: FxHashSet<(Head, Vec<Value>)>,
}

impl Ground {
    /// Add a term, with the values of its arguments and its own.
    pub fn add(&mut self, terms: &Terms, term: Term, args: Vec<Value>, result: Value) {
        if !can_match(terms, term) {
            return;
        }
        let head = head(terms, term);
        if self.seen.insert((head, args.clone())) {
            let list = self.applications.entry(head).or_default();
            self.places.entry((head, result.clone())).or_default().push(list.len());
            list.push(terms.args(term).iter().copied().zip(args).collect());
        }
    }

    /// Whether the question has every application among these terms.
    pub fn has_all(&self, terms: &Terms, all: &[Term], values: &mut Evaluator<'_>) -> bool {
        all.iter().filter(|&&term| can_match(terms, term)).all(|&term| {
            let args = terms.args(term).iter().map(|&arg| values.value(arg)).collect();
            self.seen.contains(&(head(terms, term), args))
        })
    }

    /// All ways to choose the variables so that each term of the trigger occurs. The search for
    /// them ends after `work` steps.
    pub fn matches(
        &self,
        terms: &Terms,
        ground_values: &mut Evaluator<'_>,
        vars: &[Term],
        trigger: &[Term],
        work: usize,
    ) -> Vec<Match> {
        let mut search = Search {
            ground: self,
            terms,
            ground_values,
            vars,
            chosen: vec![None; vars.len()],
            later: Vec::new(),
            found: Vec::new(),
            work,
        };
        search.go_on(trigger.iter().map(|&term| (term, None)).collect());
        search.found
    }
}

fn head(terms: &Terms, term: Term) -> Head {
    match terms.op(term) {
        Op::Apply => (Op::Apply, terms.param(term, 0)),
        op => (op, terms.sort(terms.args(term)[0]).index()),
    }
}

/// A term of a trigger, and the argument that it has to be equal to.
type Goal = (Term, Option<Known>);

struct Search<'a, 'b> {
    ground: &'a Ground,
    terms: &'a Terms,
    /// Values of the terms without variables.
    ground_values: &'a mut Evaluator<'b>,
    vars: &'a [Term],
    /// What the variables are so far.
    chosen: Vec<Option<Known>>,
    /// Goals that can only be checked when all variables have values.
    later: Vec<(Term, Value)>,
    found: Vec<Match>,
    work: usize,
}

impl Search<'_, '_> {
    /// Reach all goals in every possible way.
    fn go_on(&mut self, mut goals: Vec<Goal>) {
        let Some(left) = self.work.checked_sub(1) else { return };
        self.work = left;
        let Some((term, wanted)) = goals.pop() else { return self.finish() };
        if let Some(place) = self.vars.iter().position(|&var| var == term) {
            return self.bind(place, wanted.expect("a trigger isn't just a variable"), goals);
        }
        if can_match(self.terms, term) {
            return self.look_up(term, wanted.map(|(_, value)| value), &goals);
        }
        let (_, wanted) = wanted.expect("a trigger is an application");
        if self.terms.args(term).is_empty() {
            let is_equal = self.ground_values.value(term) == wanted;
            return if is_equal {
                self.go_on(goals)
            };
        }
        self.later.push((term, wanted));
        self.go_on(goals);
        self.later.pop();
    }

    fn bind(&mut self, place: usize, wanted: Known, goals: Vec<Goal>) {
        match &self.chosen[place] {
            Some((_, value)) if *value != wanted.1 => {}
            Some(_) => self.go_on(goals),
            None => {
                self.chosen[place] = Some(wanted);
                self.go_on(goals);
                self.chosen[place] = None;
            }
        }
    }

    /// Try every application of the same function.
    fn look_up(&mut self, term: Term, wanted: Option<Value>, goals: &[Goal]) {
        let (ground, head) = (self.ground, head(self.terms, term));
        let Some(all) = ground.applications.get(&head) else { return };
        let mut one = |args: &Vec<Known>| {
            let args = args.iter().cloned().map(Some);
            let new = self.terms.args(term).iter().copied().zip(args);
            self.go_on(goals.iter().cloned().chain(new).collect());
        };
        match wanted {
            None => all.iter().for_each(one),
            Some(value) => {
                let places = ground.places.get(&(head, value));
                places.into_iter().flatten().for_each(|&place| one(&all[place]));
            }
        }
    }

    /// All variables have values. Keep them if the other goals are reached too.
    fn finish(&mut self) {
        let chosen: Option<Vec<Known>> = self.chosen.iter().cloned().collect();
        let Some(chosen) = chosen else { return };
        let (args, values): (Vec<Term>, Vec<Value>) = chosen.into_iter().unzip();
        let mut evaluator = Evaluator::new(self.terms, self.ground_values.model());
        for (&var, value) in self.vars.iter().zip(&values) {
            evaluator.set(var, value.clone());
        }
        if self.later.iter().all(|(term, wanted)| evaluator.value(*term) == *wanted) {
            self.found.push(Match { values, args });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zorn_term::{Model, Rational, Sort};

    /// Functions of whole numbers: `f(1) = 1`, `f(2) = 1`, `g(1, 2) = 5` and `g(2, 2) = 6`.
    struct World {
        terms: Terms,
        model: Model,
        ground: Ground,
    }

    fn number(number: i64) -> Value {
        Value::Number(Rational::from(number))
    }

    impl World {
        fn new() -> World {
            let (terms, model, ground) = (Terms::new(), Model::default(), Ground::default());
            let mut world = World { terms, model, ground };
            world.add("f", &[1], 1);
            world.add("f", &[2], 1);
            world.add("g", &[1, 2], 5);
            world.add("g", &[2, 2], 6);
            world
        }

        fn apply(&mut self, name: &str, args: &[Term]) -> Term {
            let sorts = vec![Sort::INT; args.len()];
            let function = self.terms.declare(name, &sorts, Sort::INT);
            self.terms.apply(function, args).unwrap()
        }

        fn add(&mut self, name: &str, args: &[i64], result: i64) {
            let numbers = args.iter().map(|&arg| self.number(arg)).collect::<Vec<Term>>();
            let (term, args) = (self.apply(name, &numbers), args.iter().copied().map(number));
            let (args, function) = (args.collect::<Vec<_>>(), self.terms.function(term).unwrap());
            self.model.set(&self.terms, function, args.clone(), number(result));
            self.ground.add(&self.terms, term, args, number(result));
        }

        fn number(&mut self, number: i64) -> Term {
            self.terms.number(Sort::INT, &Rational::from(number))
        }

        fn matches(&self, vars: &[Term], trigger: &[Term], work: usize) -> Vec<Vec<Value>> {
            let mut values = Evaluator::new(&self.terms, &self.model);
            let found = self.ground.matches(&self.terms, &mut values, vars, trigger, work);
            let mut found: Vec<Vec<Value>> = found.into_iter().map(|one| one.values).collect();
            found.sort_unstable();
            found
        }
    }

    #[test]
    fn terms_match_by_their_values() {
        let mut world = World::new();
        let [x, y] = ["x", "y"].map(|name| world.terms.constant(name, Sort::INT));
        // g(x, x): only 2 is there twice.
        let twice = world.apply("g", &[x, x]);
        assert_eq!(world.matches(&[x], &[twice], 100), [[number(2)]]);
        // g(f(x), y): the first argument is 1, and f gives that for both numbers.
        let inner = world.apply("f", &[x]);
        let nested = world.apply("g", &[inner, y]);
        let expected = [[number(1), number(2)], [number(2), number(2)]];
        assert_eq!(world.matches(&[x, y], &[nested], 100), expected);
        // Nothing is found without work.
        assert!(world.matches(&[x, y], &[nested], 2).is_empty());
    }

    /// `n` is 2 in the model, but it isn't what the function is applied to.
    #[test]
    fn a_match_has_the_arguments_of_the_question() {
        let mut world = World::new();
        let [x, n] = ["x", "n"].map(|name| world.terms.constant(name, Sort::INT));
        let first = world.apply("h", &[n]);
        world.ground.add(&world.terms, first, vec![number(2)], number(0));
        let trigger = world.apply("h", &[x]);
        let mut values = Evaluator::new(&world.terms, &world.model);
        let found = world.ground.matches(&world.terms, &mut values, &[x], &[trigger], 100);
        assert_eq!(found.iter().map(|one| &one.args[..]).collect::<Vec<_>>(), [[n]]);
    }

    #[test]
    fn sums_are_checked_in_the_end() {
        let mut world = World::new();
        let x = world.terms.constant("x", Sort::INT);
        let one = world.number(1);
        // g(x, x + 1)
        let next = world.terms.make(Op::Add, &[x, one]);
        let trigger = world.apply("g", &[x, next]);
        assert_eq!(world.matches(&[x], &[trigger], 100), [[number(1)]]);
    }
}
