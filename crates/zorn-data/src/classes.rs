//! What the terms of a class say about its value, and what they may not say.

use rustc_hash::FxHashMap;
use zorn_term::{Evaluator, Lemma, Op, Role, Sort, SortKind, Term, Terms, Value, num_values};

use crate::values::build_values;

/// A class of equal terms of a datatype. In a model of the search, it is an element of the sort.
pub(crate) type Class = (Sort, u32);

/// What is known about a class.
pub(crate) struct Known {
    /// Its first term.
    pub(crate) name: Term,
    /// The terms that are made by a constructor, with its place.
    pub(crate) built: Vec<(usize, Term)>,
    /// The places of the constructors that were tested, with the tests and their answers.
    pub(crate) tests: FxHashMap<usize, (Term, bool)>,
    /// The fields that something asks for: the place of the constructor and the number of the
    /// field, with the term.
    pub(crate) fields: FxHashMap<(usize, usize), Term>,
}

impl Known {
    fn new(name: Term) -> Known {
        let (tests, fields) = (FxHashMap::default(), FxHashMap::default());
        Known { name, built: Vec::new(), tests, fields }
    }

    /// The place of the constructor, if anything says which one it is.
    pub(crate) fn place(&self) -> Option<usize> {
        let tested = || self.tests.iter().filter(|(_, (_, is_it))| *is_it).map(|(&place, _)| place);
        self.built.first().map(|&(place, _)| place).or_else(|| tested().min())
    }
}

/// Something that is wrong about a datatype in a model.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Broken {
    /// This field or this test, which comes first, says something else about its argument than
    /// the term does that is equal to the argument, and that a constructor made.
    Function(Term, Term),
    /// Two different constructors made these equal terms.
    Apart(Term, Term),
    /// The same constructor made these equal terms, but the arguments at this place differ.
    Argument(Term, Term, usize),
    /// Each value was built by one of the constructors.
    Split(Term),
    /// No value was built by both of these.
    Unique(Term, [usize; 2]),
    /// A value that this constructor built is what it makes of the value's fields.
    Expand(Term, usize),
    /// No value is inside of itself. The first term of each pair is an argument of the second
    /// term of the pair before, and they are equal.
    Cycle(Vec<[Term; 2]>),
}

/// The classes of a model, for the datatypes of one depth.
#[derive(Default)]
struct Found {
    depth: usize,
    /// In the order in which their first terms came.
    order: Vec<Class>,
    classes: FxHashMap<Class, Known>,
}

impl Found {
    /// What is known about the class of a term, if it has one here.
    fn class(
        &mut self,
        terms: &Terms,
        term: Term,
        values: &mut Evaluator<'_>,
    ) -> Option<&mut Known> {
        let class = class_of(terms, self.depth, term, values)?;
        let order = &mut self.order;
        Some(self.classes.entry(class).or_insert_with(|| {
            order.push(class);
            Known::new(term)
        }))
    }

    /// Add what a term says about its class, and about that of the term it's applied to.
    fn add(&mut self, terms: &Terms, term: Term, values: &mut Evaluator<'_>) {
        let role = terms.role_of(term);
        self.class(terms, term, values);
        let subject = match role {
            Some(Role::Field(..) | Role::Tester(_)) => terms.args(term)[0],
            _ => term,
        };
        let Some(known) = self.class(terms, subject, values) else { return };
        match role {
            Some(Role::Constructor(place)) => known.built.push((place, term)),
            Some(Role::Tester(place)) => {
                known.tests.insert(place, (term, values.value(term).as_bool()));
            }
            Some(Role::Field(place, number)) => _ = known.fields.insert((place, number), term),
            None => {}
        }
    }
}

/// Look at the datatypes with this depth, in a model that has the values of all arrays in them.
/// Their own terms only have an element each: the same for equal terms. `unknowns` are all terms
/// that the search gave a value to, and all arrays. Returns the values of the terms that belong to
/// these datatypes, or what is wrong. That is empty if no values were found.
pub fn check_datatypes(
    terms: &Terms,
    depth: usize,
    unknowns: &[Term],
    values: &mut Evaluator<'_>,
) -> Result<Vec<(Term, Value)>, Vec<Broken>> {
    let mut found = Found { depth, ..Found::default() };
    unknowns.iter().for_each(|&term| found.add(terms, term, values));
    let Found { order, classes, .. } = found;
    let mut check = Check { terms, depth, values, classes: &classes, broken: Vec::new() };
    order.iter().for_each(|class| check.class(*class));
    if check.broken.is_empty() {
        check.cycles(&order);
    }
    if !check.broken.is_empty() {
        return Err(check.broken);
    }
    let built = build_values(terms, depth, values, &order, &classes).ok_or_else(Vec::new)?;
    let value = |&term: &Term| Some((term, built[&class_of(terms, depth, term, values)?].clone()));
    Ok(unknowns.iter().filter_map(value).collect())
}

/// The class of a term, if it's of a datatype with this depth.
pub(crate) fn class_of(
    terms: &Terms,
    depth: usize,
    term: Term,
    values: &mut Evaluator<'_>,
) -> Option<Class> {
    let sort = terms.sort(term);
    let is_data = matches!(terms.sort_kind(sort), SortKind::Datatype { .. });
    if !is_data || terms.depth(sort) != depth {
        return None;
    }
    let Value::Element(number) = values.value(term) else { return None };
    Some((sort, number))
}

struct Check<'a, 'v, 't> {
    terms: &'a Terms,
    depth: usize,
    values: &'v mut Evaluator<'t>,
    classes: &'a FxHashMap<Class, Known>,
    broken: Vec<Broken>,
}

/// A term of a class that is inside of another one, with the term that it's an argument of. That
/// is missing if it isn't there yet.
type Step = (Option<Term>, Term, Class);

/// How far a search for cycles has come with a class.
#[derive(Clone, Copy, PartialEq)]
enum State {
    Open,
    Done,
}

impl Check<'_, '_, '_> {
    fn class(&mut self, class: Class) {
        let known = &self.classes[&class];
        match known.built[..] {
            [first, ref others @ ..] => self.built(known, first, others),
            [] => self.not_built(class.0, known),
        }
    }

    /// Compare a term that a constructor made with all that is said about its class.
    fn built(&mut self, known: &Known, (place, term): (usize, Term), others: &[(usize, Term)]) {
        for (&tested, &(test, answer)) in &known.tests {
            if answer != (tested == place) {
                self.broken.push(Broken::Function(test, term));
            }
        }
        for (&(constructor, number), &field) in &known.fields {
            let is_it = constructor == place;
            if is_it && self.differ(field, self.terms.args(term)[number]) {
                self.broken.push(Broken::Function(field, term));
            }
        }
        for &(other_place, other) in others {
            match other_place == place {
                true => self.same_arguments(term, other),
                false => self.broken.push(Broken::Apart(term, other)),
            }
        }
    }

    /// Compare the arguments of two terms that the same constructor made.
    fn same_arguments(&mut self, term: Term, other: Term) {
        for number in 0..self.terms.args(term).len() {
            let [a, b] = [term, other].map(|term| self.terms.args(term)[number]);
            if self.differ(a, b) {
                self.broken.push(Broken::Argument(term, other, number));
            }
        }
    }

    fn differ(&mut self, a: Term, b: Term) -> bool {
        a != b && self.values.value(a) != self.values.value(b)
    }

    /// See whether a class without such a term can still get a value that no other class has.
    fn not_built(&mut self, sort: Sort, known: &Known) {
        let constructors = self.terms.constructors(sort);
        let tested = known.tests.iter().filter(|(_, (_, is_it))| *is_it);
        let mut places: Vec<usize> = tested.map(|(&place, _)| place).collect();
        places.sort_unstable();
        match places[..] {
            [] => {
                let is_open = |place: usize| !known.tests.contains_key(&place);
                let mut open = (0..constructors.len()).filter(|&place| is_open(place));
                // What a field gives depends on the constructor.
                let needs_split = !known.fields.is_empty()
                    || open.clone().any(|place| self.has_hidden_elements(sort, known, place))
                    || !open.any(|place| self.has_many_values(sort, known, place));
                if needs_split {
                    self.broken.push(Broken::Split(known.name));
                }
            }
            [place]
                if self.has_many_values(sort, known, place)
                    && !self.has_hidden_elements(sort, known, place) => {}
            [place] => self.broken.push(Broken::Expand(known.name, place)),
            [a, b, ..] => self.broken.push(Broken::Unique(known.name, [a, b])),
        }
    }

    /// Whether the fields that nothing asks for have so many values that each class can have
    /// some of its own.
    fn has_many_values(&self, sort: Sort, known: &Known, place: usize) -> bool {
        let count = self.classes.len();
        let enough = (count * count + count + 1).into();
        let mut free = self.free_sorts(sort, known, place);
        free.any(|sort| num_values(self.terms, sort).is_none_or(|count| count > enough))
    }

    /// Whether the fields that nothing asks for can bring elements that no term stands for. A
    /// quantifier has to know them all, or each instance for one of them could lead to another.
    fn has_hidden_elements(&self, sort: Sort, known: &Known, place: usize) -> bool {
        let mut free = self.free_sorts(sort, known, place);
        self.terms.has_quantifiers() && free.any(|sort| self.terms.has_elements(sort))
    }

    /// The sorts of the fields that nothing asks for.
    fn free_sorts(&self, sort: Sort, known: &Known, place: usize) -> impl Iterator<Item = Sort> {
        let function = self.terms.constructors(sort)[place].function;
        let params = self.terms.signature(function).params.iter().enumerate();
        let free = params.filter(move |&(number, _)| !known.fields.contains_key(&(place, number)));
        free.map(|(_, &sort)| sort)
    }

    /// The terms of other classes that the value of a class has in it.
    fn inside(&mut self, class: Class) -> Vec<Step> {
        let known = &self.classes[&class];
        let parts: Vec<(Option<Term>, Term)> = match known.built.first() {
            Some(&(_, term)) => {
                self.terms.args(term).iter().map(|&arg| (Some(term), arg)).collect()
            }
            None => {
                let own =
                    known.fields.iter().filter(|((place, _), _)| known.place() == Some(*place));
                own.map(|(_, &field)| (None, field)).collect()
            }
        };
        let class = |(built, part)| {
            Some((built, part, class_of(self.terms, self.depth, part, self.values)?))
        };
        parts.into_iter().filter_map(class).collect()
    }

    /// Look for classes that have to be inside of themselves.
    fn cycles(&mut self, order: &[Class]) {
        let mut states: FxHashMap<Class, State> = FxHashMap::default();
        for &start in order {
            if let Some(steps) = self.find_cycle(start, &mut states) {
                return self.cycle(&steps);
            }
        }
    }

    /// The steps from a class back to itself, if there are any inside of this one that weren't
    /// looked at before.
    fn find_cycle(
        &mut self,
        start: Class,
        states: &mut FxHashMap<Class, State>,
    ) -> Option<Vec<Step>> {
        if states.contains_key(&start) {
            return None;
        }
        states.insert(start, State::Open);
        // Each entry has a class, and what is still to be looked at inside of it.
        let mut path = vec![(start, self.inside(start))];
        let mut steps: Vec<Step> = Vec::new();
        while let Some((class, open)) = path.last_mut() {
            let Some(step) = open.pop() else {
                states.insert(*class, State::Done);
                path.pop();
                steps.pop();
                continue;
            };
            match states.get(&step.2) {
                Some(State::Done) => {}
                Some(State::Open) => {
                    let first = path.iter().position(|(class, _)| *class == step.2);
                    steps.push(step);
                    return Some(steps.split_off(first.expect("it's open")));
                }
                None => {
                    states.insert(step.2, State::Open);
                    steps.push(step);
                    path.push((step.2, self.inside(step.2)));
                }
            }
        }
        None
    }

    /// Say that these steps can't come back to their start.
    fn cycle(&mut self, steps: &[Step]) {
        let start = steps.last().expect("there is a step").2;
        let classes = [start].into_iter().chain(steps.iter().map(|step| step.2));
        let mut pairs = Vec::new();
        for (class, step) in classes.zip(steps) {
            let known = &self.classes[&class];
            if step.0.is_none() {
                let place = known.place().expect("its field was looked at");
                self.broken.push(Broken::Expand(known.name, place));
            }
            // The argument is equal to the term that the next step starts from.
            let next = self.classes[&step.2].built.first();
            pairs.extend(next.map(|&(_, next)| [step.1, next]));
        }
        if self.broken.is_empty() {
            self.broken.push(Broken::Cycle(pairs));
        }
    }
}

impl Broken {
    /// The lemma that rules this out.
    pub fn lemma(&self, terms: &mut Terms) -> Lemma {
        let (rule, clause) = match self {
            &Broken::Function(function, built) => {
                ("dt_collapse", function_of_built(terms, function, built))
            }
            &Broken::Apart(a, b) => ("dt_distinct", vec![differ(terms, a, b)]),
            &Broken::Argument(a, b, place) => ("dt_injective", same_argument(terms, a, b, place)),
            &Broken::Split(term) => ("dt_split", all_tests(terms, term)),
            &Broken::Unique(term, places) => {
                ("dt_unique", places.map(|place| not_test(terms, term, place)).into())
            }
            &Broken::Expand(term, place) => ("dt_inst", made_of_fields(terms, term, place)),
            Broken::Cycle(pairs) => ("dt_cycle", some_differ(terms, pairs)),
        };
        Lemma { rule, clause }
    }
}

/// If this constructor built a term, then the term is what it makes of the term's fields.
fn made_of_fields(terms: &mut Terms, term: Term, place: usize) -> Vec<Term> {
    let constructor = terms.constructors(terms.sort(term))[place].clone();
    let fields = constructor.fields.iter();
    let fields: Vec<Term> = fields
        .map(|&field| terms.apply(field, &[term]).expect("a field takes the datatype"))
        .collect();
    let built = terms.apply(constructor.function, &fields).expect("they fit");
    vec![not_test(terms, term, place), terms.make(Op::Eq, &[term, built])]
}

/// The formula that says that a constructor built a term. If it has no arguments, that is an
/// equation, which the congruence closure can use.
fn test(terms: &mut Terms, term: Term, place: usize) -> Term {
    let constructor = &terms.constructors(terms.sort(term))[place];
    let (function, tester) = (constructor.function, constructor.tester);
    if terms.signature(function).params.is_empty() {
        let value = terms.apply(function, &[]).expect("it takes nothing");
        return terms.make(Op::Eq, &[term, value]);
    }
    terms.apply(tester, &[term]).expect("a tester takes the datatype")
}

/// If two terms that the same constructor made are equal, then so are their arguments.
fn same_argument(terms: &mut Terms, a: Term, b: Term, place: usize) -> Vec<Term> {
    let args = [a, b].map(|term| terms.args(term)[place]);
    vec![differ(terms, a, b), terms.make(Op::Eq, &args)]
}

fn all_tests(terms: &mut Terms, term: Term) -> Vec<Term> {
    let places = 0..terms.constructors(terms.sort(term)).len();
    places.map(|place| test(terms, term, place)).collect()
}

fn not_test(terms: &mut Terms, term: Term, place: usize) -> Term {
    let test = test(terms, term, place);
    terms.make(Op::Not, &[test])
}

/// The terms of one of these pairs differ. A pair of the same term twice never does.
fn some_differ(terms: &mut Terms, pairs: &[[Term; 2]]) -> Vec<Term> {
    pairs.iter().filter(|[a, b]| a != b).map(|&[a, b]| differ(terms, a, b)).collect()
}

fn differ(terms: &mut Terms, a: Term, b: Term) -> Term {
    let equal = terms.make(Op::Eq, &[a, b]);
    terms.make(Op::Not, &[equal])
}

/// What a field or a test says about its argument, if that is equal to a term that a constructor
/// made.
fn function_of_built(terms: &mut Terms, function: Term, built: Term) -> Vec<Term> {
    let subject = terms.args(function)[0];
    let result = match (terms.role_of(function), terms.role_of(built)) {
        (Some(Role::Field(_, number)), _) => {
            let arg = terms.args(built)[number];
            terms.make(Op::Eq, &[function, arg])
        }
        (Some(Role::Tester(place)), Some(Role::Constructor(made))) if place == made => function,
        _ => terms.make(Op::Not, &[function]),
    };
    let mut clause = vec![result];
    if subject != built {
        clause.insert(0, differ(terms, subject, built));
    }
    clause
}
