//! What is read at a place is what was last written there.
//!
//! Each read and each write says what is at one place of one array. This follows it to all
//! other arrays that must have the same element there: past a write to another place, into
//! the chosen side of a choice, and through a true equation. Where two of them meet and
//! disagree, a lemma says why they can't (Brummayer and Biere, "Lemmas on Demand for the
//! Extensional Theory of Arrays", JSAT 6, 2009; Preiner, Niemetz and Biere, "Lemmas on Demand
//! for Lambdas", DIFTS 2013).

use std::collections::VecDeque;
use std::sync::Arc;

use rustc_hash::FxHashMap;
use zorn_term::{
    ArrayValue, Bits, Evaluator, Op, Sort, SortKind, Term, Terms, Value, default_value,
};

use crate::Lemma;

/// The rule for lemmas about reads and writes.
pub const READ: &str = "array_read";
/// The rule that gives different arrays a place where they differ.
pub const DIFFER: &str = "array_ext";

/// Everything in a question that says something about arrays.
#[derive(Default)]
pub struct Parts {
    /// Every array, with those that it is made of.
    pub arrays: Vec<Term>,
    /// The reads.
    pub reads: Vec<Term>,
    /// The equations between arrays.
    pub equations: Vec<Term>,
    /// Everything of an uninterpreted sort that has a value.
    pub names: Vec<Term>,
}

/// A place in an array.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Place {
    Term(Term),
    /// A place that no term stands for, with its sort.
    Value(Value, Sort),
    /// Where these arrays differ, if they do. No term stands for it yet.
    Difference([Term; 2]),
}

/// Something that is known about an array.
#[derive(Clone)]
struct Access {
    array: usize,
    place: Place,
    element: Term,
}

/// Why two arrays have the same element at a place.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Link {
    /// One is the other after this write to another place.
    Write(Term),
    /// One is this choice, and the other one what it chooses.
    Choice(Term, bool),
    /// This equation is true.
    Equation(Term),
}

/// Two facts about an array that contradict each other.
#[derive(Debug)]
pub struct Clash {
    /// The places that are equal. There is only one if the other side is a constant array.
    places: Vec<Place>,
    /// How the facts came to the same array, and for which place.
    links: Vec<(Link, Place)>,
    elements: [Term; 2],
}

/// How a fact came to an array.
struct Arrival {
    access: usize,
    /// The array that it was in before.
    from: Option<(usize, Link)>,
}

struct Search<'a, 'v, 't> {
    terms: &'a Terms,
    values: &'v mut Evaluator<'t>,
    arrays: &'a [Term],
    names: &'a [Term],
    links: Vec<Vec<(usize, Link)>>,
    accesses: Vec<Access>,
    /// What is known about each array at each place.
    found: FxHashMap<(usize, Value), Arrival>,
    clashes: Vec<Clash>,
    /// Whether the arrays could only be right if a sort had no more elements than have names.
    needs_small_sort: bool,
}

/// Compare all reads and writes in a model that has a value for everything but the arrays.
/// Gives values to the arrays that aren't made of others, and returns these arrays, or else
/// what is wrong. That is empty if the arrays could only be right in a model in which an
/// uninterpreted sort has no more elements than have names.
pub fn check_arrays(
    terms: &Terms,
    parts: &Parts,
    values: &mut Evaluator<'_>,
) -> Result<Vec<Term>, Vec<Clash>> {
    let depths = parts.arrays.iter().map(|&array| depth(terms, terms.sort(array)));
    let mut free = Vec::new();
    // Elements that are arrays need their values before anyone can compare them.
    for level in 1..=depths.max().unwrap_or(0) {
        let on_level = |arrays: &[Term], array_of: fn(&Terms, Term) -> Term| {
            let is_here = |&&term: &&Term| depth(terms, terms.sort(array_of(terms, term))) == level;
            arrays.iter().filter(is_here).copied().collect()
        };
        let parts = Parts {
            arrays: on_level(&parts.arrays, |_, array| array),
            reads: on_level(&parts.reads, |terms, read| terms.args(read)[0]),
            equations: on_level(&parts.equations, |terms, equation| terms.args(equation)[0]),
            names: parts.names.clone(),
        };
        for (array, value) in check_level(terms, &parts, values)? {
            values.set(array, value);
            free.push(array);
        }
    }
    Ok(free)
}

/// How many arrays are inside of each other in a sort.
fn depth(terms: &Terms, sort: Sort) -> usize {
    match *terms.sort_kind(sort) {
        SortKind::Array { element, .. } => 1 + depth(terms, element),
        _ => 0,
    }
}

/// Compare the reads and writes of arrays whose elements all have values.
fn check_level(
    terms: &Terms,
    parts: &Parts,
    values: &mut Evaluator<'_>,
) -> Result<Vec<(Term, Value)>, Vec<Clash>> {
    let numbers = parts.arrays.iter().enumerate().map(|(number, &array)| (array, number));
    let numbers: FxHashMap<Term, usize> = numbers.collect();
    let links = links(terms, parts, &numbers, values);
    let mut search = Search {
        terms,
        values,
        arrays: &parts.arrays,
        names: &parts.names,
        links,
        accesses: Vec::new(),
        found: FxHashMap::default(),
        clashes: Vec::new(),
        needs_small_sort: false,
    };
    for (number, &array) in parts.arrays.iter().enumerate() {
        if let (Op::Store, &[_, place, element]) = (terms.op(array), terms.args(array)) {
            search.follow(Access { array: number, place: Place::Term(place), element });
        }
    }
    for &read in &parts.reads {
        let (array, place) = (numbers[&terms.args(read)[0]], terms.args(read)[1]);
        search.follow(Access { array, place: Place::Term(place), element: read });
    }
    let defaults = search.defaults();
    let is_right = search.clashes.is_empty() && !search.needs_small_sort;
    if is_right { Ok(search.model(&defaults)) } else { Err(search.clashes) }
}

/// The arrays that each one shares elements with.
fn links(
    terms: &Terms,
    parts: &Parts,
    numbers: &FxHashMap<Term, usize>,
    values: &mut Evaluator<'_>,
) -> Vec<Vec<(usize, Link)>> {
    let mut links = vec![Vec::new(); parts.arrays.len()];
    let mut equations = parts.equations.clone();
    equations.retain(|&equation| values.value(equation).as_bool());
    for (number, &array) in parts.arrays.iter().enumerate() {
        let Some((inner, link)) = inner(terms, array, values) else { continue };
        links[number].push((numbers[&inner], link));
        // Without equations, two facts that meet anywhere also meet further down.
        if !equations.is_empty() {
            links[numbers[&inner]].push((number, link));
        }
    }
    for equation in equations {
        let sides = [0, 1].map(|side| numbers[&terms.args(equation)[side]]);
        for (from, to) in [(sides[0], sides[1]), (sides[1], sides[0])] {
            links[from].push((to, Link::Equation(equation)));
        }
    }
    links
}

/// The array that a write or a choice has most of its elements from.
fn inner(terms: &Terms, array: Term, values: &mut Evaluator<'_>) -> Option<(Term, Link)> {
    match (terms.op(array), terms.args(array)) {
        (Op::Store, args) => Some((args[0], Link::Write(array))),
        (Op::Ite, &[condition, then, other]) => {
            let is_then = values.value(condition).as_bool();
            Some((if is_then { then } else { other }, Link::Choice(array, is_then)))
        }
        _ => None,
    }
}

impl Search<'_, '_, '_> {
    fn value_of(&mut self, place: &Place) -> Value {
        match place {
            Place::Term(term) => self.values.value(*term),
            Place::Value(value, _) => value.clone(),
            // No other element has this number.
            Place::Difference(_) => Value::Element(u32::MAX),
        }
    }

    /// Bring a fact to all arrays that it is true for, up to the first contradiction.
    fn follow(&mut self, access: Access) {
        let (number, start) = (self.accesses.len(), access.array);
        let place = self.value_of(&access.place);
        self.accesses.push(access);
        // The nearest arrays come first, which gives the shortest reasons.
        let mut open = VecDeque::from([(start, None)]);
        while let Some((array, from)) = open.pop_front() {
            if let Some(known) = self.contradicting(number, array, &place) {
                let clash = self.clash(number, from, array, known, &place);
                return self.clashes.push(clash);
            }
            if self.found.contains_key(&(array, place.clone())) {
                continue;
            }
            self.found.insert((array, place.clone()), Arrival { access: number, from });
            let next = self.neighbours(array, &place);
            open.extend(next.into_iter().map(|(next, link)| (next, Some((array, link)))));
        }
    }

    /// The arrays that have the same element as this one at a place.
    fn neighbours(&mut self, array: usize, place: &Value) -> Vec<(usize, Link)> {
        let mut links = self.links[array].clone();
        links.retain(|&(_, link)| !self.is_write_to(link, place));
        links
    }

    /// Whether a fact contradicts what is known about an array: the number of another fact,
    /// or none if the array has the same element everywhere.
    fn contradicting(
        &mut self,
        access: usize,
        array: usize,
        place: &Value,
    ) -> Option<Option<usize>> {
        let element = self.accesses[access].element;
        let known = self.found.get(&(array, place.clone())).map(|arrival| arrival.access);
        let other = match known {
            Some(known) => self.accesses[known].element,
            None => self.constant(array)?,
        };
        self.differ(element, other).then_some(known)
    }

    fn is_write_to(&mut self, link: Link, place: &Value) -> bool {
        matches!(link, Link::Write(write)
            if self.values.value(self.terms.args(write)[1]) == *place)
    }

    fn differ(&mut self, a: Term, b: Term) -> bool {
        a != b && self.values.value(a) != self.values.value(b)
    }

    /// The element that is everywhere in an array.
    fn constant(&self, array: usize) -> Option<Term> {
        let array = self.arrays[array];
        (self.terms.op(array) == Op::ConstArray).then(|| self.terms.args(array)[0])
    }

    /// Say how a fact and what is known about an array contradict each other. Without
    /// anything known, the array has the same element everywhere.
    fn clash(
        &self,
        access: usize,
        from: Option<(usize, Link)>,
        array: usize,
        known: Option<usize>,
        place: &Value,
    ) -> Clash {
        let mut links = Vec::new();
        self.trace(from, place, &self.accesses[access].place, &mut links);
        let mut places = vec![self.accesses[access].place.clone()];
        let element = match known {
            Some(known) => {
                let from = self.found[&(array, place.clone())].from;
                self.trace(from, place, &self.accesses[known].place, &mut links);
                places.push(self.accesses[known].place.clone());
                self.accesses[known].element
            }
            None => self.constant(array).expect("only this can contradict a single fact"),
        };
        Clash { places, links, elements: [self.accesses[access].element, element] }
    }

    fn trace(
        &self,
        mut from: Option<(usize, Link)>,
        place: &Value,
        name: &Place,
        links: &mut Vec<(Link, Place)>,
    ) {
        while let Some((array, link)) = from {
            links.push((link, name.clone()));
            from = self.found[&(array, place.clone())].from;
        }
    }

    /// The element that each array has at places that nothing speaks about. Arrays with a
    /// link between them have the same one.
    fn defaults(&mut self) -> Vec<Value> {
        let mut defaults: Vec<Option<Value>> = vec![None; self.arrays.len()];
        for start in 0..self.arrays.len() {
            if defaults[start].is_some() {
                continue;
            }
            let group = self.group(start);
            let constants: Vec<usize> =
                group.iter().copied().filter(|&array| self.constant(array).is_some()).collect();
            let elements = constants.iter().filter_map(|&array| self.constant(array));
            let elements: Vec<Term> = elements.collect();
            if elements.windows(2).any(|pair| self.differ(pair[0], pair[1])) {
                self.compare_constants(&group, &constants);
            }
            let default = match elements.first() {
                Some(&element) => self.values.value(element),
                None => default_value(self.terms, self.element_sort(start)),
            };
            group.into_iter().for_each(|array| defaults[array] = Some(default.clone()));
        }
        defaults.into_iter().map(|default| default.expect("each array is in a group")).collect()
    }

    fn element_sort(&self, array: usize) -> Sort {
        self.sorts(array).1
    }

    fn sorts(&self, array: usize) -> (Sort, Sort) {
        match *self.terms.sort_kind(self.terms.sort(self.arrays[array])) {
            SortKind::Array { index, element } => (index, element),
            _ => unreachable!("only arrays are here"),
        }
    }

    /// All arrays that are linked with this one.
    fn group(&self, start: usize) -> Vec<usize> {
        let (mut group, mut seen) = (vec![start], rustc_hash::FxHashSet::default());
        seen.insert(start);
        let mut next = 0;
        while let Some(&array) = group.get(next) {
            let linked = self.links[array].iter().map(|&(other, _)| other);
            group.extend(linked.filter(|&other| seen.insert(other)));
            next += 1;
        }
        group
    }

    /// Constant arrays with a link between them agree at each place, unless a write between
    /// them is to this place. Look for one where they don't.
    fn compare_constants(&mut self, group: &[usize], constants: &[usize]) {
        for place in self.candidates(group, [constants[0], constants[1]]) {
            for &array in constants {
                let element = self.constant(array).expect("it is constant");
                self.follow(Access { array, place: place.clone(), element });
            }
            if !self.clashes.is_empty() {
                return;
            }
        }
        // One of the places wasn't written, or they were all that there are. Only other sorts
        // can have more elements than those that have names.
        let sort = self.terms.sort_kind(self.sorts(group[0]).0);
        self.needs_small_sort |= matches!(sort, SortKind::Uninterpreted { .. });
    }

    /// Places of which one isn't written in a group of arrays, or else all that there are.
    fn candidates(&self, group: &[usize], arrays: [usize; 2]) -> Vec<Place> {
        let sort = self.sorts(group[0]).0;
        let is_write = |&&array: &&usize| self.terms.op(self.arrays[array]) == Op::Store;
        let count = group.iter().filter(is_write).count() as u64 + 1;
        match *self.terms.sort_kind(sort) {
            SortKind::Bool => {
                [false, true].map(|value| Place::Value(Value::Bool(value), sort)).into()
            }
            SortKind::BitVec(width) => {
                let numbers = (0..count).take_while(|&number| number < 1 << width.min(63));
                let bits = numbers.map(|number| Value::Bits(Bits::new(width, number)));
                bits.map(|bits| Place::Value(bits, sort)).collect()
            }
            SortKind::Int | SortKind::Real => {
                let numbers = (0..count as i64).map(|number| Value::Number(number.into()));
                numbers.map(|number| Place::Value(number, sort)).collect()
            }
            _ => {
                let named = self.names.iter().filter(|&&name| self.terms.sort(name) == sort);
                let named = named.map(|&name| Place::Term(name));
                named.chain(self.new_place(arrays)).collect()
            }
        }
    }

    /// The place where two arrays would differ, if it has no name yet.
    fn new_place(&self, arrays: [usize; 2]) -> Option<Place> {
        let arrays = arrays.map(|array| self.arrays[array]);
        let is_it =
            |&name: &Term| self.terms.op(name) == Op::ArrayDiff && self.terms.args(name) == arrays;
        (!self.names.iter().any(is_it)).then_some(Place::Difference(arrays))
    }

    /// A value for each array that isn't made of others.
    fn model(self, defaults: &[Value]) -> Vec<(Term, Value)> {
        let is_free = |array: Term| matches!(self.terms.op(array), Op::Apply | Op::Select);
        let mut arrays: Vec<ArrayValue> =
            defaults.iter().map(|default| ArrayValue::constant(default.clone())).collect();
        for ((array, place), arrival) in self.found {
            let element = self.values.value(self.accesses[arrival.access].element);
            if is_free(self.arrays[array]) && element != arrays[array].default {
                arrays[array].entries.insert(place, element);
            }
        }
        let pairs = self.arrays.iter().copied().zip(arrays);
        pairs
            .filter(|&(array, _)| is_free(array))
            .map(|(array, value)| {
                (array, Value::Array(Arc::new(value.canonical(self.terms, self.terms.sort(array)))))
            })
            .collect()
    }
}

impl Clash {
    /// The lemma that rules this out.
    pub fn lemma(&self, terms: &mut Terms) -> Lemma {
        let places: Vec<Term> = self.places.iter().map(|place| place.term(terms)).collect();
        let excuses = self.links.iter().map(|(link, place)| link.excuse(terms, place));
        let mut clause: Vec<Term> = excuses.collect();
        if let [a, b] = places[..]
            && a != b
        {
            let equal = terms.make(Op::Eq, &[a, b]);
            clause.push(terms.make(Op::Not, &[equal]));
        }
        clause.push(terms.make(Op::Eq, &self.elements));
        // Both facts can have come the same way.
        clause.sort_unstable();
        clause.dedup();
        Lemma { rule: READ, clause }
    }
}

impl Link {
    /// The formula that is true if the two arrays needn't have the same element at a place.
    fn excuse(self, terms: &mut Terms, place: &Place) -> Term {
        match self {
            Link::Write(write) => {
                let (place, written) = (place.term(terms), terms.args(write)[1]);
                terms.make(Op::Eq, &[place, written])
            }
            Link::Choice(choice, false) => terms.args(choice)[0],
            Link::Choice(choice, true) => {
                let condition = terms.args(choice)[0];
                terms.make(Op::Not, &[condition])
            }
            Link::Equation(equation) => terms.make(Op::Not, &[equation]),
        }
    }
}

impl Place {
    fn term(&self, terms: &mut Terms) -> Term {
        match self {
            Place::Term(term) => *term,
            Place::Value(Value::Bits(bits), _) => terms.bits(bits),
            Place::Value(Value::Number(number), sort) => terms.number(*sort, number),
            Place::Value(value, _) => terms.bool(value.as_bool()),
            Place::Difference(arrays) => terms.make(Op::ArrayDiff, arrays),
        }
    }
}

/// Two arrays are equal, or they differ at the place that this names.
pub fn difference(terms: &mut Terms, equation: Term) -> Lemma {
    let &[a, b] = terms.args(equation) else { unreachable!("an equation has two sides") };
    let place = terms.make(Op::ArrayDiff, &[a, b]);
    let [left, right] = [a, b].map(|array| terms.make(Op::Select, &[array, place]));
    let equal = terms.make(Op::Eq, &[left, right]);
    let differ = terms.make(Op::Not, &[equal]);
    Lemma { rule: DIFFER, clause: vec![equation, differ] }
}
