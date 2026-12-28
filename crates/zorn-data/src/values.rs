//! A value for each class, different from those of all other classes.

use rustc_hash::{FxHashMap, FxHashSet};
use zorn_term::{Evaluator, Sort, Term, Terms, Value, combinations};

use crate::classes::{Class, Known, class_of};

/// How often the values are chosen again before giving up.
const MAX_TRIES: usize = 10_000;

/// The values of the classes.
type Built = FxHashMap<Class, Value>;

/// An argument of a constructor in the value of a class.
#[derive(Debug)]
enum Part {
    Known(Value),
    /// It has the value of this class.
    Class(Class),
    /// Any value will do.
    Free,
}

impl Part {
    fn new(terms: &Terms, depth: usize, term: Term, values: &mut Evaluator<'_>) -> Part {
        match class_of(terms, depth, term, values) {
            Some(class) => Part::Class(class),
            None => Part::Known(values.value(term)),
        }
    }
}

/// What the value of a class has to look like.
#[derive(Debug)]
struct Shape {
    class: Class,
    /// The constructors that it can have, with their arguments.
    constructors: Vec<(usize, Vec<Part>)>,
    is_built: bool,
}

/// Find values for classes about which nothing is wrong.
pub(crate) fn build_values(
    terms: &Terms,
    depth: usize,
    values: &mut Evaluator<'_>,
    order: &[Class],
    classes: &FxHashMap<Class, Known>,
) -> Option<Built> {
    let mut part = |term| Part::new(terms, depth, term, values);
    let shape = |&class: &Class| shape(terms, class, &classes[&class], &mut part);
    let shapes: Vec<Shape> = order.iter().map(shape).collect();
    let sorted = arguments_first(&shapes);
    // A chosen value can turn out to be what another class is made of. Then this class gets
    // another one the next time.
    let mut refused: FxHashSet<(Class, Value)> = FxHashSet::default();
    for _ in 0..MAX_TRIES {
        match choose(terms, &sorted, &refused) {
            Ok(built) => return Some(built),
            Err(Some(wrong)) => _ = refused.insert(wrong),
            Err(None) => return None,
        }
    }
    None
}

fn shape(
    terms: &Terms,
    class: Class,
    known: &Known,
    mut part_of: impl FnMut(Term) -> Part,
) -> Shape {
    if let Some(&(place, term)) = known.built.first() {
        let args = terms.args(term).iter().map(|&arg| part_of(arg)).collect();
        return Shape { class, constructors: vec![(place, args)], is_built: true };
    }
    let places: Vec<usize> = match known.place() {
        Some(place) => vec![place],
        None => {
            let all = 0..terms.constructors(class.0).len();
            all.filter(|place| !known.tests.contains_key(place)).collect()
        }
    };
    let mut parts = |place: usize| {
        let count = terms.constructors(class.0)[place].fields.len();
        let part = |number| match known.fields.get(&(place, number)) {
            Some(&field) => part_of(field),
            None => Part::Free,
        };
        (place, (0..count).map(part).collect())
    };
    let constructors = places.into_iter().map(&mut parts).collect();
    Shape { class, constructors, is_built: false }
}

/// The classes in an order in which the parts of each one come before it. Those that are parts
/// of nothing and can be chosen come last, when it's clear which values are taken.
fn arguments_first(shapes: &[Shape]) -> Vec<&Shape> {
    let places: FxHashMap<Class, usize> =
        shapes.iter().enumerate().map(|(place, shape)| (shape.class, place)).collect();
    let (built, free): (Vec<usize>, Vec<usize>) =
        (0..shapes.len()).partition(|&place| shapes[place].is_built);
    let (mut seen, mut sorted) = (vec![false; shapes.len()], Vec::new());
    // The second number says whether the parts were looked at. The last one here comes first.
    let mut open: Vec<(usize, bool)> =
        built.into_iter().chain(free).rev().map(|place| (place, false)).collect();
    while let Some((place, is_ready)) = open.pop() {
        if is_ready {
            sorted.push(&shapes[place]);
        } else if !std::mem::replace(&mut seen[place], true) {
            open.push((place, true));
            let parts = shapes[place].constructors.iter().flat_map(|(_, parts)| parts);
            open.extend(parts.filter_map(|part| match part {
                Part::Class(class) => Some((places[class], false)),
                _ => None,
            }));
        }
    }
    sorted
}

/// Give each class the first value that nobody else has. An error says which value a class may
/// not have again, if that is known.
fn choose(
    terms: &Terms,
    sorted: &[&Shape],
    refused: &FxHashSet<(Class, Value)>,
) -> Result<Built, Option<(Class, Value)>> {
    let mut built = Built::default();
    let mut taken: FxHashMap<(Sort, Value), (Class, bool)> = FxHashMap::default();
    for shape in sorted {
        let sort = shape.class.0;
        let is_free = |value: &Value| {
            !taken.contains_key(&(sort, value.clone()))
                && !refused.contains(&(shape.class, value.clone()))
        };
        let Some(value) = first_value(terms, shape, &built, is_free) else {
            let (place, parts) = &shape.constructors[0];
            let value = combine(terms, sort, *place, parts, &built, 1).pop().ok_or(None)?;
            let other = taken.get(&(sort, value.clone())).filter(|_| shape.is_built);
            let &(other, is_built) = other.ok_or(None)?;
            return Err((!is_built).then_some((other, value)));
        };
        taken.insert((sort, value.clone()), (shape.class, shape.is_built));
        built.insert(shape.class, value);
    }
    Ok(built)
}

/// The first value of this shape that is free.
fn first_value(
    terms: &Terms,
    shape: &Shape,
    built: &Built,
    is_free: impl Fn(&Value) -> bool,
) -> Option<Value> {
    let mut most = 4;
    loop {
        let all = shape.constructors.iter();
        let all: Vec<Vec<Value>> = all
            .map(|(place, parts)| combine(terms, shape.class.0, *place, parts, built, most))
            .collect();
        let is_all = all.iter().all(|values| values.len() < most);
        let first = all.into_iter().flatten().find(|value| is_free(value));
        if first.is_some() || is_all {
            return first;
        }
        most *= 2;
    }
}

/// Values that a constructor makes with these parts, up to this many.
fn combine(
    terms: &Terms,
    sort: Sort,
    place: usize,
    parts: &[Part],
    built: &Built,
    most: usize,
) -> Vec<Value> {
    let function = terms.constructors(sort)[place].function;
    let params = terms.signature(function).params.iter();
    let part = |(&sort, part): (&Sort, &Part)| match part {
        Part::Known(value) => vec![value.clone()],
        Part::Class(class) => vec![built[class].clone()],
        // One of the parts with many values is enough to be different.
        Part::Free => terms.some_values(sort, most),
    };
    let lists: Vec<Vec<Value>> = params.zip(parts).map(part).collect();
    let args = combinations(&lists, most);
    args.into_iter().map(|args| Value::Data(place as u32, args.into())).collect()
}
