//! A value for each class, different from those of all other classes.

use std::sync::Arc;

use rustc_hash::{FxHashMap, FxHashSet};
use zorn_term::{
    ArrayValue, Evaluator, Sort, SortKind, Term, Terms, Value, combinations, default_value,
};

use crate::classes::{Class, Known};

/// How often the values are chosen again before giving up.
const MAX_TRIES: usize = 10_000;

/// The values of the classes.
#[derive(Default, Debug)]
pub struct Built {
    values: FxHashMap<Class, Value>,
}

impl Built {
    /// What a term is worth, if the search gave it this value.
    pub fn value_of(&self, terms: &Terms, term: Term, values: &mut Evaluator<'_>) -> Value {
        self.real_value(terms, terms.sort(term), &values.value(term))
    }

    /// A value in which nothing is an element of a datatype any more.
    fn real_value(&self, terms: &Terms, sort: Sort, value: &Value) -> Value {
        match (value, terms.sort_kind(sort)) {
            (Value::Element(number), SortKind::Datatype { .. }) => {
                let known = self.values.get(&(sort, *number));
                // An array has a default even if no term is of its element's sort.
                known.cloned().unwrap_or_else(|| default_value(terms, sort))
            }
            (Value::Array(array), &SortKind::Array { index, element }) => {
                let entries = array.entries.iter().map(|(place, value)| {
                    let place = self.real_value(terms, index, place);
                    (place, self.real_value(terms, element, value))
                });
                let default = self.real_value(terms, element, &array.default);
                // An element can turn out to be the default value.
                let entries = entries.filter(|(_, value)| *value != default).collect();
                let array = ArrayValue { entries, default };
                Value::Array(Arc::new(array.canonical(terms, sort)))
            }
            _ => value.clone(),
        }
    }

    /// The largest element of each uninterpreted sort that the values have in them.
    pub fn largest_elements(&self, terms: &Terms) -> FxHashMap<Sort, u32> {
        let mut largest = FxHashMap::default();
        let all = self.values.iter().map(|(&(sort, _), value)| (sort, value)).collect();
        for (sort, number) in elements_inside(terms, all) {
            let known = largest.entry(sort).or_insert(number);
            *known = number.max(*known);
        }
        largest
    }
}

/// The elements that these values have in them.
fn elements_inside(terms: &Terms, mut open: Vec<(Sort, &Value)>) -> Vec<(Sort, u32)> {
    let mut found = Vec::new();
    while let Some((sort, value)) = open.pop() {
        match (value, terms.sort_kind(sort)) {
            (Value::Data(place, args), _) => {
                let function = terms.constructors(sort)[*place as usize].function;
                open.extend(terms.signature(function).params.iter().copied().zip(&**args));
            }
            (Value::Array(array), &SortKind::Array { index, element }) => {
                open.push((element, &array.default));
                open.extend(array.entries.iter().flat_map(|(a, b)| [(index, a), (element, b)]));
            }
            (&Value::Element(number), _) => found.push((sort, number)),
            _ => {}
        }
    }
    found
}

/// An argument of a constructor in the value of a class.
#[derive(Debug)]
enum Part {
    /// Its value, perhaps with elements of datatypes in it.
    Known(Value),
    /// Any value will do.
    Free,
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
    values: &mut Evaluator<'_>,
    order: &[Class],
    classes: &FxHashMap<Class, Known>,
) -> Option<Built> {
    let shapes: Vec<Shape> =
        order.iter().map(|&class| shape(terms, values, class, &classes[&class])).collect();
    let sorted = arguments_first(terms, &shapes);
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

fn shape(terms: &Terms, values: &mut Evaluator<'_>, class: Class, known: &Known) -> Shape {
    if let Some(&(place, term)) = known.built.first() {
        let args = terms.args(term).iter().map(|&arg| Part::Known(values.value(arg)));
        return Shape { class, constructors: vec![(place, args.collect())], is_built: true };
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
            Some(&field) => Part::Known(values.value(field)),
            None => Part::Free,
        };
        (place, (0..count).map(part).collect())
    };
    let constructors = places.into_iter().map(&mut parts).collect();
    Shape { class, constructors, is_built: false }
}

/// The classes in an order in which the parts of each one come before it. Those that are parts
/// of nothing and can be chosen come last, when it's clear which values are taken.
fn arguments_first<'a>(terms: &Terms, shapes: &'a [Shape]) -> Vec<&'a Shape> {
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
            let inside = classes_inside(terms, &shapes[place]);
            open.extend(inside.iter().map(|class| (places[class], false)));
        }
    }
    sorted
}

/// The classes that the known parts of a value have in them.
fn classes_inside(terms: &Terms, shape: &Shape) -> Vec<Class> {
    let mut open = Vec::new();
    for (place, parts) in &shape.constructors {
        let function = terms.constructors(shape.class.0)[*place].function;
        let params = terms.signature(function).params.iter();
        open.extend(params.zip(parts).filter_map(|(&sort, part)| match part {
            Part::Known(value) => Some((sort, value)),
            Part::Free => None,
        }));
    }
    let mut found = elements_inside(terms, open);
    found.retain(|&(sort, _)| matches!(terms.sort_kind(sort), SortKind::Datatype { .. }));
    found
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
        built.values.insert(shape.class, value);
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
        Part::Known(value) => vec![built.real_value(terms, sort, value)],
        // One of the parts with many values is enough to be different.
        Part::Free => terms.some_values(sort, most),
    };
    let lists: Vec<Vec<Value>> = params.zip(parts).map(part).collect();
    let args = combinations(&lists, most);
    args.into_iter().map(|args| Value::Data(place as u32, args.into())).collect()
}
