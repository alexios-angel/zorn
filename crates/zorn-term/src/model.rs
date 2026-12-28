//! Values, and models that give them to declared functions.

use std::collections::BTreeMap;
use std::sync::Arc;

use num_bigint::BigUint;
use num_traits::One;
use rustc_hash::FxHashMap;

use crate::bits::Bits;
use crate::datatype::Constructor;
use crate::float::{Float, Rounding};
use crate::rational::Rational;
use crate::sort::{Sort, SortKind};
use crate::terms::{Function, Terms};

/// The value of a term. Its sort isn't part of it, because the term knows that.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Value {
    /// A value of the sort `Bool`.
    Bool(bool),
    /// A bit-vector.
    Bits(Bits),
    /// A whole number or a real number.
    Number(Rational),
    /// A way to round.
    Rounding(Rounding),
    /// A floating-point number.
    Float(Float),
    /// An element of an uninterpreted sort. Different numbers are different
    /// elements.
    Element(u32),
    /// An array.
    Array(Arc<ArrayValue>),
    /// A value of a datatype: the place of its constructor, and the arguments.
    // ponytail: comparing and dropping these goes as deep as they are nested.
    Data(u32, Arc<[Value]>),
}

/// An array: some places with their elements, and one element for all others.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ArrayValue {
    /// The places whose element isn't the default.
    pub entries: BTreeMap<Value, Value>,
    /// The element everywhere else.
    pub default: Value,
}

impl ArrayValue {
    /// The element at one place.
    pub fn select(&self, index: &Value) -> &Value {
        self.entries.get(index).unwrap_or(&self.default)
    }

    /// The array with another element at one place.
    pub fn store(&self, index: Value, element: Value) -> ArrayValue {
        let mut array = self.clone();
        if element == array.default {
            array.entries.remove(&index);
        } else {
            array.entries.insert(index, element);
        }
        array
    }

    /// The array with this element at every place.
    pub fn constant(default: Value) -> ArrayValue {
        ArrayValue { entries: Default::default(), default }
    }

    /// The same array in the one form that all equal arrays of this sort share: the default
    /// is the most common element. Only arrays with few places can have more than one form.
    pub fn canonical(self, terms: &Terms, sort: Sort) -> ArrayValue {
        let SortKind::Array { index, .. } = *terms.sort_kind(sort) else { return self };
        let Some(places) = small_sort(terms, index, 2 * self.entries.len()) else { return self };
        let mut counts: BTreeMap<&Value, usize> = BTreeMap::new();
        for place in &places {
            *counts.entry(self.select(place)).or_default() += 1;
        }
        let most = counts.values().copied().max().expect("a sort has a value");
        let common = counts.into_iter().find(|&(_, count)| count == most);
        let default = common.expect("there is a largest count").0.clone();
        let elements = places.into_iter().map(|place| (place.clone(), self.select(&place).clone()));
        let entries = elements.filter(|(_, element)| *element != default).collect();
        ArrayValue { entries, default }
    }
}

/// All values of a sort, if there are at most this many.
pub(crate) fn small_sort(terms: &Terms, sort: Sort, most: usize) -> Option<Vec<Value>> {
    match *terms.sort_kind(sort) {
        SortKind::Bool if most >= 2 => Some(vec![Value::Bool(false), Value::Bool(true)]),
        SortKind::BitVec(width) if width < 32 && most >= 1 << width => {
            Some((0..1u64 << width).map(|bits| Value::Bits(Bits::new(width, bits))).collect())
        }
        SortKind::Rounding if most >= 5 => Some(Rounding::ALL.map(Value::Rounding).into()),
        // Most bits stand for a number of their own, and the others for NaN.
        SortKind::Float(format) if format.width() < 32 && 2 * most >= 1 << format.width() => {
            let bits = (0..1u64 << format.width()).map(|bits| Bits::new(format.width(), bits));
            let floats = bits.filter_map(|bits| {
                let float = Float::from_bits(format, &bits);
                (*float.bits() == bits).then_some(Value::Float(float))
            });
            Some(floats.collect())
        }
        SortKind::Array { .. } | SortKind::Datatype { .. }
            if num_values(terms, sort)? <= most.into() =>
        {
            Some(terms.some_values(sort, most))
        }
        _ => None,
    }
}

impl Value {
    /// The truth value of a formula.
    pub fn as_bool(&self) -> bool {
        match self {
            Value::Bool(value) => *value,
            other => panic!("expected a truth value, not {other:?}"),
        }
    }

    /// The value of a bit-vector.
    pub fn as_bits(&self) -> &Bits {
        match self {
            Value::Bits(bits) => bits,
            other => panic!("expected a bit-vector, not {other:?}"),
        }
    }

    /// The value of a number.
    pub fn as_number(&self) -> &Rational {
        match self {
            Value::Number(number) => number,
            other => panic!("expected a number, not {other:?}"),
        }
    }

    /// The value of a way to round.
    pub fn as_rounding(&self) -> Rounding {
        match self {
            Value::Rounding(rounding) => *rounding,
            other => panic!("expected a rounding mode, not {other:?}"),
        }
    }

    /// The value of a floating-point number.
    pub fn as_float(&self) -> &Float {
        match self {
            Value::Float(float) => float,
            other => panic!("expected a floating-point number, not {other:?}"),
        }
    }

    /// The value of an array.
    pub fn as_array(&self) -> &ArrayValue {
        match self {
            Value::Array(array) => array,
            other => panic!("expected an array, not {other:?}"),
        }
    }
}

/// The meaning of a declared function: some arguments with their results, and one
/// result for all others.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct FunctionValue {
    /// The arguments with a result of their own.
    pub entries: BTreeMap<Vec<Value>, Value>,
    /// The result for all other arguments.
    pub default: Value,
}

/// A meaning for declared functions and constants.
#[derive(Clone, Default, Debug)]
pub struct Model {
    functions: FxHashMap<Function, FunctionValue>,
    /// How many elements the uninterpreted sorts have.
    sizes: FxHashMap<Sort, u32>,
}

impl Model {
    /// Say what a function gives for these arguments.
    pub fn set(&mut self, terms: &Terms, function: Function, args: Vec<Value>, result: Value) {
        self.functions
            .entry(function)
            .or_insert_with(|| {
                let default = default_value(terms, terms.signature(function).result);
                FunctionValue { entries: BTreeMap::new(), default }
            })
            .entries
            .insert(args, result);
    }

    /// Say how many elements an uninterpreted sort has. Their numbers start with 0.
    pub fn set_size(&mut self, sort: Sort, size: u32) {
        self.sizes.insert(sort, size);
    }

    /// Make the uninterpreted sorts large enough for all elements that a value has in it.
    pub fn make_room(&mut self, terms: &Terms, sort: Sort, value: &Value) {
        let mut open = vec![(sort, value)];
        while let Some((sort, value)) = open.pop() {
            match (value, terms.sort_kind(sort)) {
                (&Value::Element(number), _) => {
                    self.set_size(sort, self.size(sort).max(number + 1));
                }
                (Value::Data(place, args), _) => {
                    let function = terms.constructors(sort)[*place as usize].function;
                    open.extend(terms.signature(function).params.iter().copied().zip(&**args));
                }
                (Value::Array(array), &SortKind::Array { index, element }) => {
                    open.push((element, &array.default));
                    let entries = array.entries.iter();
                    open.extend(entries.flat_map(|(a, b)| [(index, a), (element, b)]));
                }
                _ => {}
            }
        }
    }

    /// How many elements an uninterpreted sort has. No sort is empty.
    pub fn size(&self, sort: Sort) -> u32 {
        self.sizes.get(&sort).copied().unwrap_or(1)
    }

    /// The uninterpreted sorts with a size, in the order of their declaration.
    pub fn sizes(&self) -> impl Iterator<Item = (Sort, u32)> {
        let mut sizes: Vec<(Sort, u32)> =
            self.sizes.iter().map(|(&sort, &size)| (sort, size)).collect();
        sizes.sort_unstable();
        sizes.into_iter()
    }

    /// The same sorts, but no functions.
    pub fn without_functions(&self) -> Model {
        Model { functions: FxHashMap::default(), sizes: self.sizes.clone() }
    }

    /// Let each function with arguments give its most common result wherever it has no entry.
    pub fn use_common_defaults(&mut self) {
        for value in self.functions.values_mut() {
            let mut counts: BTreeMap<&Value, usize> = BTreeMap::new();
            for result in value.entries.iter().filter(|(args, _)| !args.is_empty()) {
                *counts.entry(result.1).or_default() += 1;
            }
            let common = counts.into_iter().rev().max_by_key(|&(_, count)| count);
            if let Some((result, _)) = common {
                value.default = result.clone();
            }
        }
    }

    /// Replace the whole meaning of a function.
    pub fn set_function(&mut self, function: Function, value: FunctionValue) {
        self.functions.insert(function, value);
    }

    /// The functions that the model gives a meaning to, in the order of their declaration.
    pub fn functions(&self) -> impl Iterator<Item = Function> {
        let mut functions: Vec<Function> = self.functions.keys().copied().collect();
        functions.sort_unstable();
        functions.into_iter()
    }

    /// The meaning of a function, if the model has one.
    pub fn function(&self, function: Function) -> Option<&FunctionValue> {
        self.functions.get(&function)
    }

    /// What a function gives for these arguments. A function that the model
    /// doesn't mention always gives the default value of its sort.
    pub fn apply(&self, terms: &Terms, function: Function, args: &[Value]) -> Value {
        match self.functions.get(&function) {
            Some(value) => value.entries.get(args).unwrap_or(&value.default).clone(),
            None => default_value(terms, terms.signature(function).result),
        }
    }
}

/// The value that a sort gets when nothing depends on it.
pub fn default_value(terms: &Terms, sort: Sort) -> Value {
    match *terms.sort_kind(sort) {
        SortKind::Bool => Value::Bool(false),
        SortKind::BitVec(width) => Value::Bits(Bits::zero(width)),
        SortKind::Int | SortKind::Real => Value::Number(Rational::ZERO),
        SortKind::Rounding => Value::Rounding(Rounding::NearestEven),
        SortKind::Float(format) => Value::Float(Float::zero(format, false)),
        SortKind::Uninterpreted { .. } => Value::Element(0),
        SortKind::Array { element, .. } => {
            let default = default_value(terms, element);
            Value::Array(Arc::new(ArrayValue { entries: BTreeMap::new(), default }))
        }
        SortKind::Datatype { .. } => terms.default_data(sort),
    }
}

/// How many values a sort has, unless there is no limit. An uninterpreted sort
/// can be as large as a formula needs.
pub fn num_values(terms: &Terms, sort: Sort) -> Option<BigUint> {
    match *terms.sort_kind(sort) {
        SortKind::Bool => Some(2u32.into()),
        SortKind::BitVec(width) => Some(BigUint::one() << width),
        SortKind::Rounding => Some(5u32.into()),
        SortKind::Float(format) => {
            let nans = (BigUint::one() << format.digits) - 2u32;
            Some((BigUint::one() << format.width()) - nans + 1u32)
        }
        SortKind::Int | SortKind::Real | SortKind::Uninterpreted { .. } => None,
        SortKind::Array { index, element } => {
            let element = num_values(terms, element)?;
            if element.is_one() {
                return Some(element);
            }
            // Larger numbers only matter for being larger than any count of entries.
            let index = u32::try_from(&num_values(terms, index)?).ok();
            Some(element.pow(index.filter(|&index| index <= 64)?))
        }
        SortKind::Datatype { .. } if terms.is_recursive(sort) => None,
        SortKind::Datatype { .. } => {
            let count = |one: &Constructor| {
                let params = terms.signature(one.function).params.iter();
                params.map(|&param| num_values(terms, param)).product::<Option<BigUint>>()
            };
            terms.constructors(sort).iter().map(count).sum()
        }
    }
}

/// Whether these arguments of a function are equal.
fn args_equal(terms: &Terms, function: Function, left: &[Value], right: &[Value]) -> bool {
    let params = terms.signature(function).params.iter();
    params.zip(left.iter().zip(right)).all(|(&sort, (a, b))| values_equal(terms, sort, a, b))
}

/// Whether two values of a sort are equal.
///
/// Arrays can be equal without looking the same: when all places have entries,
/// the default doesn't matter.
pub fn values_equal(terms: &Terms, sort: Sort, a: &Value, b: &Value) -> bool {
    if a == b {
        return true;
    }
    if let (Value::Data(place, left), Value::Data(other, right)) = (a, b) {
        let function = terms.constructors(sort)[*place as usize].function;
        return place == other && args_equal(terms, function, left, right);
    }
    let SortKind::Array { index, element } = *terms.sort_kind(sort) else { return false };
    let (a, b) = (a.as_array(), b.as_array());
    let mut places: Vec<&Value> = a.entries.keys().chain(b.entries.keys()).collect();
    places.sort_unstable();
    places.dedup();
    let equal = |a: &Value, b: &Value| values_equal(terms, element, a, b);
    let all_places = num_values(terms, index).is_some_and(|count| count == places.len().into());
    places.iter().all(|place| equal(a.select(place), b.select(place)))
        && (all_places || equal(&a.default, &b.default))
}
