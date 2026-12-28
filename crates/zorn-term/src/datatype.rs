//! Datatypes: sorts whose values are built by constructors, such as lists and trees.
//!
//! Constructors, fields and testers are functions like all others, with a role that says what
//! they mean. SMT-LIB leaves open what a field gives for a value of another constructor. That
//! is what a model says about the field as a function.

use std::iter;
use std::sync::Arc;

use rustc_hash::{FxHashMap, FxHashSet};

use crate::bits::Bits;
use crate::model::{ArrayValue, Value, default_value, num_values, small_sort};
use crate::op::Op;
use crate::sort::{Sort, SortKind};
use crate::terms::{Function, Signature, Term, Terms};

/// One way to build the values of a datatype.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Constructor {
    /// The function that builds the values.
    pub function: Function,
    /// For each argument, the function that gives it back.
    pub fields: Box<[Function]>,
    /// The function that says whether a value was built like this.
    pub tester: Function,
}

/// What a function has to do with a datatype. Each number is the place of a constructor.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Role {
    /// It is this constructor.
    Constructor(usize),
    /// It gives back an argument of this constructor. The second number is the argument's place.
    Field(usize, usize),
    /// It says whether a value was built by this constructor.
    Tester(usize),
}

/// A constructor that isn't declared yet: its name, and the names and sorts of its fields.
pub type NewConstructor = (String, Vec<(String, Sort)>);

#[derive(Clone, Default)]
struct Datatype {
    constructors: Box<[Constructor]>,
    /// The constructor of the default value. It leads to an end, unlike some of the others.
    first: usize,
    /// Whether values can have others of the same sort in them.
    is_recursive: bool,
    /// What [`Terms::depth`] says about it.
    depth: usize,
}

/// All datatypes of a store.
#[derive(Clone, Default)]
pub(crate) struct Datatypes {
    datatypes: FxHashMap<Sort, Datatype>,
    roles: FxHashMap<Function, Role>,
    /// Those that nobody has looked at as a whole yet.
    unfinished: Vec<Sort>,
}

impl Terms {
    /// A new sort for a datatype. It differs from all others, even from one with its name.
    /// [`Terms::set_constructors`] says what its values are.
    pub fn new_datatype(&mut self, name: &str, args: &[Sort]) -> Sort {
        let number = self.datatypes.datatypes.len() as u32;
        let sort =
            self.sorts.add(SortKind::Datatype { name: name.into(), args: args.into(), number });
        self.datatypes.datatypes.insert(sort, Datatype::default());
        self.datatypes.unfinished.push(sort);
        sort
    }

    /// Say how the values of a datatype are built.
    pub fn set_constructors(&mut self, sort: Sort, constructors: &[NewConstructor]) {
        let new = constructors.iter().enumerate();
        let new = new.map(|(place, one)| self.new_constructor(sort, place, one)).collect();
        self.datatype_mut(sort).constructors = new;
    }

    fn new_constructor(
        &mut self,
        sort: Sort,
        place: usize,
        (name, fields): &NewConstructor,
    ) -> Constructor {
        let params: Vec<Sort> = fields.iter().map(|&(_, sort)| sort).collect();
        let function = self.add_with_role(name, &params, sort, Role::Constructor(place));
        let mut new = Vec::new();
        for (number, (name, result)) in fields.iter().enumerate() {
            new.push(self.add_with_role(name, &[sort], *result, Role::Field(place, number)));
        }
        let tester = self.add_with_role(name, &[sort], Sort::BOOL, Role::Tester(place));
        Constructor { function, fields: new.into(), tester }
    }

    fn add_with_role(&mut self, name: &str, params: &[Sort], result: Sort, role: Role) -> Function {
        let signature = Signature { name: name.into(), params: params.into(), result };
        let function = self.add_function(signature);
        self.datatypes.roles.insert(function, role);
        function
    }

    /// Look at the new datatypes, after all of them have their constructors. An error says why
    /// they can't be used.
    ///
    /// While others still wait for their constructors, nothing can be said.
    pub fn finish_datatypes(&mut self) -> Result<(), String> {
        if self.datatypes.unfinished.iter().any(|&sort| self.constructors(sort).is_empty()) {
            return Ok(());
        }
        let new = std::mem::take(&mut self.datatypes.unfinished);
        for &sort in &new {
            if self.is_inside_of_array(sort) {
                let sort = self.show_sort(sort);
                return Err(format!("the datatype {sort} with arrays of itself isn't supported"));
            }
            if self.holds_floats(sort) {
                let sort = self.show_sort(sort);
                return Err(format!(
                    "the datatype {sort} with floating-point numbers in it isn't supported"
                ));
            }
            let is_recursive = self.leads_to(self.field_sorts(sort), sort);
            self.datatype_mut(sort).is_recursive = is_recursive;
        }
        self.find_depths(&new);
        let mut open = new;
        while !open.is_empty() {
            let known: Vec<Option<usize>> =
                open.iter().map(|&sort| self.first_with_values(sort, &open)).collect();
            if known.iter().all(Option::is_none) {
                return Err(format!("the datatype {} has no values", self.show_sort(open[0])));
            }
            let mut left = Vec::new();
            for (sort, first) in open.into_iter().zip(known) {
                match first {
                    Some(first) => self.datatype_mut(sort).first = first,
                    None => left.push(sort),
                }
            }
            open = left;
        }
        Ok(())
    }

    /// Give up on new datatypes that turned out to be wrong.
    pub fn forget_unfinished_datatypes(&mut self) {
        self.datatypes.unfinished.clear();
    }

    /// How the names from [`Terms::open_field_name`] start.
    pub const OPEN_FIELD: &str = "@field.";

    /// How a model calls what a field gives for the values of other constructors.
    pub fn open_field_name(&self, term: Term) -> Option<String> {
        let function = self.function(term)?;
        matches!(self.role(function), Some(Role::Field(..))).then(|| self.field_name(function))
    }

    /// The same for the field itself.
    pub fn field_name(&self, field: Function) -> String {
        let Signature { name, params, .. } = self.signature(field);
        match self.sort_kind(params[0]) {
            // Fields of the same datatype for other arguments have the same name.
            SortKind::Datatype { args, .. } if !args.is_empty() => {
                format!("{}{name} {}", Terms::OPEN_FIELD, self.show_sort(params[0]))
            }
            _ => format!("{}{name}", Terms::OPEN_FIELD),
        }
    }

    fn datatype_mut(&mut self, sort: Sort) -> &mut Datatype {
        self.datatypes.datatypes.get_mut(&sort).expect("it is a datatype")
    }

    /// Give a new datatype the same nature as one of another store has.
    pub(crate) fn finish_like(&mut self, sort: Sort, from: &Terms, original: Sort) {
        let Datatype { first, is_recursive, depth, .. } = from.datatypes.datatypes[&original];
        let datatype = self.datatype_mut(sort);
        (datatype.first, datatype.is_recursive, datatype.depth) = (first, is_recursive, depth);
        self.datatypes.unfinished.retain(|&other| other != sort);
    }

    /// The first constructor whose arguments all have values, if these sorts may have none.
    fn first_with_values(&self, sort: Sort, open: &[Sort]) -> Option<usize> {
        self.constructors(sort).iter().position(|constructor| {
            let params = &self.signature(constructor.function).params;
            params.iter().all(|&param| !open.contains(&self.innermost(param)))
        })
    }

    /// The sort of the elements of the innermost arrays, or the sort itself.
    fn innermost(&self, mut sort: Sort) -> Sort {
        while let SortKind::Array { element, .. } = *self.sort_kind(sort) {
            sort = element;
        }
        sort
    }

    /// The sorts of all fields of a datatype.
    fn field_sorts(&self, sort: Sort) -> Vec<Sort> {
        let params = |one: &Constructor| self.signature(one.function).params.to_vec();
        self.constructors(sort).iter().flat_map(params).collect()
    }

    /// Whether values of one of these sorts can have values of another one in them.
    fn leads_to(&self, from: Vec<Sort>, sort: Sort) -> bool {
        let (mut open, mut seen) = (from, FxHashSet::default());
        while let Some(next) = open.pop() {
            if next == sort {
                return true;
            }
            if !seen.insert(next) {
                continue;
            }
            match *self.sort_kind(next) {
                SortKind::Array { index, element } => open.extend([index, element]),
                _ => open.extend(self.field_sorts(next)),
            }
        }
        false
    }

    /// How many arrays are inside of each other in the values of a sort.
    pub fn depth(&self, sort: Sort) -> usize {
        match *self.sort_kind(sort) {
            SortKind::Array { index, element } => 1 + self.depth(index).max(self.depth(element)),
            SortKind::Datatype { .. } => self.datatypes.datatypes[&sort].depth,
            _ => 0,
        }
    }

    fn find_depths(&mut self, new: &[Sort]) {
        let mut sorts: Vec<(Sort, Vec<Sort>)> =
            new.iter().map(|&sort| (sort, self.sorts_inside(sort))).collect();
        // Whatever a datatype is made of has fewer sorts inside, so its depth is known first. Those
        // that are made of each other have the same ones, and the first of them finds all arrays.
        sorts.sort_by_key(|(_, inside)| inside.len());
        for (sort, inside) in sorts {
            let depths = inside.into_iter().map(|one| self.depth(one));
            self.datatype_mut(sort).depth = depths.max().unwrap_or(0);
        }
    }

    /// Whether a datatype has arrays in it that lead back to it.
    fn is_inside_of_array(&self, sort: Sort) -> bool {
        let fields = self.field_sorts(sort).into_iter();
        let mut arrays =
            fields.filter(|&sort| matches!(self.sort_kind(sort), SortKind::Array { .. }));
        arrays.any(|array| self.leads_to(vec![array], sort))
    }

    /// Whether a field of a datatype is a floating-point number, a way to round, or an array of
    /// these. The fields of other datatypes were looked at when those were new.
    fn holds_floats(&self, sort: Sort) -> bool {
        let mut open = self.field_sorts(sort);
        while let Some(next) = open.pop() {
            match *self.sort_kind(next) {
                SortKind::Float(_) | SortKind::Rounding => return true,
                SortKind::Array { index, element } => open.extend([index, element]),
                _ => {}
            }
        }
        false
    }

    /// The constructors of a datatype. Other sorts have none.
    pub fn constructors(&self, sort: Sort) -> &[Constructor] {
        self.datatypes.datatypes.get(&sort).map_or(&[], |datatype| &datatype.constructors)
    }

    /// Whether anybody has asked for a datatype.
    pub fn has_datatypes(&self) -> bool {
        !self.datatypes.datatypes.is_empty()
    }

    /// What a function has to do with a datatype.
    pub fn role(&self, function: Function) -> Option<Role> {
        self.datatypes.roles.get(&function).copied()
    }

    /// Whether a datatype says what a function gives, so that a model has nothing to choose. What
    /// a field of the wrong constructor gives is open.
    pub fn is_defined(&self, function: Function) -> bool {
        matches!(self.role(function), Some(Role::Constructor(_) | Role::Tester(_)))
    }

    /// What the function that a term applies has to do with a datatype.
    pub fn role_of(&self, term: Term) -> Option<Role> {
        self.function(term).and_then(|function| self.role(function))
    }

    /// Whether nothing but names tells the values of a sort apart, as far as the congruence
    /// closure knows.
    pub fn has_classes(&self, sort: Sort) -> bool {
        matches!(self.sort_kind(sort), SortKind::Uninterpreted { .. } | SortKind::Datatype { .. })
    }

    /// Whether a datatype's values can have others of the same sort in them.
    pub(crate) fn is_recursive(&self, sort: Sort) -> bool {
        self.datatypes.datatypes[&sort].is_recursive
    }

    /// The default value of a datatype.
    pub(crate) fn default_data(&self, sort: Sort) -> Value {
        let first = self.datatypes.datatypes[&sort].first;
        let params = &self.signature(self.constructors(sort)[first].function).params;
        let args = params.iter().map(|&param| default_value(self, param)).collect();
        Value::Data(first as u32, args)
    }

    /// Different values of a sort, as many as asked for, or all if there are fewer. Each element
    /// of an uninterpreted sort counts, since a model can have as many as it needs.
    pub fn some_values(&self, sort: Sort, most: usize) -> Vec<Value> {
        let mut datatypes = self.sorts_inside(sort);
        datatypes.retain(|&sort| !self.constructors(sort).is_empty());
        let mut known: FxHashMap<Sort, Vec<Value>> =
            datatypes.iter().map(|&sort| (sort, Vec::new())).collect();
        // Each round has values that are made of those of the last one. Where there are enough, more
        // rounds would only make them larger.
        loop {
            let short = datatypes.iter().filter(|&sort| known[sort].len() < most);
            let round = short.map(|&sort| (sort, self.built_from(sort, &known, most)));
            let new: FxHashMap<Sort, Vec<Value>> = round.collect();
            if new.iter().all(|(sort, values)| known[sort].len() == values.len()) {
                break;
            }
            known.extend(new);
        }
        self.values_with(sort, &known, most)
    }

    /// A sort, and those of all values that its own ones can have in them.
    pub fn sorts_inside(&self, sort: Sort) -> Vec<Sort> {
        let (mut open, mut seen, mut found) = (vec![sort], FxHashSet::default(), Vec::new());
        while let Some(next) = open.pop() {
            if !seen.insert(next) {
                continue;
            }
            found.push(next);
            match *self.sort_kind(next) {
                SortKind::Array { index, element } => open.extend([index, element]),
                _ => open.extend(self.field_sorts(next)),
            }
        }
        found
    }

    /// Whether values of this sort have to do with elements of an uninterpreted one.
    pub fn has_elements(&self, sort: Sort) -> bool {
        let is_uninterpreted =
            |&sort: &Sort| matches!(self.sort_kind(sort), SortKind::Uninterpreted { .. });
        self.sorts_inside(sort).iter().any(is_uninterpreted)
    }

    /// The term that always has a value of this sort. There is none if elements of an
    /// uninterpreted sort are in it.
    pub fn value_term(&mut self, sort: Sort, value: &Value) -> Option<Term> {
        match value {
            Value::Bool(value) => Some(self.bool(*value)),
            Value::Bits(bits) => Some(self.bits(bits)),
            Value::Number(number) => Some(self.number(sort, number)),
            Value::Float(float) => Some(self.float(float)),
            Value::Rounding(mode) => Some(self.rounding(*mode)),
            Value::Element(_) => None,
            Value::Array(array) => self.array_term(sort, array),
            Value::Data(place, args) => {
                let function = self.constructors(sort)[*place as usize].function;
                let params = self.signature(function).params.clone();
                let args =
                    params.iter().zip(&**args).map(|(&sort, arg)| self.value_term(sort, arg));
                let args = args.collect::<Option<Vec<Term>>>()?;
                self.apply(function, &args).ok()
            }
        }
    }

    fn array_term(&mut self, sort: Sort, array: &ArrayValue) -> Option<Term> {
        let SortKind::Array { index, element } = *self.sort_kind(sort) else { return None };
        let default = self.value_term(element, &array.default)?;
        let mut result = self.make_indexed(Op::ConstArray, &[sort.index()], &[default]);
        for (place, value) in &array.entries {
            let args = [result, self.value_term(index, place)?, self.value_term(element, value)?];
            result = self.make(Op::Store, &args);
        }
        Some(result)
    }

    /// Values of a datatype whose arguments are all among the known ones.
    fn built_from(
        &self,
        sort: Sort,
        known: &FxHashMap<Sort, Vec<Value>>,
        most: usize,
    ) -> Vec<Value> {
        let mut found = Vec::new();
        for (place, constructor) in self.constructors(sort).iter().enumerate() {
            let params = &self.signature(constructor.function).params;
            let args = params.iter().map(|&param| self.values_with(param, known, most));
            let args: Vec<Vec<Value>> = args.collect();
            let missing = most - found.len();
            found.extend(
                combinations(&args, missing)
                    .into_iter()
                    .map(|args| Value::Data(place as u32, args.into())),
            );
        }
        found
    }

    /// Values of any sort, if the datatypes have these.
    fn values_with(
        &self,
        sort: Sort,
        known: &FxHashMap<Sort, Vec<Value>>,
        most: usize,
    ) -> Vec<Value> {
        match *self.sort_kind(sort) {
            SortKind::Datatype { .. } => known[&sort].clone(),
            SortKind::Int | SortKind::Real => {
                (0..most as i64).map(|number| Value::Number(number.into())).collect()
            }
            SortKind::Uninterpreted { .. } => (0..most as u32).map(Value::Element).collect(),
            SortKind::BitVec(width) => {
                let count = if width < 32 { most.min(1 << width) } else { most };
                (0..count as u64).map(|bits| Value::Bits(Bits::new(width, bits))).collect()
            }
            SortKind::Array { index, element } => {
                let elements = self.values_with(element, known, most);
                let places = self.values_with(index, known, most);
                self.some_arrays(sort, &places, &elements, most)
            }
            _ => {
                let mut all = small_sort(self, sort, usize::MAX >> 8).unwrap_or_default();
                all.truncate(most);
                all
            }
        }
    }

    /// Arrays with the same element everywhere, then those with another one at one place, and
    /// then all others if that isn't enough.
    fn some_arrays(
        &self,
        sort: Sort,
        places: &[Value],
        elements: &[Value],
        most: usize,
    ) -> Vec<Value> {
        let constants = elements.iter().map(|element| ArrayValue::constant(element.clone()));
        let others = elements.iter().skip(1).flat_map(|element| {
            let array = ArrayValue::constant(elements[0].clone());
            places.iter().map(move |place| array.store(place.clone(), element.clone()))
        });
        let all = iter::once_with(|| self.all_arrays(sort, places, elements, most)).flatten();
        let (mut seen, mut found) = (FxHashSet::default(), Vec::new());
        for array in constants.chain(others).chain(all) {
            if found.len() == most {
                break;
            }
            let array = Value::Array(Arc::new(array.canonical(self, sort)));
            found.extend(seen.insert(array.clone()).then_some(array));
        }
        found
    }

    /// All arrays with these elements, up to this many, if there are no places but these. With
    /// more places than are wanted, one other element is enough to have as many arrays.
    fn all_arrays(
        &self,
        sort: Sort,
        places: &[Value],
        elements: &[Value],
        most: usize,
    ) -> Vec<ArrayValue> {
        let SortKind::Array { index, .. } = *self.sort_kind(sort) else { return Vec::new() };
        if num_values(self, index) != Some(places.len().into()) {
            return Vec::new();
        }
        let choices = combinations(&vec![elements.to_vec(); places.len()], most).into_iter();
        let entries = choices.map(|choice| places.iter().cloned().zip(choice).collect());
        entries.map(|entries| ArrayValue { entries, default: elements[0].clone() }).collect()
    }
}

/// All ways to choose one value from each list, up to this many.
pub fn combinations(lists: &[Vec<Value>], most: usize) -> Vec<Vec<Value>> {
    let count = lists.iter().try_fold(1usize, |count, list| count.checked_mul(list.len()));
    let choose = |mut number: usize| {
        let one = |list: &Vec<Value>| {
            let value = list[number % list.len()].clone();
            number /= list.len();
            value
        };
        lists.iter().map(one).collect()
    };
    (0..count.unwrap_or(usize::MAX).min(most)).map(choose).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::Evaluator;
    use crate::model::{Model, values_equal};

    fn field(name: &str, sort: Sort) -> (String, Sort) {
        (name.to_string(), sort)
    }

    /// Lists of whole numbers.
    fn list(terms: &mut Terms) -> Sort {
        let list = terms.new_datatype("List", &[]);
        let cons = vec![field("head", Sort::INT), field("tail", list)];
        terms.set_constructors(list, &[("cons".into(), cons), ("nil".into(), vec![])]);
        terms.finish_datatypes().unwrap();
        list
    }

    /// A datatype with a constructor for each of these lists of sorts.
    fn data(terms: &mut Terms, constructors: &[&[Sort]]) -> (Sort, Result<(), String>) {
        let sort = terms.new_datatype("D", &[]);
        let fields = |sorts: &&[Sort]| sorts.iter().map(|&sort| field("f", sort)).collect();
        let all: Vec<NewConstructor> =
            constructors.iter().map(|sorts| ("c".to_string(), fields(sorts))).collect();
        terms.set_constructors(sort, &all);
        (sort, terms.finish_datatypes())
    }

    fn cons_and_nil(terms: &mut Terms) -> [Constructor; 2] {
        let sort = list(terms);
        [0, 1].map(|place| terms.constructors(sort)[place].clone())
    }

    /// An array from bytes to lists, with elements for two places.
    #[test]
    fn a_value_is_that_of_its_term() {
        let mut terms = Terms::new();
        let (list, byte) = (list(&mut terms), terms.bit_vec_sort(8));
        let nil = Value::Data(1, [].into());
        let one = |number: i64| Value::Data(0, [Value::Number(number.into()), nil.clone()].into());
        let array = ArrayValue::constant(one(5))
            .store(Value::Bits(Bits::new(8, 3)), one(4))
            .store(Value::Bits(Bits::new(8, 9)), nil.clone());
        let (sort, value) = (terms.array_sort(byte, list), Value::Array(array.into()));
        let term = terms.value_term(sort, &value).unwrap();
        assert_eq!((terms.sort(term), terms.op(term)), (sort, Op::Store));
        assert_eq!(Evaluator::new(&terms, &Model::default()).value(term), value);
        let set = terms.uninterpreted_sort("Set", &[]);
        assert_eq!(terms.value_term(set, &Value::Element(0)), None);
    }

    /// The elements are fields, a place in an array, what is there, and what is everywhere else.
    /// The highest number is neither the first one nor the last.
    #[test]
    fn a_model_has_room_for_every_element_in_a_value() {
        use Value::Element;
        let mut terms = Terms::new();
        let sorts = ["U", "V", "W"].map(|name| terms.uninterpreted_sort(name, &[]));
        let row = terms.array_sort(sorts[1], sorts[2]);
        let (sort, finished) = data(&mut terms, &[&[sorts[0], sorts[0], row, sorts[0]]]);
        assert_eq!(finished, Ok(()));
        let array = ArrayValue::constant(Element(2)).store(Element(5), Element(1));
        let fields = [Element(3), Element(4), Value::Array(array.into()), Element(3)];
        let mut model = Model::default();
        model.make_room(&terms, sort, &Value::Data(0, fields.into()));
        assert_eq!(sorts.map(|sort| model.size(sort)), [5, 6, 3]);
    }

    fn height(value: &Value) -> usize {
        let Value::Data(_, args) = value else { return 0 };
        1 + args.iter().map(height).max().unwrap_or(0)
    }

    /// There is one more number after each round. If trees were made again too, each would have
    /// one of the last ones in it.
    #[test]
    fn values_stay_small_once_there_are_enough() {
        let mut terms = Terms::new();
        let [number, tree] = ["Number", "Tree"].map(|name| terms.new_datatype(name, &[]));
        let next = vec![field("before", number)];
        terms.set_constructors(number, &[("zero".into(), vec![]), ("next".into(), next)]);
        let node = vec![field("left", tree), field("right", tree), field("size", number)];
        terms.set_constructors(tree, &[("leaf".into(), vec![]), ("node".into(), node)]);
        terms.finish_datatypes().unwrap();
        let values = terms.some_values(tree, 64);
        assert_eq!(values.iter().collect::<FxHashSet<&Value>>().len(), 64);
        let highest = values.iter().map(height).max().unwrap();
        assert!(highest < 8, "one has {highest} others inside of each other");
    }

    #[test]
    fn fields_give_back_what_was_put_in() {
        let mut terms = Terms::new();
        let [cons, nil] = cons_and_nil(&mut terms);
        let empty = terms.apply(nil.function, &[]).unwrap();
        let mut one = terms.number(Sort::INT, &7.into());
        one = terms.apply(cons.function, &[one, empty]).unwrap();
        let nothing = Value::Data(1, [].into());
        assert_eq!(default_value(&terms, terms.sort(empty)), nothing);
        // Nobody says what the first element of an empty list is, only the model does.
        let mut model = Model::default();
        model.set(&terms, cons.fields[0], vec![nothing.clone()], Value::Number(3.into()));
        for (function, term, result) in [
            (cons.fields[0], one, Value::Number(7.into())),
            (cons.fields[1], one, nothing),
            (cons.fields[0], empty, Value::Number(3.into())),
            (cons.tester, one, Value::Bool(true)),
            (cons.tester, empty, Value::Bool(false)),
            (nil.tester, one, Value::Bool(false)),
            (nil.tester, empty, Value::Bool(true)),
        ] {
            let term = terms.apply(function, &[term]).unwrap();
            assert_eq!(Evaluator::new(&terms, &model).value(term), result);
        }
    }

    #[test]
    fn datatypes_need_values() {
        let mut terms = Terms::new();
        let lonely = terms.new_datatype("Stream", &[]);
        terms.set_constructors(lonely, &[("next".into(), vec![field("rest", lonely)])]);
        assert_eq!(terms.finish_datatypes(), Err("the datatype Stream has no values".into()));
        let inside = terms.new_datatype("Tree", &[]);
        let children = terms.array_sort(Sort::INT, inside);
        let all = [("leaf".into(), vec![]), ("node".into(), vec![field("children", children)])];
        terms.set_constructors(inside, &all);
        assert!(terms.finish_datatypes().unwrap_err().contains("arrays of itself"));
    }

    #[test]
    fn values_are_different_and_as_many_as_there_are() {
        let mut terms = Terms::new();
        let two = terms.bit_vec_sort(1);
        let sorts = [
            (list(&mut terms), 50),
            (data(&mut terms, &[&[], &[], &[]]).0, 3),
            (data(&mut terms, &[&[Sort::BOOL, two], &[], &[two]]).0, 7),
            (data(&mut terms, &[&[Sort::BOOL, Sort::REAL]]).0, 50),
        ];
        for (sort, expected) in sorts {
            let values = terms.some_values(sort, 50);
            assert_eq!(values.len(), expected);
            for (place, a) in values.iter().enumerate() {
                assert!(values[..place].iter().all(|b| !values_equal(&terms, sort, a, b)));
            }
        }
    }

    /// What a write to any of these arrays leads to is one of them again.
    fn check_writes(terms: &Terms, sort: Sort, all: &[Value], index: Sort, element: Sort) {
        let (places, elements) = (terms.some_values(index, 99), terms.some_values(element, 99));
        for (array, place) in all.iter().flat_map(|one| places.iter().map(move |at| (one, at))) {
            for element in &elements {
                let new = array.as_array().store(place.clone(), element.clone());
                let new = Value::Array(Arc::new(new.canonical(terms, sort)));
                assert_eq!(new.as_array().select(place), element);
                assert!(all.contains(&new), "{new:?} has another form");
            }
        }
    }

    #[test]
    fn equal_arrays_have_one_form() {
        let mut terms = Terms::new();
        let [unit, color] = [1, 3].map(|count| data(&mut terms, &vec![&[][..]; count]).0);
        let row = terms.array_sort(Sort::BOOL, Sort::BOOL);
        let colors = terms.array_sort(Sort::BOOL, color);
        for (index, element, count) in [
            (color, Sort::BOOL, 8),
            (row, Sort::BOOL, 16),
            (row, color, 81),
            (color, row, 64),
            (colors, Sort::BOOL, 512),
            (row, colors, 6561),
            (Sort::INT, unit, 1),
        ] {
            let sort = terms.array_sort(index, element);
            assert_eq!(num_values(&terms, sort), Some(count.into()));
            let all = terms.some_values(sort, 10_000);
            assert_eq!(all.iter().collect::<FxHashSet<&Value>>().len(), count);
            if count < 1000 && index != Sort::INT {
                check_writes(&terms, sort, &all, index, element);
            }
        }
    }

    #[test]
    fn arrays_inside_of_each_other_are_counted() {
        let mut terms = Terms::new();
        let numbers = list(&mut terms);
        let array = terms.array_sort(Sort::INT, numbers);
        let [shelf, forest, tree, bag] =
            ["Shelf", "Forest", "Tree", "Bag"].map(|name| terms.new_datatype(name, &[]));
        // All four are declared together, and each one before those that it is made of.
        let row = terms.array_sort(Sort::INT, bag);
        terms.set_constructors(shelf, &[("shelf".into(), vec![field("bags", row)])]);
        let bags = terms.array_sort(tree, array);
        terms.set_constructors(bag, &[("bag".into(), vec![field("trees", bags)])]);
        let some = vec![field("first", tree), field("rest", forest)];
        terms.set_constructors(forest, &[("none".into(), vec![]), ("some".into(), some)]);
        terms.set_constructors(tree, &[("node".into(), vec![field("children", forest)])]);
        terms.finish_datatypes().unwrap();
        assert_eq!(
            [Sort::INT, numbers, array, forest, tree, bags, bag, row, shelf]
                .map(|sort| terms.depth(sort)),
            [0, 0, 1, 0, 0, 2, 2, 3, 3]
        );
    }
}
