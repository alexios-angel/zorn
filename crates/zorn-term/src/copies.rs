//! Copying terms from one store to another.

use rustc_hash::{FxHashMap, FxHashSet};

use crate::datatype::{Constructor, NewConstructor};
use crate::op::Op;
use crate::sort::{Sort, SortKind};
use crate::terms::{Function, Signature, Term, Terms};

/// Copies terms from one store to another one, and remembers the copies. So it has to get
/// the same two stores every time.
#[derive(Default)]
pub struct Copies {
    terms: FxHashMap<Term, Term>,
    functions: FxHashMap<Function, Function>,
    sorts: FxHashMap<Sort, Sort>,
}

impl Copies {
    /// The copy of a term.
    pub fn term(&mut self, from: &Terms, to: &mut Terms, root: Term) -> Term {
        let (mut order, mut seen) = (Vec::new(), FxHashSet::default());
        let is_new = |term| !self.terms.contains_key(&term) && seen.insert(term);
        from.visit_all(&[root], is_new, |term| order.push(term));
        for term in order {
            let params = self.params(from, to, term);
            let args: Vec<Term> = from.args(term).iter().map(|arg| self.terms[arg]).collect();
            let copy = match (from.bits_of(term), from.number_of(term)) {
                (Some(bits), _) => to.bits(&bits),
                (_, Some(number)) => to.number(from.sort(term), &number),
                _ => to.make_indexed(from.op(term), &params, &args),
            };
            self.terms.insert(term, copy);
        }
        self.terms[&root]
    }

    /// The numbers that belong to the operator, in the other store.
    fn params(&mut self, from: &Terms, to: &mut Terms, term: Term) -> Vec<u32> {
        match from.op(term) {
            Op::Apply => {
                let function = from.function(term).expect("an application has a function");
                vec![self.function(from, to, function).index()]
            }
            // The name of a variable isn't a function that anybody declared.
            Op::Var => {
                let sort = self.sort(from, to, from.sort(term));
                let name = to.declare(from.variable_name(term), &[], sort);
                vec![from.param(term, 0), name.index()]
            }
            Op::ConstArray => vec![self.sort(from, to, from.sort(term)).index()],
            _ => from.params(term).collect(),
        }
    }

    /// The copy of a function.
    pub fn function(&mut self, from: &Terms, to: &mut Terms, function: Function) -> Function {
        if let Some(&copy) = self.functions.get(&function) {
            return copy;
        }
        let signature = from.signature(function);
        let params: Vec<Sort> =
            signature.params.iter().map(|&sort| self.sort(from, to, sort)).collect();
        let result = self.sort(from, to, signature.result);
        // The functions of a datatype came with its sort.
        if let Some(&copy) = self.functions.get(&function) {
            return copy;
        }
        let declare = if from.is_fresh(function) { Terms::fresh_function } else { Terms::declare };
        let copy = declare(to, &signature.name, &params, result);
        self.functions.insert(function, copy);
        copy
    }

    /// All functions that were copied, each with its copy.
    pub fn functions(&self) -> impl Iterator<Item = (Function, Function)> {
        self.functions.iter().map(|(&function, &copy)| (function, copy))
    }

    /// All sorts that were copied, each with its copy.
    pub fn sorts(&self) -> impl Iterator<Item = (Sort, Sort)> {
        self.sorts.iter().map(|(&sort, &copy)| (sort, copy))
    }

    /// Copies in the other direction, in which each copied function and sort becomes its original
    /// again.
    pub fn reversed(&self) -> Copies {
        let functions = self.functions().map(|(function, copy)| (copy, function)).collect();
        let sorts = self.sorts().map(|(sort, copy)| (copy, sort)).collect();
        Copies { terms: FxHashMap::default(), functions, sorts }
    }

    fn sort(&mut self, from: &Terms, to: &mut Terms, sort: Sort) -> Sort {
        if let Some(&copy) = self.sorts.get(&sort) {
            return copy;
        }
        let copy = match from.sort_kind(sort) {
            SortKind::Bool | SortKind::Int | SortKind::Real | SortKind::Rounding => sort,
            SortKind::BitVec(width) => to.bit_vec_sort(*width),
            SortKind::Float(format) => to.float_sort(*format),
            SortKind::Array { index, element } => {
                let (index, element) = (self.sort(from, to, *index), self.sort(from, to, *element));
                to.array_sort(index, element)
            }
            SortKind::Uninterpreted { name, args } => {
                let args: Vec<Sort> = args.iter().map(|&arg| self.sort(from, to, arg)).collect();
                to.uninterpreted_sort(name, &args)
            }
            SortKind::Datatype { name, args, .. } => {
                let args: Vec<Sort> = args.iter().map(|&arg| self.sort(from, to, arg)).collect();
                let copy = to.new_datatype(name, &args);
                return self.datatype(from, to, sort, copy);
            }
        };
        self.sorts.insert(sort, copy);
        copy
    }

    /// Give the copy of a datatype its constructors. Their arguments can be of the same sort.
    fn datatype(&mut self, from: &Terms, to: &mut Terms, sort: Sort, copy: Sort) -> Sort {
        self.sorts.insert(sort, copy);
        let originals = from.constructors(sort);
        let mut constructors: Vec<NewConstructor> = Vec::new();
        for Constructor { function, fields, .. } in originals {
            let mut field = |&field: &Function| {
                let Signature { name, result, .. } = from.signature(field);
                (name.to_string(), self.sort(from, to, *result))
            };
            let fields = fields.iter().map(&mut field).collect();
            constructors.push((from.signature(*function).name.to_string(), fields));
        }
        to.set_constructors(copy, &constructors);
        to.finish_like(copy, from, sort);
        for (old, new) in originals.iter().zip(to.constructors(copy)) {
            self.functions.extend([(old.function, new.function), (old.tester, new.tester)]);
            self.functions.extend(old.fields.iter().copied().zip(new.fields.iter().copied()));
        }
        copy
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bits, Rational};

    /// The low bits of the name of an element of a memory.
    fn example(terms: &mut Terms) -> Term {
        let (byte, set) = (terms.bit_vec_sort(8), terms.uninterpreted_sort("Set", &[Sort::BOOL]));
        let memory = terms.array_sort(byte, set);
        let name = terms.declare("name", &[set], byte);
        let empty = terms.constant("empty", set);
        let zeros = terms.make_indexed(Op::ConstArray, &[memory.index()], &[empty]);
        let place = terms.bits(&Bits::new(8, 7));
        let element = terms.make(Op::Select, &[zeros, place]);
        let named = terms.apply(name, &[element]).unwrap();
        terms.make_indexed(Op::Extract, &[3, 0], &[named])
    }

    /// Two stores in which the numbers of sorts and functions differ.
    fn stores() -> (Terms, Terms) {
        let mut to = Terms::new();
        to.bit_vec_sort(3);
        to.constant("z", Sort::BOOL);
        (Terms::new(), to)
    }

    #[test]
    fn a_copy_says_the_same() {
        let (mut from, mut to) = stores();
        let original = example(&mut from);
        let mut copies = Copies::default();
        let copy = copies.term(&from, &mut to, original);
        assert_eq!(copies.term(&from, &mut to, original), copy);
        // It is what the other store calls by the same names.
        assert_eq!(example(&mut to), copy);
        let mut names: Vec<_> =
            copies.functions().map(|(_, copy)| &*to.signature(copy).name).collect();
        names.sort_unstable();
        assert_eq!(names, ["empty", "name"]);
    }

    #[test]
    fn functions_with_the_same_name_can_differ() {
        let (mut from, mut to) = stores();
        let declared = from.constant("x", Sort::INT);
        let [first, second] = [from.fresh("x", Sort::INT), from.fresh("x", Sort::INT)];
        let mut copies = Copies::default();
        let copied = [declared, first, second].map(|term| copies.term(&from, &mut to, term));
        assert_eq!(copied[0], to.constant("x", Sort::INT));
        assert!(copied[0] != copied[1] && copied[1] != copied[2] && copied[0] != copied[2]);
        // The way back leads to the originals.
        let mut back = copies.reversed();
        let originals = copied.map(|copy| back.term(&to, &mut from, copy));
        assert_eq!(originals, [declared, first, second]);
    }

    #[test]
    fn the_way_back_leads_to_the_same_datatype() {
        let (mut from, mut to) = stores();
        let sort = from.new_datatype("Tree", &[]);
        let node = ("node".to_string(), vec![("left".to_string(), sort)]);
        from.set_constructors(sort, &[("leaf".to_string(), Vec::new()), node]);
        from.finish_datatypes().unwrap();
        let tree = from.constant("t", sort);
        let left = from.constructors(sort)[1].fields[0];
        let original = from.apply(left, &[tree]).unwrap();
        let mut copies = Copies::default();
        let copy = copies.term(&from, &mut to, original);
        assert_eq!(copies.reversed().term(&to, &mut from, copy), original);
        // A new constant has only the sort in common with the copies.
        let copy = to.constant("u", to.sort(copy));
        let original = copies.reversed().term(&to, &mut from, copy);
        assert_eq!(from.sort(original), sort);
    }

    /// A model gives the arrays inside of a datatype their values before the datatype.
    #[test]
    fn a_copied_datatype_knows_its_arrays() {
        let (mut from, mut to) = (Terms::new(), Terms::new());
        let row = from.array_sort(Sort::INT, Sort::INT);
        let sort = from.new_datatype("Table", &[]);
        let rows = vec![("first".into(), row), ("others".into(), from.array_sort(row, row))];
        from.set_constructors(sort, &[("table".into(), rows)]);
        from.finish_datatypes().unwrap();
        let table = from.constant("t", sort);
        let copy = Copies::default().term(&from, &mut to, table);
        assert_eq!([from.depth(sort), to.depth(to.sort(copy))], [2, 2]);
    }

    #[test]
    fn a_number_keeps_its_value_and_its_sort() {
        let (mut from, mut to) = (Terms::new(), Terms::new());
        let third = from.number(Sort::REAL, &Rational::new(1.into(), 3.into()));
        let copy = Copies::default().term(&from, &mut to, third);
        assert_eq!(to.number_of(copy), from.number_of(third));
        assert_eq!(to.sort(copy), Sort::REAL);
    }
}
