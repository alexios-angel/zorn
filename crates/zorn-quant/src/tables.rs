//! Putting a model into a formula.

use std::collections::BTreeMap;
use std::rc::Rc;

use rustc_hash::{FxHashMap, FxHashSet};
use zorn_term::{Bits, Function, Model, Op, Rational, Role, Sort, SortKind, Term, Terms, Value};

/// Formulas with a model's functions put in: each application becomes a choice between the
/// results that the model has. Elements of an uninterpreted sort become numbers of a few bits.
/// So the result has no functions any more, and nothing but its variables is unknown.
pub struct Tables<'a> {
    model: &'a Model,
    functions: FxHashMap<Function, Rc<Table>>,
}

/// The results of a function with the arguments that give them, and the result for all others.
struct Table {
    results: Vec<(Term, Vec<Vec<Term>>)>,
    default: Term,
}

/// Brings a new term into its simplest form.
type Simplify<'a> = dyn FnMut(&mut Terms, Term) -> Term + 'a;

impl<'a> Tables<'a> {
    /// The tables of this model.
    pub fn new(model: &'a Model) -> Tables<'a> {
        Tables { model, functions: FxHashMap::default() }
    }

    /// Put the model into a formula, and these terms in place of some others. An error names
    /// what isn't supported.
    pub fn put_in(
        &mut self,
        terms: &mut Terms,
        root: Term,
        others: &[(Term, Term)],
        simplify: &mut Simplify<'_>,
    ) -> Result<Term, String> {
        let mut results: FxHashMap<Term, Term> = others.iter().copied().collect();
        let (mut order, mut seen) = (Vec::new(), FxHashSet::default());
        let is_new = |term| !results.contains_key(&term) && seen.insert(term);
        terms.visit_all(&[root], is_new, |term| order.push(term));
        for term in order {
            let args: Vec<Term> = terms.args(term).iter().map(|arg| results[arg]).collect();
            let new = self.translate(terms, term, &args)?;
            results.insert(term, simplify(terms, new));
        }
        Ok(results[&root])
    }

    fn translate(&mut self, terms: &mut Terms, term: Term, args: &[Term]) -> Result<Term, String> {
        match terms.op(term) {
            Op::Apply => {
                let function = terms.function(term).expect("an application has a function");
                match terms.role(function) {
                    None => Ok(self.table(terms, function)?.apply(terms, args)),
                    Some(Role::Field(place, _)) => self.field(terms, function, place, args),
                    Some(_) => terms.apply(function, args),
                }
            }
            Op::Var => {
                let sort = self.sort(terms, terms.sort(term))?;
                let name = terms.variable_name(term).to_string();
                let name = terms.declare(&name, &[], sort);
                Ok(terms.make_indexed(Op::Var, &[terms.param(term, 0), name.index()], &[]))
            }
            Op::Forall | Op::Exists => self.quantifier(terms, term, args),
            Op::ConstArray => {
                let sort = self.sort(terms, terms.sort(term))?;
                Ok(terms.make_indexed(Op::ConstArray, &[sort.index()], args))
            }
            Op::Eq | Op::Distinct
                if has_elements_as_places(terms, terms.sort(terms.args(term)[0])) =>
            {
                Err("a quantifier with an equation between arrays whose indices are of an \
                     uninterpreted sort"
                    .into())
            }
            Op::Div | Op::IntDiv | Op::Mod => self.divide(terms, terms.op(term), args),
            _ if args.is_empty() => Ok(term),
            // Not all sorts are still the same.
            op => {
                let params: Vec<u32> = terms.params(term).collect();
                terms.add(op, &params, args)
            }
        }
    }

    /// A field of a datatype, with what the model says about values of other constructors.
    fn field(
        &mut self,
        terms: &mut Terms,
        field: Function,
        place: usize,
        args: &[Term],
    ) -> Result<Term, String> {
        self.sort(terms, terms.sort(args[0]))?;
        let tester = terms.constructors(terms.sort(args[0]))[place].tester;
        let has_field = terms.apply(tester, args)?;
        let own = terms.apply(field, args)?;
        let otherwise = self.table(terms, field)?.apply(terms, args);
        Ok(terms.make(Op::Ite, &[has_field, own, otherwise]))
    }

    /// A division, with what the model says about the divisor zero.
    fn divide(&mut self, terms: &mut Terms, op: Op, args: &[Term]) -> Result<Term, String> {
        let zero = terms.number(terms.sort(args[0]), &Rational::ZERO);
        let mut result = args[0];
        for &by in &args[1..] {
            let mut quotient = terms.make(op, &[result, by]);
            if terms.op(by) != Op::NumValue || by == zero {
                let by_zero = terms.by_zero(op);
                let otherwise = self.table(terms, by_zero)?.apply(terms, &[result]);
                let is_zero = terms.make(Op::Eq, &[by, zero]);
                quotient = terms.make(Op::Ite, &[is_zero, otherwise, quotient]);
            }
            result = quotient;
        }
        Ok(result)
    }

    /// A quantifier whose variables may have more values now than there are elements.
    fn quantifier(&self, terms: &mut Terms, term: Term, args: &[Term]) -> Result<Term, String> {
        let count = terms.param(term, 0);
        let vars = terms.quantifier(term).0.to_vec();
        let mut args = args[..=count as usize].to_vec();
        let mut limits = Vec::new();
        for (&var, &new) in vars.iter().zip(&args) {
            limits.extend(self.limit(terms, terms.sort(var), new)?);
        }
        if !limits.is_empty() {
            let limits = terms.make(Op::And, &limits);
            let op = if terms.op(term) == Op::Forall { Op::Implies } else { Op::And };
            let body = args.pop().expect("there is a body");
            args.push(terms.make(op, &[limits, body]));
        }
        Ok(terms.make_indexed(terms.op(term), &[count], &args))
    }

    /// The formula that says that a term is one of the elements of its original sort. Nothing,
    /// if it has to be one anyway.
    pub fn limit(&self, terms: &mut Terms, sort: Sort, term: Term) -> Result<Option<Term>, String> {
        match *terms.sort_kind(sort) {
            SortKind::Uninterpreted { .. } => {
                let (width, size) = (terms.width(term), self.model.size(sort));
                let last = terms.bits(&Bits::new(width, u64::from(size) - 1));
                Ok(Some(terms.make(Op::BvUle, &[term, last])))
            }
            SortKind::Array { .. } if terms.has_elements(sort) => {
                Err("a quantifier over arrays with elements of an uninterpreted sort".into())
            }
            _ => Ok(None),
        }
    }

    /// The sort of the terms that take the place of those of this sort.
    pub fn sort(&self, terms: &mut Terms, sort: Sort) -> Result<Sort, String> {
        match *terms.sort_kind(sort) {
            SortKind::Uninterpreted { .. } => {
                let last = self.model.size(sort) - 1;
                Ok(terms.bit_vec_sort((u32::BITS - last.leading_zeros()).max(1)))
            }
            SortKind::Array { index, element } => {
                let (index, element) = (self.sort(terms, index)?, self.sort(terms, element)?);
                Ok(terms.array_sort(index, element))
            }
            SortKind::Rounding | SortKind::Float(_) => {
                Err("a quantifier about floating-point numbers".into())
            }
            SortKind::Datatype { .. } if terms.has_elements(sort) => {
                Err("a quantifier over datatypes with elements of an uninterpreted sort".into())
            }
            _ => Ok(sort),
        }
    }

    /// The term for a value of this original sort.
    pub fn value(&self, terms: &mut Terms, sort: Sort, value: &Value) -> Result<Term, String> {
        let new = self.sort(terms, sort)?;
        Ok(match (value, terms.sort_kind(sort).clone()) {
            (Value::Bool(value), _) => terms.bool(*value),
            (Value::Bits(bits), _) => terms.bits(bits),
            (Value::Number(number), _) => terms.number(sort, number),
            (&Value::Element(number), _) => {
                let sort = terms.sort_kind(new);
                let SortKind::BitVec(width) = *sort else { unreachable!("elements are numbers") };
                terms.bits(&Bits::new(width, number.into()))
            }
            (Value::Array(array), SortKind::Array { index, element }) => {
                let mut result = self.value(terms, element, &array.default)?;
                result = terms.make_indexed(Op::ConstArray, &[new.index()], &[result]);
                for (place, value) in &array.entries {
                    let place = self.value(terms, index, place)?;
                    let value = self.value(terms, element, value)?;
                    result = terms.make(Op::Store, &[result, place, value]);
                }
                result
            }
            (Value::Data(place, args), SortKind::Datatype { .. }) => {
                self.data(terms, terms.constructors(sort)[*place as usize].function, args)?
            }
            (value, _) => return Err(format!("a quantifier with a value such as {value:?}")),
        })
    }

    fn data(
        &self,
        terms: &mut Terms,
        constructor: Function,
        args: &[Value],
    ) -> Result<Term, String> {
        let args = self.args(terms, constructor, args)?;
        terms.apply(constructor, &args)
    }

    /// The terms for these arguments of a function.
    fn args(
        &self,
        terms: &mut Terms,
        function: Function,
        args: &[Value],
    ) -> Result<Vec<Term>, String> {
        let params = terms.signature(function).params.clone();
        params.iter().zip(args).map(|(&sort, arg)| self.value(terms, sort, arg)).collect()
    }

    fn table(&mut self, terms: &mut Terms, function: Function) -> Result<Rc<Table>, String> {
        if let Some(table) = self.functions.get(&function) {
            return Ok(Rc::clone(table));
        }
        let signature = terms.signature(function).clone();
        if signature.params.iter().any(|&sort| has_elements_as_places(terms, sort)) {
            return Err("a quantifier with a function of arrays whose indices are of an \
                        uninterpreted sort"
                .into());
        }
        let known = self.model.function(function).cloned();
        let default = match &known {
            Some(value) => value.default.clone(),
            None => zorn_term::default_value(terms, signature.result),
        };
        let mut results: BTreeMap<Value, Vec<Vec<Term>>> = BTreeMap::new();
        for (args, result) in known.into_iter().flat_map(|value| value.entries) {
            let args = self.args(terms, function, &args)?;
            if result != default || args.is_empty() {
                results.entry(result).or_default().push(args);
            }
        }
        let results = results
            .into_iter()
            .map(|(result, args)| Ok((self.value(terms, signature.result, &result)?, args)));
        let results = results.collect::<Result<Vec<_>, String>>()?;
        let default = self.value(terms, signature.result, &default)?;
        let table = Rc::new(Table { results, default });
        self.functions.insert(function, Rc::clone(&table));
        Ok(table)
    }
}

impl Table {
    /// The result for these arguments, as a choice between all that are possible.
    fn apply(&self, terms: &mut Terms, args: &[Term]) -> Term {
        let mut choice = self.default;
        for (result, places) in &self.results {
            let cases = places.iter().filter_map(|place| equal(terms, args, place));
            let cases: Vec<Vec<Term>> = cases.collect();
            if cases.iter().any(Vec::is_empty) {
                return *result;
            }
            if !cases.is_empty() {
                let cases = cases.iter().map(|equal| terms.make(Op::And, equal));
                let cases: Vec<Term> = cases.collect();
                let is_here = terms.make(Op::Or, &cases);
                choice = terms.make(Op::Ite, &[is_here, *result, choice]);
            }
        }
        choice
    }
}

/// The equations that say that these arguments are at this place of the table. None are left
/// if they are, and there is no way if two values differ.
fn equal(terms: &mut Terms, args: &[Term], place: &[Term]) -> Option<Vec<Term>> {
    let mut equations = Vec::new();
    for (&arg, &value) in args.iter().zip(place) {
        let is_value = matches!(terms.op(arg), Op::BvValue | Op::NumValue | Op::True | Op::False);
        if arg == value {
            continue;
        }
        if is_value {
            return None;
        }
        equations.push(terms.make(Op::Eq, &[arg, value]));
    }
    Some(equations)
}

/// Whether an array of this sort has elements of an uninterpreted sort as its places. As
/// numbers they are more, so two arrays could differ where there is no element.
pub fn has_elements_as_places(terms: &Terms, sort: Sort) -> bool {
    match *terms.sort_kind(sort) {
        SortKind::Array { index, element } => {
            terms.has_elements(index) || has_elements_as_places(terms, element)
        }
        _ => false,
    }
}
