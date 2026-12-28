//! The store of all terms.

use std::fmt;

use hashbrown::HashTable;
use hashbrown::hash_table::Entry;
use num_bigint::{BigInt, BigUint, Sign};
use rustc_hash::{FxHashMap, FxHashSet, FxHasher};

use crate::bits::Bits;
use crate::datatype::Datatypes;
use crate::float::Format;
use crate::op::Op;
use crate::rational::Rational;
use crate::sort::{Sort, SortKind, Sorts};

/// A term, as a number that only means something to one [`Terms`]. Equal terms
/// have equal numbers.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Term(u32);

impl Term {
    /// The term's number, for use as an index.
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// A declared function. A declared constant is a function without arguments.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Function(u32);

impl Function {
    /// The function's number, which is the parameter of `Op::Apply`.
    pub fn index(self) -> u32 {
        self.0
    }
}

/// The name and the sorts of a declared function.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Signature {
    /// The declared name.
    pub name: Box<str>,
    /// The sorts of the arguments.
    pub params: Box<[Sort]>,
    /// The sort of the result.
    pub result: Sort,
}

/// 16 bytes for each term. The parameters and arguments are in a list that all
/// nodes share, from `start` on: first the parameters, then the arguments.
#[derive(Clone, Copy)]
struct Node {
    op: Op,
    sort: Sort,
    start: u32,
    len: u32,
}

/// All terms, each one stored once. The store only grows.
#[derive(Clone, Default)]
pub struct Terms {
    nodes: Vec<Node>,
    /// Parameters are plain numbers, kept as terms so that arguments can be read
    /// without copying them.
    lists: Vec<Term>,
    table: HashTable<Term>,
    pub(crate) sorts: Sorts,
    pub(crate) datatypes: Datatypes,
    functions: Vec<Signature>,
    declared: FxHashMap<Signature, Function>,
    has_floats: bool,
    has_quantifiers: bool,
    joins_numbers: bool,
}

impl Terms {
    /// A store without terms.
    pub fn new() -> Terms {
        Terms::default()
    }

    /// A store in which `(- 1)` and `(/ 1.0 3.0)` are numbers, however they come about. That is how
    /// SMT-LIB writes such numbers, so a reader can't tell the difference.
    pub fn with_joined_numbers() -> Terms {
        Terms { joins_numbers: true, ..Terms::default() }
    }

    /// How many different terms there are.
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Whether there are no terms yet.
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Roughly how many bytes the store takes.
    pub fn bytes(&self) -> usize {
        self.nodes.capacity() * size_of::<Node>()
            + self.lists.capacity() * size_of::<Term>()
            + self.table.capacity() * (size_of::<Term>() + 1)
    }

    /// The operator of a term.
    pub fn op(&self, term: Term) -> Op {
        self.nodes[term.index()].op
    }

    /// The sort of a term.
    pub fn sort(&self, term: Term) -> Sort {
        self.nodes[term.index()].sort
    }

    fn list(&self, term: Term) -> &[Term] {
        let node = self.nodes[term.index()];
        &self.lists[node.start as usize..(node.start + node.len) as usize]
    }

    fn num_params(&self, term: Term) -> usize {
        match self.op(term) {
            Op::BvValue | Op::NumValue => self.nodes[term.index()].len as usize,
            op => op.num_params(),
        }
    }

    /// The arguments of a term.
    pub fn args(&self, term: Term) -> &[Term] {
        &self.list(term)[self.num_params(term)..]
    }

    /// The numbers that belong to the operator, such as the places of `extract`.
    pub fn params(&self, term: Term) -> impl ExactSizeIterator<Item = u32> {
        self.list(term)[..self.num_params(term)].iter().map(|param| param.0)
    }

    /// One of the numbers that belong to the operator.
    pub fn param(&self, term: Term, index: usize) -> u32 {
        assert!(index < self.num_params(term));
        self.list(term)[index].0
    }

    /// Build a term. An error says which sorts don't fit.
    pub fn add(&mut self, op: Op, params: &[u32], args: &[Term]) -> Result<Term, String> {
        let sort = self.result_sort(op, params, args)?;
        Ok(self.store_any(op, sort, params, args))
    }

    /// Build a term from an operator without parameters. The arguments must fit.
    pub fn make(&mut self, op: Op, args: &[Term]) -> Term {
        self.make_indexed(op, &[], args)
    }

    /// Build a term. The parameters and the arguments must fit.
    pub fn make_indexed(&mut self, op: Op, params: &[u32], args: &[Term]) -> Term {
        self.add(op, params, args).unwrap_or_else(|error| panic!("an ill-formed term: {error}"))
    }

    fn store_any(&mut self, op: Op, sort: Sort, params: &[u32], args: &[Term]) -> Term {
        if matches!(op, Op::Forall | Op::Exists)
            && let Some(args) = self.with_larger_variables(params[0] as usize, args)
        {
            return self.store(op, sort, params, &args);
        }
        match self.joins_numbers.then(|| self.joined_number(op, args)).flatten() {
            Some(number) => self.number(sort, &number),
            None => self.store(op, sort, params, args),
        }
    }

    fn joined_number(&self, op: Op, args: &[Term]) -> Option<Rational> {
        match (op, args) {
            (Op::Sub, &[a]) => Some(-&self.number_of(a)?),
            (Op::ToReal, &[a]) => self.number_of(a),
            (Op::Div, &[a, by]) => {
                let by = self.number_of(by).filter(|by| !by.is_zero())?;
                Some(&self.number_of(a)? / &by)
            }
            _ => None,
        }
    }

    fn store(&mut self, op: Op, sort: Sort, params: &[u32], args: &[Term]) -> Term {
        let list = || params.iter().map(|&param| Term(param)).chain(args.iter().copied());
        let hash = hash(op, sort, list());
        let (nodes, lists) = (&self.nodes, &self.lists);
        let stored = |term: Term| {
            let node = nodes[term.index()];
            let list = &lists[node.start as usize..(node.start + node.len) as usize];
            (node, list)
        };
        let is_equal = |&other: &Term| {
            let (node, other_list) = stored(other);
            node.op == op && node.sort == sort && other_list.iter().copied().eq(list())
        };
        let rehash = |&other: &Term| {
            let (node, list) = stored(other);
            hash_list(node.op, node.sort, list)
        };
        match self.table.entry(hash, is_equal, rehash) {
            Entry::Occupied(entry) => *entry.get(),
            Entry::Vacant(entry) => {
                let term = Term(nodes.len() as u32);
                entry.insert(term);
                let start = u32::try_from(lists.len()).expect("a store holds 2^32 arguments");
                let len = (params.len() + args.len()) as u32;
                self.nodes.push(Node { op, sort, start, len });
                self.lists
                    .extend(params.iter().map(|&param| Term(param)).chain(args.iter().copied()));
                term
            }
        }
    }

    /// `true` or `false`.
    pub fn bool(&mut self, value: bool) -> Term {
        self.make(if value { Op::True } else { Op::False }, &[])
    }

    /// A bit-vector value.
    pub fn bits(&mut self, bits: &Bits) -> Term {
        let sort = self.bit_vec_sort(bits.width());
        self.store(Op::BvValue, sort, &bits.words(), &[])
    }

    /// The value, if the term is a bit-vector value.
    pub fn bits_of(&self, term: Term) -> Option<Bits> {
        let is_value = self.op(term) == Op::BvValue;
        is_value.then(|| Bits::from_words(self.width(term), self.params(term)))
    }

    /// A whole number or a real number, depending on the sort.
    pub fn number(&mut self, sort: Sort, number: &Rational) -> Term {
        let fits = sort == Sort::REAL || (sort == Sort::INT && number.is_integer());
        assert!(fits, "{number} isn't a value of {}", self.show_sort(sort));
        let numer = number.numer();
        // The sign and the length of the numerator come first.
        let mut words = vec![0];
        words.extend(numer.iter_u32_digits());
        words[0] = (words.len() as u32 - 1) << 1 | u32::from(number.is_negative());
        words.extend(number.denom().iter_u32_digits());
        self.store(Op::NumValue, sort, &words, &[])
    }

    /// The value, if the term is a number.
    pub fn number_of(&self, term: Term) -> Option<Rational> {
        if self.op(term) != Op::NumValue {
            return None;
        }
        let words: Vec<u32> = self.params(term).collect();
        let (numer, denom) = words[1..].split_at(words[0] as usize >> 1);
        let sign = match (numer.is_empty(), words[0] & 1) {
            (true, _) => Sign::NoSign,
            (_, 0) => Sign::Plus,
            _ => Sign::Minus,
        };
        let numer = BigInt::from_biguint(sign, BigUint::from_slice(numer));
        Some(Rational::new(numer, BigUint::from_slice(denom).into()))
    }

    /// What `/`, `div` or `mod` gives for the divisor zero. SMT-LIB leaves that open: it is
    /// some function of the first argument.
    pub fn by_zero(&mut self, op: Op) -> Function {
        let Signature { name, params, result } = by_zero_signature(op);
        self.declare(&name, &params, result)
    }

    /// The name of the function [`Terms::by_zero`]. Names that start with `@` belong to
    /// solvers.
    pub fn by_zero_name(op: Op) -> Option<&'static str> {
        match op {
            Op::Div => Some("@div0"),
            Op::IntDiv => Some("@idiv0"),
            Op::Mod => Some("@mod0"),
            _ => None,
        }
    }

    /// Like [`Terms::by_zero`], if anybody has asked for this function already.
    pub fn known_by_zero(&self, op: Op) -> Option<Function> {
        self.known(&by_zero_signature(op))
    }

    pub(crate) fn known(&self, signature: &Signature) -> Option<Function> {
        self.declared.get(signature).copied()
    }

    /// Declare a function. The same name and sorts give the same function.
    pub fn declare(&mut self, name: &str, params: &[Sort], result: Sort) -> Function {
        let signature = Signature { name: name.into(), params: params.into(), result };
        if let Some(&function) = self.declared.get(&signature) {
            return function;
        }
        let function = self.add_function(signature.clone());
        self.declared.insert(signature, function);
        function
    }

    pub(crate) fn add_function(&mut self, signature: Signature) -> Function {
        self.functions.push(signature);
        Function(self.functions.len() as u32 - 1)
    }

    /// The name and the sorts of a function.
    pub fn signature(&self, function: Function) -> &Signature {
        &self.functions[function.0 as usize]
    }

    pub(crate) fn signature_of(&self, function: u32) -> &Signature {
        &self.functions[function as usize]
    }

    /// Apply a declared function, or use a declared constant.
    pub fn apply(&mut self, function: Function, args: &[Term]) -> Result<Term, String> {
        self.add(Op::Apply, &[function.0], args)
    }

    /// The function that a term applies, if it does.
    pub fn function(&self, term: Term) -> Option<Function> {
        (self.op(term) == Op::Apply).then(|| Function(self.param(term, 0)))
    }

    /// Declare a constant.
    pub fn constant(&mut self, name: &str, sort: Sort) -> Term {
        let function = self.declare(name, &[], sort);
        self.apply(function, &[]).expect("a constant takes no arguments")
    }

    /// A new constant that differs from all others, even from one with its name.
    pub fn fresh(&mut self, name: &str, sort: Sort) -> Term {
        let function = self.fresh_function(name, &[], sort);
        self.apply(function, &[]).expect("a constant takes no arguments")
    }

    /// A new function that differs from all others, even from one with its name and sorts.
    pub fn fresh_function(&mut self, name: &str, params: &[Sort], result: Sort) -> Function {
        self.add_function(Signature { name: name.into(), params: params.into(), result })
    }

    /// Whether others can have the same name and sorts as this function. So these aren't enough
    /// to tell it apart. That goes for the functions of datatypes too.
    pub fn is_fresh(&self, function: Function) -> bool {
        self.known(self.signature(function)) != Some(function)
    }

    /// The sort `(_ BitVec width)`.
    pub fn bit_vec_sort(&mut self, width: u32) -> Sort {
        assert!(width > 0, "a bit-vector has at least one bit");
        self.sorts.add(SortKind::BitVec(width))
    }

    /// The sort of the ways to round.
    pub fn rounding_sort(&mut self) -> Sort {
        self.has_floats = true;
        Sort::ROUNDING
    }

    /// Whether anybody has asked for floating-point numbers or for ways to round them.
    pub fn has_floats(&self) -> bool {
        self.has_floats
    }

    /// Whether anybody has asked for a quantifier.
    pub fn has_quantifiers(&self) -> bool {
        self.has_quantifiers
    }

    pub(crate) fn meet_quantifier(&mut self) {
        self.has_quantifiers = true;
    }

    /// The sort of floating-point numbers of a format.
    pub fn float_sort(&mut self, format: Format) -> Sort {
        self.has_floats = true;
        self.sorts.add(SortKind::Float(format))
    }

    /// The sort `(Array index element)`.
    pub fn array_sort(&mut self, index: Sort, element: Sort) -> Sort {
        self.sorts.add(SortKind::Array { index, element })
    }

    /// A sort of which nothing is known.
    pub fn uninterpreted_sort(&mut self, name: &str, args: &[Sort]) -> Sort {
        self.sorts.add(SortKind::Uninterpreted { name: name.into(), args: args.into() })
    }

    /// The sort of the elements, if this is the number of an array sort.
    pub fn element_of(&self, sort: u32) -> Option<Sort> {
        match *self.sort_kind(Sort(sort)) {
            SortKind::Array { element, .. } => Some(element),
            _ => None,
        }
    }

    /// What a sort is made of.
    pub fn sort_kind(&self, sort: Sort) -> &SortKind {
        self.sorts.kind(sort)
    }

    /// The width of a bit-vector term.
    pub fn width(&self, term: Term) -> u32 {
        match self.sort_kind(self.sort(term)) {
            SortKind::BitVec(width) => *width,
            other => panic!("only bit-vectors have a width, not {other:?}"),
        }
    }

    /// Whether a term is a formula.
    pub fn is_bool(&self, term: Term) -> bool {
        self.sort(term) == Sort::BOOL
    }

    /// A sort as SMT-LIB writes it.
    pub fn show_sort(&self, sort: Sort) -> ShowSort<'_> {
        ShowSort { terms: self, sort }
    }

    /// `x` and `y` if the term is `x + -1 * y`, which is how rewriting leaves `x - y`.
    pub fn difference(&self, term: Term) -> Option<(Term, Term)> {
        let (Op::BvAdd, &[a, b]) = (self.op(term), self.args(term)) else { return None };
        let negated = |term: Term| {
            let (Op::BvMul, &[x, factor]) = (self.op(term), self.args(term)) else { return None };
            self.bits_of(factor).is_some_and(|factor| factor.is_ones()).then_some(x)
        };
        match (negated(a), negated(b)) {
            (None, Some(b)) => Some((a, b)),
            (Some(a), None) => Some((b, a)),
            _ => None,
        }
    }

    /// Replace terms by others of the same sort, wherever they occur. A quantifier's own
    /// variables stay as they are inside of it.
    pub fn substitute(&mut self, root: Term, replaced: &FxHashMap<Term, Term>) -> Term {
        self.substitute_all(&[root], replaced)[0]
    }

    /// Like [`Terms::substitute`] for many terms, which can share parts.
    pub fn substitute_all(
        &mut self,
        roots: &[Term],
        replaced: &FxHashMap<Term, Term>,
    ) -> Vec<Term> {
        let mut results = replaced.clone();
        let mut order = Vec::new();
        let mut seen = FxHashSet::default();
        // The insides of replaced terms don't matter.
        let is_new = |term| !replaced.contains_key(&term) && seen.insert(term);
        let args = |term| if self.hides(term, replaced) { &[] } else { self.args(term) };
        visit(args, roots, is_new, |term| order.push(term));
        for term in order {
            if self.hides(term, replaced) {
                let mut others = replaced.clone();
                others.retain(|var, _| !self.quantifier(term).0.contains(var));
                let result = self.substitute(term, &others);
                results.insert(term, result);
                continue;
            }
            let args: Vec<Term> = self.args(term).iter().map(|arg| results[arg]).collect();
            let result = if args == self.args(term) { term } else { self.with_args(term, &args) };
            results.insert(term, result);
        }
        roots.iter().map(|root| results[root]).collect()
    }

    /// The same operator with other arguments, which must have the same sorts.
    pub fn with_args(&mut self, term: Term, args: &[Term]) -> Term {
        let params: Vec<u32> = self.params(term).collect();
        self.store_any(self.op(term), self.sort(term), &params, args)
    }

    /// Visit all terms that the roots are made of, arguments before the terms that
    /// use them. `is_new` is asked once for each use of a term, and returns true
    /// at most once for each term. What is inside of a quantifier isn't visited.
    pub fn visit(&self, roots: &[Term], is_new: impl FnMut(Term) -> bool, found: impl FnMut(Term)) {
        visit(|term| self.open_args(term), roots, is_new, found);
    }

    /// Like [`Terms::visit`], and inside of quantifiers too, with their variables.
    pub fn visit_all(
        &self,
        roots: &[Term],
        is_new: impl FnMut(Term) -> bool,
        found: impl FnMut(Term),
    ) {
        visit(|term| self.args(term), roots, is_new, found);
    }

    /// The arguments of a term, and nothing for a quantifier.
    pub(crate) fn open_args(&self, term: Term) -> &[Term] {
        if self.is_quantifier(term) { &[] } else { self.args(term) }
    }
}

/// Visit terms and their arguments, arguments first.
fn visit<'a>(
    args: impl Fn(Term) -> &'a [Term],
    roots: &[Term],
    mut is_new: impl FnMut(Term) -> bool,
    mut found: impl FnMut(Term),
) {
    // Each entry is a term and how many of its arguments were looked at.
    let mut open: Vec<(Term, usize)> = Vec::new();
    let mut roots = roots.iter();
    loop {
        let Some((term, next)) = open.last_mut() else {
            let Some(&root) = roots.next() else { return };
            open.extend(is_new(root).then_some((root, 0)));
            continue;
        };
        let Some(&arg) = args(*term).get(*next) else {
            found(*term);
            open.pop();
            continue;
        };
        *next += 1;
        open.extend(is_new(arg).then_some((arg, 0)));
    }
}

fn by_zero_signature(op: Op) -> Signature {
    let name = Terms::by_zero_name(op).expect("this is a division");
    let sort = if op == Op::Div { Sort::REAL } else { Sort::INT };
    Signature { name: name.into(), params: [sort].into(), result: sort }
}

fn hash_list(op: Op, sort: Sort, list: &[Term]) -> u64 {
    hash(op, sort, list.iter().copied())
}

fn hash(op: Op, sort: Sort, list: impl Iterator<Item = Term>) -> u64 {
    use std::hash::Hasher;
    let mut hasher = FxHasher::default();
    hasher.write_u32((op as u32) << 16 ^ sort.0);
    list.for_each(|term| hasher.write_u32(term.0));
    hasher.finish()
}

/// Prints a sort as SMT-LIB writes it.
#[derive(Clone, Copy)]
pub struct ShowSort<'a> {
    terms: &'a Terms,
    sort: Sort,
}

impl fmt::Display for ShowSort<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let show = |sort| self.terms.show_sort(sort);
        match self.terms.sort_kind(self.sort) {
            SortKind::Bool => write!(f, "Bool"),
            SortKind::Int => write!(f, "Int"),
            SortKind::Real => write!(f, "Real"),
            SortKind::BitVec(width) => write!(f, "(_ BitVec {width})"),
            SortKind::Rounding => write!(f, "RoundingMode"),
            SortKind::Float(Format { exponent, digits }) => {
                write!(f, "(_ FloatingPoint {exponent} {digits})")
            }
            SortKind::Array { index, element } => {
                write!(f, "(Array {} {})", show(*index), show(*element))
            }
            SortKind::Uninterpreted { name, args } | SortKind::Datatype { name, args, .. }
                if args.is_empty() =>
            {
                write!(f, "{}", quoted(name))
            }
            SortKind::Uninterpreted { name, args } | SortKind::Datatype { name, args, .. } => {
                write!(f, "({}", quoted(name))?;
                args.iter().try_for_each(|&arg| write!(f, " {}", show(arg)))?;
                write!(f, ")")
            }
        }
    }
}

/// A symbol as SMT-LIB writes it: between bars if it isn't a simple one.
pub fn quoted(name: &str) -> impl fmt::Display {
    let is_simple = |c: char| c.is_ascii_alphanumeric() || "~!@$%^&*_-+=<>.?/".contains(c);
    let simple = !name.is_empty()
        && !name.starts_with(|c: char| c.is_ascii_digit())
        && name.chars().all(is_simple)
        && !RESERVED.contains(&name);
    if simple { name.to_string() } else { format!("|{name}|") }
}

/// Words that SMT-LIB keeps for itself, so they need bars as names.
const RESERVED: [&str; 11] =
    ["_", "!", "as", "let", "exists", "forall", "match", "par", "BINARY", "DECIMAL", "NUMERAL"];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn written_numbers_are_joined_however_they_come_about() {
        let mut terms = Terms::with_joined_numbers();
        let x = terms.constant("x", Sort::REAL);
        let [one, three] = [1, 3].map(|number| terms.number(Sort::REAL, &Rational::from(number)));
        let third = terms.make(Op::Div, &[x, three]);
        let less = terms.make(Op::Sub, &[third]);
        let result = terms.substitute(less, &[(x, one)].into_iter().collect());
        assert_eq!(terms.number_of(result), Some(Rational::new((-1).into(), 3.into())));
        // The solver itself needs to know which one it was.
        let mut terms = Terms::new();
        let one = terms.number(Sort::REAL, &Rational::ONE);
        let less = terms.make(Op::Sub, &[one]);
        assert_eq!(terms.op(less), Op::Sub);
    }

    #[test]
    fn equal_terms_are_stored_once() {
        let mut terms = Terms::new();
        let byte = terms.bit_vec_sort(8);
        let (x, y) = (terms.constant("x", byte), terms.constant("y", byte));
        let sum = terms.make(Op::BvAdd, &[x, y]);
        assert_eq!(terms.make(Op::BvAdd, &[x, y]), sum);
        assert_ne!(terms.make(Op::BvAdd, &[y, x]), sum);
        assert_ne!(terms.fresh("x", byte), x);
        let low = terms.make_indexed(Op::Extract, &[3, 0], &[sum]);
        assert_eq!((terms.args(low), terms.param(low, 0), terms.width(low)), (&[sum][..], 3, 4));
        // The same words at another width are another value.
        let (five, long_five) = (terms.bits(&Bits::new(8, 5)), terms.bits(&Bits::new(9, 5)));
        assert_ne!(five, long_five);
        assert_eq!(terms.bits_of(long_five), Some(Bits::new(9, 5)));
    }

    #[test]
    fn numbers_keep_their_value_and_their_sort() {
        let mut terms = Terms::new();
        let large: BigInt = BigInt::from(7) << 100;
        for (numer, denom) in [(0, 1), (5, 1), (-5, 1), (1, 3), (-7, 2)] {
            for scale in [BigInt::from(1), large.clone()] {
                let number = Rational::new(scale * numer, denom.into());
                let term = terms.number(Sort::REAL, &number);
                assert_eq!(terms.number_of(term), Some(number.clone()));
                assert_eq!(terms.number(Sort::REAL, &number), term);
            }
        }
        let [whole, real] = [Sort::INT, Sort::REAL].map(|sort| terms.number(sort, &Rational::ONE));
        assert_ne!(whole, real);
    }

    #[test]
    fn many_terms_survive_a_growing_table() {
        let mut terms = Terms::new();
        let numbers: Vec<Term> = (0..5000).map(|n| terms.bits(&Bits::new(32, n))).collect();
        for (n, &term) in numbers.iter().enumerate() {
            assert_eq!(terms.bits(&Bits::new(32, n as u64)), term);
        }
        assert_eq!(terms.len(), 5000);
    }

    #[test]
    fn substitution_replaces_all_at_once() {
        let mut terms = Terms::new();
        let [a, b, c] = ["a", "b", "c"].map(|name| terms.constant(name, Sort::BOOL));
        let not_a = terms.make(Op::Not, &[a]);
        let formula = terms.make(Op::And, &[a, b, not_a]);
        // `a` becomes `b` while `b` becomes `a`, and `not a` goes as a whole.
        let swapped =
            terms.substitute(formula, &[(a, b), (b, a), (not_a, c)].into_iter().collect());
        assert_eq!(swapped, terms.make(Op::And, &[b, a, c]));
        assert_eq!(terms.substitute(formula, &FxHashMap::default()), formula);
    }

    #[test]
    fn sorts_print_as_in_smt_lib() {
        let mut terms = Terms::new();
        let byte = terms.bit_vec_sort(8);
        let strange = terms.uninterpreted_sort("my sort", &[]);
        let pair = terms.uninterpreted_sort("Pair", &[byte, strange]);
        let array = terms.array_sort(byte, pair);
        let shown = terms.show_sort(array).to_string();
        assert_eq!(shown, "(Array (_ BitVec 8) (Pair (_ BitVec 8) |my sort|))");
    }

    #[test]
    fn visiting_sees_arguments_first() {
        let mut terms = Terms::new();
        let (a, b) = (terms.constant("a", Sort::BOOL), terms.constant("b", Sort::BOOL));
        let not_a = terms.make(Op::Not, &[a]);
        let both = terms.make(Op::And, &[not_a, a, b]);
        let (mut seen, mut order) = (Vec::new(), Vec::new());
        let is_new = |term| {
            !seen.contains(&term) && {
                seen.push(term);
                true
            }
        };
        terms.visit(&[both, a], is_new, |term| order.push(term));
        assert_eq!(order, [a, not_a, b, both]);
    }
}
