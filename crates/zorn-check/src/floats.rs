//! Checking which bit-vectors stand for floating-point numbers.
//!
//! A step with the rule `fp_bits` says that a term about floating-point numbers has the same
//! value as another one about bit-vectors only. This is the one kind of step that isn't proved.
//! Instead both sides are worked out exactly, for many values of what they are made of. These
//! are often special ones, or close to each other, because that is where mistakes hide.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

use zorn_term::{
    ArrayValue, Bits, Evaluator, Float, Format, Function, FunctionValue, Model, Op, Rational,
    Rounding, Signature, Sort, SortKind, Term, Terms, Value, values_equal,
};

/// For how many choices of values both sides are worked out.
const NUM_WORLDS: u64 = 500;
/// How many elements a sort has that a script declares.
const NUM_ELEMENTS: u32 = 3;
/// How many arguments get a result of their own.
const NUM_ENTRIES: usize = 4;

/// Check that the two terms of each pair have the same value.
pub(crate) fn check(terms: &mut Terms, pairs: &[[Term; 2]]) -> Result<(), String> {
    if pairs.is_empty() {
        return Ok(());
    }
    let unknowns = Unknowns::of(terms, &pairs.concat())?;
    let terms = &*terms;
    for number in 0..NUM_WORLDS {
        let mut world = World { terms, state: number, known: HashMap::new() };
        let model = world.model(&unknowns);
        let mut values = Evaluator::new(terms, &model);
        for &var in &unknowns.vars {
            values.set(var, world.value(terms.sort(var)).original);
        }
        pairs.iter().try_for_each(|&pair| check_pair(&mut values, pair))?;
    }
    Ok(())
}

fn check_pair(values: &mut Evaluator<'_>, [a, b]: [Term; 2]) -> Result<(), String> {
    let (left, right) = (values.value(a), values.value(b));
    if values_equal(values.terms(), values.terms().sort(a), &left, &right) {
        return Ok(());
    }
    Err(format!("this step of fp_bits is wrong: {left:?} isn't {right:?}"))
}

/// What needs a value before terms can be worked out.
struct Unknowns {
    /// The functions and constants, oldest first, each with the one that gives its bits.
    functions: Vec<(Function, Option<Function>)>,
    /// Variables, and quantified formulas. What holds for any value of these holds for theirs.
    vars: Vec<Term>,
}

impl Unknowns {
    fn of(terms: &mut Terms, roots: &[Term]) -> Result<Unknowns, String> {
        let (mut seen, mut parts) = (HashSet::new(), Vec::new());
        terms.visit(roots, |term| seen.insert(term), |term| parts.push(term));
        // A function says what some operators give where SMT-LIB leaves it open.
        let is_open = |term: &&Term| terms.open_case_name(**term).is_some();
        let open: Vec<Term> = parts.iter().filter(is_open).copied().collect();
        let mut all: Vec<Function> = open.into_iter().map(|term| terms.open_case(term)).collect();
        all.extend(parts.iter().filter_map(|&term| terms.function(term)));
        parts.retain(|&term| terms.op(term) == Op::Var || terms.is_quantifier(term));
        Ok(Unknowns { functions: with_their_bits(terms, all)?, vars: parts })
    }
}

/// These functions, oldest first, each with the one among them that gives its bits.
fn with_their_bits(
    terms: &Terms,
    mut functions: Vec<Function>,
) -> Result<Vec<(Function, Option<Function>)>, String> {
    functions.sort_unstable();
    functions.dedup();
    let name = |function: Function| &*terms.signature(function).name;
    let original = |&function: &Function| name(function).strip_prefix(Terms::BITS_OF);
    let (bits, functions): (Vec<_>, Vec<_>) =
        functions.into_iter().partition(|function| original(function).is_some());
    let mut bits: HashMap<_, _> = bits.into_iter().map(|one| (original(&one), one)).collect();
    let pairs: Vec<_> =
        functions.into_iter().map(|one| (one, bits.remove(&Some(name(one))))).collect();
    let is_right = |&(function, bits): &(Function, Option<Function>)| {
        bits.is_none_or(|bits| is_translated(terms, function, bits))
    };
    if bits.is_empty() && pairs.iter().all(is_right) {
        Ok(pairs)
    } else {
        Err("a function gives the bits of nothing".into())
    }
}

/// Whether the second function has bit-vectors wherever the first one has numbers.
fn is_translated(terms: &Terms, function: Function, bits: Function) -> bool {
    let [function, bits] = [function, bits].map(|function| terms.signature(function));
    let sorts = |one: &Signature| [&one.params[..], &[one.result]].concat();
    let (from, to) = (sorts(function), sorts(bits));
    from.len() == to.len() && from.into_iter().zip(to).all(|(a, b)| is_plain_sort(terms, a, b))
}

fn is_plain_sort(terms: &Terms, sort: Sort, plain: Sort) -> bool {
    match (terms.sort_kind(sort), terms.sort_kind(plain)) {
        (SortKind::Float(format), SortKind::BitVec(width)) => format.width() == *width,
        (SortKind::Rounding, SortKind::BitVec(3)) => true,
        (SortKind::Array { index, element }, SortKind::Array { index: place, element: bits }) => {
            is_plain_sort(terms, *index, *place) && is_plain_sort(terms, *element, *bits)
        }
        _ => sort == plain,
    }
}

/// A value, and what stands for it. A way to round has its place in the list of SMT-LIB.
#[derive(Clone)]
struct Pair {
    original: Value,
    plain: Value,
}

/// One choice of values.
struct World<'a> {
    terms: &'a Terms,
    /// The state of a generator of random numbers.
    state: u64,
    /// Values that something has already.
    known: HashMap<Sort, Vec<Pair>>,
}

impl World<'_> {
    fn model(&mut self, unknowns: &Unknowns) -> Model {
        let mut model = Model::default();
        // Constants come first, so that functions can have a result for them.
        let is_constant = |function| self.terms.signature(function).params.is_empty();
        let (constants, others): (Vec<_>, Vec<_>) =
            unknowns.functions.iter().partition(|(function, _)| is_constant(*function));
        for &(function, bits) in constants.iter().chain(&others) {
            let [original, plain] = self.function(function);
            model.set_function(function, original);
            bits.into_iter().for_each(|bits| model.set_function(bits, plain.clone()));
        }
        model
    }

    /// The meaning of a function, and of the one for its bits.
    fn function(&mut self, function: Function) -> [FunctionValue; 2] {
        let Signature { params, result, .. } = self.terms.signature(function).clone();
        let default = self.value(result);
        self.known.entry(result).or_default().push(default.clone());
        let new = |default| FunctionValue { entries: BTreeMap::new(), default };
        let mut values = [new(default.original), new(default.plain)];
        for _ in 0..if params.is_empty() { 0 } else { NUM_ENTRIES } {
            let args: Vec<Pair> = params.iter().map(|&sort| self.exact(sort)).collect();
            let result = self.value(result);
            let (original, plain) = args.into_iter().map(|arg| (arg.original, arg.plain)).unzip();
            values[0].entries.insert(original, result.original);
            values[1].entries.insert(plain, result.plain);
        }
        values
    }

    /// Any value of a sort. The bits can be some that no operator gives.
    fn value(&mut self, sort: Sort) -> Pair {
        let same = |value: Value| Pair { original: value.clone(), plain: value };
        match *self.terms.sort_kind(sort) {
            SortKind::Bool => same(Value::Bool(self.below(2) == 0)),
            SortKind::BitVec(width) => same(Value::Bits(self.word(width))),
            SortKind::Int => same(Value::Number(self.whole())),
            SortKind::Real => same(Value::Number(&self.whole() / &Rational::from(4))),
            SortKind::Uninterpreted { .. } => {
                same(Value::Element(self.below(NUM_ELEMENTS.into()) as u32))
            }
            SortKind::Rounding => {
                let number = self.below(8);
                let mode = Rounding::ALL.get(number as usize).copied();
                let original = Value::Rounding(mode.unwrap_or(Rounding::Zero));
                Pair { original, plain: Value::Bits(Bits::new(3, number)) }
            }
            SortKind::Float(format) => {
                let bits = self.float(format);
                let original = Value::Float(Float::from_bits(format, &bits));
                Pair { original, plain: Value::Bits(bits) }
            }
            SortKind::Array { index, element } => self.array(index, element),
            // None of these has floating-point numbers in it.
            SortKind::Datatype { .. } => {
                let some = self.terms.some_values(sort, 8);
                same(some[self.below(some.len() as u64) as usize].clone())
            }
        }
    }

    fn array(&mut self, index: Sort, element: Sort) -> Pair {
        let default = self.value(element);
        let mut original = ArrayValue::constant(default.original);
        let mut plain = ArrayValue::constant(default.plain);
        for _ in 0..NUM_ENTRIES {
            let (place, value) = (self.exact(index), self.value(element));
            original = original.store(place.original, value.original);
            plain = plain.store(place.plain, value.plain);
        }
        let [original, plain] = [original, plain].map(|array| Value::Array(Arc::new(array)));
        Pair { original, plain }
    }

    /// A value with the only bits that it has as an argument: NaN has just one form there.
    /// Often it's one that something else has too.
    fn exact(&mut self, sort: Sort) -> Pair {
        let choice = self.below(8) as usize;
        let known = self.known.get(&sort).and_then(|known| known.get(choice)).cloned();
        let mut pair = known.unwrap_or_else(|| self.value(sort));
        match &pair.original {
            Value::Float(float) => pair.plain = Value::Bits(float.bits().clone()),
            Value::Rounding(mode) => {
                let place = Rounding::ALL.iter().position(|other| other == mode);
                pair.plain = Value::Bits(Bits::new(3, place.expect("all are there") as u64));
            }
            _ => {}
        }
        pair
    }

    /// The bits of a number: a special one, one near another number, or any.
    fn float(&mut self, format: Format) -> Bits {
        let (exponent, digits) = (format.exponent, format.digits - 1);
        let one = Bits::one(exponent);
        let sign = self.random(1);
        let (exponent, digits) = match self.below(16) {
            0 | 15 => (Bits::zero(exponent), Bits::zero(digits)),
            1 => (Bits::ones(exponent), Bits::zero(digits)),
            2 => (Bits::ones(exponent), self.random(digits)),
            3 => (Bits::zero(exponent), self.word(digits)),
            4 => (Bits::ones(exponent).sub(&one), self.word(digits)),
            5 => (self.random(exponent), self.random(digits)),
            // Not far from 1, and often with few digits.
            6..11 => {
                let distance = Bits::new(exponent, self.below(16));
                (Bits::ones(exponent).lshr(&one).add(&distance), self.word(digits))
            }
            _ => return self.near_another(format),
        };
        sign.concat(&exponent).concat(&digits)
    }

    /// A number like one that is known, with a small change in its last digits or in its size.
    /// Sometimes it's so much smaller that a sum of both has to be rounded in its last digit.
    fn near_another(&mut self, format: Format) -> Bits {
        let (width, digits) = (format.width(), format.digits);
        let is_right = |sort: &Sort| *self.terms.sort_kind(*sort) == SortKind::Float(format);
        let sort = self.known.keys().copied().find(is_right);
        let known = sort.map_or(&[][..], |sort| &self.known[&sort]);
        let known: Vec<Bits> = known.iter().map(|pair| pair.plain.as_bits().clone()).collect();
        if known.is_empty() {
            return self.random(width);
        }
        let bits = &known[self.below(known.len() as u64) as usize];
        let shift = Bits::new(width, u64::from(digits - 1));
        let step = match self.below(4) {
            0 => Bits::new(width, self.below(4)),
            1 => Bits::new(width, self.below(4)).shl(&shift),
            2 => Bits::new(width, u64::from(digits) - self.below(2)).shl(&shift),
            _ => Bits::zero(width),
        };
        let bits = if self.below(2) == 0 { bits.add(&step) } else { bits.sub(&step) };
        if self.below(2) == 0 { bits } else { bits.xor(&Bits::min_signed(width)) }
    }

    /// A small number, a large one, one with a single bit, or any.
    fn word(&mut self, width: u32) -> Bits {
        let small = Bits::new(width, self.below(16));
        match self.below(5) {
            0 => small,
            1 => small.not(),
            2 => Bits::min_signed(width).add(&small),
            3 => {
                let mut bits = vec![false; width as usize];
                bits[self.below(width.into()) as usize] = true;
                Bits::from_bits(&bits)
            }
            _ => self.random(width),
        }
    }

    fn random(&mut self, width: u32) -> Bits {
        let words: Vec<u32> = (0..width.div_ceil(32)).map(|_| self.next() as u32).collect();
        Bits::from_words(width, words.into_iter())
    }

    fn whole(&mut self) -> Rational {
        Rational::from(self.below(41) as i64 - 20)
    }

    fn below(&mut self, limit: u64) -> u64 {
        self.next() % limit
    }

    /// The generator `SplitMix64` (Steele, Lea and Flood, OOPSLA 2014). The same proof always
    /// gets the same values.
    fn next(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut mixed = self.state;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ (mixed >> 31)
    }
}
