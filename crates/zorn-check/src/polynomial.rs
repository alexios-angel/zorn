//! Sums and products of bit-vectors in a form that only depends on what they mean.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, HashMap, HashSet};

use zorn_term::{Bits, Op, Term, Terms};

/// A sum of products, modulo a power of two.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Polynomial {
    width: u32,
    /// The factor of each product. A product is the list of its parts in order, and the
    /// empty one stands for 1. No factor is zero.
    products: BTreeMap<Vec<Term>, Bits>,
}

/// More products than this are too many to check.
const MAX_PRODUCTS: usize = 10_000;

impl Polynomial {
    fn zero(width: u32) -> Polynomial {
        Polynomial { width, products: BTreeMap::new() }
    }

    /// A factor times a product.
    fn product(parts: Vec<Term>, factor: Bits) -> Polynomial {
        let mut single = Polynomial::zero(factor.width());
        single.add_product(parts, &factor);
        single
    }

    fn constant(value: Bits) -> Polynomial {
        Polynomial::product(Vec::new(), value)
    }

    fn add_product(&mut self, parts: Vec<Term>, factor: &Bits) {
        match self.products.entry(parts) {
            Entry::Vacant(entry) if !factor.is_zero() => _ = entry.insert(factor.clone()),
            Entry::Vacant(_) => {}
            Entry::Occupied(mut entry) => {
                let sum = entry.get().add(factor);
                if sum.is_zero() { _ = entry.remove() } else { _ = entry.insert(sum) }
            }
        }
    }

    /// `self + other * factor`
    fn plus(mut self, other: &Polynomial, factor: &Bits) -> Polynomial {
        for (parts, by) in &other.products {
            self.add_product(parts.clone(), &by.mul(factor));
        }
        self
    }

    fn minus(self, other: &Polynomial) -> Polynomial {
        let minus_one = Bits::ones(self.width);
        self.plus(other, &minus_one)
    }

    fn scaled(&self, factor: &Bits) -> Polynomial {
        Polynomial::zero(self.width).plus(self, factor)
    }

    fn times(&self, other: &Polynomial) -> Result<Polynomial, String> {
        if self.products.len() * other.products.len() > MAX_PRODUCTS {
            return Err("this sum is too large to check".into());
        }
        let mut result = Polynomial::zero(self.width);
        for (left, by) in &self.products {
            for (right, factor) in &other.products {
                let mut parts = [&left[..], right].concat();
                parts.sort_unstable();
                result.add_product(parts, &by.mul(factor));
            }
        }
        Ok(result)
    }

    /// The largest power of two that divides all factors, as the number of zeros at their
    /// low end.
    fn zeros(&self) -> u32 {
        self.products.values().map(low_zeros).min().unwrap_or(self.width)
    }

    /// Whether this is an odd number times the other one. Then one is zero exactly when
    /// the other one is, because an odd number has an inverse.
    fn is_odd_multiple(&self, other: &Polynomial) -> bool {
        let zeros = other.zeros();
        let mut products = other.products.iter();
        let Some((parts, theirs)) = products.find(|(_, factor)| low_zeros(factor) == zeros) else {
            return self.products.is_empty();
        };
        let Some(ours) = self.products.get(parts) else { return false };
        let shift = Bits::new(self.width, zeros.into());
        let by = ours.lshr(&shift).mul(&inverse(&theirs.lshr(&shift)));
        by.bit(0) && other.scaled(&by) == *self
    }
}

fn low_zeros(bits: &Bits) -> u32 {
    (0..bits.width()).take_while(|&place| !bits.bit(place)).count() as u32
}

/// Whether `(concat high low)` is a number moved to the left, with zeros at its low end.
fn is_shift(terms: &Terms, term: Term, high: Term, low: Term) -> bool {
    terms.bits_of(low).is_some_and(|low| low.is_zero())
        && terms.op(high) == Op::Extract
        && terms.param(high, 1) == 0
        && terms.width(terms.args(high)[0]) == terms.width(term)
}

/// The inverse of an odd number (Newton's method, which doubles the right bits).
fn inverse(odd: &Bits) -> Bits {
    let two = Bits::one(odd.width()).add(&Bits::one(odd.width()));
    let mut inverse = odd.clone();
    for _ in 0..u32::BITS {
        inverse = inverse.mul(&two.sub(&odd.mul(&inverse)));
    }
    inverse
}

/// Turns terms into sums of products.
struct Expander<'a> {
    terms: &'a Terms,
    /// Terms that stay as they are.
    units: HashSet<Term>,
    /// What the other terms stand for, as far as that was asked.
    known: HashMap<Term, Polynomial>,
}

impl<'a> Expander<'a> {
    fn new(terms: &'a Terms, units: HashSet<Term>) -> Expander<'a> {
        Expander { terms, units, known: HashMap::new() }
    }

    fn expand(&mut self, term: Term) -> Result<Polynomial, String> {
        if let Some(known) = self.known.get(&term) {
            return Ok(known.clone());
        }
        let one = Bits::one(self.terms.width(term));
        let sum = match (self.terms.op(term), self.terms.args(term)) {
            (Op::BvValue, _) => Polynomial::constant(self.terms.bits_of(term).expect("a value")),
            _ if self.units.contains(&term) => Polynomial::product(vec![term], one),
            (Op::BvAdd, &[a, b]) => self.expand(a)?.plus(&self.expand(b)?, &one),
            (Op::BvMul, &[a, b]) => self.expand(a)?.times(&self.expand(b)?)?,
            // -x - 1
            (Op::BvNot, &[x]) => Polynomial::constant(one.neg()).minus(&self.expand(x)?),
            (Op::Concat, &[high, low]) if is_shift(self.terms, term, high, low) => {
                let shift = Bits::new(one.width(), self.terms.width(low).into());
                self.expand(self.terms.args(high)[0])?.scaled(&one.shl(&shift))
            }
            _ => Polynomial::product(vec![term], one),
        };
        self.known.insert(term, sum.clone());
        Ok(sum)
    }

    /// The left side of an equation minus the right one.
    fn difference(&mut self, equation: Term) -> Result<Polynomial, String> {
        let args = self.terms.args(equation);
        Ok(self.expand(args[0])?.minus(&self.expand(args[1])?))
    }

    /// Whether two terms are the same sum of products, or two equations between such sums
    /// say the same.
    fn same(&mut self, a: Term, b: Term) -> Result<bool, String> {
        if self.terms.op(a) != Op::Eq {
            return Ok(self.expand(a)? == self.expand(b)?);
        }
        let difference = self.difference(a)?;
        Ok(match (self.terms.op(b), self.terms.args(b)) {
            (Op::True, _) => difference.products.is_empty(),
            // All values of the sum are a multiple of a power of two, plus a constant.
            (Op::False, _) => {
                let mut unknown = difference.clone();
                let constant = unknown.products.remove(&Vec::new());
                constant.is_some_and(|constant| low_zeros(&constant) < unknown.zeros())
            }
            (Op::Eq, &[left, _]) if self.terms.width(left) == difference.width => {
                difference.is_odd_multiple(&self.difference(b)?)
            }
            (Op::Eq, &[low, value]) => {
                let other = self.low_bits(low, value, &difference)?;
                other.is_some_and(|other| difference.is_odd_multiple(&other))
            }
            _ => false,
        })
    }

    /// A sum that is zero exactly when the low bits of a number have a given value. Those
    /// are the bits that aren't lost in this difference, which multiplies with a power of
    /// two.
    fn low_bits(
        &mut self,
        low: Term,
        value: Term,
        difference: &Polynomial,
    ) -> Result<Option<Polynomial>, String> {
        let terms = self.terms;
        let (Op::Extract, Some(value)) = (terms.op(low), terms.bits_of(value)) else {
            return Ok(None);
        };
        let (width, zeros) = (difference.width, difference.zeros());
        let number = terms.args(low)[0];
        let is_low = terms.param(low, 1) == 0 && value.width() + zeros == width;
        if !is_low || terms.width(number) != width {
            return Ok(None);
        }
        let value = Polynomial::constant(value.zero_extend(zeros));
        let factor = Bits::one(width).shl(&Bits::new(width, zeros.into()));
        Ok(Some(self.expand(number)?.minus(&value).scaled(&factor)))
    }
}

/// Whether two terms are the same sum of products, or two equations between such sums say
/// the same.
pub(crate) fn same(terms: &Terms, a: Term, b: Term) -> Result<bool, String> {
    // Most steps change a small part of a large sum. What both sides have in common can
    // stay as it is then.
    let (left, right) = (arithmetic(terms, a), arithmetic(terms, b));
    let common = left.intersection(&right).copied().collect();
    if Expander::new(terms, common).same(a, b) == Ok(true) {
        return Ok(true);
    }
    Expander::new(terms, HashSet::new()).same(a, b)
}

/// All terms that the expander could look at, from this one on.
fn arithmetic(terms: &Terms, root: Term) -> HashSet<Term> {
    let (mut found, mut open) = (HashSet::new(), vec![root]);
    while let Some(term) = open.pop() {
        if !found.insert(term) {
            continue;
        }
        match (terms.op(term), terms.args(term)) {
            (Op::Eq | Op::BvAdd | Op::BvMul | Op::BvNot | Op::Extract, args) => open.extend(args),
            (Op::Concat, &[high, low]) if is_shift(terms, term, high, low) => {
                open.push(terms.args(high)[0]);
            }
            _ => {}
        }
    }
    found
}

/// Whether two terms have different values, whatever the constants in them are.
pub(crate) fn differ(terms: &Terms, a: Term, b: Term) -> bool {
    if terms.is_bool(a) {
        return matches!((terms.op(a), terms.op(b)), (Op::True, Op::False) | (Op::False, Op::True));
    }
    let mut sums = Expander::new(terms, HashSet::new());
    let (Ok(a), Ok(b)) = (sums.expand(a), sums.expand(b)) else { return false };
    let difference = a.minus(&b).products;
    difference.len() == 1 && difference.contains_key(&Vec::new())
}
