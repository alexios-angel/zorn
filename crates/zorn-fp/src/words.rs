//! Short ways to build bit-vector terms.

use std::cell::RefCell;

use zorn_rewrite::Rewriter;
use zorn_term::{Bits, Op, Term, Terms};

/// Builds terms, and simplifies each one at once. All methods take `&self`, so that one call can
/// be the argument of another.
pub(crate) struct Words<'a> {
    store: RefCell<(&'a mut Terms, &'a mut Rewriter)>,
}

impl<'a> Words<'a> {
    pub(crate) fn new(terms: &'a mut Terms, rewriter: &'a mut Rewriter) -> Words<'a> {
        Words { store: RefCell::new((terms, rewriter)) }
    }

    /// Ask the store of terms something, or change it. No other method can be called meanwhile.
    pub(crate) fn with_terms<T>(&self, ask: impl FnOnce(&mut Terms) -> T) -> T {
        ask(self.store.borrow_mut().0)
    }

    /// The simplest form of a term that the rules find.
    pub(crate) fn simplify(&self, term: Term) -> Term {
        let (terms, rewriter) = &mut *self.store.borrow_mut();
        rewriter.rewrite(terms, term)
    }

    pub(crate) fn make(&self, op: Op, args: &[Term]) -> Term {
        self.make_indexed(op, &[], args)
    }

    pub(crate) fn make_indexed(&self, op: Op, params: &[u32], args: &[Term]) -> Term {
        self.simplify(self.with_terms(|terms| terms.make_indexed(op, params, args)))
    }

    pub(crate) fn width(&self, word: Term) -> u32 {
        self.with_terms(|terms| terms.width(word))
    }

    pub(crate) fn constant(&self, bits: &Bits) -> Term {
        self.with_terms(|terms| terms.bits(bits))
    }

    pub(crate) fn number(&self, width: u32, number: i64) -> Term {
        self.constant(&Bits::from_bigint(width, &number.into()))
    }

    pub(crate) fn zeros(&self, width: u32) -> Term {
        self.constant(&Bits::zero(width))
    }

    pub(crate) fn no(&self) -> Term {
        self.with_terms(|terms| terms.bool(false))
    }

    pub(crate) fn not(&self, formula: Term) -> Term {
        self.make(Op::Not, &[formula])
    }

    pub(crate) fn all(&self, formulas: &[Term]) -> Term {
        self.make(Op::And, formulas)
    }

    pub(crate) fn any(&self, formulas: &[Term]) -> Term {
        self.make(Op::Or, formulas)
    }

    /// Whether exactly one of two formulas is true.
    pub(crate) fn differ(&self, a: Term, b: Term) -> Term {
        self.make(Op::Xor, &[a, b])
    }

    pub(crate) fn equal(&self, a: Term, b: Term) -> Term {
        self.make(Op::Eq, &[a, b])
    }

    /// Whether a word is this number.
    pub(crate) fn is(&self, word: Term, number: i64) -> Term {
        self.equal(word, self.number(self.width(word), number))
    }

    pub(crate) fn is_zero(&self, word: Term) -> Term {
        self.is(word, 0)
    }

    /// Whether a number without a sign is less than another one.
    pub(crate) fn less(&self, a: Term, b: Term) -> Term {
        self.make(Op::BvUlt, &[a, b])
    }

    /// Whether a number without a sign is at most another one.
    pub(crate) fn at_most(&self, a: Term, b: Term) -> Term {
        self.make(Op::BvUle, &[a, b])
    }

    /// Whether a number with a sign is below this one.
    pub(crate) fn is_below(&self, word: Term, limit: i64) -> Term {
        self.make(Op::BvSlt, &[word, self.number(self.width(word), limit)])
    }

    pub(crate) fn if_else(&self, condition: Term, yes: Term, no: Term) -> Term {
        self.make(Op::Ite, &[condition, yes, no])
    }

    /// The word of the first condition that is true, or the last word.
    pub(crate) fn first_of(&self, cases: &[(Term, Term)], otherwise: Term) -> Term {
        let cases = cases.iter().rev();
        cases.fold(otherwise, |other, &(condition, word)| self.if_else(condition, word, other))
    }

    /// A formula as one bit.
    pub(crate) fn bit(&self, formula: Term) -> Term {
        self.if_else(formula, self.number(1, 1), self.zeros(1))
    }

    /// Whether the bit at a place is set.
    pub(crate) fn has_bit(&self, word: Term, place: u32) -> Term {
        self.is(self.field(word, place, place), 1)
    }

    /// The bits from `high` down to `low`.
    pub(crate) fn field(&self, word: Term, high: u32, low: u32) -> Term {
        self.make_indexed(Op::Extract, &[high, low], &[word])
    }

    /// The highest bits.
    pub(crate) fn top(&self, word: Term, count: u32) -> Term {
        let width = self.width(word);
        self.field(word, width - 1, width - count)
    }

    pub(crate) fn join(&self, high: Term, low: Term) -> Term {
        self.make(Op::Concat, &[high, low])
    }

    /// The word with this many zeros behind it.
    pub(crate) fn with_zeros(&self, word: Term, count: u32) -> Term {
        if count == 0 { word } else { self.join(word, self.zeros(count)) }
    }

    /// Move a word to the left and put other bits at its end. Its first bits are lost.
    pub(crate) fn push(&self, word: Term, end: Term) -> Term {
        let kept = self.width(word) - self.width(end);
        self.join(self.field(word, kept - 1, 0), end)
    }

    /// A number without a sign, with this many bits. Bits that don't fit are lost.
    pub(crate) fn resize(&self, word: Term, width: u32) -> Term {
        match width.checked_sub(self.width(word)) {
            Some(extra) => self.make_indexed(Op::ZeroExtend, &[extra], &[word]),
            None => self.field(word, width - 1, 0),
        }
    }

    /// A number with a sign, with this many bits. Bits that don't fit are lost.
    pub(crate) fn resize_signed(&self, word: Term, width: u32) -> Term {
        match width.checked_sub(self.width(word)) {
            Some(extra) => self.make_indexed(Op::SignExtend, &[extra], &[word]),
            None => self.field(word, width - 1, 0),
        }
    }

    pub(crate) fn add(&self, a: Term, b: Term) -> Term {
        self.make(Op::BvAdd, &[a, b])
    }

    pub(crate) fn sub(&self, a: Term, b: Term) -> Term {
        self.make(Op::BvSub, &[a, b])
    }

    pub(crate) fn add_number(&self, word: Term, number: i64) -> Term {
        self.add(word, self.number(self.width(word), number))
    }

    /// The exact sum or difference of two numbers with a sign. It has a bit more.
    pub(crate) fn exact(&self, op: Op, a: Term, b: Term) -> Term {
        let width = self.width(a).max(self.width(b)) + 1;
        self.make(op, &[a, b].map(|word| self.resize_signed(word, width)))
    }

    /// The bits moved to the right. The lowest bit of the result is also set if a bit that is
    /// set fell out.
    pub(crate) fn shift_out(&self, word: Term, amount: Term) -> Term {
        let width = self.width(word);
        let (mut word, mut lost) = (word, self.no());
        for place in 0..self.width(amount) {
            let is_moved = self.has_bit(amount, place);
            let (moved, out) = match 1u32.checked_shl(place).filter(|&count| count < width) {
                Some(count) => (self.top(word, width - count), self.field(word, count - 1, 0)),
                None => (self.zeros(width), word),
            };
            lost = self.any(&[lost, self.all(&[is_moved, self.not(self.is_zero(out))])]);
            word = self.if_else(is_moved, self.resize(moved, width), word);
        }
        self.make(Op::BvOr, &[word, self.resize(self.bit(lost), width)])
    }

    /// Move the highest bit that is set to the top, and say how far that is. Zero stays zero.
    pub(crate) fn normalize(&self, word: Term) -> (Term, Term) {
        let width = self.width(word);
        let (mut word, mut distance) = (word, None);
        // The number of places in the distance.
        let places = (width - 1).max(1).ilog2() + 1;
        for count in (0..places).rev().map(|place| 1 << place) {
            // A word with fewer bits than this has nothing to move.
            let mut is_moved = self.no();
            if count < width {
                is_moved = self.is_zero(self.top(word, count));
                word = self.if_else(is_moved, self.push(word, self.zeros(count)), word);
            }
            let bit = self.bit(is_moved);
            distance = Some(distance.map_or(bit, |higher| self.join(higher, bit)));
        }
        (word, distance.expect("there is at least one place"))
    }
}
