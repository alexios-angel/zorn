//! The operators, on the stored bits of their arguments.

use zorn_term::{Bits, Format, Op, Rounding, Term};

use crate::parts::{Mode, Parts, Rest, Scaled, mode_number, signed_width};
use crate::words::Words;

/// What a number has in front of its point, and what follows.
struct Whole {
    integer: Term,
    rest: Rest,
    is_too_large: Term,
}

impl Words<'_> {
    /// The result of an operator, unless one of the special cases applies.
    fn unless(&self, format: Format, is_nan: Term, cases: &[(Term, Term)], other: Term) -> Term {
        self.if_else(is_nan, self.nan(format), self.first_of(cases, other))
    }

    /// The nearest number of a format.
    fn pack(&self, format: Format, mode: Mode, number: Parts) -> Term {
        let is_negative = number.scaled.is_negative;
        let cases = [
            (number.is_infinite, self.infinity(format, is_negative)),
            (number.is_zero, self.signed_zero(format, is_negative)),
        ];
        self.unless(format, number.is_nan, &cases, self.round(format, mode, number.scaled))
    }

    /// The nearest number of another format.
    pub(crate) fn convert(&self, from: Format, to: Format, mode: Mode, bits: Term) -> Term {
        self.pack(to, mode, self.unpack(from, bits))
    }

    pub(crate) fn sum(&self, format: Format, mode: Mode, [a, b]: [Term; 2]) -> Term {
        // The stored sizes have the order of the numbers.
        let is_ordered = self.at_most(self.size(b), self.size(a));
        let [a, b] = [a, b].map(|bits| self.unpack(format, bits));
        self.rounded_sum(format, mode, [a, b], is_ordered)
    }

    /// The nearest number to a sum. The numbers have equally many digits, and `is_ordered` says
    /// that the second one isn't larger.
    fn rounded_sum(
        &self,
        format: Format,
        mode: Mode,
        [a, b]: [Parts; 2],
        is_ordered: Term,
    ) -> Term {
        let large = self.choose(is_ordered, a.scaled, b.scaled);
        let sum = self.exact_sum(large, self.choose(is_ordered, b.scaled, a.scaled));
        let signs = [a.scaled.is_negative, b.scaled.is_negative];
        let is_other = self.differ(signs[0], signs[1]);
        let is_open = self.all(&[a.is_infinite, b.is_infinite, is_other]);
        let sign_of_zero = self.if_else(is_other, mode.is_down, signs[0]);
        let cases = [
            (a.is_infinite, self.infinity(format, signs[0])),
            (b.is_infinite, self.infinity(format, signs[1])),
            (self.is_zero(sum.digits), self.signed_zero(format, sign_of_zero)),
        ];
        let is_nan = self.any(&[a.is_nan, b.is_nan, is_open]);
        self.unless(format, is_nan, &cases, self.round(format, mode, self.normalized(sum)))
    }

    /// The sum of two numbers with equally many digits, of which the first isn't smaller. It can
    /// have zeros in front.
    fn exact_sum(&self, large: Scaled, small: Scaled) -> Scaled {
        // A digit more in front for the sum, and three behind for rounding.
        let width = self.width(large.digits) + 4;
        let first = self.resize(self.with_zeros(large.digits, 3), width);
        let other = self.resize(self.with_zeros(small.digits, 3), width);
        let distance = self.exact(Op::BvSub, large.exponent, small.exponent);
        let moved = self.shift_out(other, distance);
        let is_other = self.differ(large.is_negative, small.is_negative);
        Scaled {
            is_negative: large.is_negative,
            exponent: self.exact(Op::BvAdd, large.exponent, self.number(2, 1)),
            digits: self.if_else(is_other, self.sub(first, moved), self.add(first, moved)),
            range: (large.range.0.min(small.range.0), large.range.1.max(small.range.1) + 1),
        }
    }

    pub(crate) fn product(&self, format: Format, mode: Mode, factors: [Term; 2]) -> Term {
        self.pack(format, mode, self.exact_product(format, factors))
    }

    /// The exact product, with twice as many digits.
    fn exact_product(&self, format: Format, factors: [Term; 2]) -> Parts {
        let [a, b] = factors.map(|bits| self.unpack(format, bits));
        let digits = [a, b].map(|number| self.resize(number.scaled.digits, 2 * format.digits));
        let exponent = self.exact(Op::BvAdd, a.scaled.exponent, b.scaled.exponent);
        let ranges = [a.scaled.range, b.scaled.range];
        // Two numbers from 1 to 2 have a product from 1 to 4.
        let scaled = Scaled {
            is_negative: self.differ(a.scaled.is_negative, b.scaled.is_negative),
            exponent: self.exact(Op::BvAdd, exponent, self.number(2, 1)),
            digits: self.make(Op::BvMul, &digits),
            range: (ranges[0].0 + ranges[1].0 + 1, ranges[0].1 + ranges[1].1 + 1),
        };
        let is_infinite = self.any(&[a.is_infinite, b.is_infinite]);
        let is_zero = self.any(&[a.is_zero, b.is_zero]);
        let is_open = self.all(&[is_infinite, is_zero]);
        let is_nan = self.any(&[a.is_nan, b.is_nan, is_open]);
        Parts { is_nan, is_infinite, is_zero, scaled: self.nearly_normalized(scaled) }
    }

    /// `a * b + c`, rounded once.
    pub(crate) fn product_and_sum(
        &self,
        format: Format,
        mode: Mode,
        factors: [Term; 2],
        added: Term,
    ) -> Term {
        let product = self.exact_product(format, factors);
        let mut added = self.unpack(format, added);
        added.scaled.digits = self.with_zeros(added.scaled.digits, format.digits);
        let is_larger = self.is_larger(product.scaled, added.scaled);
        let is_ordered = self.all(&[self.not(product.is_zero), is_larger]);
        let is_ordered = self.any(&[added.is_zero, is_ordered]);
        self.rounded_sum(format, mode, [product, added], is_ordered)
    }

    /// Whether the size of the first number isn't smaller, if none is zero.
    fn is_larger(&self, a: Scaled, b: Scaled) -> Term {
        let distance = self.exact(Op::BvSub, b.exponent, a.exponent);
        let has_more = self.at_most(b.digits, a.digits);
        let is_next = self.all(&[self.is_zero(distance), has_more]);
        self.any(&[self.is_below(distance, 0), is_next])
    }

    pub(crate) fn quotient(&self, format: Format, mode: Mode, a: Term, b: Term) -> Term {
        let [a, b] = [a, b].map(|bits| self.unpack(format, bits));
        let both_zero = self.all(&[a.is_zero, b.is_zero]);
        let both_infinite = self.all(&[a.is_infinite, b.is_infinite]);
        let quotient = Parts {
            is_nan: self.any(&[a.is_nan, b.is_nan, both_zero, both_infinite]),
            is_infinite: self.any(&[a.is_infinite, b.is_zero]),
            is_zero: self.any(&[a.is_zero, b.is_infinite]),
            scaled: self.exact_quotient(format, a.scaled, b.scaled),
        };
        self.pack(format, mode, quotient)
    }

    /// The quotient with three digits more than the format has. The last one says whether there
    /// are more.
    fn exact_quotient(&self, format: Format, a: Scaled, b: Scaled) -> Scaled {
        let places = format.digits + 1;
        let dividend = self.with_zeros(a.digits, places);
        let args = [dividend, self.resize(b.digits, self.width(dividend))];
        let quotient = self.field(self.make(Op::BvUdiv, &args), places, 0);
        let has_more = self.not(self.is_zero(self.make(Op::BvUrem, &args)));
        // The quotient of two numbers from 1 to 2 is more than 1/2.
        self.nearly_normalized(Scaled {
            is_negative: self.differ(a.is_negative, b.is_negative),
            exponent: self.exact(Op::BvSub, a.exponent, b.exponent),
            digits: self.join(quotient, self.bit(has_more)),
            range: (a.range.0 - b.range.1, a.range.1 - b.range.0),
        })
    }

    pub(crate) fn root(&self, format: Format, mode: Mode, bits: Term) -> Term {
        let number = self.unpack(format, bits);
        let Scaled { exponent, digits, range, .. } = number.scaled;
        // The root of `4 * x` is twice that of `x`, so the exponent has to be even.
        let once = self.resize(digits, format.digits + 1);
        let even = self.if_else(self.has_bit(exponent, 0), self.with_zeros(digits, 1), once);
        let root = Scaled {
            is_negative: self.no(),
            exponent: self.field(exponent, self.width(exponent) - 1, 1),
            digits: self.root_digits(even),
            range: (range.0 / 2 - 1, range.1 / 2),
        };
        let cases = [
            (number.is_zero, bits),
            (number.scaled.is_negative, self.nan(format)),
            (number.is_infinite, bits),
        ];
        self.unless(format, number.is_nan, &cases, self.round(format, mode, root))
    }

    /// The digits of a root, found one after the other, and whether there are more. The number
    /// is from 1 to 4 and has two digits in front of its point.
    fn root_digits(&self, number: Term) -> Term {
        let count = self.width(number);
        let square = self.with_zeros(number, count);
        let (mut rest, mut root) = (self.zeros(count + 3), self.zeros(count + 3));
        for place in (0..count).rev() {
            rest = self.push(rest, self.field(square, 2 * place + 1, 2 * place));
            // The next digit is 1 if `(2 * root + 1)^2` isn't too large.
            let step = self.push(root, self.number(2, 1));
            let (less, fits) = self.take_away(rest, step);
            (rest, root) = (less, self.push(root, self.bit(fits)));
        }
        let has_more = self.not(self.is_zero(rest));
        self.join(self.field(root, count - 1, 0), self.bit(has_more))
    }

    /// The difference of two numbers, or the first of them if it's smaller. The second result
    /// says which one it is.
    fn take_away(&self, word: Term, by: Term) -> (Term, Term) {
        let fits = self.at_most(by, word);
        (self.if_else(fits, self.sub(word, by), word), fits)
    }

    /// What is left of a number if the nearest whole multiple of another one is taken away.
    pub(crate) fn remainder(&self, format: Format, bits: Term, by: Term) -> Term {
        let [a, b] = [bits, by].map(|bits| self.unpack(format, bits));
        let distance = self.exact(Op::BvSub, a.scaled.exponent, b.scaled.exponent);
        let most = a.scaled.range.1 - b.scaled.range.0;
        let rest = self.long_division([a.scaled.digits, b.scaled.digits], distance, most);
        let result = self.nearest_rest(format, a.scaled.is_negative, b.scaled, rest);
        let is_far = self.is_below(distance, -1);
        let is_same = self.any(&[is_far, b.is_infinite, a.is_zero]);
        let is_nan = self.any(&[a.is_nan, b.is_nan, a.is_infinite, b.is_zero]);
        self.unless(format, is_nan, &[(is_same, bits)], result)
    }

    /// The rest of a division, or what is missing for the next multiple if that is nearer.
    fn nearest_rest(
        &self,
        format: Format,
        is_negative: Term,
        by: Scaled,
        (halves, is_odd): (Term, Term),
    ) -> Term {
        let half = self.resize(by.digits, self.width(halves));
        let is_odd_half = self.all(&[self.equal(half, halves), is_odd]);
        let is_past = self.any(&[self.less(half, halves), is_odd_half]);
        let missing = self.sub(self.push(half, self.zeros(1)), halves);
        let size = self.field(self.if_else(is_past, missing, halves), format.digits - 1, 0);
        let rest = Scaled {
            is_negative: self.differ(is_negative, is_past),
            exponent: self.exact(Op::BvSub, by.exponent, self.number(2, 1)),
            digits: size,
            range: (by.range.0 - 1, by.range.1 - 1),
        };
        // It has no more digits than there is room for, so any way to round is right.
        let rest = self.round(format, self.mode(self.zeros(3)), self.normalized(rest));
        self.if_else(self.is_zero(size), self.signed_zero(format, is_negative), rest)
    }

    /// Divide `a * 2^distance` by `b`, digit by digit. The results are twice the rest, and
    /// whether the quotient is odd. For the distance -1, it is `a` that is twice the rest.
    fn long_division(&self, [a, b]: [Term; 2], distance: Term, most: i64) -> (Term, Term) {
        let width = self.width(a) + 1;
        let (mut rest, by) = (self.resize(a, width), self.resize(b, width));
        let mut is_odd = self.no();
        for place in (0..=most).rev() {
            let is_active = self.not(self.is_below(distance, place));
            let (mut next, fits) = self.take_away(rest, by);
            if place > 0 {
                next = self.push(next, self.zeros(1));
            }
            rest = self.if_else(is_active, next, rest);
            is_odd = self.if_else(is_active, fits, is_odd);
        }
        let (twice, once) = (self.with_zeros(rest, 1), self.resize(rest, width + 1));
        (self.if_else(self.is_below(distance, 0), once, twice), is_odd)
    }

    /// The digits of a number in front of its point, which are at most `width`, and what
    /// follows them.
    fn whole(&self, format: Format, number: Parts, width: u32) -> Whole {
        let places = self.width(number.scaled.exponent).max(signed_width(width.into())) + 1;
        let exponent = self.resize_signed(number.scaled.exponent, places);
        // Numbers below 1/2 have no digit that says more than that they aren't zero.
        let is_tiny = self.is_below(exponent, -1);
        let all = width + format.digits;
        let distance = self.resize(self.add_number(exponent, 1), all);
        let moved = self.make(Op::BvShl, &[self.resize(number.scaled.digits, all), distance]);
        let moved = self.if_else(is_tiny, self.zeros(all), moved);
        let has_more = self.not(self.is_zero(self.field(moved, format.digits - 2, 0)));
        let is_something = self.all(&[is_tiny, self.not(number.is_zero)]);
        Whole {
            integer: self.top(moved, width),
            rest: Rest {
                half: self.has_bit(moved, format.digits - 1),
                more: self.any(&[has_more, is_something]),
            },
            is_too_large: self.not(self.is_below(exponent, width.into())),
        }
    }

    /// The nearest whole number without its sign. It has a bit more than `whole`.
    fn nearest(&self, mode: Mode, is_negative: Term, whole: &Whole) -> Term {
        let is_odd = self.has_bit(whole.integer, 0);
        let is_up = self.rounds_up(mode, is_negative, is_odd, whole.rest);
        let width = self.width(whole.integer) + 1;
        self.add(self.resize(whole.integer, width), self.resize(self.bit(is_up), width))
    }

    pub(crate) fn round_to_integral(&self, format: Format, mode: Mode, bits: Term) -> Term {
        let number = self.unpack(format, bits);
        let is_negative = number.scaled.is_negative;
        // Numbers with more digits than that in front of the point are whole.
        let whole = self.whole(format, number, format.digits - 1);
        let nearest = self.nearest(mode, is_negative, &whole);
        let result = self.with_size(format, mode, is_negative, nearest);
        let zero = self.signed_zero(format, is_negative);
        let is_same = self.any(&[number.is_infinite, number.is_zero, whole.is_too_large]);
        let cases = [(is_same, bits), (self.is_zero(nearest), zero)];
        self.unless(format, number.is_nan, &cases, result)
    }

    /// The nearest number to a whole one that isn't zero.
    fn with_size(&self, format: Format, mode: Mode, is_negative: Term, size: Term) -> Term {
        let highest = i64::from(self.width(size)) - 1;
        let exponent = self.number(signed_width(highest), highest);
        let whole = Scaled { is_negative, exponent, digits: size, range: (highest, highest) };
        self.round(format, mode, self.normalized(whole))
    }

    /// The nearest number to a whole one, with or without a sign.
    pub(crate) fn word_to_float(
        &self,
        format: Format,
        mode: Mode,
        word: Term,
        is_signed: bool,
    ) -> Term {
        let is_negative = if is_signed { self.is_negative(word) } else { self.no() };
        let size = self.if_else(is_negative, self.make(Op::BvNeg, &[word]), word);
        let result = self.with_size(format, mode, is_negative, size);
        self.if_else(self.is_zero(word), self.zeros(format.width()), result)
    }

    /// The nearest whole number as a word, and whether it fits.
    pub(crate) fn float_to_word(
        &self,
        format: Format,
        mode: Mode,
        bits: Term,
        (width, is_signed): (u32, bool),
    ) -> (Term, Term) {
        let number = self.unpack(format, bits);
        let whole = self.whole(format, number, width);
        let size = self.nearest(mode, number.scaled.is_negative, &whole);
        let word = self.field(size, width - 1, 0);
        let opposite = self.make(Op::BvNeg, &[word]);
        let fits = self.size_fits(size, number.scaled.is_negative, is_signed);
        // Zero has no exponent that means anything.
        let is_open = [number.is_nan, number.is_infinite, whole.is_too_large, self.not(fits)];
        let fits = self.any(&[number.is_zero, self.not(self.any(&is_open))]);
        let result = self.if_else(number.scaled.is_negative, opposite, word);
        (self.if_else(number.is_zero, self.zeros(width), result), fits)
    }

    /// Whether a word that is one bit shorter than this size can hold the number.
    fn size_fits(&self, size: Term, is_negative: Term, is_signed: bool) -> Term {
        let width = self.width(size) - 1;
        if !is_signed {
            let is_short = self.not(self.has_bit(size, width));
            return self.if_else(is_negative, self.is_zero(size), is_short);
        }
        let is_short = self.is_zero(self.field(size, width, width - 1));
        let least = self.constant(&Bits::min_signed(width).zero_extend(1));
        let is_least = self.all(&[is_negative, self.equal(size, least)]);
        self.any(&[is_short, is_least])
    }

    fn both_zero(&self, a: Term, b: Term) -> Term {
        self.is_zero(self.make(Op::BvOr, &[self.size(a), self.size(b)]))
    }

    fn are_numbers(&self, format: Format, a: Term, b: Term) -> Term {
        self.not(self.any(&[self.is_nan(format, a), self.is_nan(format, b)]))
    }

    /// Whether the first number is less.
    pub(crate) fn is_less(&self, format: Format, a: Term, b: Term) -> Term {
        let (up, down) =
            (self.less(self.size(a), self.size(b)), self.less(self.size(b), self.size(a)));
        let is_nonzero = self.not(self.both_zero(a, b));
        let is_negative = self.is_negative(b);
        let below = self.if_else(is_negative, down, is_nonzero);
        let above = self.all(&[self.not(is_negative), up]);
        let is_less = self.if_else(self.is_negative(a), below, above);
        self.all(&[self.are_numbers(format, a, b), is_less])
    }

    /// Whether both are the same number, as `fp.eq` means it.
    pub(crate) fn is_same_number(&self, format: Format, a: Term, b: Term) -> Term {
        let is_same = self.any(&[self.both_zero(a, b), self.equal(a, b)]);
        self.all(&[self.are_numbers(format, a, b), is_same])
    }

    /// A word that stands for a way to round, if it comes from outside.
    pub(crate) fn known_mode(&self, word: Term) -> Term {
        let last = self.number(3, mode_number(Rounding::Zero));
        self.if_else(self.at_most(word, last), word, last)
    }
}
