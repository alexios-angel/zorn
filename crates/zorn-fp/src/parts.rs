//! Taking numbers apart, and rounding them.

use zorn_term::{Float, Format, Op, Rounding, Term};

use crate::words::Words;

/// A number in its parts. If it's NaN, infinite or zero, the exponent and the digits mean
/// nothing, but the digits of zero are zero.
#[derive(Clone, Copy)]
pub(crate) struct Parts {
    pub(crate) is_nan: Term,
    pub(crate) is_infinite: Term,
    pub(crate) is_zero: Term,
    pub(crate) scaled: Scaled,
}

/// The number `digits * 2^exponent`, with the point behind the first digit. Zero has no first
/// digit that is set, but all other numbers have.
#[derive(Clone, Copy)]
pub(crate) struct Scaled {
    pub(crate) is_negative: Term,
    /// A word with a sign.
    pub(crate) exponent: Term,
    pub(crate) digits: Term,
    /// The lowest and the highest exponent that can occur.
    pub(crate) range: (i64, i64),
}

/// The ways to round that a term can stand for.
#[derive(Clone, Copy)]
pub(crate) struct Mode {
    is_even: Term,
    is_away: Term,
    is_up: Term,
    pub(crate) is_down: Term,
}

/// How a number continues behind its last digit.
#[derive(Clone, Copy)]
pub(crate) struct Rest {
    /// The next digit.
    pub(crate) half: Term,
    /// Whether any digit after that is set.
    pub(crate) more: Term,
}

/// The exponent of the smallest number that has all digits.
fn least_normal(format: Format) -> i64 {
    1 - format.bias()
}

/// How many bits a number with a sign needs that is at most this far from zero.
pub(crate) fn signed_width(most: i64) -> u32 {
    most.unsigned_abs().max(1).ilog2() + 2
}

/// How many bits an exponent in this range needs.
fn range_width(range: (i64, i64)) -> u32 {
    signed_width(range.0).max(signed_width(range.1))
}

/// The number of a way to round in circuits.
pub(crate) fn mode_number(mode: Rounding) -> i64 {
    Rounding::ALL.iter().position(|&other| other == mode).expect("all of them are there") as i64
}

impl Words<'_> {
    pub(crate) fn mode(&self, word: Term) -> Mode {
        let is = |mode| self.is(word, mode_number(mode));
        Mode {
            is_even: is(Rounding::NearestEven),
            is_away: is(Rounding::NearestAway),
            is_up: is(Rounding::Positive),
            is_down: is(Rounding::Negative),
        }
    }

    pub(crate) fn nan(&self, format: Format) -> Term {
        self.constant(Float::nan(format).bits())
    }

    /// Infinity without its sign.
    fn size_of_infinity(&self, format: Format) -> Term {
        self.constant(&Float::infinity(format, false).bits().extract(format.width() - 2, 0))
    }

    /// Infinity with a sign.
    pub(crate) fn infinity(&self, format: Format, is_negative: Term) -> Term {
        self.with_sign(is_negative, self.size_of_infinity(format))
    }

    /// Zero with a sign.
    pub(crate) fn signed_zero(&self, format: Format, is_negative: Term) -> Term {
        self.with_sign(is_negative, self.zeros(format.width() - 1))
    }

    fn with_sign(&self, is_negative: Term, size: Term) -> Term {
        self.join(self.bit(is_negative), size)
    }

    /// The bits of a number without the one of its sign.
    pub(crate) fn size(&self, bits: Term) -> Term {
        self.field(bits, self.width(bits) - 2, 0)
    }

    pub(crate) fn is_negative(&self, bits: Term) -> Term {
        self.has_bit(bits, self.width(bits) - 1)
    }

    /// Whether the stored exponent and the stored digits are zero, and whether the exponent is
    /// as large as that of infinity.
    pub(crate) fn kind(&self, format: Format, bits: Term) -> [Term; 3] {
        let exponent = self.field(bits, format.width() - 2, format.digits - 1);
        let digits = self.field(bits, format.digits - 2, 0);
        [self.is_zero(exponent), self.is_zero(digits), self.is(exponent, -1)]
    }

    pub(crate) fn is_nan(&self, format: Format, bits: Term) -> Term {
        let [_, no_digits, is_highest] = self.kind(format, bits);
        self.all(&[is_highest, self.not(no_digits)])
    }

    /// The same number, but NaN has the usual bits.
    pub(crate) fn with_one_nan(&self, format: Format, bits: Term) -> Term {
        self.if_else(self.is_nan(format, bits), self.nan(format), bits)
    }

    /// The number with the other sign.
    pub(crate) fn negative(&self, bits: Term) -> Term {
        self.with_sign(self.not(self.is_negative(bits)), self.size(bits))
    }

    /// Take a stored number apart.
    pub(crate) fn unpack(&self, format: Format, bits: Term) -> Parts {
        let [is_low, no_digits, is_highest] = self.kind(format, bits);
        let is_negative = self.is_negative(bits);
        let stored = self.field(bits, format.digits - 2, 0);
        // Small numbers have the least exponent, and zeros before their first digit.
        let least = least_normal(format);
        let exponent = self.number(signed_width(least - 1), least - 1);
        let small = Scaled { is_negative, exponent, digits: stored, range: (least - 1, least - 1) };
        let small = self.normalized(small);
        let small = Scaled { digits: self.with_zeros(small.digits, 1), ..small };
        let exponent = self.field(bits, format.width() - 2, format.digits - 1);
        let normal = Scaled {
            is_negative,
            exponent: self.add_number(self.resize(exponent, format.exponent + 1), -format.bias()),
            digits: self.join(self.number(1, 1), stored),
            range: (least, format.bias()),
        };
        Parts {
            is_nan: self.all(&[is_highest, self.not(no_digits)]),
            is_infinite: self.all(&[is_highest, no_digits]),
            is_zero: self.all(&[is_low, no_digits]),
            scaled: self.choose(is_low, small, normal),
        }
    }

    /// The same number with its first digit in front, unless it's zero.
    pub(crate) fn normalized(&self, number: Scaled) -> Scaled {
        let (digits, distance) = self.normalize(number.digits);
        // A zero in front, because the distance has no sign.
        let distance = self.resize(distance, self.width(distance) + 1);
        let exponent = self.exact(Op::BvSub, number.exponent, distance);
        let (lowest, highest) = number.range;
        Scaled {
            exponent,
            digits,
            range: (lowest + 1 - i64::from(self.width(digits)), highest),
            ..number
        }
    }

    /// Like [`Words::normalized`], for a number that has one zero at most before its first digit.
    pub(crate) fn nearly_normalized(&self, number: Scaled) -> Scaled {
        let is_done = self.has_bit(number.digits, self.width(number.digits) - 1);
        let moved = self.push(number.digits, self.zeros(1));
        let step = self.join(self.zeros(1), self.bit(self.not(is_done)));
        Scaled {
            exponent: self.exact(Op::BvSub, number.exponent, step),
            digits: self.if_else(is_done, number.digits, moved),
            range: (number.range.0 - 1, number.range.1),
            ..number
        }
    }

    /// One of two numbers.
    pub(crate) fn choose(&self, condition: Term, yes: Scaled, no: Scaled) -> Scaled {
        let range = (yes.range.0.min(no.range.0), yes.range.1.max(no.range.1));
        let exponents = [yes, no].map(|one| self.resize_signed(one.exponent, range_width(range)));
        Scaled {
            is_negative: self.if_else(condition, yes.is_negative, no.is_negative),
            exponent: self.if_else(condition, exponents[0], exponents[1]),
            digits: self.if_else(condition, yes.digits, no.digits),
            range,
        }
    }

    /// Whether the size of a number between two others becomes that of the larger one.
    pub(crate) fn rounds_up(
        &self,
        mode: Mode,
        is_negative: Term,
        is_odd: Term,
        rest: Rest,
    ) -> Term {
        let is_inexact = self.any(&[rest.half, rest.more]);
        self.any(&[
            self.all(&[mode.is_even, rest.half, self.any(&[rest.more, is_odd])]),
            self.all(&[mode.is_away, rest.half]),
            self.all(&[mode.is_up, self.not(is_negative), is_inexact]),
            self.all(&[mode.is_down, is_negative, is_inexact]),
        ])
    }

    /// What a number becomes that is larger than all others.
    fn too_large(&self, format: Format, mode: Mode, is_negative: Term) -> Term {
        let up = self.all(&[mode.is_up, self.not(is_negative)]);
        let down = self.all(&[mode.is_down, is_negative]);
        let is_infinite = self.any(&[mode.is_even, mode.is_away, up, down]);
        let infinity = self.size_of_infinity(format);
        self.if_else(is_infinite, infinity, self.add_number(infinity, -1))
    }

    /// The bits of the number that is next to an exact one, which isn't zero.
    ///
    /// The last digit can say that the exact number has more digits after it, if there are at
    /// least two more digits than the format has.
    pub(crate) fn round(&self, format: Format, mode: Mode, number: Scaled) -> Term {
        let missing = (format.digits + 2).saturating_sub(self.width(number.digits));
        let digits = self.with_zeros(number.digits, missing);
        // The exponent as it is stored. It isn't positive if the number is too small for that.
        let width = self.width(number.exponent).max(signed_width(format.bias() + 1)) + 2;
        let exponent = self.resize_signed(number.exponent, width);
        let mut stored = (self.add_number(exponent, format.bias()), digits);
        if number.range.0 < least_normal(format) {
            stored = self.with_least_exponent(stored.0, stored.1);
        }
        let mut size = self.rounded_size(format, mode, number.is_negative, stored);
        if number.range.1 > format.bias() {
            let is_in_range = self.is_below(stored.0, format.bias() * 2 + 1);
            size =
                self.if_else(is_in_range, size, self.too_large(format, mode, number.is_negative));
        }
        self.with_sign(number.is_negative, size)
    }

    /// The stored bits without the sign, if the number isn't too large.
    fn rounded_size(
        &self,
        format: Format,
        mode: Mode,
        is_negative: Term,
        (exponent, digits): (Term, Term),
    ) -> Term {
        let kept = self.top(digits, format.digits);
        let places = self.width(digits) - format.digits;
        let more = self.not(self.is_zero(self.field(digits, places - 2, 0)));
        let rest = Rest { half: self.has_bit(digits, places - 1), more };
        let is_up = self.rounds_up(mode, is_negative, self.has_bit(kept, 0), rest);
        // If all digits are 1, rounding up gives the next exponent with zeros behind it.
        let exponent = self.field(exponent, format.exponent - 1, 0);
        let stored = self.join(exponent, self.field(kept, format.digits - 2, 0));
        self.add(stored, self.resize(self.bit(is_up), format.width() - 1))
    }

    /// Give a number that is too small for its digits the least exponent, and zeros before
    /// the first digit. Then the stored exponent is 0.
    fn with_least_exponent(&self, exponent: Term, digits: Term) -> (Term, Term) {
        let width = self.width(exponent);
        let (zero, one) = (self.zeros(width), self.number(width, 1));
        let is_small = self.is_below(exponent, 1);
        let distance = self.if_else(is_small, self.sub(one, exponent), zero);
        (self.if_else(is_small, zero, exponent), self.shift_out(digits, distance))
    }
}
