//! Arithmetic on numbers made of wires. The lowest bit comes first.

use zorn_term::Bits;

use crate::graph::{Graph, Wire};

/// The negation of every bit.
pub(crate) fn not(bits: &[Wire]) -> Vec<Wire> {
    bits.iter().map(|&bit| !bit).collect()
}

/// A number that is known.
pub(crate) fn constant(value: &Bits) -> Vec<Wire> {
    (0..value.width()).map(|place| value.bit(place).into()).collect()
}

/// The number, if all of its bits are known.
pub(crate) fn as_constant(bits: &[Wire]) -> Option<Bits> {
    let is_known = |&bit: &Wire| bit == Wire::FALSE || bit == Wire::TRUE;
    let values = || bits.iter().map(|&bit| bit == Wire::TRUE).collect::<Vec<bool>>();
    bits.iter().all(is_known).then(|| Bits::from_bits(&values()))
}

impl Graph {
    /// `a + b + carry`, without the last carry.
    pub(crate) fn add(&mut self, a: &[Wire], b: &[Wire], mut carry: Wire) -> Vec<Wire> {
        let mut sum = Vec::with_capacity(a.len());
        for (&a, &b) in a.iter().zip(b) {
            let differ = self.xor(a, b);
            sum.push(self.xor(differ, carry));
            carry = self.ite(differ, carry, a);
        }
        sum
    }

    /// `a - b`.
    pub(crate) fn subtract(&mut self, a: &[Wire], b: &[Wire]) -> Vec<Wire> {
        self.add(a, &not(b), Wire::TRUE)
    }

    /// `a < b` for numbers without a sign.
    ///
    /// These are the carries of `a - b`. A program often needs both, and then they
    /// share their gates.
    pub(crate) fn less(&mut self, a: &[Wire], b: &[Wire]) -> Wire {
        let mut carry = Wire::TRUE;
        for (&a, &b) in a.iter().zip(b) {
            let differ = self.xor(a, !b);
            carry = self.ite(differ, carry, a);
        }
        !carry
    }

    /// `a < b` for numbers whose highest bit is a sign.
    pub(crate) fn less_signed(&mut self, a: &[Wire], b: &[Wire]) -> Wire {
        // Without a sign, the numbers have the same order after adding the same
        // power of two to both.
        let shifted = |bits: &[Wire]| {
            let mut bits = bits.to_vec();
            let sign = bits.last_mut().expect("a number has at least one bit");
            *sign = !*sign;
            bits
        };
        self.less(&shifted(a), &shifted(b))
    }

    pub(crate) fn equal(&mut self, a: &[Wire], b: &[Wire]) -> Wire {
        a.iter().zip(b).fold(Wire::TRUE, |equal, (&a, &b)| {
            let differ = self.xor(a, b);
            self.and(equal, !differ)
        })
    }

    pub(crate) fn choose(&mut self, condition: Wire, then: &[Wire], other: &[Wire]) -> Vec<Wire> {
        then.iter().zip(other).map(|(&then, &other)| self.ite(condition, then, other)).collect()
    }

    /// `a * b`: each true bit of `b` adds a shifted copy of `a`.
    pub(crate) fn multiply(&mut self, a: &[Wire], b: &[Wire]) -> Vec<Wire> {
        if let Some(factor) = as_constant(b) {
            return self.multiply_by_value(a, &factor);
        }
        let zeros = |bits: &[Wire]| bits.iter().filter(|&&bit| bit == Wire::FALSE).count();
        let (a, b) = if zeros(a) > zeros(b) { (b, a) } else { (a, b) };
        let mut sum = vec![Wire::FALSE; a.len()];
        for (place, &bit) in b.iter().enumerate().filter(|&(_, &bit)| bit != Wire::FALSE) {
            let row: Vec<Wire> =
                a[..a.len() - place].iter().map(|&wire| self.and(wire, bit)).collect();
            self.add_shifted(&mut sum, &row, place, false);
        }
        sum
    }

    /// Add `row`, moved up by `place` bits, or subtract it.
    fn add_shifted(&mut self, sum: &mut [Wire], row: &[Wire], place: usize, subtract: bool) {
        let high = &mut sum[place..];
        let result =
            if subtract { self.subtract(high, row) } else { self.add(high, row, Wire::FALSE) };
        high.copy_from_slice(&result);
    }

    /// Multiply by a known number, with as few additions as its digits allow.
    fn multiply_by_value(&mut self, a: &[Wire], factor: &Bits) -> Vec<Wire> {
        let ones: Vec<(usize, bool)> = (0..a.len())
            .filter(|&place| factor.bit(place as u32))
            .map(|place| (place, false))
            .collect();
        let mut digits = signed_digits(factor);
        if digits.len() >= ones.len() {
            digits = ones;
        }
        // The first addition is to zero, which costs nothing. A subtraction does.
        digits.sort_by_key(|&(place, negative)| (negative, place));
        let mut sum = vec![Wire::FALSE; a.len()];
        for (place, negative) in digits {
            self.add_shifted(&mut sum, &a[..a.len() - place], place, negative);
        }
        sum
    }

    /// `a / b` and the rest, by long division. Division by zero gives what SMT-LIB
    /// wants without further care: every step fits, so the quotient is all ones,
    /// and nothing is subtracted, so the rest is `a`.
    pub(crate) fn divide(&mut self, a: &[Wire], b: &[Wire]) -> (Vec<Wire>, Vec<Wire>) {
        let width = a.len();
        // Whether `b` has no bits from each place on.
        let mut is_short = vec![Wire::TRUE; width + 1];
        for place in (0..width).rev() {
            is_short[place] = self.and(is_short[place + 1], !b[place]);
        }
        let mut quotient = vec![Wire::FALSE; width];
        let mut rest: Vec<Wire> = Vec::new();
        for place in (0..width).rev() {
            // The rest is a number of as many bits as `a` has given so far.
            rest.insert(0, a[place]);
            let low = &b[..rest.len()];
            let is_less = self.less(&rest, low);
            let fits = self.and(!is_less, is_short[rest.len()]);
            let difference = self.subtract(&rest, low);
            rest = self.choose(fits, &difference, &rest);
            quotient[place] = fits;
        }
        (quotient, rest)
    }

    /// Move the bits down by `amount` places, and fill up with `fill`.
    pub(crate) fn shift_right(&mut self, a: &[Wire], amount: &[Wire], fill: Wire) -> Vec<Wire> {
        let mut result = a.to_vec();
        let mut too_far = Wire::FALSE;
        for (place, &bit) in amount.iter().enumerate() {
            match 1usize.checked_shl(place as u32).filter(|&distance| distance < a.len()) {
                Some(distance) => {
                    let mut moved = result[distance..].to_vec();
                    moved.resize(a.len(), fill);
                    result = self.choose(bit, &moved, &result);
                }
                None => too_far = self.or(too_far, bit),
            }
        }
        self.choose(too_far, &vec![fill; a.len()], &result)
    }

    /// Move the bits up by `amount` places.
    pub(crate) fn shift_left(&mut self, a: &[Wire], amount: &[Wire]) -> Vec<Wire> {
        let reversed: Vec<Wire> = a.iter().rev().copied().collect();
        let mut result = self.shift_right(&reversed, amount, Wire::FALSE);
        result.reverse();
        result
    }
}

/// The places of a number's digits 1 and -1, with whether they are negative. No two
/// are neighbours, so there are as few as possible: 7 is `8 - 1`.
fn signed_digits(number: &Bits) -> Vec<(usize, bool)> {
    let bit = |place: u32| place < number.width() && number.bit(place);
    let mut digits = Vec::new();
    let mut carry = false;
    for place in 0..number.width() {
        if bit(place) != carry {
            // Another one follows, so this one starts a block.
            carry = bit(place + 1);
            digits.push((place as usize, carry));
        }
    }
    digits
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_digits_are_few_and_add_up() {
        for number in 0..256u64 {
            let digits = signed_digits(&Bits::new(8, number));
            let sum = digits.iter().fold(0i64, |sum, &(place, negative)| {
                if negative { sum - (1 << place) } else { sum + (1 << place) }
            });
            assert_eq!(sum.rem_euclid(256), number as i64);
            assert!(
                digits.windows(2).all(|pair| pair[0].0 + 1 < pair[1].0),
                "{number}: {digits:?}"
            );
        }
    }
}
