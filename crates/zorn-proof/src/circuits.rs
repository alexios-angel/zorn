//! What each operator does to single bits.
//!
//! These circuits aren't small, but simple, so that a checker can build them again. They
//! are the ones of cvc5 and of Carcara, which checks Alethe proofs (Andreotti, Lachnitt
//! and Barbosa, "Carcara: An Efficient Proof Checker and Elaborator for SMT Proofs in the
//! Alethe Format", TACAS 2023; see `src/checker/rules/bitvectors.rs` there). The lowest
//! bit comes first.

use zorn_term::{Op, Term, Terms};

/// The formula or the bits that a term stands for, and the name of the rule that says so.
/// All bit-vectors among the arguments have to be given by their bits. There is no rule for
/// an operator that is rewritten before.
pub fn circuit(terms: &mut Terms, term: Term) -> Option<(&'static str, Term)> {
    let args = terms.args(term).to_vec();
    let bits: Vec<Vec<Term>> = args.iter().map(|&arg| terms.args(arg).to_vec()).collect();
    let params: Vec<usize> = terms.params(term).map(|param| param as usize).collect();
    let op = terms.op(term);
    let mut gates = Gates { terms };
    let (rule, result) = match (op, &bits[..]) {
        (Op::Eq, [x, y]) => return Some(("bitblast_equal", gates.equal(x, y))),
        (Op::BvUlt, [x, y]) => return Some(("bitblast_ult", gates.less(x, y))),
        (Op::BvSlt, [x, y]) => return Some(("bitblast_slt", gates.less_signed(x, y))),
        (Op::BvNot, [x]) => ("bitblast_not", x.iter().map(|&x| gates.not(x)).collect()),
        (Op::BvAnd, [x, y]) => ("bitblast_and", gates.bitwise(Op::And, x, y)),
        (Op::BvXor, [x, y]) => ("bitblast_xor", gates.bitwise(Op::Xor, x, y)),
        (Op::BvAdd, [x, y]) => {
            let zero = gates.bit(false);
            ("bitblast_add", gates.add(x, y, zero).0)
        }
        (Op::BvMul, [x, y]) => ("bitblast_mult", gates.multiply(x, y)),
        (Op::BvUdiv, [x, y]) => ("bitblast_udiv", gates.divide(x, y).0),
        (Op::BvUrem, [x, y]) => ("bitblast_urem", gates.divide(x, y).1),
        (Op::BvShl, [x, y]) => ("bitblast_shl", gates.shift(op, x, y)),
        (Op::BvLshr, [x, y]) => ("bitblast_lshr", gates.shift(op, x, y)),
        (Op::BvAshr, [x, y]) => ("bitblast_ashr", gates.shift(op, x, y)),
        (Op::Concat, [high, low]) => ("bitblast_concat", [&low[..], high].concat()),
        (Op::Extract, [x]) => ("bitblast_extract", x[params[1]..=params[0]].to_vec()),
        (Op::SignExtend, [x]) => {
            let mut extended = x.clone();
            extended.resize(x.len() + params[0], x[x.len() - 1]);
            ("bitblast_sign_extend", extended)
        }
        (Op::Ite, [_, x, y]) => {
            let choose = |(&x, &y)| gates.gate(Op::Ite, &[args[0], x, y]);
            ("bitblast_ite", x.iter().zip(y).map(choose).collect())
        }
        _ => return None,
    };
    Some((rule, terms.make(Op::FromBits, &result)))
}

struct Gates<'a> {
    terms: &'a mut Terms,
}

impl Gates<'_> {
    fn gate(&mut self, op: Op, args: &[Term]) -> Term {
        self.terms.make(op, args)
    }

    fn bit(&mut self, value: bool) -> Term {
        self.terms.bool(value)
    }

    fn not(&mut self, x: Term) -> Term {
        self.gate(Op::Not, &[x])
    }

    fn bitwise(&mut self, op: Op, x: &[Term], y: &[Term]) -> Vec<Term> {
        x.iter().zip(y).map(|(&x, &y)| self.gate(op, &[x, y])).collect()
    }

    /// `(or (and a b) (and c d))`
    fn either(&mut self, [a, b]: [Term; 2], [c, d]: [Term; 2]) -> Term {
        let (first, second) = (self.gate(Op::And, &[a, b]), self.gate(Op::And, &[c, d]));
        self.gate(Op::Or, &[first, second])
    }

    fn equal(&mut self, x: &[Term], y: &[Term]) -> Term {
        match self.bitwise(Op::Eq, x, y)[..] {
            [one] => one,
            ref all => self.gate(Op::And, all),
        }
    }

    /// `x < y` without a sign. The highest bit in which they differ decides.
    fn less(&mut self, x: &[Term], y: &[Term]) -> Term {
        let mut result = None;
        for (&x, &y) in x.iter().zip(y) {
            let not_x = self.not(x);
            result = Some(match result {
                None => self.gate(Op::And, &[not_x, y]),
                Some(result) => {
                    let equal = self.gate(Op::Eq, &[x, y]);
                    self.either([equal, result], [not_x, y])
                }
            });
        }
        result.expect("a bit-vector has at least one bit")
    }

    fn less_signed(&mut self, x: &[Term], y: &[Term]) -> Term {
        let high = x.len() - 1;
        let positive = self.not(y[high]);
        if high == 0 {
            return self.gate(Op::And, &[x[0], positive]);
        }
        let below = self.less(&x[..high], &y[..high]);
        let equal = self.gate(Op::Eq, &[x[high], y[high]]);
        self.either([equal, below], [x[high], positive])
    }

    /// The sum of two numbers and a bit, and the last carry.
    fn add(&mut self, x: &[Term], y: &[Term], mut carry: Term) -> (Vec<Term>, Term) {
        let mut sum = Vec::with_capacity(x.len());
        for (&x, &y) in x.iter().zip(y) {
            let differ = self.gate(Op::Xor, &[x, y]);
            sum.push(self.gate(Op::Xor, &[differ, carry]));
            carry = self.either([x, y], [differ, carry]);
        }
        (sum, carry)
    }

    /// `x * y`: each true bit of `y` adds a shifted copy of `x`.
    fn multiply(&mut self, x: &[Term], y: &[Term]) -> Vec<Term> {
        let zero = self.bit(false);
        let mut sum = Vec::new();
        for (place, &bit) in y.iter().enumerate() {
            let row: Vec<Term> =
                x[..x.len() - place].iter().map(|&x| self.gate(Op::And, &[bit, x])).collect();
            if place == 0 {
                sum = row;
            } else {
                let high = self.add(&sum[place..], &row, zero).0;
                sum.splice(place.., high);
            }
        }
        sum
    }

    /// Move the bits of `x` by `y` places.
    fn shift(&mut self, op: Op, x: &[Term], y: &[Term]) -> Vec<Term> {
        let width = x.len();
        let place_of = |place: usize| place < usize::BITS as usize && width >> place & 1 == 1;
        let limit: Vec<Term> = (0..width).map(|place| self.bit(place_of(place))).collect();
        let is_near = self.less(y, &limit);
        let fill = if op == Op::BvAshr { x[width - 1] } else { self.bit(false) };
        let mut result = x.to_vec();
        for (stage, &bit) in y.iter().enumerate().take_while(|(stage, _)| 1 << stage < width) {
            let distance = 1 << stage;
            let far = self.not(bit);
            result = (0..width)
                .map(|place| match op {
                    Op::BvShl => {
                        let moved = place.checked_sub(distance).map_or(fill, |from| result[from]);
                        self.gate(Op::Ite, &[bit, moved, result[place]])
                    }
                    _ if place + distance >= width => {
                        self.gate(Op::Ite, &[bit, fill, result[place]])
                    }
                    _ => self.gate(Op::Ite, &[far, result[place], result[place + distance]]),
                })
                .collect();
        }
        result.into_iter().map(|bit| self.gate(Op::Ite, &[is_near, bit, fill])).collect()
    }

    /// `x / y` and the rest, by long division: first for `x` without its lowest bit, then
    /// for `x`.
    fn divide(&mut self, x: &[Term], y: &[Term]) -> (Vec<Term>, Vec<Term>) {
        let (yes, no) = (self.bit(true), self.bit(false));
        let zeros = vec![no; x.len()];
        let not_y: Vec<Term> = y.iter().map(|&y| self.not(y)).collect();
        let (mut quotient, mut rest) = (zeros.clone(), zeros.clone());
        // Without bits that can be true, the quotient and the rest are zero.
        let len = x.iter().rposition(|&bit| bit != no).map_or(0, |last| last + 1);
        for place in (0..len).rev() {
            let mut high = x[place..].to_vec();
            high.resize(x.len(), no);
            quotient.rotate_right(1);
            rest.rotate_right(1);
            (quotient[0], rest[0]) = (no, no);
            let is_one = self.gate(Op::Eq, &[x[place], yes]);
            let is_odd = self.gate(Op::Ite, &[is_one, yes, no]);
            rest = self.add(&rest, &zeros, is_odd).0;
            let (difference, carry) = self.add(&rest, &not_y, yes);
            let is_negative = self.not(carry);
            quotient[0] = self.gate(Op::Ite, &[is_negative, quotient[0], yes]);
            rest = self.choose(is_negative, &rest, &difference);
            let (_, carry) = self.add(&high, &not_y, yes);
            let is_less = self.not(carry);
            quotient = self.choose(is_less, &zeros, &quotient);
            rest = self.choose(is_less, &high, &rest);
        }
        let is_zero = self.equal(y, &zeros);
        (self.choose(is_zero, &vec![yes; x.len()], &quotient), self.choose(is_zero, x, &rest))
    }

    fn choose(&mut self, condition: Term, x: &[Term], y: &[Term]) -> Vec<Term> {
        x.iter().zip(y).map(|(&x, &y)| self.gate(Op::Ite, &[condition, x, y])).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zorn_term::{Bits, Evaluator, Model, Value};

    /// Every operator gives the right bits for all inputs of a width.
    #[test]
    fn circuits_do_what_the_operators_mean() {
        let ops = [
            Op::Eq,
            Op::BvUlt,
            Op::BvSlt,
            Op::BvAnd,
            Op::BvXor,
            Op::BvAdd,
            Op::BvMul,
            Op::BvUdiv,
            Op::BvUrem,
            Op::BvShl,
            Op::BvLshr,
            Op::BvAshr,
            Op::Concat,
        ];
        for width in 1..=5 {
            let mut terms = Terms::new();
            let sort = terms.bit_vec_sort(width);
            let numbers = [terms.constant("x", sort), terms.constant("y", sort)];
            let [x, y] = numbers.map(|number| {
                let bit = |place| terms.make_indexed(Op::BitOf, &[place], &[number]);
                let bits: Vec<Term> = (0..width).map(bit).collect();
                terms.make(Op::FromBits, &bits)
            });
            let choice = terms.make_indexed(Op::BitOf, &[0], &[x]);
            let mut cases: Vec<Term> = ops.iter().map(|&op| terms.make(op, &[x, y])).collect();
            cases.push(terms.make(Op::BvNot, &[x]));
            cases.push(terms.make(Op::Ite, &[choice, x, y]));
            cases.push(terms.make_indexed(Op::SignExtend, &[3], &[x]));
            cases.push(terms.make_indexed(Op::Extract, &[width - 1, width / 2], &[x]));
            let results: Vec<Term> =
                cases.iter().map(|&case| circuit(&mut terms, case).unwrap().1).collect();
            for number in 0..1u64 << (2 * width) {
                let mut model = Model::default();
                for (term, number) in numbers.into_iter().zip([number, number >> width]) {
                    let function = terms.function(term).unwrap();
                    model.set(&terms, function, vec![], Value::Bits(Bits::new(width, number)));
                }
                let mut values = Evaluator::new(&terms, &model);
                for (&case, &result) in cases.iter().zip(&results) {
                    let name = terms.op(case).name();
                    assert_eq!(values.value(result), values.value(case), "{name} {width} {number}");
                }
            }
        }
    }
    /// The bits of a number, as `true` and `false`.
    fn known_bits(terms: &mut Terms, width: u32, number: u64) -> Term {
        let bits: Vec<Term> =
            (0..width).map(|place| terms.bool(number >> place & 1 == 1)).collect();
        terms.make(Op::FromBits, &bits)
    }

    /// Division is shorter if the first number has zeros at its end that everybody can see.
    #[test]
    fn known_bits_can_be_divided() {
        let (width, nothing) = (3, Model::default());
        let mut terms = Terms::new();
        for case in 0..1 << (2 * width) {
            let x = known_bits(&mut terms, width, case);
            let y = known_bits(&mut terms, width, case >> width);
            for op in [Op::BvUdiv, Op::BvUrem] {
                let term = terms.make(op, &[x, y]);
                let result = circuit(&mut terms, term).unwrap().1;
                let mut values = Evaluator::new(&terms, &nothing);
                assert_eq!(values.value(result), values.value(term), "{op:?} {case}");
            }
        }
    }
}
