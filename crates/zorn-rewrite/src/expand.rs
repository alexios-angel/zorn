//! Multiplying out sums, to see whether their products cancel.

use std::collections::BTreeMap;

use zorn_term::{Bits, Op, Term, Terms};

use crate::sum::{Sum, is_sum};

/// Products of terms with their factors, none of them zero. The empty product is 1.
type Expanded = BTreeMap<Vec<Term>, Bits>;

/// How many sums may be opened, and how many products may come out.
const MAX_WORK: usize = 64;

/// The same sum multiplied out, if all products cancel. Otherwise it stays as it is, because
/// `x * (y + z)` needs one circuit for a product, and `x * y + x * z` needs two.
pub(crate) fn without_products(terms: &Terms, sum: &Sum) -> Option<Sum> {
    if !sum.parts.iter().any(|&(term, _)| is_open(terms, term)) {
        return None;
    }
    let mut constant = Bits::zero(sum.constant.width());
    let mut parts = Vec::new();
    for (product, factor) in expand(terms, sum, &mut 0)? {
        match product[..] {
            [] => constant = factor,
            [term] => parts.push((term, factor)),
            _ => return None,
        }
    }
    Some(Sum { parts, constant })
}

/// Whether there is something in a term to multiply out.
fn is_open(terms: &Terms, term: Term) -> bool {
    is_sum(terms, term) || terms.op(term) == Op::BvMul
}

/// Multiply out a sum. Nothing, if that is too much work.
fn expand(terms: &Terms, sum: &Sum, opened: &mut usize) -> Option<Expanded> {
    *opened += 1;
    if *opened > MAX_WORK {
        return None;
    }
    let mut result = Expanded::new();
    add(&mut result, Vec::new(), &sum.constant);
    for (term, factor) in &sum.parts {
        for (product, by) in expand_part(terms, *term, opened)? {
            add(&mut result, product, &by.mul(factor));
        }
    }
    Some(result)
}

/// Multiply out one part of a sum, which is a product or a single term.
fn expand_part(terms: &Terms, term: Term, opened: &mut usize) -> Option<Expanded> {
    let one = Bits::one(terms.width(term));
    let is_product = terms.op(term) == Op::BvMul;
    let args = if is_product { terms.args(term) } else { std::slice::from_ref(&term) };
    let mut result = Expanded::from([(Vec::new(), one.clone())]);
    for &arg in args {
        let inner = if is_open(terms, arg) {
            expand(terms, &Sum::of(terms, arg)?, opened)?
        } else {
            Expanded::from([(vec![arg], one.clone())])
        };
        result = multiply(&result, &inner)?;
    }
    Some(result)
}

fn multiply(a: &Expanded, b: &Expanded) -> Option<Expanded> {
    if a.len() * b.len() > MAX_WORK {
        return None;
    }
    let mut result = Expanded::new();
    for (left, by) in a {
        for (right, factor) in b {
            let mut product = [&left[..], right].concat();
            product.sort_unstable();
            add(&mut result, product, &by.mul(factor));
        }
    }
    Some(result)
}

/// Add a multiple of a product. What cancels is removed.
fn add(sum: &mut Expanded, product: Vec<Term>, factor: &Bits) {
    let total = sum.get(&product).map_or_else(|| factor.clone(), |old| old.add(factor));
    if total.is_zero() {
        sum.remove(&product);
    } else {
        sum.insert(product, total);
    }
}

#[cfg(test)]
mod tests {
    use zorn_term::{Bits, Op, Terms};

    use crate::Rewriter;
    use crate::check::check_equal;

    /// Whether the simplest form of `left = right` has a product, for three numbers. The form
    /// is tried on all values of three bits.
    fn keeps_a_product(
        left: impl Fn(&mut Sums) -> usize,
        right: impl Fn(&mut Sums) -> usize,
    ) -> bool {
        let mut sums = Sums::new();
        let (left, right) = (left(&mut sums), right(&mut sums));
        let Sums { mut terms, all } = sums;
        let equation = terms.make(Op::Eq, &[all[left], all[right]]);
        let result = Rewriter::new().rewrite(&mut terms, equation);
        check_equal(&terms, &all[..3], equation, result).unwrap();
        let mut found = false;
        terms.visit(&[result], |_| true, |term| found |= terms.op(term) == Op::BvMul);
        found
    }

    /// Terms by their place in a list. The first four are x, y, z and 2.
    struct Sums {
        terms: Terms,
        all: Vec<zorn_term::Term>,
    }

    impl Sums {
        fn new() -> Sums {
            let mut terms = Terms::new();
            let sort = terms.bit_vec_sort(3);
            let mut all = ["x", "y", "z"].map(|name| terms.constant(name, sort)).to_vec();
            all.push(terms.bits(&Bits::new(3, 2)));
            Sums { terms, all }
        }

        fn make(&mut self, op: Op, a: usize, b: usize) -> usize {
            self.all.push(self.terms.make(op, &[self.all[a], self.all[b]]));
            self.all.len() - 1
        }

        /// `x * (y + z)`
        fn product(&mut self) -> usize {
            let sum = self.make(Op::BvAdd, 1, 2);
            self.make(Op::BvMul, 0, sum)
        }

        /// `x * y + x * z`
        fn parts(&mut self) -> usize {
            let (xy, xz) = (self.make(Op::BvMul, 0, 1), self.make(Op::BvMul, 0, 2));
            self.make(Op::BvAdd, xy, xz)
        }

        /// `(y + z) * (y - z)`
        fn pair(&mut self) -> usize {
            let (sum, difference) = (self.make(Op::BvAdd, 1, 2), self.make(Op::BvSub, 1, 2));
            self.make(Op::BvMul, sum, difference)
        }

        /// `y * y - z * z`
        fn squares(&mut self) -> usize {
            let (yy, zz) = (self.make(Op::BvMul, 1, 1), self.make(Op::BvMul, 2, 2));
            self.make(Op::BvSub, yy, zz)
        }

        /// One of the first four terms added to the last one.
        fn plus(&mut self, other: usize) -> usize {
            self.make(Op::BvAdd, self.all.len() - 1, other)
        }
    }

    #[test]
    fn products_cancel_in_equations() {
        assert!(!keeps_a_product(Sums::product, Sums::parts));
        assert!(!keeps_a_product(Sums::pair, Sums::squares));
        for other in [1, 3] {
            let more = |sums: &mut Sums| {
                sums.parts();
                sums.plus(other)
            };
            assert!(!keeps_a_product(Sums::product, more));
        }
        assert!(keeps_a_product(Sums::product, Sums::squares));
    }
}
