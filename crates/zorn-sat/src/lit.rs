//! Variables and literals.

use std::fmt;
use std::ops::Not;

/// A boolean variable. Variables are numbered from 0.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Var(u32);

impl Var {
    /// The variable with this number.
    pub fn new(index: usize) -> Var {
        assert!(index < (1 << 30), "a solver holds at most 2^30 variables");
        Var(index as u32)
    }

    /// The variable's number, for use as an index.
    pub fn index(self) -> usize {
        self.0 as usize
    }

    /// The literal that says the variable is true.
    pub fn positive(self) -> Lit {
        Lit(self.0 << 1)
    }

    /// The literal that says the variable is false.
    pub fn negative(self) -> Lit {
        !self.positive()
    }
}

/// A variable or its negation, stored as `2 * variable + negated`.
///
/// Both literals of a variable are neighbours, so arrays can be indexed by
/// literal, and negating one is flipping a bit.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Lit(u32);

impl Lit {
    /// The literal of `var` that is true when `var` has the value `positive`.
    pub fn new(var: Var, positive: bool) -> Lit {
        Lit(var.0 << 1 | u32::from(!positive))
    }

    /// The variable of this literal.
    pub fn var(self) -> Var {
        Var(self.0 >> 1)
    }

    /// Whether this literal is a variable, rather than a negated one.
    pub fn is_positive(self) -> bool {
        self.0 & 1 == 0
    }

    /// The literal's number, for use as an index.
    pub fn index(self) -> usize {
        self.0 as usize
    }

    /// The literal in the DIMACS file format: variables count from 1, and a
    /// minus sign negates.
    pub fn to_dimacs(self) -> i64 {
        let number = i64::from(self.0 >> 1) + 1;
        if self.is_positive() { number } else { -number }
    }

    /// The clause store keeps its headers in the same array as its literals, so
    /// it needs to pass plain numbers through this type.
    pub(crate) const fn from_raw(raw: u32) -> Lit {
        Lit(raw)
    }

    pub(crate) const fn raw(self) -> u32 {
        self.0
    }
}

impl Not for Lit {
    type Output = Lit;

    fn not(self) -> Lit {
        Lit(self.0 ^ 1)
    }
}

impl fmt::Debug for Lit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_dimacs())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_literal_knows_its_variable_and_sign() {
        let lit = Lit::new(Var::new(4), false);
        assert_eq!(lit.var(), Var::new(4));
        assert!(!lit.is_positive());
        assert_eq!(!lit, Var::new(4).positive());
        assert_eq!(lit.to_dimacs(), -5);
    }
}
