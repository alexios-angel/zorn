//! Numbers that can be a tiny step away from an exact one.

use std::cmp::Ordering;

use zorn_term::Rational;

use crate::bounds::Side;

/// `number + step * e`, where `e` is positive and smaller than all that matters. So `x < 5`
/// becomes `x <= 5 - e`, and strict bounds need no rules of their own.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) struct Point {
    pub(crate) number: Rational,
    pub(crate) step: Rational,
}

impl Point {
    pub(crate) const ZERO: Point = Point { number: Rational::ZERO, step: Rational::ZERO };

    pub(crate) fn new(number: Rational, step: i64) -> Point {
        Point { number, step: step.into() }
    }

    pub(crate) fn minus(&self, other: &Point) -> Point {
        Point { number: &self.number - &other.number, step: &self.step - &other.step }
    }

    pub(crate) fn times(&self, factor: &Rational) -> Point {
        Point { number: &self.number * factor, step: self.step_times(factor) }
    }

    pub(crate) fn divided_by(&self, factor: &Rational) -> Point {
        self.times(&(&Rational::ONE / factor))
    }

    /// The last whole number within this bound.
    pub(crate) fn rounded(&self, side: Side) -> Point {
        let number = match side {
            Side::Lower if self.step.is_positive() => &self.number.floor() + &Rational::ONE,
            Side::Lower => self.number.ceil(),
            Side::Upper if self.step.is_negative() => &self.number.ceil() - &Rational::ONE,
            Side::Upper => self.number.floor(),
        };
        Point::new(number, 0)
    }

    /// Add a multiple of another point.
    pub(crate) fn add_multiple(&mut self, factor: &Rational, other: &Point) {
        self.number = &self.number + &(factor * &other.number);
        if !other.step.is_zero() {
            self.step = &self.step + &other.step_times(factor);
        }
    }

    /// Most steps are zero.
    fn step_times(&self, factor: &Rational) -> Rational {
        if self.step.is_zero() { Rational::ZERO } else { &self.step * factor }
    }

    /// The largest `e` up to the given one for which this point isn't above another one, if
    /// it isn't above that one for tiny steps.
    pub(crate) fn largest_step(&self, other: &Point, most: Rational) -> Rational {
        if self.number.cmp(&other.number) != Ordering::Less || self.step <= other.step {
            return most;
        }
        let room = &(&other.number - &self.number) / &(&self.step - &other.step);
        room.min(most)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A bound for a whole number: its limit, the step away from it, and the first whole numbers
    /// from there on upwards and downwards.
    #[test]
    fn a_bound_of_a_whole_number_is_the_next_whole_one() {
        for (halves, step, up, down) in [
            (4, 0, 2, 2),
            (4, 1, 3, 2),
            (4, -1, 2, 1),
            (5, 0, 3, 2),
            (5, 1, 3, 2),
            (-5, -1, -2, -3),
        ] {
            let point = Point::new(&Rational::from(halves) / &Rational::from(2), step);
            assert_eq!(point.rounded(Side::Lower), Point::new(up.into(), 0), "{point:?}");
            assert_eq!(point.rounded(Side::Upper), Point::new(down.into(), 0), "{point:?}");
        }
    }
}
