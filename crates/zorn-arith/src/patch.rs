//! Making numbers whole by moving a single other one.
//!
//! The simplex method leaves numbers at their bounds, and others get fractions from that. Often
//! there is room to move one number a little so that another one becomes whole, and nothing
//! else breaks. Z3 calls this patching (de Moura and Bjørner, "Model-based Theory
//! Combination", SMT 2007, move numbers in the same way to make fewer of them equal).

use rustc_hash::FxHashMap;
use zorn_term::Rational;

use crate::bounds::{Entry, Numbers, Side, Unknown};
use crate::point::Point;

impl Point {
    fn is_whole(&self) -> bool {
        self.number.is_integer() && self.step.is_zero()
    }
}

impl Numbers {
    /// Make unknowns whole that have to be, where moving one other number is enough.
    pub fn patch(&mut self) {
        for place in 0..self.entries.len() {
            let unknown = Unknown(place as u32);
            let entry = self.entry(unknown);
            let is_sum = self.definitions.contains_key(&unknown);
            if is_sum || !entry.is_whole || entry.point.is_whole() {
                continue;
            }
            if let Some((helper, target)) = self.way_out(unknown) {
                self.move_to(helper, &target);
            }
        }
    }

    /// Move some of these unknowns so that fewer of them are equal by accident. Terms that look
    /// equal need lemmas, and nothing says that these are.
    pub fn spread(&mut self, unknowns: &[Unknown]) {
        self.fix_step();
        let mut counts = FxHashMap::<Point, usize>::default();
        for &unknown in unknowns {
            *counts.entry(self.entry(unknown).point.clone()).or_default() += 1;
        }
        let mut distance = 0;
        for &unknown in unknowns {
            if counts.get(&self.entry(unknown).point).is_none_or(|&count| count < 2) {
                continue;
            }
            // No two of them go equally far.
            distance += 1;
            if let Some((helper, target)) = self.way_apart(unknown, distance) {
                *counts.get_mut(&self.entry(unknown).point).expect("it was counted") -= 1;
                self.move_to(helper, &target);
            }
        }
    }

    /// Give the tiny step its number. A number like `7/2 - e/2` is only whole for some steps, and
    /// each move can change how large the step may be.
    pub(crate) fn fix_step(&mut self) {
        let step = self.step();
        for entry in self.entries.iter_mut().filter(|entry| !entry.point.step.is_zero()) {
            let point = &entry.point;
            entry.point = Point::new(&point.number + &(&point.step * &step), 0);
        }
    }

    /// A number to move, and where to, that gives this unknown another value.
    fn way_apart(&self, unknown: Unknown, distance: i64) -> Option<(Unknown, Point)> {
        let helpers: Vec<Unknown> = match self.entry(unknown).row {
            None => vec![unknown],
            Some(row) => {
                let parts = self.table.rows[row as usize].iter();
                parts.map(|part| Unknown(part.column)).filter(|&part| part != unknown).collect()
            }
        };
        let ways = [distance, -distance, 1, -1].map(|by| Point::new(by.into(), 0));
        let mut all = helpers.iter().flat_map(|&helper| ways.iter().map(move |way| (helper, way)));
        let (helper, way) = all.find(|(helper, way)| self.can_move(*helper, way))?;
        Some((helper, self.moved(helper, &Rational::ONE, way)))
    }

    /// A number to move, and where to, that makes this unknown whole.
    fn way_out(&self, unknown: Unknown) -> Option<(Unknown, Point)> {
        let Entry { row, point, .. } = self.entry(unknown);
        let below = Point::new(point.number.floor(), 0);
        let above = Point::new(&below.number + &Rational::ONE, 0);
        let ways = [below, above].map(|target| target.minus(point));
        let parts = self.table.rows[(*row)? as usize].iter();
        let helpers = parts.filter(|part| part.column != unknown.0).flat_map(|part| {
            let inverse = &Rational::ONE / &part.factor;
            ways.each_ref().map(|way| (Unknown(part.column), way.times(&inverse)))
        });
        let (helper, way) =
            helpers.into_iter().find(|(helper, way)| self.can_move(*helper, way))?;
        Some((helper, self.moved(helper, &Rational::ONE, &way)))
    }

    fn moved(&self, unknown: Unknown, factor: &Rational, way: &Point) -> Point {
        let mut point = self.entry(unknown).point.clone();
        point.add_multiple(factor, way);
        point
    }

    /// Whether a number can go this way without leaving bounds or breaking whole numbers.
    fn can_move(&self, helper: Unknown, way: &Point) -> bool {
        self.is_harmless(helper, &Rational::ONE, way)
            && self.table.columns[helper.0 as usize].iter().all(|&(row, place)| {
                let factor = &self.table.rows[row as usize][place as usize].factor;
                self.is_harmless(self.owners[row as usize], factor, way)
            })
    }

    fn is_harmless(&self, unknown: Unknown, factor: &Rational, way: &Point) -> bool {
        let (entry, point) = (self.entry(unknown), self.moved(unknown, factor, way));
        let is_inside = |side: Side| {
            self.bound(unknown, side).is_none_or(|bound| !side.is_beyond(&point, &bound.point))
        };
        let stays_whole = !entry.is_whole || point.is_whole() || !entry.point.is_whole();
        stays_whole && [Side::Lower, Side::Upper].into_iter().all(is_inside)
    }
}
