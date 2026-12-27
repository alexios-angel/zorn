//! Making a sum as large as the bounds allow.
//!
//! This is the primal simplex method: exchange numbers as long as one of them can still make
//! the sum larger, and always take the first that helps, because that can't go in circles
//! (Bland, "New Finite Pivoting Rules for the Simplex Method", 1977). Sebastiani and Tomasi,
//! "Optimization Modulo Theories with Linear Rational Costs", TOCL 2015, use it like this
//! beside a SAT solver.

use zorn_sat::{Budget, Stop};
use zorn_term::Rational;

use crate::bounds::{Numbers, Side, Unknown};
use crate::point::Point;
use crate::table::Place;

/// Values for all numbers that depend on one more number `t`: each is `start + way * t`.
pub struct Path {
    points: Vec<Point>,
}

impl Path {
    /// The start and the way of a number.
    pub fn part(&self, unknown: Unknown) -> (&Rational, &Rational) {
        let point = &self.points[unknown.0 as usize];
        (&point.number, &point.step)
    }
}

/// How far a sum can grow within the bounds.
pub enum Growth {
    /// Up to this number.
    UpTo(Rational),
    /// Up to this number, but not to the number itself. The path gets there if `t` goes down
    /// to 0.
    Below(Rational, Path),
    /// There is no limit. The path is within all bounds for each whole `t` that isn't negative.
    Endless(Path),
}

impl Numbers {
    /// The numbers as they are now. They don't depend on `t`.
    pub fn here(&mut self) -> Path {
        self.fix_step();
        self.path()
    }

    fn path(&self) -> Path {
        Path { points: self.entries.iter().map(|entry| entry.point.clone()).collect() }
    }

    /// Give each number its value on a path that is within the bounds for this `t`.
    pub fn go_to(&mut self, path: &Path, t: &Rational) {
        for (entry, point) in self.entries.iter_mut().zip(&path.points) {
            entry.point = Point::new(&point.number + &(&point.step * t), 0);
        }
    }

    /// Make a sum as large as possible. The unknowns that have to be whole either keep their
    /// values, or they can get others that aren't whole.
    pub fn grow(
        &mut self,
        sum: Unknown,
        keeps_whole: bool,
        budget: &mut Budget,
    ) -> Result<Growth, Stop> {
        let start = self.here();
        while let Some((helper, side)) = self.next_helper(sum, keeps_whole) {
            let steps = match self.first_stop(helper, side, keeps_whole) {
                None => return Ok(Growth::Endless(self.endless_path(start, helper, side))),
                Some((target, None)) => {
                    self.move_to(helper, &target);
                    1
                }
                Some((target, Some(row))) => self.exchange(row, helper, &target),
            };
            budget.spend(steps as u64, || self.bytes())?;
        }
        let Point { number, step } = self.entry(sum).point.clone();
        Ok(if step.is_zero() { Growth::UpTo(number) } else { Growth::Below(number, self.path()) })
    }

    /// How far a number can go on one side.
    fn end(&self, unknown: Unknown, side: Side, keeps_whole: bool) -> Option<&Point> {
        let entry = self.entry(unknown);
        if keeps_whole && entry.is_whole {
            return Some(&entry.point);
        }
        self.bound(unknown, side).map(|bound| &bound.point)
    }

    /// The first number without a row that makes the sum larger if it goes to a side, and that
    /// has room there.
    fn next_helper(&self, sum: Unknown, keeps_whole: bool) -> Option<(Unknown, Side)> {
        let parts: Vec<(Unknown, bool)> = match self.entry(sum).row {
            None => vec![(sum, true)],
            Some(row) => {
                let parts = self.table.rows[row as usize].iter();
                let others = parts.filter(|part| part.column != sum.0);
                others.map(|part| (Unknown(part.column), part.factor.is_positive())).collect()
            }
        };
        let sides = parts.into_iter().map(|(unknown, helps_upwards)| {
            (unknown, if helps_upwards { Side::Upper } else { Side::Lower })
        });
        let has_room = |&(unknown, side): &(Unknown, Side)| {
            self.end(unknown, side, keeps_whole) != Some(&self.entry(unknown).point)
        };
        sides.filter(has_room).min_by_key(|&(unknown, _)| unknown)
    }

    /// If a number goes to one side, the end that is met first: its own, or that of the number
    /// of a row, which comes with it.
    fn first_stop(
        &self,
        helper: Unknown,
        side: Side,
        keeps_whole: bool,
    ) -> Option<(Point, Option<Place>)> {
        let mine = (self.end(helper, side, keeps_whole))
            .map(|end| (self.distance(helper, end, &Rational::ONE), helper, end, None));
        let users = self.table.columns[helper.0 as usize].iter();
        let others = users.filter_map(|&(row, place)| {
            let owner = self.owners[row as usize];
            let factor = &self.table.rows[row as usize][place as usize].factor;
            let side = if factor.is_positive() { side } else { side.other() };
            let end = self.end(owner, side, keeps_whole)?;
            Some((self.distance(owner, end, factor), owner, end, Some(row)))
        });
        let first = mine.into_iter().chain(others).min_by(|a, b| (&a.0, a.1).cmp(&(&b.0, b.1)));
        first.map(|(_, _, end, row)| (end.clone(), row))
    }

    /// How far a helper goes until the number that depends on it with this factor is there.
    fn distance(&self, unknown: Unknown, end: &Point, factor: &Rational) -> Point {
        let way = end.minus(&self.entry(unknown).point).divided_by(&factor.abs());
        if way < Point::ZERO { Point::ZERO.minus(&way) } else { way }
    }

    /// The path from the start on that never ends, where whole numbers stay whole.
    fn endless_path(&self, mut start: Path, helper: Unknown, side: Side) -> Path {
        let direction = Rational::from(if side == Side::Upper { 1 } else { -1 });
        let users = self.table.columns[helper.0 as usize].iter().map(|&(row, place)| {
            let factor = &self.table.rows[row as usize][place as usize].factor;
            (self.owners[row as usize], factor * &direction)
        });
        let mut ways: Vec<_> = users.chain([(helper, direction.clone())]).collect();
        for index in 0..ways.len() {
            let (unknown, way) = &ways[index];
            if self.entry(*unknown).is_whole && !way.is_integer() {
                let scale = Rational::from(way.denom());
                ways.iter_mut().for_each(|(_, way)| *way = &*way * &scale);
            }
        }
        for (unknown, way) in ways {
            start.points[unknown.0 as usize].step = way;
        }
        start
    }
}
