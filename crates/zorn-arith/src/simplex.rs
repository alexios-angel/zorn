//! Moving numbers until all of them are within their bounds.

use std::cmp::Reverse;

use zorn_sat::{Budget, Halt, Lit};
use zorn_term::Rational;

use crate::bounds::{Numbers, Side, Unknown};
use crate::point::Point;
use crate::table::Place;

/// A number that has to be repaired more often than this in one search for a point takes the
/// first number that helps from then on. That is slower, but it can't go in circles (Bland,
/// "New Finite Pivoting Rules for the Simplex Method", 1977). cvc5 counts in the same way.
const PATIENCE: u32 = 1;

impl Numbers {
    /// Remember a number that may be outside of its bounds.
    pub(crate) fn look_at(&mut self, unknown: Unknown) {
        let entry = self.entry_mut(unknown);
        if !entry.is_open {
            entry.is_open = true;
            self.open.push(Reverse(unknown));
        }
    }

    /// Change a number that others depend on, and those others with it.
    pub(crate) fn move_to(&mut self, unknown: Unknown, target: &Point) {
        let way = target.minus(&self.entry(unknown).point);
        for index in 0..self.table.columns[unknown.0 as usize].len() {
            let (row, place) = self.table.columns[unknown.0 as usize][index];
            let owner = self.owners[row as usize];
            let factor = &self.table.rows[row as usize][place as usize].factor;
            self.entries[owner.0 as usize].point.add_multiple(factor, &way);
            self.look_at(owner);
        }
        self.entry_mut(unknown).point = target.clone();
    }

    /// Bring every number within its bounds, or say which bounds make that impossible.
    pub(crate) fn repair(&mut self, budget: &mut Budget) -> Result<(), Halt> {
        self.num_searches += 1;
        while let Some(Reverse(unknown)) = self.open.pop() {
            self.entry_mut(unknown).is_open = false;
            let Some(row) = self.entry(unknown).row else { continue };
            let Some(side) = self.broken_side(unknown) else { continue };
            let is_circling = self.count_repair(unknown) > PATIENCE;
            let Some(helper) = self.helper(row, side, is_circling) else {
                self.look_at(unknown);
                return Err(Halt::Conflict(self.why_stuck(row, side)));
            };
            let bound = self.bound(unknown, side).expect("it is broken").point.clone();
            let steps = self.exchange(row, helper, &bound);
            budget.spend(steps as u64, || self.bytes()).map_err(Halt::Limit)?;
        }
        Ok(())
    }

    /// Count one more repair of a number. Returns how many there are in this search.
    fn count_repair(&mut self, unknown: Unknown) -> u32 {
        let search = self.num_searches;
        let (last, count) = &mut self.entry_mut(unknown).repairs;
        *count = if *last == search { *count + 1 } else { 1 };
        *last = search;
        *count
    }

    /// The side on which a number is outside of its bounds.
    fn broken_side(&self, unknown: Unknown) -> Option<Side> {
        let point = &self.entry(unknown).point;
        [Side::Lower, Side::Upper].into_iter().find(|&side| {
            self.bound(unknown, side).is_some_and(|bound| side.is_beyond(point, &bound.point))
        })
    }

    /// The side at which a part of a row stops helping, if the number of the row is too far on
    /// the given side.
    fn blocked_side(factor: &Rational, side: Side) -> Side {
        if factor.is_negative() { side } else { side.other() }
    }

    /// A number in the row that can still move the way that is needed. One without bounds never
    /// has to come back, and one that few rows depend on is cheap to exchange.
    fn helper(&self, row: Place, side: Side, first: bool) -> Option<Unknown> {
        // The number of the row itself is too far already, so this never finds it.
        let can_move = |&(unknown, blocked): &(Unknown, Side)| {
            let point = &self.entry(unknown).point;
            self.bound(unknown, blocked)
                .is_none_or(|bound| blocked.other().is_beyond(point, &bound.point))
        };
        let parts = self.table.rows[row as usize].iter();
        parts
            .map(|part| (Unknown(part.column), Numbers::blocked_side(&part.factor, side)))
            .filter(can_move)
            .map(|(unknown, _)| unknown)
            .min_by_key(|&unknown| {
                if first {
                    return (false, 0, unknown);
                }
                let has_bounds = self.entry(unknown).bounds.iter().any(Option::is_some);
                (has_bounds, self.table.columns[unknown.0 as usize].len(), unknown)
            })
    }

    /// The bounds that keep the number of a row outside of its own.
    fn why_stuck(&self, row: Place, side: Side) -> Vec<Lit> {
        let parts = self.table.rows[row as usize].iter();
        // The factor -1 of the row's own number leads to the bound that it breaks.
        let bounds = parts.map(|part| {
            self.bound(Unknown(part.column), Numbers::blocked_side(&part.factor, side))
        });
        bounds.map(|bound| !bound.expect("it can't move").reason).collect()
    }

    /// If a number can't get back within its bounds, the bounds that keep it outside. Each comes
    /// with the factor that it has in the row.
    pub(crate) fn stuck_bounds(&self, row: Place) -> Option<Vec<(Lit, Rational)>> {
        let side = self.broken_side(self.owners[row as usize])?;
        if self.helper(row, side, false).is_some() {
            return None;
        }
        let reasons = self.why_stuck(row, side).into_iter().map(|lit| !lit);
        let factors = self.table.rows[row as usize].iter().map(|part| part.factor.abs());
        Some(reasons.zip(factors).collect())
    }

    /// Move the number of a row to a target with the help of another one, which gets the row.
    /// Returns the number of steps that this took.
    pub(crate) fn exchange(&mut self, row: Place, helper: Unknown, target: &Point) -> usize {
        let owner = self.owners[row as usize];
        let inverse = &Rational::ONE / self.table.factor(row, helper.0);
        let way = target.minus(&self.entry(owner).point).times(&inverse);
        let mut helper_target = self.entry(helper).point.clone();
        helper_target.add_multiple(&Rational::ONE, &way);
        self.move_to(helper, &helper_target);

        self.table.scale(row, &-&inverse);
        let mut steps = self.table.rows[row as usize].len();
        let users = self.table.columns[helper.0 as usize].clone();
        for (user, _) in users.into_iter().filter(|&(user, _)| user != row) {
            let factor = self.table.factor(user, helper.0).clone();
            steps += self.table.add_multiple(user, &factor, row);
        }
        self.owners[row as usize] = helper;
        self.entry_mut(owner).row = None;
        self.entry_mut(helper).row = Some(row);
        self.look_at(helper);
        steps
    }
}
