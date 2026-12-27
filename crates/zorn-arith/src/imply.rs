//! Comparisons that follow from bounds, so that the search needn't guess them.
//!
//! The bounds of all numbers in a row but one say how large that one can be (Dutertre and
//! de Moura, "A Fast Linear-Arithmetic Solver for DPLL(T)", CAV 2006, section 4.3).

use zorn_sat::Lit;

use crate::bounds::{Bound, Numbers, Side, Unknown};
use crate::point::Point;
use crate::table::{Part, Place};

/// Longer rows seldom say anything, and they are slow to look at.
const MAX_PARTS: usize = 60;

impl Numbers {
    /// Say which comparisons are decided by the bounds that changed.
    pub(crate) fn decide(&mut self, implied: &mut Vec<Lit>) {
        while let Some(unknown) = self.changed.pop() {
            self.entry_mut(unknown).is_changed = false;
            self.decide_own(unknown, Side::Lower, implied);
            self.decide_own(unknown, Side::Upper, implied);
            self.note_rows(unknown);
        }
        while let Some(row) = self.changed_rows.pop() {
            self.is_row_changed[row as usize] = false;
            for side in [Side::Lower, Side::Upper] {
                self.look_along(row, side, implied);
            }
        }
    }

    /// Decide the comparisons of a number by its own bound.
    fn decide_own(&mut self, unknown: Unknown, side: Side, implied: &mut Vec<Lit>) {
        if let Some(Bound { point, reason }) = self.bound(unknown, side).cloned() {
            let add_reason = |numbers: &mut Numbers| numbers.reasons.push(reason);
            self.decide_atoms(unknown, side, &point, implied, add_reason);
        }
    }

    /// Remember the rows with an unknown that has new bounds.
    fn note_rows(&mut self, unknown: Unknown) {
        if let Some(row) = self.entry(unknown).row {
            return self.note_row(row);
        }
        for index in 0..self.table.columns[unknown.0 as usize].len() {
            self.note_row(self.table.columns[unknown.0 as usize][index].0);
        }
    }

    fn note_row(&mut self, row: Place) {
        let is_changed = &mut self.is_row_changed[row as usize];
        if !*is_changed && self.table.rows[row as usize].len() <= MAX_PARTS {
            *is_changed = true;
            self.changed_rows.push(row);
        }
    }

    /// The bound that limits a part of a row on the given side.
    fn part_bound(&self, part: &Part, side: Side) -> Option<&Bound> {
        self.bound(Unknown(part.column), side_of(part, side))
    }

    /// A row is zero. So if its parts have bounds on one side, each part has one on the other
    /// side too, which comes from the rest of the row.
    fn look_along(&mut self, row: Place, side: Side, implied: &mut Vec<Lit>) {
        let parts = &self.table.rows[row as usize];
        let mut free = None;
        for (place, part) in parts.iter().enumerate() {
            if self.part_bound(part, side).is_none() && free.replace(place).is_some() {
                return;
            }
        }
        let places = free.map_or(0..parts.len(), |place| place..place + 1);
        if !parts[places.clone()].iter().any(|part| self.has_open_atom(Unknown(part.column))) {
            return;
        }
        let mut total = Point::ZERO;
        for part in parts {
            if let Some(bound) = self.part_bound(part, side) {
                total.add_multiple(&part.factor, &bound.point);
            }
        }
        for place in places {
            self.look_at_part(row, place, side, &total, implied);
        }
    }

    /// Decide the comparisons of one number by the bounds of the others in its row.
    fn look_at_part(
        &mut self,
        row: Place,
        place: usize,
        side: Side,
        total: &Point,
        implied: &mut Vec<Lit>,
    ) {
        let part = &self.table.rows[row as usize][place];
        let unknown = Unknown(part.column);
        if !self.has_open_atom(unknown) {
            return;
        }
        // What the others leave for this part, and then for its number.
        let mut room = Point::ZERO.minus(total);
        if let Some(bound) = self.part_bound(part, side) {
            room.add_multiple(&part.factor, &bound.point);
        }
        let limit = room.divided_by(&part.factor);
        let limited = side_of(part, side).other();
        self.decide_atoms(unknown, limited, &limit, implied, |numbers| {
            numbers.add_reasons(row, place, side);
        });
    }

    /// Add the literals behind the bounds of all parts of a row but one.
    fn add_reasons(&mut self, row: Place, except: usize, side: Side) {
        for (place, part) in self.table.rows[row as usize].iter().enumerate() {
            if place != except {
                let bounds = &self.entries[part.column as usize].bounds;
                let bound = bounds[side_of(part, side) as usize].as_ref();
                self.reasons.push(bound.expect("it is part of the total").reason);
            }
        }
    }

    fn has_open_atom(&self, unknown: Unknown) -> bool {
        self.entry(unknown).atoms.iter().any(|atom| self.is_undecided(atom.lit))
    }

    /// Whether the search doesn't know yet if a literal is true.
    fn is_undecided(&self, lit: Lit) -> bool {
        let variable = &self.variables[lit.var().index()];
        !variable.has_value && variable.cause.is_none()
    }

    /// Say which comparisons of a number are decided if it has a bound at `limit`. The
    /// function adds the literals that this bound comes from to `reasons`.
    fn decide_atoms(
        &mut self,
        unknown: Unknown,
        side: Side,
        limit: &Point,
        implied: &mut Vec<Lit>,
        add_reasons: impl Fn(&mut Numbers),
    ) {
        let limit = if self.entry(unknown).is_whole { &limit.rounded(side) } else { limit };
        let mut cause = None;
        for index in 0..self.entry(unknown).atoms.len() {
            let atom = &self.entry(unknown).atoms[index];
            let lit = match side {
                Side::Upper if *limit <= atom.upper => atom.lit,
                Side::Lower if *limit >= atom.lower => !atom.lit,
                _ => continue,
            };
            if !self.is_undecided(lit) {
                continue;
            }
            let cause = *cause.get_or_insert_with(|| {
                let start = self.reasons.len();
                add_reasons(self);
                (start, self.reasons.len())
            });
            self.imply(lit, cause);
            implied.push(lit);
        }
    }
}

/// The side of a number that limits a part of a row on the given side.
fn side_of(part: &Part, side: Side) -> Side {
    if part.factor.is_negative() { side.other() } else { side }
}
