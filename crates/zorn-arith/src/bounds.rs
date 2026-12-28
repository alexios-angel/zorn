//! Unknown numbers with their bounds, and the literals that the bounds come from.

use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};

use rustc_hash::FxHashMap;
use zorn_sat::{Budget, Halt, Lit, Theory, Var};
use zorn_term::Rational;

use crate::point::Point;
use crate::table::{Place, Table};

/// A number that isn't known, or a sum of such numbers.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Unknown(pub(crate) Place);

/// What `<=` or `<` compares an unknown with.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Limit {
    /// The number.
    pub number: Rational,
    /// Whether the number itself is too large.
    pub is_strict: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Side {
    Lower,
    Upper,
}

use Side::{Lower, Upper};

impl Side {
    pub(crate) fn other(self) -> Side {
        if self == Lower { Upper } else { Lower }
    }

    /// Whether a point is outside of a bound on this side.
    pub(crate) fn is_beyond(self, point: &Point, bound: &Point) -> bool {
        if self == Lower { point < bound } else { point > bound }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Bound {
    pub(crate) point: Point,
    /// The literal that says so.
    pub(crate) reason: Lit,
}

/// What is known about an unknown number.
#[derive(Clone)]
pub(crate) struct Entry {
    /// The row that tells the number of this one, if it isn't one that others depend on.
    pub(crate) row: Option<Place>,
    pub(crate) point: Point,
    pub(crate) bounds: [Option<Bound>; 2],
    pub(crate) is_whole: bool,
    /// The comparisons of this number.
    pub(crate) atoms: Vec<Atom>,
    /// Whether this waits in [`Numbers::open`].
    pub(crate) is_open: bool,
    /// Whether this waits in [`Numbers::changed`].
    pub(crate) is_changed: bool,
    /// The last search for a point that repaired this number, and how often it did.
    pub(crate) repairs: (u64, u32),
}

/// A literal that is true if a number is at most `upper`, and false if it is at least `lower`.
#[derive(Clone)]
pub(crate) struct Atom {
    pub(crate) lit: Lit,
    pub(crate) upper: Point,
    pub(crate) lower: Point,
}

/// What has to be undone when a decision is taken back.
#[derive(Clone)]
enum Undo {
    Bound(Unknown, Side, Option<Bound>),
    /// The literal of this variable had no value before.
    Value(usize),
    /// Nothing implied the literal of this variable before.
    Cause(usize),
}

/// What is known about the variable of a comparison.
#[derive(Clone, Default)]
pub(crate) struct Variable {
    /// The numbers that are compared, with the places of the comparisons.
    atoms: Vec<(Unknown, usize)>,
    pub(crate) has_value: bool,
    /// The part of [`Numbers::reasons`] that implied its value, if this theory did that.
    pub(crate) cause: Option<(usize, usize)>,
}

/// Unknown numbers, sums of them, and bounds for both.
#[derive(Clone, Default)]
pub struct Numbers {
    pub(crate) entries: Vec<Entry>,
    /// Each row says that a sum is zero. The unknown that the row belongs to has the factor -1.
    pub(crate) table: Table,
    /// For each row, the unknown that it belongs to.
    pub(crate) owners: Vec<Unknown>,
    sums: FxHashMap<Vec<(Unknown, Rational)>, Unknown>,
    /// What each sum is made of.
    pub(crate) definitions: FxHashMap<Unknown, Vec<(Unknown, Rational)>>,
    pub(crate) variables: Vec<Variable>,
    /// Literals that implied others.
    pub(crate) reasons: Vec<Lit>,
    /// Unknowns that may be outside of their bounds. The lowest one comes first.
    pub(crate) open: BinaryHeap<Reverse<Unknown>>,
    /// How many searches for a point there were.
    pub(crate) num_searches: u64,
    /// Unknowns with new bounds, which can decide comparisons.
    pub(crate) changed: Vec<Unknown>,
    /// Rows with such unknowns, and for each row whether it is one of them.
    pub(crate) changed_rows: Vec<Place>,
    pub(crate) is_row_changed: Vec<bool>,
    /// Literals that became true and weren't looked at yet, with their levels.
    pending: VecDeque<(Lit, u32)>,
    undo: Vec<Undo>,
    /// Where each decision level starts in `undo` and in `reasons`.
    levels: Vec<(usize, usize)>,
}

impl Numbers {
    /// Roughly how many bytes the tables take.
    pub fn bytes(&self) -> usize {
        self.table.bytes()
            + self.entries.capacity() * size_of::<Entry>()
            + self.variables.capacity() * (size_of::<Variable>() + size_of::<Atom>())
    }

    /// Add an unknown number, which is a whole one or a real one.
    pub fn add(&mut self, is_whole: bool) -> Unknown {
        self.table.add_column();
        self.entries.push(Entry {
            row: None,
            point: Point::ZERO,
            bounds: [None, None],
            is_whole,
            atoms: Vec::new(),
            is_open: false,
            is_changed: false,
            repairs: (0, 0),
        });
        Unknown(self.entries.len() as Place - 1)
    }

    /// The unknown that is equal to a sum. Each unknown can occur once in it, and no factor is
    /// zero.
    pub fn sum(&mut self, mut parts: Vec<(Unknown, Rational)>) -> Unknown {
        parts.sort_unstable_by_key(|&(unknown, _)| unknown);
        if let [(only, factor)] = &parts[..]
            && *factor == Rational::ONE
        {
            return *only;
        }
        if let Some(&known) = self.sums.get(&parts) {
            return known;
        }
        let is_whole = |(unknown, factor): &(Unknown, Rational)| {
            self.entry(*unknown).is_whole && factor.is_integer()
        };
        let sum = self.add(parts.iter().all(is_whole));
        let row = self.table.add_row();
        self.owners.push(sum);
        self.is_row_changed.push(false);
        self.entry_mut(sum).row = Some(row);
        self.table.push(row, sum.0, Rational::from(-1));
        let mut point = Point::ZERO;
        for (unknown, factor) in &parts {
            point.add_multiple(factor, &self.entry(*unknown).point);
            self.table.push(row, unknown.0, factor.clone());
        }
        self.entry_mut(sum).point = point;
        // A row only speaks about unknowns that have no row themselves.
        for (unknown, factor) in &parts {
            if let Some(other) = self.entry(*unknown).row {
                self.table.add_multiple(row, factor, other);
            }
        }
        self.sums.insert(parts.clone(), sum);
        self.definitions.insert(sum, parts);
        sum
    }

    /// Say that a literal is true exactly if an unknown keeps to a limit from above. The
    /// search has to observe its variable after this.
    pub fn bind(&mut self, lit: Lit, unknown: Unknown, limit: &Limit) {
        let (number, is_strict) = (&limit.number, i64::from(limit.is_strict));
        let entry = &mut self.entries[unknown.0 as usize];
        let (upper, lower) = if entry.is_whole {
            let most =
                if limit.is_strict { &number.ceil() - &Rational::ONE } else { number.floor() };
            (Point::new(most.clone(), 0), Point::new(&most + &Rational::ONE, 0))
        } else {
            (Point::new(number.clone(), -is_strict), Point::new(number.clone(), 1 - is_strict))
        };
        entry.atoms.push(Atom { lit, upper, lower });
        let place = entry.atoms.len() - 1;
        let var = lit.var().index();
        if self.variables.len() <= var {
            self.variables.resize(var + 1, Variable::default());
        }
        self.variables[var].atoms.push((unknown, place));
        self.note_change(unknown);
    }

    pub(crate) fn entry(&self, unknown: Unknown) -> &Entry {
        &self.entries[unknown.0 as usize]
    }

    pub(crate) fn entry_mut(&mut self, unknown: Unknown) -> &mut Entry {
        &mut self.entries[unknown.0 as usize]
    }

    pub(crate) fn bound(&self, unknown: Unknown, side: Side) -> Option<&Bound> {
        self.entry(unknown).bounds[side as usize].as_ref()
    }

    fn note_change(&mut self, unknown: Unknown) {
        let entry = self.entry_mut(unknown);
        if !entry.is_changed {
            entry.is_changed = true;
            self.changed.push(unknown);
        }
    }

    /// Nothing goes back below level 0.
    fn note_undo(&mut self, undo: Undo) {
        if !self.levels.is_empty() {
            self.undo.push(undo);
        }
    }

    /// Use the literals that became true since the last time.
    pub(crate) fn take_pending(&mut self) -> Result<(), Halt> {
        while let Some((lit, level)) = self.pending.pop_front() {
            debug_assert!(self.levels.len() <= level as usize, "nobody said to go back");
            while self.levels.len() < level as usize {
                self.levels.push((self.undo.len(), self.reasons.len()));
            }
            self.note_undo(Undo::Value(lit.var().index()));
            for place in 0..self.variables[lit.var().index()].atoms.len() {
                let (unknown, atom) = self.variables[lit.var().index()].atoms[place];
                let atom = &self.entry(unknown).atoms[atom];
                let (side, point) = match atom.lit == lit {
                    true => (Upper, atom.upper.clone()),
                    false => (Lower, atom.lower.clone()),
                };
                self.tighten(unknown, side, Bound { point, reason: lit })?;
            }
        }
        Ok(())
    }

    /// Add a bound, if it says more than the one before.
    fn tighten(&mut self, unknown: Unknown, side: Side, bound: Bound) -> Result<(), Halt> {
        let is_inside = |old: &Bound| side.other().is_beyond(&bound.point, &old.point);
        if self.bound(unknown, side).is_some_and(|old| !is_inside(old)) {
            return Ok(());
        }
        if let Some(other) = self.bound(unknown, side.other()).filter(|other| is_inside(other)) {
            return Err(Halt::Conflict(vec![!bound.reason, !other.reason]));
        }
        let is_broken = side.is_beyond(&self.entry(unknown).point, &bound.point);
        let point = bound.point.clone();
        let old = self.entry_mut(unknown).bounds[side as usize].replace(bound);
        self.note_undo(Undo::Bound(unknown, side, old));
        self.note_change(unknown);
        match self.entry(unknown).row {
            _ if !is_broken => {}
            Some(_) => self.look_at(unknown),
            None => self.move_to(unknown, &point),
        }
        Ok(())
    }

    /// Remember why a literal is implied.
    pub(crate) fn imply(&mut self, lit: Lit, cause: (usize, usize)) {
        let var = lit.var().index();
        self.variables[var].cause = Some(cause);
        self.note_undo(Undo::Cause(var));
    }

    /// How large the tiny step can be without breaking any bound.
    pub fn step(&self) -> Rational {
        let mut step = Rational::ONE;
        for entry in &self.entries {
            let [lower, upper] = &entry.bounds;
            if let Some(lower) = lower {
                step = lower.point.largest_step(&entry.point, step);
            }
            if let Some(upper) = upper {
                step = entry.point.largest_step(&upper.point, step);
            }
        }
        step
    }

    /// The number that was found for an unknown, with the result of [`Numbers::step`].
    pub fn value(&self, unknown: Unknown, step: &Rational) -> Rational {
        let point = &self.entry(unknown).point;
        &point.number + &(&point.step * step)
    }
}

impl Theory for Numbers {
    fn assign(&mut self, lit: Lit, level: u32) {
        let variable = self.variables.get_mut(lit.var().index());
        if let Some(variable) = variable.filter(|variable| !variable.atoms.is_empty()) {
            variable.has_value = true;
            self.pending.push_back((lit, level));
        }
    }

    fn backtrack(&mut self, level: u32) {
        let known = self.pending.partition_point(|&(_, at)| at <= level);
        for (lit, _) in self.pending.drain(known..) {
            self.variables[lit.var().index()].has_value = false;
        }
        let Some(&(start, num_reasons)) = self.levels.get(level as usize) else { return };
        self.levels.truncate(level as usize);
        self.reasons.truncate(num_reasons);
        for undo in self.undo.drain(start..).rev() {
            match undo {
                Undo::Bound(unknown, side, old) => {
                    self.entries[unknown.0 as usize].bounds[side as usize] = old;
                }
                Undo::Value(var) => self.variables[var].has_value = false,
                Undo::Cause(var) => self.variables[var].cause = None,
            }
        }
    }

    fn propagate(&mut self, implied: &mut Vec<Lit>, budget: &mut Budget) -> Result<(), Halt> {
        self.take_pending()?;
        self.repair(budget)?;
        self.decide(implied);
        Ok(())
    }

    fn explain(&mut self, lit: Lit) -> Vec<Lit> {
        let cause = self.variables[lit.var().index()].cause;
        let (start, end) = cause.expect("bounds implied it");
        let reasons = self.reasons[start..end].iter().map(|&reason| !reason);
        [lit].into_iter().chain(reasons).collect()
    }

    /// The numbers that were found last already agree with this value.
    fn guess(&self, var: Var) -> Option<bool> {
        let &(unknown, atom) = self.variables.get(var.index())?.atoms.first()?;
        let atom = &self.entry(unknown).atoms[atom];
        Some((self.entry(unknown).point <= atom.upper) == atom.lit.is_positive())
    }
}
