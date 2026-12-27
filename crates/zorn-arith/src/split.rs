//! Sums that must be whole, and aren't.
//!
//! The simplex method finds a point where many sums are exactly at one of their bounds. If
//! those sums can't all have these values for whole numbers, some combination of them says
//! why: its factors are whole, but its value isn't. The search can then decide on which side of
//! that value the combination is. This often ends at once where deciding one number after
//! the other would go on forever. The method is from Dillig, Dillig and Aiken, "Cuts from
//! Proofs: A Complete and Practical Technique for Solving Linear Inequalities over
//! Integers", CAV 2009, and uses the Hermite normal form.

use zorn_term::Rational;

use crate::bounds::{Numbers, Side, Unknown};

/// A question about more sums takes longer than it's worth.
const MAX_SUMS: usize = 60;

/// Larger factors come from long combinations, which seldom help.
const MAX_FACTOR: i64 = 1 << 40;

impl Numbers {
    /// A sum with whole factors, of whole numbers, with the value that isn't whole at the
    /// point that was found.
    pub fn split(&self) -> Option<(Vec<(Unknown, Rational)>, Rational)> {
        let (sums, values): (Vec<_>, Vec<_>) = self.tight_sums().into_iter().unzip();
        let mut columns: Vec<Unknown> = sums.iter().flatten().map(|&(part, _)| part).collect();
        columns.sort_unstable();
        columns.dedup();
        let rows: Vec<Vec<Rational>> = sums.iter().map(|parts| row(&columns, parts)).collect();
        let (factors, value) = combination(rows, values)?;
        let mut parts: Vec<(Unknown, Rational)> = columns.into_iter().zip(factors).collect();
        parts.retain(|(_, factor)| !factor.is_zero());
        let is_small = parts.iter().all(|(_, factor)| factor.abs() < Rational::from(MAX_FACTOR));
        is_small.then_some((parts, value))
    }

    /// Whole sums that are at a bound, with their values. First come those without a row, which
    /// don't depend on each other. Among these, the ones that can have no other value come first,
    /// then the shorter ones.
    fn tight_sums(&self) -> Vec<(Vec<(Unknown, Rational)>, Rational)> {
        let mut found = Vec::new();
        for place in 0..self.entries.len() {
            let unknown = Unknown(place as u32);
            let entry = self.entry(unknown);
            let is_tight =
                |side| self.bound(unknown, side).is_some_and(|bound| bound.point == entry.point);
            let sides = [Side::Lower, Side::Upper].map(is_tight);
            if !entry.is_whole || sides == [false; 2] {
                continue;
            }
            let itself = vec![(unknown, Rational::ONE)];
            let parts = self.definitions.get(&unknown).cloned().unwrap_or(itself);
            let order = (entry.row.is_some(), sides != [true; 2], parts.len());
            found.push((order, parts, entry.point.number.clone()));
        }
        found.sort_by_key(|&(order, ..)| order);
        found.truncate(MAX_SUMS);
        found.into_iter().map(|(_, parts, value)| (parts, value)).collect()
    }
}

/// The factors of a sum, one for each column.
fn row(columns: &[Unknown], parts: &[(Unknown, Rational)]) -> Vec<Rational> {
    let mut row = vec![Rational::ZERO; columns.len()];
    for (unknown, factor) in parts {
        row[columns.binary_search(unknown).expect("it's a column")] = factor.clone();
    }
    row
}

/// Add up multiples of the rows so that all factors are whole, but not the value. There is
/// such a combination exactly if no whole numbers give all rows their values. The rows have
/// whole factors, and some numbers, whole or not, give them these values.
fn combination(
    mut rows: Vec<Vec<Rational>>,
    mut values: Vec<Rational>,
) -> Option<(Vec<Rational>, Rational)> {
    let mut table = rows.clone();
    let mut solution: Vec<Rational> = Vec::new();
    while let Some(value) = values.get(solution.len()) {
        let place = solution.len();
        if !clear_right_of(&mut table, place) {
            // The rows before this one say the same already.
            table.remove(place);
            rows.remove(place);
            values.remove(place);
            continue;
        }
        let known = table[place].iter().zip(&solution).map(|(factor, value)| factor * value);
        let rest = known.fold(value.clone(), |rest, part| &rest - &part);
        let value = &rest / &table[place][place];
        if !value.is_integer() {
            return Some(add_up(&multiples(&table, place), &rows, &values));
        }
        solution.push(value);
    }
    None
}

/// Add up multiples of rows, and of their values.
fn add_up(
    multiples: &[Rational],
    rows: &[Vec<Rational>],
    values: &[Rational],
) -> (Vec<Rational>, Rational) {
    let mut sum = (vec![Rational::ZERO; rows[0].len()], Rational::ZERO);
    for ((multiple, row), value) in multiples.iter().zip(rows).zip(values) {
        // A whole row more or less makes no difference, and small factors are better.
        let multiple = multiple - &multiple.floor();
        for (total, factor) in sum.0.iter_mut().zip(row) {
            *total = &*total + &(&multiple * factor);
        }
        sum.1 = &sum.1 + &(&multiple * value);
    }
    sum
}

/// Make all factors of a row zero that are to the right of its place on the diagonal. This
/// adds multiples of columns to others, which is like giving other names to the unknowns.
/// Returns whether there is anything on the diagonal then.
fn clear_right_of(table: &mut [Vec<Rational>], place: usize) -> bool {
    loop {
        let row = &table[place];
        let used = (place..row.len()).filter(|&column| !row[column].is_zero());
        let Some(smallest) = used.min_by_key(|&column| row[column].abs()) else { return false };
        table[place..].iter_mut().for_each(|row| row.swap(place, smallest));
        for column in place + 1..table[place].len() {
            let times = (&table[place][column] / &table[place][place]).floor();
            subtract(&mut table[place..], place, column, &times);
        }
        if table[place][place + 1..].iter().all(Rational::is_zero) {
            return true;
        }
    }
}

/// Subtract a multiple of one column from another.
fn subtract(rows: &mut [Vec<Rational>], from: usize, column: usize, times: &Rational) {
    for row in rows.iter_mut().filter(|_| !times.is_zero()) {
        row[column] = &row[column] - &(times * &row[from]);
    }
}

/// How often to take each row up to this one, to get the row that has 1 at this place and
/// nothing before it.
fn multiples(table: &[Vec<Rational>], place: usize) -> Vec<Rational> {
    let mut multiples = vec![Rational::ZERO; place + 1];
    multiples[place] = &Rational::ONE / &table[place][place];
    for column in (0..place).rev() {
        let mut rest = Rational::ZERO;
        for row in column + 1..=place {
            rest = &rest - &(&multiples[row] * &table[row][column]);
        }
        multiples[column] = &rest / &table[column][column];
    }
    multiples
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Always gives the same numbers.
    fn below(random: &mut u64, end: u64) -> i64 {
        *random = random.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        ((*random >> 33) % end) as i64
    }

    /// Rows with zeros after the diagonal, and whether whole numbers can give them these values.
    fn triangle(random: &mut u64) -> (Vec<Vec<i64>>, Vec<i64>, bool) {
        let factor = |random: &mut u64| below(random, 7) - 3;
        let (mut rows, mut values, mut solution) = (Vec::new(), Vec::new(), Vec::new());
        for place in 0..3 {
            let mut row: Vec<i64> = (0..4).map(|_| factor(random)).collect();
            row[place] = 1 + below(random, 4);
            row[place + 1..].fill(0);
            let value = factor(random);
            let known: i64 = row.iter().zip(&solution).map(|(factor, value)| factor * value).sum();
            // After the first value that isn't whole, the others don't matter.
            if solution.len() == place && (value - known) % row[place] == 0 {
                solution.push((value - known) / row[place]);
            }
            rows.push(row);
            values.push(value);
        }
        (rows, values, solution.len() == 3)
    }

    /// Other names for the unknowns change nothing.
    fn rename(random: &mut u64, rows: &mut [Vec<i64>]) {
        for _ in 0..6 {
            let [from, to] = [0; 2].map(|_| below(random, 4) as usize);
            let times = if from == to { 0 } else { below(random, 5) - 2 };
            rows.iter_mut().for_each(|row| row[to] += times * row[from]);
        }
    }

    #[test]
    fn a_combination_shows_that_there_are_no_whole_numbers() {
        let (mut random, mut counts) = (1, [0; 2]);
        for _ in 0..2000 {
            let (mut rows, values, is_possible) = triangle(&mut random);
            rename(&mut random, &mut rows);
            let exact = |row: Vec<i64>| row.into_iter().map(Rational::from).collect();
            let mut rows: Vec<Vec<Rational>> = rows.into_iter().map(exact).collect();
            let mut values = exact(values);
            // A row that follows from the first two changes nothing.
            rows.insert(2, rows[0].iter().zip(&rows[1]).map(|(a, b)| a - b).collect());
            values.insert(2, &values[0] - &values[1]);
            let found = combination(rows.clone(), values);
            assert_eq!(found.is_none(), is_possible, "{rows:?}");
            counts[usize::from(is_possible)] += 1;
            if let Some((sum, value)) = found {
                assert!(sum.iter().all(Rational::is_integer) && !value.is_integer());
            }
        }
        assert!(counts.iter().all(|&count| count > 200), "{counts:?}");
    }
}
