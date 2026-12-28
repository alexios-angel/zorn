//! The rows of the simplex method: sums that are zero.

use zorn_term::Rational;

/// A row, or a column.
pub(crate) type Place = u32;

/// One part of a row: a factor for the number of a column.
#[derive(Clone)]
pub(crate) struct Part {
    pub(crate) column: Place,
    pub(crate) factor: Rational,
    /// Where the column has this part.
    in_column: Place,
}

/// A table of which most places are empty. Rows and columns know each other, so that both can
/// be walked along.
#[derive(Clone, Default)]
pub(crate) struct Table {
    pub(crate) rows: Vec<Vec<Part>>,
    /// For each column, the rows that it has a part in, with the place in the row.
    pub(crate) columns: Vec<Vec<(Place, Place)>>,
    /// For each column, one more than its place in the row that is added to at the moment.
    /// Zero everywhere at other times.
    marks: Vec<Place>,
    num_parts: usize,
}

impl Table {
    pub(crate) fn bytes(&self) -> usize {
        self.num_parts * (size_of::<Part>() + size_of::<(Place, Place)>()) * 3 / 2
            + self.columns.len() * (size_of::<Vec<Part>>() + 4)
    }

    pub(crate) fn add_column(&mut self) -> Place {
        self.columns.push(Vec::new());
        self.marks.push(0);
        self.columns.len() as Place - 1
    }

    pub(crate) fn add_row(&mut self) -> Place {
        self.rows.push(Vec::new());
        self.rows.len() as Place - 1
    }

    /// Add a part for a column that the row doesn't have yet.
    pub(crate) fn push(&mut self, row: Place, column: Place, factor: Rational) {
        let parts = &mut self.rows[row as usize];
        let rows = &mut self.columns[column as usize];
        parts.push(Part { column, factor, in_column: rows.len() as Place });
        rows.push((row, parts.len() as Place - 1));
        self.num_parts += 1;
    }

    /// Take a part out. The last ones of its row and its column fill the gaps.
    fn remove(&mut self, row: Place, place: Place) {
        let parts = &mut self.rows[row as usize];
        let part = parts.swap_remove(place as usize);
        if let Some(moved) = parts.get(place as usize) {
            self.columns[moved.column as usize][moved.in_column as usize].1 = place;
        }
        let rows = &mut self.columns[part.column as usize];
        rows.swap_remove(part.in_column as usize);
        if let Some(&(row, place)) = rows.get(part.in_column as usize) {
            self.rows[row as usize][place as usize].in_column = part.in_column;
        }
        self.num_parts -= 1;
    }

    /// The factor of a column in a row that has it.
    pub(crate) fn factor(&self, row: Place, column: Place) -> &Rational {
        let parts = &self.rows[row as usize];
        &parts.iter().find(|part| part.column == column).expect("it is in the row").factor
    }

    pub(crate) fn scale(&mut self, row: Place, factor: &Rational) {
        for part in &mut self.rows[row as usize] {
            part.factor = &part.factor * factor;
        }
    }

    /// Add a multiple of one row to another. Returns how many parts it looked at.
    pub(crate) fn add_multiple(&mut self, to: Place, factor: &Rational, from: Place) -> usize {
        for (place, part) in self.rows[to as usize].iter().enumerate() {
            self.marks[part.column as usize] = place as Place + 1;
        }
        let source = std::mem::take(&mut self.rows[from as usize]);
        for part in &source {
            let product = &part.factor * factor;
            match self.marks[part.column as usize] {
                0 => self.push(to, part.column, product),
                mark => {
                    let sum = &mut self.rows[to as usize][mark as usize - 1].factor;
                    *sum = &*sum + &product;
                }
            }
        }
        let count = source.len() + self.rows[to as usize].len();
        self.rows[from as usize] = source;
        for place in (0..self.rows[to as usize].len()).rev() {
            let part = &self.rows[to as usize][place];
            self.marks[part.column as usize] = 0;
            if part.factor.is_zero() {
                self.remove(to, place as Place);
            }
        }
        count
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Rows and columns say the same about each other, and there are no zeros.
    fn check(table: &Table) {
        let parts = table.rows.iter().map(Vec::len).sum::<usize>();
        assert_eq!(parts, table.columns.iter().map(Vec::len).sum());
        assert_eq!(parts, table.num_parts);
        assert!(table.marks.iter().all(|&mark| mark == 0));
        for (row, parts) in table.rows.iter().enumerate() {
            for (place, part) in parts.iter().enumerate() {
                let back = table.columns[part.column as usize][part.in_column as usize];
                assert_eq!(back, (row as Place, place as Place));
                assert!(!part.factor.is_zero());
            }
        }
    }

    fn numbers(table: &Table, row: usize) -> Vec<i64> {
        let mut numbers = vec![0; table.columns.len()];
        for part in &table.rows[row] {
            numbers[part.column as usize] = part.factor.to_string().parse().unwrap();
        }
        numbers
    }

    fn example() -> (Table, Vec<Vec<i64>>) {
        let mut table = Table::default();
        (0..7).for_each(|_| _ = table.add_column());
        let row = |row: i64| (0..7).map(|column| (row * 3 + column * 5) % 7 - 3).collect();
        let lists: Vec<Vec<i64>> = (0..5).map(row).collect();
        for list in &lists {
            let row = table.add_row();
            for (column, &number) in list.iter().enumerate().filter(|(_, number)| **number != 0) {
                table.push(row, column as Place, number.into());
            }
        }
        (table, lists)
    }

    #[test]
    fn adding_rows_is_like_adding_lists() {
        let (mut table, mut lists) = example();
        for step in 0..200 {
            let (to, from, factor) = (step % 5, (step * 7 + 1 + step / 5) % 5, step as i64 % 3 - 1);
            if to == from || factor == 0 {
                continue;
            }
            // Often take the last step back, so that the numbers stay small and zeros appear.
            for factor in [factor, -factor].into_iter().take(1 + usize::from(step % 4 != 0)) {
                table.add_multiple(to as Place, &factor.into(), from as Place);
                check(&table);
                let source = lists[from].clone();
                lists[to].iter_mut().zip(source).for_each(|(sum, part)| *sum += factor * part);
                assert_eq!(numbers(&table, to), lists[to]);
            }
        }
    }
}
