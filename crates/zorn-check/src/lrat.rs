//! Checks a proof in the LRAT format.
//!
//! Each line adds a clause and names the clauses that it follows from:
//! `<number> <literals> 0 <hints> 0`. To check it, assume that all of its
//! literals are false and look at the hints in turn. Each one must have a single
//! literal left, which then has to be true, until one has none left. That is the
//! contradiction. A line `<number> d <numbers> 0` deletes clauses.
//!
//! The method and the first tests come from `oxiz-proof/src/lrat_check.rs` in
//! OxiZ 0.3.4, Copyright 2026 COOLJAPAN OU (Team KitaSan), Apache-2.0 (see
//! `LICENSES/OxiZ.txt`). It was rewritten to be shorter, and faster on long
//! proofs.

use std::collections::HashMap;

/// Check every line of a proof. Returns the last clause that it derives, which is
/// empty if the proof shows that the clauses contradict each other.
///
/// Literals are numbers as in the DIMACS format. The clauses are numbered from 1.
pub fn check_lrat(clauses: &[Vec<i64>], proof: &str) -> Result<Vec<i64>, String> {
    let mut checker = Checker::default();
    for (index, clause) in clauses.iter().enumerate() {
        checker.add(index as u64 + 1, clause.clone())?;
    }
    let mut last = None;
    for (index, line) in proof.lines().enumerate() {
        match checker.line(line) {
            Ok(Some(clause)) => last = Some(clause),
            Ok(None) => {}
            Err(error) => return Err(format!("line {} of the proof: {error}", index + 1)),
        }
    }
    let given = || clauses.iter().find(|clause| clause.is_empty()).cloned();
    last.or_else(given).ok_or_else(|| "the proof derives nothing".into())
}

#[derive(Default)]
struct Checker {
    clauses: HashMap<u64, Vec<i64>>,
    /// The value of each variable: 1, -1, or 0 for unknown.
    values: Vec<i8>,
    assigned: Vec<usize>,
}

impl Checker {
    fn add(&mut self, number: u64, clause: Vec<i64>) -> Result<(), String> {
        let largest = clause.iter().map(|lit| lit.unsigned_abs() as usize).max().unwrap_or(0);
        if largest >= self.values.len() {
            self.values.resize(largest + 1, 0);
        }
        match self.clauses.insert(number, clause) {
            None => Ok(()),
            Some(_) => Err(format!("clause {number} exists already")),
        }
    }

    /// Check one line. Returns the clause that it adds.
    fn line(&mut self, line: &str) -> Result<Option<Vec<i64>>, String> {
        let mut words = line.split_ascii_whitespace().peekable();
        let Some(number) = words.next() else { return Ok(None) };
        let number: u64 = number.parse().map_err(|_| format!("'{number}' is not a number"))?;
        let deletes = words.next_if_eq(&"d").is_some();
        let mut lists = vec![Vec::new()];
        for word in words {
            match word.parse::<i64>() {
                Ok(0) => lists.push(Vec::new()),
                Ok(value) => lists.last_mut().expect("never empty").push(value),
                Err(_) => return Err(format!("'{word}' is not a number")),
            }
        }
        match (deletes, &mut lists[..]) {
            (true, [numbers, rest]) if rest.is_empty() => {
                for number in numbers {
                    self.clauses.remove(&number.unsigned_abs());
                }
                Ok(None)
            }
            (false, [clause, hints, rest]) if rest.is_empty() => {
                let clause = std::mem::take(clause);
                self.add(number, clause.clone())?;
                let result = self.follows(number, &clause, hints);
                self.assigned.drain(..).for_each(|var| self.values[var] = 0);
                result.map(|()| Some(clause))
            }
            _ => Err("the zeros are in the wrong place".into()),
        }
    }

    fn value(&self, lit: i64) -> i8 {
        self.values[lit.unsigned_abs() as usize] * lit.signum() as i8
    }

    fn make_true(&mut self, lit: i64) {
        let var = lit.unsigned_abs() as usize;
        self.values[var] = lit.signum() as i8;
        self.assigned.push(var);
    }

    fn follows(&mut self, number: u64, clause: &[i64], hints: &[i64]) -> Result<(), String> {
        for &lit in clause {
            match self.value(lit) {
                // The clause contains a variable and its negation.
                1 => return Ok(()),
                0 => self.make_true(-lit),
                _ => {}
            }
        }
        for &hint in hints {
            let hinted = match self.clauses.get(&hint.unsigned_abs()) {
                Some(hinted) if hint > 0 && hint.unsigned_abs() != number => hinted,
                _ => return Err(format!("there is no clause {hint}")),
            };
            let mut left = hinted.iter().copied().filter(|&lit| self.value(lit) >= 0);
            match (left.next(), left.next()) {
                (None, _) => return Ok(()),
                (Some(lit), None) if self.value(lit) == 0 => self.make_true(lit),
                (Some(lit), None) => return Err(format!("{lit} in clause {hint} is true already")),
                _ => return Err(format!("clause {hint} has more than one literal left")),
            }
        }
        Err("the hints don't end in a contradiction".into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// All four clauses over two variables.
    fn clauses() -> Vec<Vec<i64>> {
        vec![vec![1, 2], vec![-1, 2], vec![1, -2], vec![-1, -2]]
    }

    fn error(proof: &str) -> String {
        check_lrat(&clauses(), proof).unwrap_err()
    }

    #[test]
    fn a_right_proof_is_accepted() {
        let proof = "5 2 0 1 2 0\n6 -2 0 3 4 0\n7 0 5 6 0\n";
        assert_eq!(check_lrat(&clauses(), proof), Ok(vec![]));
        let without_the_end = "5 2 0 1 2 0\n6 d 1 0\n";
        assert_eq!(check_lrat(&clauses(), without_the_end), Ok(vec![2]));
        assert_eq!(check_lrat(&[vec![1], vec![]], ""), Ok(vec![]));
        assert_eq!(check_lrat(&clauses(), "5 1 -1 0 0\n"), Ok(vec![1, -1]));
    }

    #[test]
    fn wrong_proofs_are_refused_with_a_reason() {
        assert_eq!(error("5 2 0 1 99 0\n"), "line 1 of the proof: there is no clause 99");
        assert_eq!(
            error("5 0 1 0\n"),
            "line 1 of the proof: clause 1 has more than one literal left"
        );
        assert_eq!(
            error("5 2 0 1 0\n"),
            "line 1 of the proof: the hints don't end in a contradiction"
        );
        assert_eq!(error("5 0 5 0\n"), "line 1 of the proof: there is no clause 5");
        assert_eq!(error("4 2 0 1 2 0\n"), "line 1 of the proof: clause 4 exists already");
        assert_eq!(error("5 2 0 1 1 2 0\n"), "line 1 of the proof: 1 in clause 1 is true already");
        assert_eq!(error("5 d 1 0\n5 2 0 1 2 0\n"), "line 2 of the proof: there is no clause 1");
        assert_eq!(error("5 2 0 1 2\n"), "line 1 of the proof: the zeros are in the wrong place");
        assert_eq!(error("5 x 0 0\n"), "line 1 of the proof: 'x' is not a number");
        assert_eq!(error(""), "the proof derives nothing");
    }
}
