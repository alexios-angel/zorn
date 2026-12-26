//! Reading formulas in the DIMACS format.

use crate::lit::{Lit, Var};

/// A formula: clauses over numbered variables.
#[derive(Default, Debug)]
pub struct Cnf {
    /// How many variables there are.
    pub num_vars: usize,
    /// The clauses.
    pub clauses: Vec<Vec<Lit>>,
}

/// Read a formula in the DIMACS format. An error says what is wrong, and in
/// which line.
pub fn parse_dimacs(text: &str) -> Result<Cnf, String> {
    let mut cnf = Cnf::default();
    let mut expected = None;
    let mut clause = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let error = |what: &str| Err(format!("line {}: {what}", index + 1));
        let mut words = line.split_ascii_whitespace().peekable();
        match words.peek() {
            None | Some(&"c") => continue,
            // Some old files end with a percent sign and a zero.
            Some(&"%") => break,
            Some(&"p") => {
                let header: Vec<_> = words.collect();
                let ["p", "cnf", vars, clauses] = header[..] else {
                    return error("expected 'p cnf <variables> <clauses>'");
                };
                let (Ok(vars), Ok(clauses)) = (vars.parse(), clauses.parse::<usize>()) else {
                    return error("expected two numbers after 'p cnf'");
                };
                cnf.num_vars = vars;
                expected = Some(clauses);
                continue;
            }
            Some(_) if expected.is_none() => return error("clauses before the 'p cnf' line"),
            Some(_) => {}
        }
        for word in words {
            match word.parse::<i64>() {
                Ok(0) => cnf.clauses.push(std::mem::take(&mut clause)),
                Ok(number) if number.unsigned_abs() as usize <= cnf.num_vars => {
                    let var = Var::new(number.unsigned_abs() as usize - 1);
                    clause.push(Lit::new(var, number > 0));
                }
                Ok(number) => return error(&format!("variable {number} is not in the header")),
                Err(_) => return error(&format!("'{word}' is not a number")),
            }
        }
    }
    let Some(expected) = expected else { return Err("there is no 'p cnf' line".into()) };
    if !clause.is_empty() {
        return Err("the last clause doesn't end with 0".into());
    }
    if cnf.clauses.len() != expected {
        return Err(format!(
            "the header says {expected} clauses, but there are {}",
            cnf.clauses.len()
        ));
    }
    Ok(cnf)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_formula_is_read_with_comments_and_long_clauses() {
        let cnf = parse_dimacs("c hello\np cnf 3 2\n1 -2\n 3 0\n-3 0\n").unwrap();
        let numbers: Vec<Vec<i64>> = cnf
            .clauses
            .iter()
            .map(|clause| clause.iter().map(|lit| lit.to_dimacs()).collect())
            .collect();
        assert_eq!((cnf.num_vars, numbers), (3, vec![vec![1, -2, 3], vec![-3]]));
    }

    #[test]
    fn errors_name_the_line() {
        let message = |text| parse_dimacs(text).unwrap_err();
        assert_eq!(message("p cnf 2 1\n1 x 0\n"), "line 2: 'x' is not a number");
        assert_eq!(message("p cnf 2 1\n3 0\n"), "line 2: variable 3 is not in the header");
        assert_eq!(message("1 0\n"), "line 1: clauses before the 'p cnf' line");
        assert_eq!(message("p cnf 2 1\n1 2\n"), "the last clause doesn't end with 0");
        assert_eq!(message("p cnf 2 3\n1 2 0\n"), "the header says 3 clauses, but there are 1");
    }
}
