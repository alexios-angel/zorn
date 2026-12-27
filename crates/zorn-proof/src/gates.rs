//! Clauses that say what a connective means (Tseitin, "On the Complexity of Derivation in
//! Propositional Calculus", 1968). The names of the rules are those of Alethe.

use zorn_term::{Op, Term, Terms};

/// A clause with this rule follows from the two before it. It isn't needed, but it implies
/// more than they do.
pub(crate) const RESOLUTION: &str = "resolution";

/// One clause about a connective. The connective is number 1 and its arguments follow
/// from 2 on. A negative number stands for a negation.
pub(crate) struct Gate {
    pub(crate) rule: &'static str,
    pub(crate) signs: Vec<i32>,
    /// The argument that the clause is about, if the rule wants to know.
    pub(crate) place: Option<usize>,
}

/// The clauses for a formula. A negation has none.
pub(crate) fn gates(terms: &Terms, formula: Term) -> Vec<Gate> {
    let numbers = 2..2 + terms.args(formula).len() as i32;
    let one_for_each = |rule, gate: i32, sign: i32| {
        let clause = move |(place, number)| Gate {
            rule,
            signs: vec![gate, sign * number],
            place: Some(place),
        };
        numbers.clone().enumerate().map(clause)
    };
    let one_for_all = |rule, gate: i32, sign: i32| {
        let signs = std::iter::once(gate).chain(numbers.clone().map(|number| sign * number));
        Gate { rule, signs: signs.collect(), place: None }
    };
    match terms.op(formula) {
        Op::And => {
            let last = one_for_all("and_neg", 1, -1);
            one_for_each("and_pos", -1, 1).chain([last]).collect()
        }
        Op::Or => {
            let last = one_for_all("or_pos", -1, 1);
            one_for_each("or_neg", 1, -1).chain([last]).collect()
        }
        op => {
            let gate =
                |&(rule, signs): &(_, &[i32])| Gate { rule, signs: signs.into(), place: None };
            fixed_clauses(op).iter().map(gate).collect()
        }
    }
}

/// The clauses of a connective that always has the same number of arguments.
fn fixed_clauses(op: Op) -> &'static [(&'static str, &'static [i32])] {
    match op {
        Op::True => &[("true", &[1])],
        Op::False => &[("false", &[-1])],
        Op::Xor => &[
            ("xor_pos1", &[-1, 2, 3]),
            ("xor_pos2", &[-1, -2, -3]),
            ("xor_neg1", &[1, 2, -3]),
            ("xor_neg2", &[1, -2, 3]),
        ],
        Op::Eq => &[
            ("equiv_pos1", &[-1, 2, -3]),
            ("equiv_pos2", &[-1, -2, 3]),
            ("equiv_neg1", &[1, -2, -3]),
            ("equiv_neg2", &[1, 2, 3]),
        ],
        Op::Ite => &[
            ("ite_pos1", &[-1, 2, 4]),
            ("ite_pos2", &[-1, -2, 3]),
            (RESOLUTION, &[-1, 3, 4]),
            ("ite_neg1", &[1, 2, -4]),
            ("ite_neg2", &[1, -2, -3]),
            (RESOLUTION, &[1, -3, -4]),
        ],
        op => unreachable!("{} isn't a connective", op.name()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What a connective says about its arguments.
    fn value(op: Op, args: &[bool]) -> bool {
        match (op, args) {
            (Op::And, _) => args.iter().all(|&arg| arg),
            (Op::Or, _) => args.iter().any(|&arg| arg),
            (Op::Xor, [a, b]) => a != b,
            (Op::Eq, [a, b]) => a == b,
            (Op::Ite, [condition, then, other]) => *(if *condition { then } else { other }),
            _ => op == Op::True,
        }
    }

    fn clauses_of(op: Op, count: usize) -> Vec<Gate> {
        let mut terms = Terms::new();
        let names = (0..count).map(|place| format!("p{place}"));
        let args: Vec<Term> =
            names.map(|name| terms.constant(&name, zorn_term::Sort::BOOL)).collect();
        let formula = terms.make(op, &args);
        gates(&terms, formula)
    }

    /// All clauses are true just when the connective has the value of its arguments.
    #[test]
    fn clauses_say_what_a_connective_means() {
        let ops = [
            (Op::True, 0),
            (Op::False, 0),
            (Op::And, 2),
            (Op::And, 3),
            (Op::Or, 2),
            (Op::Or, 3),
            (Op::Xor, 2),
            (Op::Eq, 2),
            (Op::Ite, 3),
        ];
        for (op, count) in ops {
            let clauses = clauses_of(op, count);
            for case in 0..1 << (count + 1) {
                let values: Vec<bool> = (0..=count).map(|place| case >> place & 1 == 1).collect();
                let is_true = |&sign: &i32| values[sign.unsigned_abs() as usize - 1] == (sign > 0);
                let all = clauses.iter().all(|clause| clause.signs.iter().any(is_true));
                assert_eq!(all, values[0] == value(op, &values[1..]), "{op:?} {values:?}");
            }
        }
    }
}
