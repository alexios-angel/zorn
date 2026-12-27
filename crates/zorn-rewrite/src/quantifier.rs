//! Making quantifiers simpler, or getting rid of them.

use rustc_hash::FxHashSet;
use zorn_term::{Op, SortKind, Term, Terms};

use crate::linear::solve_equation;

/// One step for a quantifier whose body is as simple as it gets.
pub(crate) fn simplify_quantifier(terms: &mut Terms, term: Term) -> Option<Term> {
    if terms.op(term) == Op::Exists {
        return Some(without_exists(terms, term));
    }
    let (vars, body, patterns) = terms.quantifier(term);
    let (vars, patterns) = (vars.to_vec(), patterns.to_vec());
    let used = variables(terms, body);
    if !vars.iter().all(|var| used.contains(var)) {
        let vars: Vec<Term> = vars.into_iter().filter(|var| used.contains(var)).collect();
        return Some(for_all(terms, &vars, body, &patterns));
    }
    match terms.op(body) {
        // What holds for all is true of each part.
        Op::And => {
            let parts = terms.args(body).to_vec();
            let parts = parts.into_iter().map(|part| for_all(terms, &vars, part, &patterns));
            let parts: Vec<Term> = parts.collect();
            Some(terms.make(Op::And, &parts))
        }
        Op::Forall => {
            let (inner_vars, inner_body, inner_patterns) = terms.quantifier(body);
            let all = [&vars[..], inner_vars].concat();
            let patterns = [&patterns[..], inner_patterns].concat();
            Some(for_all(terms, &all, inner_body, &patterns))
        }
        Op::Not => without_known(terms, &vars, body, &patterns),
        _ => None,
    }
}

/// `(not (forall x (not body)))` for `(exists x body)`
fn without_exists(terms: &mut Terms, term: Term) -> Term {
    let (count, mut args) = (terms.param(term, 0), terms.args(term).to_vec());
    let body = &mut args[count as usize];
    *body = terms.make(Op::Not, &[*body]);
    let all = terms.make_indexed(Op::Forall, &[count], &args);
    terms.make(Op::Not, &[all])
}

/// `(forall vars body)` with those patterns that say what all variables are.
fn for_all(terms: &mut Terms, vars: &[Term], body: Term, patterns: &[Term]) -> Term {
    if vars.is_empty() {
        return body;
    }
    let fits = |&&pattern: &&Term| {
        let used = variables(terms, pattern);
        vars.iter().all(|var| used.contains(var))
    };
    let mut args = [vars, &[body]].concat();
    args.extend(patterns.iter().filter(fits));
    terms.make_indexed(Op::Forall, &[vars.len() as u32], &args)
}

/// All variables in a term.
fn variables(terms: &Terms, term: Term) -> FxHashSet<Term> {
    let (mut seen, mut found) = (FxHashSet::default(), FxHashSet::default());
    let is_new = |term| seen.insert(term);
    terms.visit_all(&[term], is_new, |term| {
        if terms.op(term) == Op::Var {
            found.insert(term);
        }
    });
    found
}

/// `(forall x (not (and (= x t) rest)))` only says something about `t`, so it can take the
/// place of `x`.
fn without_known(terms: &mut Terms, vars: &[Term], body: Term, patterns: &[Term]) -> Option<Term> {
    let (var, value) = known_in_body(terms, vars, body)?;
    let replaced = [(var, value)].into_iter().collect();
    let roots = [&[body], patterns].concat();
    let new = terms.substitute_all(&roots, &replaced);
    let vars: Vec<Term> = vars.iter().copied().filter(|&other| other != var).collect();
    // A pattern may have a variable from the value now that is bound further out.
    Some(for_all(terms, &vars, new[0], &new[1..]))
}

/// The variable that the simplest form of a quantifier lacks because its value is known, and that
/// value.
pub fn known_value(terms: &mut Terms, quantifier: Term) -> Option<(Term, Term)> {
    let (vars, body, _) = terms.quantifier(quantifier);
    let vars = vars.to_vec();
    let used = variables(terms, body);
    let is_last_step = terms.op(quantifier) == Op::Forall
        && terms.op(body) == Op::Not
        && vars.iter().all(|var| used.contains(var));
    if is_last_step { known_in_body(terms, &vars, body) } else { None }
}

/// The same for a body that is `(not (and ...))`.
fn known_in_body(terms: &mut Terms, vars: &[Term], body: Term) -> Option<(Term, Term)> {
    let inside = terms.args(body)[0];
    let parts = match terms.op(inside) {
        Op::And => terms.args(inside).to_vec(),
        _ => vec![inside],
    };
    parts.into_iter().find_map(|part| known_variable(terms, vars, part))
}

/// The variable that a formula gives a value to, and the value.
fn known_variable(terms: &mut Terms, vars: &[Term], part: Term) -> Option<(Term, Term)> {
    match (terms.op(part), terms.args(part)) {
        (Op::Var, _) if vars.contains(&part) => Some((part, terms.bool(true))),
        (Op::Not, &[inner]) if vars.contains(&inner) => Some((inner, terms.bool(false))),
        (Op::Eq, &[a, b]) => {
            let is_known = |terms: &Terms, &(var, value): &(Term, Term)| {
                vars.contains(&var) && !variables(terms, value).contains(&var)
            };
            solutions(terms, vars, a, b).into_iter().find(|pair| is_known(terms, pair))
        }
        _ => None,
    }
}

/// What the sides of an equation are, and what its variables are if it can be solved for them.
fn solutions(terms: &mut Terms, vars: &[Term], a: Term, b: Term) -> Vec<(Term, Term)> {
    match terms.sort_kind(terms.sort(a)) {
        SortKind::Int | SortKind::Real => {
            solve_equation(terms, a, b, |_, term| vars.contains(&term))
        }
        SortKind::BitVec(_) => {
            let solve = |&var: &Term| {
                let value = terms.undo(a, b, var).or_else(|| terms.undo(b, a, var))?;
                Some((var, value))
            };
            vars.iter().filter_map(solve).collect()
        }
        _ => vec![(a, b), (b, a)],
    }
}

#[cfg(test)]
mod tests {
    use zorn_term::{Op, Sort, Term, Terms};

    use crate::Rewriter;

    /// Four whole numbers.
    fn world() -> (Terms, [Term; 4]) {
        let mut terms = Terms::new();
        let numbers = ["x", "y", "a", "b"].map(|name| terms.constant(name, Sort::INT));
        (terms, numbers)
    }

    /// The simplest form of a quantified formula.
    fn simple(terms: &mut Terms, op: Op, vars: &[Term], body: Term) -> Term {
        let term = terms.quantify(op, vars, body, &[]).unwrap();
        Rewriter::new().rewrite(terms, term)
    }

    #[test]
    fn known_variables_disappear() {
        let (mut terms, [x, y, a, b]) = world();
        let [is_a, is_x] = [[x, a], [y, x]].map(|pair| terms.make(Op::Eq, &pair));
        let [less, known] = [[x, b], [a, b]].map(|pair| {
            let less = terms.make(Op::Lt, &pair);
            Rewriter::new().rewrite(&mut terms, less)
        });
        // Every x that is a is less than b, and there is an x that is both.
        let body = terms.make(Op::Implies, &[is_a, less]);
        assert_eq!(simple(&mut terms, Op::Forall, &[x], body), known);
        // One variable leads to the other.
        let body = terms.make(Op::And, &[is_a, is_x, less]);
        assert_eq!(simple(&mut terms, Op::Exists, &[x, y], body), known);
    }

    #[test]
    fn a_sum_of_bits_is_solved() {
        let mut terms = Terms::new();
        let sort = terms.bit_vec_sort(8);
        let [x, a, b] = ["x", "a", "b"].map(|name| terms.constant(name, sort));
        let sum = terms.make(Op::BvAdd, &[x, a]);
        let equal = terms.make(Op::Eq, &[sum, b]);
        let yes = terms.bool(true);
        assert_eq!(simple(&mut terms, Op::Exists, &[x], equal), yes);
    }

    #[test]
    fn a_formula_can_be_a_variable() {
        let mut terms = Terms::new();
        let [p, q] = ["p", "q"].map(|name| terms.constant(name, Sort::BOOL));
        let either = terms.make(Op::Or, &[p, q]);
        assert_eq!(simple(&mut terms, Op::Forall, &[p], either), q);
        assert_eq!(simple(&mut terms, Op::Exists, &[p], q), q);
    }

    #[test]
    fn a_variable_in_its_own_value_stays() {
        let (mut terms, [x, _, a, b]) = world();
        let less = terms.make(Op::Lt, &[x, a]);
        let choice = terms.make(Op::Ite, &[less, b, a]);
        let equal = terms.make(Op::Eq, &[x, choice]);
        let result = simple(&mut terms, Op::Exists, &[x], equal);
        assert_eq!(terms.op(terms.args(result)[0]), Op::Forall);
    }

    #[test]
    fn quantifiers_split() {
        let (mut terms, [x, y, a, b]) = world();
        let [low, high] = [[a, x], [y, b]].map(|pair| terms.make(Op::Lt, &pair));
        let both = terms.make(Op::And, &[low, high]);
        let split = simple(&mut terms, Op::Forall, &[x, y], both);
        assert_eq!(terms.op(split), Op::And);
        assert!(terms.args(split).iter().all(|&part| terms.quantifier(part).0.len() == 1));
    }

    #[test]
    fn nested_quantifiers_merge() {
        let (mut terms, [x, y, ..]) = world();
        let less = terms.make(Op::Lt, &[x, y]);
        let inner = terms.quantify(Op::Forall, &[x], less, &[]).unwrap();
        let result = simple(&mut terms, Op::Forall, &[y], inner);
        assert_eq!(terms.quantifier(result).0.len(), 2);
    }
}
