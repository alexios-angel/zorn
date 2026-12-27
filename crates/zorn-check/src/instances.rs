//! Checking steps about quantifiers.
//!
//! A variable that no quantifier binds stands for any value. So a step with one in it has to
//! hold for all values, and what is equal can take its place inside of a quantifier too.

use std::collections::{HashMap, HashSet};

use zorn_term::{Op, SortKind, Term, Terms};

use crate::numbers;

/// Constants that stand for an example of a formula: the values for which it is false, if it
/// is false for any. A formula has only one example, so the places of its variables are enough to
/// find the constants.
#[derive(Default)]
pub(crate) struct Examples(HashMap<(Term, u32), Term>);

impl Examples {
    /// The constant for a variable of a quantified formula, given by its place.
    pub(crate) fn add(
        &mut self,
        terms: &mut Terms,
        quantifier: Term,
        place: u32,
    ) -> Result<Term, String> {
        if terms.op(quantifier) != Op::Forall || !free_variables(terms, quantifier).is_empty() {
            return Err("only a formula that depends on nothing has one example".into());
        }
        let var = *terms.quantifier(quantifier).0.get(place as usize).ok_or("no such variable")?;
        // Nothing else can say anything about a new constant.
        let new = || terms.fresh("example", terms.sort(var));
        Ok(*self.0.entry((quantifier, place)).or_insert_with(new))
    }

    /// `(cl (forall x P) (not P[c]))`, where the constants are the example of this formula.
    pub(crate) fn is_example(&self, terms: &mut Terms, clause: &[Term], chosen: &[Term]) -> bool {
        let &[quantifier, is_false] = clause else { return false };
        let is_own = |(place, constant): (usize, &Term)| {
            self.0.get(&(quantifier, place as u32)) == Some(constant)
        };
        fits(terms, quantifier, chosen)
            && chosen.iter().enumerate().all(is_own)
            && terms.op(is_false) == Op::Not
            && terms.instantiate(quantifier, chosen) == terms.args(is_false)[0]
    }
}

/// `(cl (not (forall x P)) P[t])`
pub(crate) fn is_instance(terms: &mut Terms, clause: &[Term], chosen: &[Term]) -> bool {
    let &[unless, instance] = clause else { return false };
    if terms.op(unless) != Op::Not {
        return false;
    }
    let quantifier = terms.args(unless)[0];
    fits(terms, quantifier, chosen)
        && !would_capture(terms, terms.quantifier(quantifier).1, chosen)
        && terms.instantiate(quantifier, chosen) == instance
}

/// Whether there is a term for each variable, with its sort.
fn fits(terms: &Terms, quantifier: Term, chosen: &[Term]) -> bool {
    terms.op(quantifier) == Op::Forall && {
        let vars = terms.quantifier(quantifier).0.iter();
        vars.map(|&var| terms.sort(var)).eq(chosen.iter().map(|&term| terms.sort(term)))
    }
}

/// Whether two formulas mean the same, by one step of rewriting a quantifier. Patterns mean
/// nothing. If a variable disappears because its value is known, `known` has both.
pub(crate) fn is_same(terms: &mut Terms, a: Term, b: Term, known: &[Term]) -> bool {
    if !terms.is_quantifier(a) {
        return false;
    }
    let (vars, body, _) = terms.quantifier(a);
    let vars = vars.to_vec();
    if terms.op(a) == Op::Exists {
        let is_false = terms.make(Op::Not, &[body]);
        let all = bind(terms, Op::Forall, &vars, is_false);
        return terms.op(b) == Op::Not && is_alike(terms, terms.args(b)[0], all);
    }
    if let &[var, value] = known {
        let rest: Vec<Term> = vars.iter().copied().filter(|&other| other != var).collect();
        return rest.len() < vars.len()
            && is_known(terms, body, var, value)
            && !would_capture(terms, body, &[value])
            && {
                let new = terms.substitute(body, &[(var, value)].into_iter().collect());
                is_for_all(terms, b, &rest, new)
            };
    }
    is_for_all(terms, b, &vars, body)
        || is_split(terms, b, &vars, body)
        || is_merged(terms, b, &vars, body)
}

/// Whether two quantifiers are the same if their bodies are, which a premise says.
pub(crate) fn is_replacement(terms: &mut Terms, [a, b]: [Term; 2], known: &[[Term; 2]]) -> bool {
    let (vars, body, _) = terms.quantifier(a);
    let (vars, new) = match *known {
        [] => (vars.to_vec(), body),
        [[old, new]] if old == body => (vars.to_vec(), new),
        _ => return false,
    };
    let expected = bind(terms, terms.op(a), &vars, new);
    is_alike(terms, b, expected)
}

/// A quantifier without patterns, or only the body if there are no variables.
fn bind(terms: &mut Terms, op: Op, vars: &[Term], body: Term) -> Term {
    match vars.len() as u32 {
        0 => body,
        count => terms.make_indexed(op, &[count], &[vars, &[body]].concat()),
    }
}

/// Whether two formulas are the same, apart from patterns if they are quantifiers.
fn is_alike(terms: &Terms, a: Term, b: Term) -> bool {
    let meaning = |term| (terms.op(term), terms.quantifier(term).0, terms.quantifier(term).1);
    a == b || terms.is_quantifier(a) && terms.is_quantifier(b) && meaning(a) == meaning(b)
}

/// Whether a formula says `(forall vars body)`, perhaps without the variables that don't occur.
fn is_for_all(terms: &mut Terms, formula: Term, vars: &[Term], body: Term) -> bool {
    let free = free_variables(terms, body);
    let used: Vec<Term> = vars.iter().copied().filter(|var| free.contains(var)).collect();
    [vars, &used].into_iter().any(|vars| {
        let expected = bind(terms, Op::Forall, vars, body);
        is_alike(terms, formula, expected)
    })
}

/// What holds for all is true of each part.
fn is_split(terms: &mut Terms, formula: Term, vars: &[Term], body: Term) -> bool {
    if [terms.op(body), terms.op(formula)] != [Op::And; 2] {
        return false;
    }
    let (parts, all) = (terms.args(body).to_vec(), terms.args(formula).to_vec());
    parts.len() == all.len()
        && parts.into_iter().zip(all).all(|(part, one)| is_for_all(terms, one, vars, part))
}

/// Two quantifiers right after each other are like one.
fn is_merged(terms: &mut Terms, formula: Term, vars: &[Term], body: Term) -> bool {
    if terms.op(body) != Op::Forall {
        return false;
    }
    let (inner_vars, inner_body, _) = terms.quantifier(body);
    // They are all different: the numbers of variables get smaller from the outside in.
    let all = [vars, inner_vars].concat();
    is_for_all(terms, formula, &all, inner_body)
}

/// Whether the body `(not (and ... part ...))` has a part that is only true if the variable has
/// this value, which doesn't depend on it.
fn is_known(terms: &mut Terms, body: Term, var: Term, value: Term) -> bool {
    if terms.op(body) != Op::Not || free_variables(terms, value).contains(&var) {
        return false;
    }
    let inside = terms.args(body)[0];
    let parts = match terms.op(inside) {
        Op::And => terms.args(inside).to_vec(),
        _ => vec![inside],
    };
    parts.into_iter().any(|part| says_value(terms, part, var, value))
}

fn says_value(terms: &mut Terms, part: Term, var: Term, value: Term) -> bool {
    match (terms.op(part), terms.args(part)) {
        _ if part == var => terms.op(value) == Op::True,
        (Op::Not, &[inner]) if inner == var => terms.op(value) == Op::False,
        (Op::Eq, &[a, b]) => {
            if [a, b] == [var, value] || [b, a] == [var, value] {
                return true;
            }
            if let SortKind::BitVec(_) = terms.sort_kind(terms.sort(var)) {
                return counterpart(terms, a, var, value) == Some(b)
                    || counterpart(terms, b, var, value) == Some(a);
            }
            let equation = terms.make(Op::Eq, &[var, value]);
            numbers::is_same(terms, part, equation).unwrap_or(false)
        }
        _ => false,
    }
}

/// The term that `whole` equals exactly if the variable has this value. There is none if an
/// operation around the variable can't be undone, or if the value doesn't undo it.
fn counterpart(terms: &Terms, whole: Term, var: Term, value: Term) -> Option<Term> {
    // Each operation around the variable, and the place of the argument with the variable.
    let (mut around, mut inner) = (Vec::new(), whole);
    while inner != var {
        let args = terms.args(inner);
        let has_var = |&arg: &Term| free_variables(terms, arg).contains(&var);
        // If other arguments have it too, the value has them inside, and can't be right.
        let place = args.iter().position(has_var)?;
        around.push((inner, place));
        inner = args[place];
    }
    around.into_iter().rev().try_fold(value, |value, (term, place)| {
        let mut others = terms.args(term).to_vec();
        others.remove(place);
        undone(terms, (terms.op(term), &others, place), value)
    })
}

/// The `result` for which `value` is what the missing argument of an operation has to be. The
/// operation comes with its other arguments and with the place of the missing one.
fn undone(terms: &Terms, operation: (Op, &[Term], usize), value: Term) -> Option<Term> {
    let is_minus =
        |(&arg, &other): (&Term, &Term)| terms.op(arg) == Op::BvNeg && terms.args(arg) == [other];
    match (operation, terms.op(value), terms.args(value)) {
        ((Op::BvNot, [], _), Op::BvNot, &[result]) | ((Op::BvNeg, [], _), Op::BvNeg, &[result]) => {
            Some(result)
        }
        ((Op::BvXor, others, _), Op::BvXor, &[result, ref rest @ ..]) => {
            (rest == others).then_some(result)
        }
        ((Op::BvAdd, others, _), Op::BvAdd, &[result, ref rest @ ..]) => {
            (rest.len() == others.len() && rest.iter().zip(others).all(is_minus)).then_some(result)
        }
        ((Op::BvSub, &[other], 0), Op::BvAdd, &[result, by]) => (by == other).then_some(result),
        ((Op::BvSub, &[other], 1), Op::BvSub, &[from, result]) => (from == other).then_some(result),
        ((Op::BvMul, &[factor], _), Op::BvMul, &[by, result]) => {
            is_inverse(terms, factor, by).then_some(result)
        }
        _ => None,
    }
}

/// Whether the product of two values is 1.
fn is_inverse(terms: &Terms, a: Term, b: Term) -> bool {
    let known = terms.bits_of(a).zip(terms.bits_of(b));
    known.is_some_and(|(a, b)| a.mul(&b).is_one())
}

/// The variables in a term that no quantifier in it binds.
fn free_variables(terms: &Terms, term: Term) -> HashSet<Term> {
    find_free(terms, term, &mut HashMap::new())
}

/// The same, with a table for the quantifiers that were looked at. This calls itself once for
/// each quantifier around another one.
fn find_free(terms: &Terms, root: Term, known: &mut HashMap<Term, HashSet<Term>>) -> HashSet<Term> {
    let (mut seen, mut quantifiers, mut found) = (HashSet::new(), Vec::new(), HashSet::new());
    terms.visit(
        &[root],
        |term| seen.insert(term),
        |term| match terms.op(term) {
            Op::Var => _ = found.insert(term),
            Op::Forall | Op::Exists => quantifiers.push(term),
            _ => {}
        },
    );
    for quantifier in quantifiers {
        if !known.contains_key(&quantifier) {
            let (vars, body, _) = terms.quantifier(quantifier);
            let mut free = find_free(terms, body, known);
            vars.iter().for_each(|var| _ = free.remove(var));
            known.insert(quantifier, free);
        }
        found.extend(&known[&quantifier]);
    }
    found
}

/// Whether a quantifier in a term binds a variable that is free in one of these terms. Then
/// they would mean something else inside of it.
fn would_capture(terms: &Terms, root: Term, others: &[Term]) -> bool {
    let free: HashSet<Term> =
        others.iter().flat_map(|&other| free_variables(terms, other)).collect();
    let (mut seen, mut is_bound) = (HashSet::new(), false);
    let mut look = |term| {
        if terms.is_quantifier(term) {
            is_bound |= terms.quantifier(term).0.iter().any(|var| free.contains(var));
        }
    };
    terms.visit_all(&[root], |term| seen.insert(term), &mut look);
    is_bound
}
