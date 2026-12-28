//! Quantified formulas, and the variables that they bind.
//!
//! The arguments of a quantifier are its variables, its body, and then its patterns. Each
//! variable has a number, and the quantifiers inside of a body only bind smaller ones. So two
//! formulas that differ only in how deep they stand are the same term, and a term that is put
//! in for a variable never gets caught by a quantifier further in.

use rustc_hash::{FxHashMap, FxHashSet};

use crate::op::Op;
use crate::sort::Sort;
use crate::terms::{Signature, Term, Terms};

impl Terms {
    /// Whether a term is a `forall` or an `exists`.
    pub fn is_quantifier(&self, term: Term) -> bool {
        matches!(self.op(term), Op::Forall | Op::Exists)
    }

    /// The outermost quantifiers in some terms.
    pub fn quantifiers_in(&self, roots: &[Term]) -> Vec<Term> {
        let (mut seen, mut found) = (FxHashSet::default(), Vec::new());
        let is_new = |term| seen.insert(term);
        self.visit(roots, is_new, |term| found.extend(self.is_quantifier(term).then_some(term)));
        found
    }

    /// The variables that a quantifier binds, its body, and its patterns.
    pub fn quantifier(&self, term: Term) -> (&[Term], Term, &[Term]) {
        assert!(self.is_quantifier(term), "{} binds nothing", self.op(term).name());
        let (vars, rest) = self.args(term).split_at(self.param(term, 0) as usize);
        (vars, rest[0], &rest[1..])
    }

    /// The name of a variable.
    pub fn variable_name(&self, var: Term) -> &str {
        assert_eq!(self.op(var), Op::Var, "only a variable has this name");
        &self.signature_of(self.param(var, 1)).name
    }

    /// The variable with this name, number and sort. Only proofs write variables this way.
    pub fn variable(&mut self, name: &str, number: u32, sort: Sort) -> Term {
        let function = self.declare(name, &[], sort);
        self.make_indexed(Op::Var, &[number, function.index()], &[])
    }

    /// Bind constants in a formula and in its patterns, which are terms with the operator
    /// [`Op::Pattern`]. The constants become variables with their names.
    pub fn quantify(
        &mut self,
        op: Op,
        constants: &[Term],
        body: Term,
        patterns: &[Term],
    ) -> Result<Term, String> {
        let mut roots = vec![body];
        roots.extend(patterns);
        let first = self.first_free_number(&roots);
        let mut replaced = FxHashMap::default();
        let mut args = Vec::new();
        for (number, &constant) in (first..).zip(constants) {
            let function = self.function(constant).filter(|_| self.args(constant).is_empty());
            let function = function.ok_or("only a constant can become a variable")?;
            // A fresh constant shares its name with others, and the variable is the same.
            let Signature { name, result, .. } = self.signature(function).clone();
            let var = self.variable(&name, number, result);
            if replaced.insert(constant, var).is_some() {
                return Err("a quantifier can't bind the same constant twice".into());
            }
            args.push(var);
        }
        args.extend(self.substitute_all(&roots, &replaced));
        self.add(op, &[constants.len() as u32], &args)
    }

    /// The arguments of a quantifier with larger numbers for its variables, if one further in
    /// binds the same or a larger one. A formula that was put into another can bring those.
    pub(crate) fn with_larger_variables(
        &mut self,
        count: usize,
        args: &[Term],
    ) -> Option<Vec<Term>> {
        let (vars, roots) = args.split_at(count);
        let own = vars.iter().map(|&var| self.param(var, 0)).min()?;
        let (mut seen, mut inner) = (FxHashSet::default(), Vec::new());
        self.visit(
            roots,
            |term| seen.insert(term),
            |term| {
                if self.is_quantifier(term) {
                    inner.extend(self.quantifier(term).0.iter().map(|&var| self.param(var, 0)));
                }
            },
        );
        if inner.iter().all(|&number| number < own) {
            return None;
        }
        let first = self.first_free_number(args);
        let new = (first..).zip(vars).map(|(number, &var)| {
            let name = self.param(var, 1);
            self.make_indexed(Op::Var, &[number, name], &[])
        });
        let mut new: Vec<Term> = new.collect();
        let replaced = vars.iter().copied().zip(new.iter().copied()).collect();
        new.extend(self.substitute_all(roots, &replaced));
        Some(new)
    }

    /// A number that is larger than those of all variables in these terms.
    fn first_free_number(&self, roots: &[Term]) -> u32 {
        let (mut seen, mut first) = (FxHashSet::default(), 0);
        self.visit_all(
            roots,
            |term| seen.insert(term),
            |term| {
                if self.op(term) == Op::Var {
                    first = first.max(self.param(term, 0) + 1);
                }
            },
        );
        first
    }

    /// The body of a quantifier with these terms in place of its variables. No quantifier may
    /// bind anything in the terms.
    pub fn instantiate(&mut self, quantifier: Term, values: &[Term]) -> Term {
        let (vars, body, _) = self.quantifier(quantifier);
        assert_eq!(vars.len(), values.len(), "each variable needs a value");
        let replaced = vars.iter().copied().zip(values.iter().copied()).collect();
        self.substitute(body, &replaced)
    }

    /// Whether the quantifier binds one of the replaced terms, so that inside of it they mean
    /// something else.
    pub(crate) fn hides(&self, term: Term, replaced: &FxHashMap<Term, Term>) -> bool {
        self.is_quantifier(term)
            && self.quantifier(term).0.iter().any(|var| replaced.contains_key(var))
    }

    /// Whether all these terms fit a quantifier with this many variables.
    pub(crate) fn binds(&self, op: Op, count: u32, args: &[Term]) -> Result<(), String> {
        let count = count as usize;
        if count == 0 || args.len() <= count {
            return Err(format!("{} needs variables and a body", op.name()));
        }
        let (vars, rest) = args.split_at(count);
        let is_new =
            |(place, var): (usize, &Term)| self.op(*var) == Op::Var && !vars[..place].contains(var);
        if !vars.iter().enumerate().all(is_new) {
            return Err(format!("{} binds different variables", op.name()));
        }
        if !self.is_bool(rest[0]) {
            let sort = self.show_sort(self.sort(rest[0]));
            return Err(format!("the body of {} is a formula, not {sort}", op.name()));
        }
        match rest[1..].iter().all(|&pattern| self.op(pattern) == Op::Pattern) {
            true => Ok(()),
            false => Err(format!("only patterns follow the body of {}", op.name())),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Copies, Sort};

    /// `(forall ((x Int)) (< x free))`, with a pattern
    fn example(terms: &mut Terms, name: &str) -> Term {
        let (x, free) = (terms.fresh(name, Sort::INT), terms.constant("free", Sort::INT));
        let less = terms.make(Op::Lt, &[x, free]);
        let sum = terms.make(Op::Add, &[x, free]);
        let pattern = terms.make(Op::Pattern, &[sum]);
        terms.quantify(Op::Forall, &[x], less, &[pattern]).unwrap()
    }

    #[test]
    fn the_same_formula_is_one_term() {
        let mut terms = Terms::new();
        let first = example(&mut terms, "x");
        assert_eq!(example(&mut terms, "x"), first);
        // It doesn't matter that it stands inside of another one.
        let y = terms.constant("y", Sort::INT);
        let same = terms.make(Op::Eq, &[y, y]);
        let both = terms.make(Op::And, &[first, same]);
        let outer = terms.quantify(Op::Exists, &[y], both, &[]).unwrap();
        let (vars, body, _) = terms.quantifier(outer);
        assert_eq!(terms.args(body)[0], first);
        assert!(terms.param(vars[0], 0) > terms.param(terms.quantifier(first).0[0], 0));
    }

    #[test]
    fn instances_have_no_variables() {
        let mut terms = Terms::new();
        let quantifier = example(&mut terms, "x");
        let [five, free] = ["five", "free"].map(|name| terms.constant(name, Sort::INT));
        let instance = terms.instantiate(quantifier, &[five]);
        assert_eq!(instance, terms.make(Op::Lt, &[five, free]));
    }

    #[test]
    fn substitution_leaves_bound_variables_alone() {
        let mut terms = Terms::new();
        let quantifier = example(&mut terms, "x");
        let [five, free] = ["five", "free"].map(|name| terms.constant(name, Sort::INT));
        let (&[var], body, _) = terms.quantifier(quantifier) else { panic!("one variable") };
        let both = terms.make(Op::And, &[body, quantifier]);
        let result = terms.substitute(both, &[(var, five)].into_iter().collect());
        let instance = terms.make(Op::Lt, &[five, free]);
        assert_eq!(result, terms.make(Op::And, &[instance, quantifier]));
    }

    #[test]
    fn constants_are_replaced_inside_of_quantifiers() {
        let mut terms = Terms::new();
        let quantifier = example(&mut terms, "x");
        let [five, free] = ["five", "free"].map(|name| terms.constant(name, Sort::INT));
        let (&[var], ..) = terms.quantifier(quantifier) else { panic!("one variable") };
        let result = terms.substitute(quantifier, &[(free, five)].into_iter().collect());
        let less = terms.make(Op::Lt, &[var, five]);
        let (_, body, patterns) = terms.quantifier(result);
        assert_eq!(body, less);
        assert_eq!(terms.args(terms.args(patterns[0])[0]), [var, five]);
    }

    #[test]
    fn a_formula_inside_of_itself_has_other_variables() {
        let mut terms = Terms::new();
        let [a, x] = ["a", "x"].map(|name| terms.constant(name, Sort::BOOL));
        let same = terms.make(Op::Eq, &[x, a]);
        let inner = terms.quantify(Op::Forall, &[x], same, &[]).unwrap();
        // The variables of both had the same number.
        let outer = terms.substitute(inner, &[(a, inner)].into_iter().collect());
        let (&[var], body, _) = terms.quantifier(outer) else { panic!("one variable") };
        assert_eq!(terms.args(body), [var, inner]);
        assert!(terms.param(var, 0) > terms.param(terms.quantifier(inner).0[0], 0));
    }

    #[test]
    fn an_ill_formed_quantifier_is_refused() {
        let mut terms = Terms::new();
        let x = terms.constant("x", Sort::INT);
        let same = terms.make(Op::Eq, &[x, x]);
        assert!(terms.quantify(Op::Forall, &[], same, &[]).is_err());
        assert!(terms.quantify(Op::Forall, &[x, x], same, &[]).is_err());
        assert!(terms.quantify(Op::Forall, &[same], same, &[]).is_err());
        assert!(terms.quantify(Op::Forall, &[x], x, &[]).is_err());
        assert!(terms.quantify(Op::Forall, &[x], same, &[same]).is_err());
    }

    #[test]
    fn a_copy_has_the_same_variables() {
        let (mut from, mut to) = (Terms::new(), Terms::new());
        to.constant("z", Sort::BOOL);
        let original = example(&mut from, "x");
        let mut copies = Copies::default();
        let copy = copies.term(&from, &mut to, original);
        assert_eq!(example(&mut to, "x"), copy);
        // A variable isn't a function that a model says something about.
        let names: Vec<_> = copies.functions().map(|(_, copy)| &*to.signature(copy).name).collect();
        assert_eq!(names, ["free"]);
    }
}
