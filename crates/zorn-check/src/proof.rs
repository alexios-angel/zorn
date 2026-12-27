//! Checking proofs in the Alethe format, step by step.
//!
//! `zorn-proof` says which rules Zorn adds to those of Alethe.

use std::collections::{HashMap, HashSet};

use zorn_proof::circuit;
use zorn_smtlib::Script;
use zorn_term::{Op, Rational, SortKind, Term, Terms};

use crate::arrays::is_read;
use crate::data;
use crate::floats;
use crate::instances::{self, Examples};
use crate::replay::inside;
use crate::rewriting::{
    is_commuted, is_definition, is_evaluation, is_rewrite, is_same_conjunction, unquoted,
};
use crate::{numbers, polynomial};

/// Check that a proof derives a contradiction from these formulas. It can use all names of
/// the script.
pub(crate) fn check_proof(
    terms: &mut Terms,
    script: Script,
    facts: &[Term],
    proof: &str,
) -> Result<(), String> {
    let facts = facts.iter().copied().collect();
    let (clauses, examples) = (HashMap::new(), Examples::default());
    let mut checker = Checker { terms, script, facts, clauses, examples, bits: Vec::new() };
    let mut is_contradiction = false;
    for item in inside(proof) {
        is_contradiction = checker.item(item).map_err(|error| format!("{error}: {item}"))?;
    }
    if !is_contradiction {
        return Err("the proof doesn't end in a contradiction".into());
    }
    floats::check(checker.terms, &checker.bits)
}

struct Checker<'a, 'p> {
    terms: &'a mut Terms,
    script: Script,
    facts: HashSet<Term>,
    /// What each step says.
    clauses: HashMap<&'p str, Vec<Term>>,
    examples: Examples,
    /// Terms with floating-point numbers, each with one that has bit-vectors in their place.
    /// They are checked together at the end.
    bits: Vec<[Term; 2]>,
}

impl<'p> Checker<'_, 'p> {
    /// Read and check one step. Returns whether it is a contradiction.
    fn item(&mut self, item: &'p str) -> Result<bool, String> {
        let (name, clause) = match inside(item)[..] {
            ["define-fun", name, "()", _, term] => {
                let term = self.definition(term)?;
                self.script.name_term(name, term);
                return Ok(false);
            }
            ["declare-fun", ..] => {
                self.script.declare_bits(self.terms, item)?;
                return Ok(false);
            }
            ["assume", name, formula] => {
                let formula = self.term(formula)?;
                if !self.facts.contains(&formula) {
                    return Err("nobody asserted this".into());
                }
                (name, vec![formula])
            }
            ["step", name, clause, ":rule", rule, ref rest @ ..] => {
                (name, self.step(clause, rule, rest)?)
            }
            _ => return Err("this isn't a step".into()),
        };
        let is_contradiction = clause.is_empty();
        self.clauses.insert(name, clause);
        Ok(is_contradiction)
    }

    /// Check a step, and return the clause that it derives.
    fn step(&mut self, clause: &str, rule: &str, rest: &[&str]) -> Result<Vec<Term>, String> {
        let (mut premises, mut args) = (Vec::new(), Vec::new());
        for part in rest.chunks(2) {
            match part {
                [":premises", names] => premises = inside(names),
                [":args", list] => args = inside(list),
                _ => return Err("this step has an unknown part".into()),
            }
        }
        let ["cl", clause @ ..] = &inside(clause)[..] else {
            return Err("this step has no clause".into());
        };
        let clause = self.term_list(clause)?;
        let known = premises.iter().map(|name| self.clauses.get(name).cloned());
        let premises: Option<Vec<Vec<Term>>> = known.collect();
        let premises = premises.ok_or("a premise comes later, or never")?;
        let is_right = match self.is_right_lemma(rule, &clause, &args)? {
            Some(is_right) => Some(is_right),
            None => self.is_right_clause(rule, &clause, &premises),
        };
        let is_right = match is_right {
            Some(is_right) => is_right,
            None => self.is_right_equation(rule, &clause, &premises, &args)?,
        };
        if is_right { Ok(clause) } else { Err("this step is wrong".into()) }
    }

    /// What a name stands for. `(@quantifiers_skolemize formula n)` is a value of the variable
    /// with this place for which the formula is false, if it is false at all.
    fn definition(&mut self, text: &str) -> Result<Term, String> {
        match inside(text)[..] {
            ["@quantifiers_skolemize", formula, place] => {
                let formula = self.term(formula)?;
                let place = place.parse().map_err(|_| "this isn't the place of a variable")?;
                self.examples.add(self.terms, formula, place)
            }
            _ => self.term(text),
        }
    }

    fn term(&mut self, text: &str) -> Result<Term, String> {
        self.script.proof_term(self.terms, text)
    }

    fn term_list(&mut self, texts: &[&str]) -> Result<Vec<Term>, String> {
        texts.iter().map(|text| self.term(text)).collect()
    }

    /// Whether a rule for clauses allows this step. There is no answer for other rules.
    fn is_right_clause(
        &mut self,
        rule: &str,
        clause: &[Term],
        premises: &[Vec<Term>],
    ) -> Option<bool> {
        Some(match rule {
            "resolution" => self.is_resolution(clause, premises),
            "contraction" => {
                let set = |formulas: &[Term]| formulas.iter().copied().collect::<HashSet<_>>();
                matches!(premises, [premise] if set(premise) == set(clause))
            }
            "not_not" => {
                let inner = |not| self.inner(not);
                let &[not, formula] = clause else { return Some(false) };
                inner(not).and_then(inner).and_then(inner) == Some(formula)
            }
            "true" | "false" | "and_pos" | "and_neg" | "or_pos" | "or_neg" | "xor_pos1"
            | "xor_pos2" | "xor_neg1" | "xor_neg2" | "equiv_pos1" | "equiv_pos2" | "equiv_neg1"
            | "equiv_neg2" | "ite_pos1" | "ite_pos2" | "ite_neg1" | "ite_neg2" => {
                self.is_tautology(clause)
            }
            "equiv1" | "equiv2" => self.is_direction(clause, premises, rule == "equiv1"),
            "eq_transitive" => self.is_chain(clause),
            "eq_congruent" => self.is_congruence(clause),
            "ite_then" | "ite_else" => self.is_choice(clause, rule == "ite_then"),
            "array_read" => self.refute(clause).is_none_or(|values| is_read(self.terms, &values)),
            "array_ext" => self.is_difference(clause),
            _ => return None,
        })
    }

    /// Whether a rule about numbers or quantifiers allows this step. There is no answer for
    /// other rules.
    fn is_right_lemma(
        &mut self,
        rule: &str,
        clause: &[Term],
        args: &[&str],
    ) -> Result<Option<bool>, String> {
        Ok(Some(match rule {
            "la_generic" => {
                let args = self.term_list(args)?;
                let factors = args.iter().map(|&arg| self.terms.number_of(arg));
                let factors: Option<Vec<Rational>> = factors.collect();
                let factors = factors.ok_or("a factor isn't a number")?;
                numbers::is_contradiction(self.terms, clause, &factors)?
            }
            "la_equality" => numbers::is_equality(self.terms, clause),
            "forall_inst" => {
                let chosen = self.term_list(args)?;
                instances::is_instance(self.terms, clause, &chosen)
            }
            "forall_example" => {
                let chosen = self.term_list(args)?;
                self.examples.is_example(self.terms, clause, &chosen)
            }
            "fp_bits" => self.equation(clause).map(|pair| self.bits.push(pair)).is_some(),
            "la_definition" => numbers::is_definition(self.terms, clause),
            _ => return Ok(data::is_lemma(self.terms, rule, clause)),
        }))
    }

    /// Whether a rule that derives an equation, if need be from others, allows this step.
    fn is_right_equation(
        &mut self,
        rule: &str,
        clause: &[Term],
        premises: &[Vec<Term>],
        args: &[&str],
    ) -> Result<bool, String> {
        let premises = premises.iter().map(|premise| self.equation(premise));
        let premises: Vec<[Term; 2]> =
            premises.collect::<Option<_>>().ok_or("a premise isn't an equation")?;
        let [a, b] = self.equation(clause).ok_or("this step isn't an equation")?;
        Ok(match rule {
            "eq_reflexive" => a == b,
            "eq_symmetric" => {
                let [left, right] = [a, b].map(|side| self.equation(&[side]));
                left.is_some_and(|[x, y]| right == Some([y, x]))
            }
            "trans" => {
                let next = |at: Term, &[from, to]: &[Term; 2]| (at == from).then_some(to);
                premises.iter().try_fold(a, next) == Some(b)
            }
            "cong" if self.terms.is_quantifier(a) && self.terms.is_quantifier(b) => {
                instances::is_replacement(self.terms, [a, b], &premises)
            }
            "cong" => self.is_replacement([a, b], &premises),
            "quantifier" => {
                let known = self.term_list(args)?;
                instances::is_same(self.terms, a, b, &known)
            }
            "evaluate" => is_evaluation(self.terms, a, b),
            "define" => is_definition(self.terms, a, b),
            "conjunction" => is_same_conjunction(self.terms, a, b),
            "dt_simplify" => data::is_simplified(self.terms, a, b),
            "commute" => is_commuted(self.terms, a, b),
            "number" => numbers::is_same(self.terms, a, b)?,
            "polynomial" => polynomial::same(self.terms, a, b)?,
            "rewrite" => {
                let [name, letters @ ..] = args else { return Err("there is no name".into()) };
                let letters = self.term_list(letters)?;
                is_rewrite(self.terms, unquoted(name), &letters, a, b)
            }
            _ if rule.starts_with("bitblast_") => self.is_circuit(rule, a, b),
            _ => return Err(format!("the rule {rule} isn't known")),
        })
    }

    /// The two sides of a clause that is one equation.
    fn equation(&self, clause: &[Term]) -> Option<[Term; 2]> {
        let &[equation] = clause else { return None };
        let args = self.terms.args(equation).try_into().ok()?;
        (self.terms.op(equation) == Op::Eq).then_some(args)
    }

    /// Whether the clause can't be false if the premises are true. The premises, from the
    /// last one on, give one more fact each, until one has nothing left.
    fn is_resolution(&self, clause: &[Term], premises: &[Vec<Term>]) -> bool {
        let Some(mut values) = self.refute(clause) else { return true };
        for premise in premises.iter().rev() {
            let mut open = HashSet::new();
            let mut is_true_already = false;
            for &formula in premise {
                let (atom, is_true) = self.signed(formula);
                match values.get(&atom) {
                    None => _ = open.insert((atom, is_true)),
                    Some(&value) => is_true_already |= value == is_true,
                }
            }
            match open.into_iter().collect::<Vec<_>>()[..] {
                [] if !is_true_already => return true,
                [(atom, is_true)] if !is_true_already => _ = values.insert(atom, is_true),
                // Nothing new follows from this premise. As two negations make no difference
                // here, that can happen in a right step: what `not_not` gives is always true.
                _ => {}
            }
        }
        false
    }

    /// Whether the clause can't be false, because of what the connective of one of its
    /// formulas means.
    fn is_tautology(&self, clause: &[Term]) -> bool {
        let Some(values) = self.refute(clause) else { return true };
        values.iter().any(|(&formula, &given)| {
            self.work_out(formula, &values).is_some_and(|value| value != given)
        })
    }

    /// The value that a formula has because of the values of its arguments. There is none
    /// if those aren't enough.
    fn work_out(&self, formula: Term, values: &HashMap<Term, bool>) -> Option<bool> {
        let value = |arg: Term| {
            let (atom, is_true) = self.signed(arg);
            let known = match self.terms.op(atom) {
                Op::True => Some(true),
                Op::False => Some(false),
                _ => values.get(&atom).copied(),
            };
            known.map(|value| value == is_true)
        };
        let args = self.terms.args(formula);
        // One argument with the first value decides, and so do all with the other one.
        let decide = |first: bool| {
            let mut all = args.iter().map(|&arg| value(arg));
            if all.clone().any(|value| value == Some(first)) {
                return Some(first);
            }
            all.all(|value| value == Some(!first)).then_some(!first)
        };
        match (self.terms.op(formula), args) {
            (Op::True, _) => Some(true),
            (Op::False, _) => Some(false),
            (Op::And, _) => decide(false),
            (Op::Or, _) => decide(true),
            (Op::Xor, &[a, b]) => Some(value(a)? != value(b)?),
            (Op::Eq, &[a, b]) if self.terms.is_bool(a) => Some(value(a)? == value(b)?),
            (Op::Ite, &[a, b, c]) => value(if value(a)? { b } else { c }),
            _ => None,
        }
    }

    /// The values that make every formula of a clause false. There are none if it has a
    /// formula and its opposite.
    fn refute(&self, clause: &[Term]) -> Option<HashMap<Term, bool>> {
        let mut values = HashMap::new();
        for &formula in clause {
            let (atom, is_true) = self.signed(formula);
            if *values.entry(atom).or_insert(!is_true) == is_true {
                return None;
            }
        }
        Some(values)
    }

    /// A formula without the negations around it, and the value that makes it true.
    fn signed(&self, mut formula: Term) -> (Term, bool) {
        let mut is_true = true;
        while self.terms.op(formula) == Op::Not {
            (formula, is_true) = (self.terms.args(formula)[0], !is_true);
        }
        (formula, is_true)
    }

    /// What a negation is the negation of.
    fn inner(&self, not: Term) -> Option<Term> {
        (self.terms.op(not) == Op::Not).then(|| self.terms.args(not)[0])
    }

    /// `(cl (not a) b)` or `(cl a (not b))`, if the premise is `(cl (= a b))`.
    fn is_direction(&self, clause: &[Term], premises: &[Vec<Term>], is_first: bool) -> bool {
        let (&[first, second], [premise]) = (clause, premises) else { return false };
        let Some([a, b]) = self.equation(premise) else { return false };
        if is_first {
            self.inner(first) == Some(a) && second == b
        } else {
            first == a && self.inner(second) == Some(b)
        }
    }

    /// The equations whose negations a clause starts with, and the one at its end.
    fn implication(&self, clause: &[Term]) -> Option<(Vec<[Term; 2]>, [Term; 2])> {
        let (&last, conditions) = clause.split_last()?;
        let condition = |&not: &Term| self.equation(&[self.inner(not)?]);
        Some((conditions.iter().map(condition).collect::<Option<_>>()?, self.equation(&[last])?))
    }

    /// `(cl (not (= a b)) (not (= b c)) (= a c))`, where equations can have either side first.
    fn is_chain(&self, clause: &[Term]) -> bool {
        let Some((conditions, [start, end])) = self.implication(clause) else { return false };
        let next = |at: Term, &[a, b]: &[Term; 2]| match at {
            _ if at == a => Some(b),
            _ if at == b => Some(a),
            _ => None,
        };
        conditions.iter().try_fold(start, next) == Some(end)
    }

    /// `(cl (not (= a b)) (= (f a) (f b)))`, where conditions can have either side first.
    fn is_congruence(&self, clause: &[Term]) -> bool {
        let Some((conditions, [a, b])) = self.implication(clause) else { return false };
        let pairs = self.terms.args(a).iter().zip(self.terms.args(b));
        // What is equal for one value of a variable may not be for the others.
        !self.terms.is_quantifier(a)
            && self.is_same_operator(a, b)
            && self.terms.args(a).len() == conditions.len()
            && conditions
                .iter()
                .zip(pairs)
                .all(|(&[x, y], (&a, &b))| [x, y] == [a, b] || [y, x] == [a, b])
    }

    fn is_same_operator(&self, a: Term, b: Term) -> bool {
        self.terms.op(a) == self.terms.op(b)
            && self.terms.params(a).eq(self.terms.params(b))
            && self.terms.args(a).len() == self.terms.args(b).len()
    }

    /// Whether the second term is what the first one becomes if the premises replace arguments of
    /// it, in their order.
    fn is_replacement(&mut self, [a, b]: [Term; 2], premises: &[[Term; 2]]) -> bool {
        let mut args = self.terms.args(a).to_vec();
        // SMT-LIB writes the number -1 as `(- 1)`, like the term that it was worked out from.
        let mut changes = premises.iter().filter(|[old, new]| old != new).peekable();
        for arg in &mut args {
            if let Some([_, new]) = changes.next_if(|[old, _]| old == arg) {
                *arg = *new;
            }
        }
        self.terms.with_args(a, &args) == b
    }

    /// `(cl (not c) (= (ite c x y) x))` or `(cl c (= (ite c x y) y))`
    fn is_choice(&self, clause: &[Term], is_then: bool) -> bool {
        let &[unless, equation] = clause else { return false };
        let Some([choice, result]) = self.equation(&[equation]) else { return false };
        let (Op::Ite, &[condition, then, other]) = (self.terms.op(choice), self.terms.args(choice))
        else {
            return false;
        };
        if is_then {
            self.inner(unless) == Some(condition) && result == then
        } else {
            unless == condition && result == other
        }
    }

    /// `(cl (= a b) (not (= (select a k) (select b k))))`, where `k` is the place where `a`
    /// and `b` differ.
    fn is_difference(&mut self, clause: &[Term]) -> bool {
        let &[equation, not_same] = clause else { return false };
        let Some(arrays) = self.equation(&[equation]) else { return false };
        if !matches!(self.terms.sort_kind(self.terms.sort(arrays[0])), SortKind::Array { .. }) {
            return false;
        }
        let place = self.terms.make(Op::ArrayDiff, &arrays);
        let reads = arrays.map(|array| self.terms.make(Op::Select, &[array, place]));
        let same = self.terms.make(Op::Eq, &reads);
        self.inner(not_same) == Some(same)
    }

    /// Whether the second term has the bits that the operator of the first one gives.
    fn is_circuit(&mut self, rule: &str, a: Term, b: Term) -> bool {
        let bits_of = |term| (self.terms.op(term) == Op::FromBits).then(|| self.terms.args(term));
        match rule {
            "bitblast_const" => {
                let (Some(value), Some(bits)) = (self.terms.bits_of(a), bits_of(b)) else {
                    return false;
                };
                let mut bits = bits.iter().zip(0..);
                bits.all(|(&bit, place)| match self.terms.op(bit) {
                    Op::True => value.bit(place),
                    Op::False => !value.bit(place),
                    _ => false,
                })
            }
            "bitblast_var" => bits_of(b).is_some_and(|bits| {
                bits.iter().zip(0..).all(|(&bit, place)| {
                    self.terms.op(bit) == Op::BitOf
                        && self.terms.args(bit) == [a]
                        && self.terms.param(bit, 0) == place
                })
            }),
            _ => {
                // Only the condition of a choice isn't given by bits.
                let args = self.terms.args(a);
                let numbers = if self.terms.op(a) == Op::Ite { &args[1..] } else { args };
                numbers.iter().all(|&arg| bits_of(arg).is_some())
                    && circuit(self.terms, a).is_some_and(|(name, bits)| name == rule && bits == b)
            }
        }
    }
}
