//! Checking single steps of the rewriter.

use std::collections::{HashMap, HashSet};

use zorn_rewrite::RULES;
use zorn_smtlib::items;
use zorn_term::{Bits, Evaluator, Model, Op, Term, Terms};

use crate::polynomial::differ;
use crate::replay::inside;

/// Whether a rule of the table says that two terms are equal, if its letters stand for
/// these terms.
pub(crate) fn is_rewrite(terms: &Terms, rule: &str, letters: &[Term], a: Term, b: Term) -> bool {
    let Some((_, pattern, result, condition)) = RULES.iter().find(|(name, ..)| *name == rule)
    else {
        return false;
    };
    let mut names = Vec::new();
    collect_letters(pattern, &mut names);
    if names.len() != letters.len() {
        return false;
    }
    let letters = names.into_iter().zip(letters.iter().copied()).collect();
    let mut rule = Rule { terms, letters, numbers: HashMap::new() };
    rule.matches(pattern, a)
        && rule.matches(result, b)
        && (condition.is_empty() || rule.holds(condition) == Some(true))
}

/// The letters for terms, in the order in which a text first has them.
fn collect_letters<'t>(text: &'t str, letters: &mut Vec<&'t str>) {
    let letter = letter_of(text);
    let is_term = matches!(letter.as_bytes(), [b'a'..=b'h' | b's'..=b'z']);
    if is_term && !letters.contains(&letter) {
        letters.push(letter);
    }
    inside(text).into_iter().skip(1).for_each(|part| collect_letters(part, letters));
}

/// `#c` stands for the same term as `c`, but only for a value.
fn letter_of(word: &str) -> &str {
    word.strip_prefix('#').unwrap_or(word)
}

struct Rule<'a> {
    terms: &'a Terms,
    letters: HashMap<&'a str, Term>,
    /// The letters for numbers get their value where the pattern first has them.
    numbers: HashMap<&'a str, i64>,
}

impl<'a> Rule<'a> {
    /// Whether a term looks like this.
    fn matches(&mut self, text: &'a str, term: Term) -> bool {
        match &inside(text)[..] {
            [] => self.is_word(text, term),
            ["bits", word, width] => {
                self.is_word(word, term)
                    && self.number(width) == Some(self.terms.width(term).into())
            }
            [name, parts @ ..] => {
                self.terms.op(term).name() == *name && self.matches_parts(parts, term)
            }
        }
    }

    /// Whether the numbers and the arguments of a term look like this. Two arguments can
    /// also come in the other order, if that makes no difference to their operator.
    fn matches_parts(&mut self, parts: &[&'a str], term: Term) -> bool {
        let (op, args) = (self.terms.op(term), self.terms.args(term));
        if parts.len() != op.num_params() + args.len() {
            return false;
        }
        let (numbers, texts) = parts.split_at(op.num_params());
        let mut numbers = numbers.iter().zip(self.terms.params(term));
        if !numbers.all(|(text, param)| self.is_number(text, param.into())) {
            return false;
        }
        let before = self.numbers.clone();
        if texts.iter().zip(args).all(|(text, &arg)| self.matches(text, arg)) {
            return true;
        }
        self.numbers = before;
        op.is_commutative()
            && texts.iter().zip(args.iter().rev()).all(|(text, &arg)| self.matches(text, arg))
    }

    fn is_word(&self, word: &str, term: Term) -> bool {
        let value = self.terms.bits_of(term);
        match (word, value) {
            ("true" | "false", _) => self.terms.op(term).name() == word,
            ("0", Some(value)) => value.is_zero(),
            ("1", Some(value)) => value.is_one(),
            ("-1", Some(value)) => value.is_ones(),
            (_, None) if word.starts_with('#') => false,
            _ => self.letters.get(letter_of(word)) == Some(&term),
        }
    }

    fn is_number(&mut self, text: &'a str, param: i64) -> bool {
        if text.starts_with(|char: char| ('i'..='n').contains(&char)) {
            return *self.numbers.entry(text).or_insert(param) == param;
        }
        self.number(text) == Some(param)
    }

    /// Work out a number, such as `(- (width x) 1)`.
    fn number(&self, text: &str) -> Option<i64> {
        let parts = inside(text);
        let [name, args @ ..] = &parts[..] else {
            return text.parse().ok().or_else(|| self.numbers.get(text).copied());
        };
        if let [a, b] = args {
            let (a, b) = (self.number(a)?, self.number(b)?);
            return match *name {
                "+" => Some(a + b),
                "-" => Some(a - b),
                "mod" => a.checked_rem_euclid(b),
                _ => None,
            };
        }
        let term = *self.letters.get(letter_of(args.first()?))?;
        if *name == "width" {
            return Some(self.terms.width(term).into());
        }
        number_of(name, &self.terms.bits_of(term)?)
    }

    /// Whether a condition holds. Nothing, if it can't be worked out.
    fn holds(&self, condition: &str) -> Option<bool> {
        let parts = inside(condition);
        let [name, args @ ..] = &parts[..] else { return None };
        if *name == "and" {
            return args.iter().try_fold(true, |all, part| Some(all && self.holds(part)?));
        }
        let &[a, b] = args else { return None };
        let numbers = || Some((self.number(a)?, self.number(b)?));
        match *name {
            "<" => numbers().map(|(a, b)| a < b),
            "<=" => numbers().map(|(a, b)| a <= b),
            "=" => numbers().map(|(a, b)| a == b),
            "differ" => {
                let [a, b] = [a, b].map(|letter| self.letters.get(letter_of(letter)));
                Some(differ(self.terms, *a?, *b?))
            }
            // This only keeps the rewriter from going in circles.
            "before" => Some(true),
            _ => None,
        }
    }
}

/// What the text of a rule can ask about a value.
fn number_of(name: &str, bits: &Bits) -> Option<i64> {
    let all: Vec<bool> = (0..bits.width()).map(|place| bits.bit(place)).collect();
    let first = |value: bool| all.iter().take_while(|&&bit| bit == value).count() as i64;
    let last = |value: bool| all.iter().rev().take_while(|&&bit| bit == value).count() as i64;
    match name {
        // Larger numbers are only compared with the width of a term.
        "value" => Some(bits.to_u64().map_or(1 << 40, |value| value.min(1 << 40)) as i64),
        "log2" => {
            let is_power = all.iter().filter(|&&bit| bit).count() == 1;
            Some(if is_power { first(false) } else { -1 })
        }
        "runs" => Some(1 + all.windows(2).filter(|pair| pair[0] != pair[1]).count() as i64),
        "zeros" => Some(last(false)),
        "ones" => Some(last(true)),
        "low-zeros" => Some(first(false)),
        _ => None,
    }
}

/// Whether two terms without functions have the same value.
pub(crate) fn is_evaluation(terms: &Terms, a: Term, b: Term) -> bool {
    let (mut seen, mut has_functions) = (HashSet::new(), false);
    terms.visit(
        &[a, b],
        |term| seen.insert(term),
        |term| {
            has_functions |= matches!(
                terms.op(term),
                Op::Apply | Op::ArrayDiff | Op::Var | Op::Forall | Op::Exists
            );
        },
    );
    let nothing = Model::default();
    let mut values = Evaluator::new(terms, &nothing);
    !has_functions && values.value(a) == values.value(b)
}

/// Whether two conjunctions have the same parts, or the second one is false because the
/// first one contradicts itself.
pub(crate) fn is_same_conjunction(terms: &Terms, a: Term, b: Term) -> bool {
    let ((left, implied), (right, _)) = (parts_of_and(terms, a), parts_of_and(terms, b));
    let is_contradiction = |&part: &Term| {
        terms.op(part) == Op::False
            || terms.op(part) == Op::Not && implied.contains(&terms.args(part)[0])
    };
    left == right || terms.op(b) == Op::False && left.iter().any(is_contradiction)
}

/// The parts of a conjunction that aren't conjunctions themselves, and all that it says is
/// true, inner conjunctions included.
fn parts_of_and(terms: &Terms, root: Term) -> (HashSet<Term>, HashSet<Term>) {
    let (mut seen, mut parts, mut open) = (HashSet::new(), HashSet::new(), vec![root]);
    while let Some(term) = open.pop() {
        match terms.op(term) {
            _ if !seen.insert(term) => {}
            Op::And => open.extend(terms.args(term)),
            Op::True => {}
            _ => _ = parts.insert(term),
        }
    }
    (parts, seen)
}

/// Whether the second term is what an operator with one argument, or with more than two,
/// stands for.
pub(crate) fn is_definition(terms: &Terms, a: Term, b: Term) -> bool {
    let (op, args) = (terms.op(a), terms.args(a));
    let is_not = |a: Term, b: Term| terms.op(a) == Op::Not && terms.args(a) == [b];
    let is_equation = |term, x, y| terms.op(term) == Op::Eq && terms.args(term) == [x, y];
    let parts = if terms.op(b) == Op::And { terms.args(b) } else { &[] };
    match op {
        Op::Apply => false,
        Op::Or | Op::Xor | Op::Implies if args.len() == 1 => b == args[0],
        Op::Or | Op::Implies => is_refutation(terms, op == Op::Implies, args, b),
        Op::Eq => {
            let mut pairs = parts.iter().zip(args.windows(2));
            parts.len() + 1 == args.len()
                && pairs.all(|(&part, pair)| is_equation(part, pair[0], pair[1]))
        }
        Op::Distinct => {
            let one = [b];
            let parts = if parts.is_empty() { &one } else { parts };
            let pairs: Vec<(Term, Term)> =
                (0..args.len()).flat_map(|b| (0..b).map(move |a| (args[a], args[b]))).collect();
            let is_right = |(&part, &(x, y)): (&Term, &(Term, Term))| {
                terms
                    .args(part)
                    .first()
                    .is_some_and(|&equal| is_not(part, equal) && is_equation(equal, x, y))
            };
            parts.len() == pairs.len() && parts.iter().zip(&pairs).all(is_right)
        }
        _ => is_grouping(terms, op, args, b),
    }
}

/// Whether a term is `(not (and ...))`, with the opposite of each argument. All but the
/// last argument of an implication are conditions, and stay as they are.
fn is_refutation(terms: &Terms, is_implication: bool, args: &[Term], term: Term) -> bool {
    let not = |term| (terms.op(term) == Op::Not).then(|| terms.args(term)[0]);
    let Some(all) = not(term).filter(|&all| terms.op(all) == Op::And) else { return false };
    let parts = terms.args(all);
    let is_opposite = |place: usize| {
        let is_condition = is_implication && place + 1 < args.len();
        if is_condition {
            parts[place] == args[place]
        } else {
            not(parts[place]) == Some(args[place])
        }
    };
    parts.len() == args.len() && (0..args.len()).all(is_opposite)
}

/// Whether a term applies an operator to two arguments at a time, from the left. Only
/// `concat` can start from the right, because that makes no difference.
fn is_grouping(terms: &Terms, op: Op, mut args: &[Term], mut term: Term) -> bool {
    while let &[first, .., last] = args {
        let (true, &[left, right]) = (terms.op(term) == op, terms.args(term)) else { return false };
        let is_right = if op == Op::Concat {
            (args, term) = (&args[1..], right);
            left == first
        } else {
            (args, term) = (&args[..args.len() - 1], left);
            right == last
        };
        if !is_right {
            return false;
        }
    }
    args == [term]
}

/// Whether two terms only differ in the order of two arguments that may change places.
pub(crate) fn is_commuted(terms: &Terms, a: Term, b: Term) -> bool {
    let (left, right) = (terms.args(a), terms.args(b));
    terms.op(a).is_commutative()
        && terms.op(a) == terms.op(b)
        && left.len() == 2
        && right.len() == 2
        && left[0] == right[1]
        && left[1] == right[0]
}

/// The parts of an argument like `"name"`.
pub(crate) fn unquoted(text: &str) -> &str {
    items(text).next().unwrap_or_default().trim_matches('"')
}
