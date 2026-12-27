//! Tests that try every rule for all inputs at small widths.

use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use zorn_term::{Bits, Evaluator, Model, Op, Sort, SortKind, Term, Terms, Value, values_equal};

use crate::matching::{Letters, build};
use crate::pattern::{Condition, MAX_LETTERS, Number, Pattern, Rule};
use crate::rewriter::{Reason, Rewriter};
use crate::rules::RULES;

/// The largest width of a letter.
const MAX_WIDTH: u32 = 4;
/// With more bits than this in all letters together, there are too many inputs.
const MAX_BITS: u32 = 9;

/// The kinds of letters that a pattern has.
#[derive(Default)]
struct Kinds {
    terms: [Option<Kind>; MAX_LETTERS],
    numbers: [bool; MAX_LETTERS],
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Any,
    Value,
    /// A condition may only hold if the letter stands for a value.
    Both,
}

impl Kinds {
    fn of(rule: &Rule) -> Kinds {
        let mut kinds = Kinds::default();
        kinds.collect(&rule.pattern);
        for condition in &rule.conditions {
            if let Condition::Differ(a, b) = condition {
                kinds.terms[*a] = Some(Kind::Both);
                kinds.terms[*b] = Some(Kind::Both);
            }
        }
        kinds
    }

    fn collect(&mut self, pattern: &Pattern) {
        match pattern {
            Pattern::Any(letter) => self.terms[*letter] = Some(Kind::Any),
            Pattern::Value(letter) => self.terms[*letter] = Some(Kind::Value),
            Pattern::Number(_) | Pattern::Bits(..) => {}
            Pattern::Apply { params, args, .. } => {
                for param in params {
                    if let Number::Letter(letter) = param {
                        self.numbers[*letter] = true;
                    }
                }
                args.iter().for_each(|arg| self.collect(arg));
            }
        }
    }
}

/// All values of a sort.
fn values(terms: &Terms, sort: Sort) -> Vec<Value> {
    match *terms.sort_kind(sort) {
        SortKind::Bool => vec![Value::Bool(false), Value::Bool(true)],
        SortKind::BitVec(width) => {
            (0..1 << width).map(|number| Value::Bits(Bits::new(width, number))).collect()
        }
        SortKind::Array { index, element } => {
            let mut arrays = vec![zorn_term::default_value(terms, sort)];
            for place in values(terms, index) {
                arrays = arrays
                    .iter()
                    .flat_map(|array| {
                        let store = |value| array.as_array().store(place.clone(), value);
                        values(terms, element).into_iter().map(store)
                    })
                    .map(|array| Value::Array(array.into()))
                    .collect();
            }
            arrays
        }
        SortKind::Int
        | SortKind::Real
        | SortKind::Rounding
        | SortKind::Float(_)
        | SortKind::Uninterpreted { .. }
        | SortKind::Datatype { .. } => {
            unreachable!("the rules don't need one")
        }
    }
}

fn num_bits(terms: &Terms, sort: Sort) -> u32 {
    values(terms, sort).len().ilog2()
}

/// Go through all combinations of one choice from each list.
fn for_each_choice<T: Clone>(lists: &[Vec<T>], mut visit: impl FnMut(&[T])) {
    let mut places = vec![0; lists.len()];
    loop {
        let choice: Vec<T> =
            lists.iter().zip(&places).map(|(list, &at)| list[at].clone()).collect();
        visit(&choice);
        let Some(next) = (0..lists.len()).find(|&at| places[at] + 1 < lists[at].len()) else {
            return;
        };
        places[next] += 1;
        places[..next].fill(0);
    }
}

/// Whether two terms have the same value for all values of their letters.
pub(crate) fn check_equal(terms: &Terms, letters: &[Term], a: Term, b: Term) -> Result<(), String> {
    let sorts: Vec<Sort> = letters.iter().map(|&letter| terms.sort(letter)).collect();
    let lists: Vec<Vec<Value>> = sorts.iter().map(|&sort| values(terms, sort)).collect();
    let mut wrong = None;
    for_each_choice(&lists, |choice| {
        let mut model = Model::default();
        for (&letter, value) in letters.iter().zip(choice) {
            let function = terms.function(letter).expect("a letter is a constant");
            model.set(terms, function, vec![], value.clone());
        }
        let mut evaluator = Evaluator::new(terms, &model);
        let (left, right) = (evaluator.value(a), evaluator.value(b));
        if !values_equal(terms, terms.sort(a), &left, &right) {
            wrong = Some(format!("{left:?} became {right:?} for {choice:?}"));
        }
    });
    wrong.map_or(Ok(()), Err)
}

/// Calls `visit` for each way to fill in the letters of a rule's pattern.
fn for_each_instance(rule: &Rule, mut visit: impl FnMut(&mut Terms, &[Term], Term)) {
    let (pattern, kinds) = (&rule.pattern, Kinds::of(rule));
    let mut terms = Terms::new();
    let mut sorts: Vec<Sort> = (1..=MAX_WIDTH).map(|width| terms.bit_vec_sort(width)).collect();
    sorts.push(Sort::BOOL);
    let (bit, two) = (sorts[0], sorts[1]);
    sorts.extend([terms.array_sort(bit, bit), terms.array_sort(two, bit)]);
    // For a value, each number is a choice of its own.
    let any = sorts.iter().map(|&sort| Some((sort, None)));
    let some_values = |max_width| {
        (0..max_width as usize)
            .flat_map(|place| (0..2 << place).map(move |number| (place, number)))
            .map(|(place, number)| Some((sorts[place], Some(number))))
    };
    let choices = kinds.terms.map(|kind| match kind {
        None => vec![None],
        Some(Kind::Any) => any.clone().collect(),
        Some(Kind::Value) => some_values(MAX_WIDTH).collect(),
        Some(Kind::Both) => any.clone().chain(some_values(2)).collect(),
    });
    let mut numbers: Vec<Vec<Option<i64>>> = kinds
        .numbers
        .map(|used| if used { (0..=5).map(Some).collect() } else { vec![None] })
        .to_vec();
    // The sorts of arrays are numbers as well.
    let is_array_rule = matches!(pattern, Pattern::Apply { op: Op::Select | Op::Store, .. });
    if is_array_rule && kinds.numbers[0] {
        numbers[0] = sorts.iter().map(|sort| Some(sort.index().into())).collect();
    }
    for_each_choice(&choices, |choice| {
        let mut letters = Letters::default();
        for (place, choice) in choice.iter().enumerate() {
            letters.terms[place] = choice.map(|(sort, value): (Sort, Option<u64>)| match value {
                None => terms.constant(&format!("x{place}"), sort),
                Some(number) => {
                    let SortKind::BitVec(width) = *terms.sort_kind(sort) else { unreachable!() };
                    terms.bits(&Bits::new(width, number))
                }
            });
        }
        let free: Vec<Term> = letters
            .terms
            .into_iter()
            .flatten()
            .filter(|&term| terms.op(term) == Op::Apply)
            .collect();
        if free.iter().map(|&letter| num_bits(&terms, terms.sort(letter))).sum::<u32>() > MAX_BITS {
            return;
        }
        for_each_choice(&numbers, |numbers| {
            letters.numbers.copy_from_slice(numbers);
            let mut last = None;
            for width in 1..=MAX_WIDTH {
                // An error says that the sorts don't fit together.
                if let Ok(term) = build(&mut terms, pattern, Some(width), &letters)
                    && last != Some(term)
                {
                    last = Some(term);
                    visit(&mut terms, &free, term);
                }
            }
        });
    });
}

/// Try a rule on everything that it can apply to.
fn check_rule(place: u16, rule: &Rule) -> Result<(), String> {
    let (mut applied, mut used, mut wrong) = (0, 0, None);
    for_each_instance(rule, |terms, letters, term| {
        if wrong.is_some() {
            return;
        }
        if let Some(result) = rule.apply(terms, term) {
            applied += 1;
            if terms.sort(term) != terms.sort(result) {
                wrong = Some("the sort changes".into());
                return;
            }
            wrong = check_equal(terms, letters, term, result).err();
        }
        let mut rewriter = Rewriter::new();
        let result = rewriter.rewrite(terms, term);
        if let Err(all) = check_equal(terms, letters, term, result) {
            let steps: Vec<_> = rewriter.steps(term).map(|(reason, _)| reason).collect();
            wrong = Some(format!("the rules together are wrong: {all}, {steps:?}"));
        }
        used += usize::from(rewriter.steps(term).any(|(why, _)| why == Reason::Rule(place)));
    });
    match wrong {
        Some(wrong) => Err(wrong),
        None if applied == 0 => Err("it never applies".into()),
        None if used == 0 => Err("it's never used, because others come first".into()),
        None => Ok(()),
    }
}

#[test]
fn every_rule_is_right_and_used() {
    let (next, wrong) = (AtomicUsize::new(0), Mutex::new(Vec::new()));
    let threads = std::thread::available_parallelism().map_or(4, usize::from).min(8);
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| {
                while let Some(text) = RULES.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let place = RULES.iter().position(|rule| rule.0 == text.0).unwrap();
                    if let Err(why) = check_rule(place as u16, &Rule::new(text)) {
                        wrong.lock().unwrap().push(format!("{}: {why}", text.0));
                    }
                }
            });
        }
    });
    let wrong = wrong.into_inner().unwrap();
    assert!(wrong.is_empty(), "{} of {} rules:\n{}", wrong.len(), RULES.len(), wrong.join("\n"));
}

#[test]
fn names_are_unique() {
    let mut names: Vec<&str> = RULES.iter().map(|rule| rule.0).collect();
    names.sort_unstable();
    let count = names.len();
    names.dedup();
    assert_eq!(names.len(), count);
}
