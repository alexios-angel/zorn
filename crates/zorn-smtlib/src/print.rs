//! Writing terms, values and models as SMT-LIB.

use std::fmt::Write;

use rustc_hash::FxHashMap;
use zorn_term::{
    ArrayValue, Function, Model, Op, Rational, Sort, SortKind, Term, Terms, Value, quoted,
};

use crate::floats::{show_float, show_rounding};

/// A term as SMT-LIB writes it. Parts that occur more than once are written once,
/// with `let`.
pub fn show_term(terms: &Terms, root: Term) -> String {
    let mut uses: FxHashMap<Term, u32> = FxHashMap::default();
    let mut order = Vec::new();
    let is_new = |term| {
        let count = uses.entry(term).or_default();
        *count += 1;
        *count == 1
    };
    terms.visit(&[root], is_new, |term| order.push(term));
    // SMT-LIB keeps names that start with a dot for solvers.
    let mut names: FxHashMap<Term, String> = FxHashMap::default();
    let mut text = String::new();
    for term in order {
        if term != root && uses[&term] > 1 && !terms.args(term).is_empty() {
            let name = format!(".{}", names.len() + 1);
            write!(text, "(let (({name} ").expect("writing to a string can't fail");
            write_term(&mut text, terms, term, &names);
            text.push_str(")) ");
            names.insert(term, name);
        }
    }
    write_term(&mut text, terms, root, &names);
    text.push_str(&")".repeat(names.len()));
    text
}

/// Add a term to a text. Parts that have a name are written as that name.
pub fn write_term(text: &mut String, terms: &Terms, term: Term, names: &FxHashMap<Term, String>) {
    enum Next {
        Term(Term),
        Close,
    }
    let mut open = vec![Next::Term(term)];
    while let Some(next) = open.pop() {
        let Next::Term(term) = next else {
            text.push(')');
            continue;
        };
        if !text.ends_with(['(', ' ']) && !text.is_empty() {
            text.push(' ');
        }
        if let Some(name) = names.get(&term) {
            text.push_str(name);
            continue;
        }
        let args = terms.args(term);
        if args.is_empty() {
            text.push_str(&head(terms, term));
            continue;
        }
        text.push('(');
        text.push_str(&head(terms, term));
        open.push(Next::Close);
        open.extend(args.iter().rev().map(|&arg| Next::Term(arg)));
    }
}

/// What stands before the arguments.
fn head(terms: &Terms, term: Term) -> String {
    let op = terms.op(term);
    match op {
        Op::Apply => {
            let function = terms.function(term).expect("an application has a function");
            quoted(&terms.signature(function).name).to_string()
        }
        Op::BvValue => terms.bits_of(term).expect("a value").to_string(),
        Op::NumValue => show_number(terms.sort(term), &terms.number_of(term).expect("a value")),
        Op::ConstArray => format!("(as const {})", terms.show_sort(terms.sort(term))),
        _ if op.num_params() == 0 => op.name().to_string(),
        _ => {
            let params: Vec<String> = terms.params(term).map(|param| param.to_string()).collect();
            format!("(_ {} {})", op.name(), params.join(" "))
        }
    }
}

/// A value as SMT-LIB writes it.
pub fn show_value(terms: &Terms, sort: Sort, value: &Value) -> String {
    match (value, terms.sort_kind(sort)) {
        (Value::Bool(value), _) => value.to_string(),
        (Value::Bits(bits), _) => bits.to_string(),
        (Value::Number(number), _) => show_number(sort, number),
        (Value::Rounding(rounding), _) => show_rounding(*rounding).to_string(),
        (Value::Float(float), _) => show_float(float),
        (Value::Element(number), SortKind::Uninterpreted { name, .. }) => {
            let element = format!("@{name}_{number}");
            format!("(as {} {})", quoted(&element), terms.show_sort(sort))
        }
        (Value::Array(array), &SortKind::Array { index, element }) => {
            show_array(terms, sort, (index, element), array)
        }
        (value, kind) => panic!("{value:?} isn't a value of {kind:?}"),
    }
}

/// SMT-LIB has no negative numerals, and writes a fraction as a division.
fn show_number(sort: Sort, number: &Rational) -> String {
    let point = if sort == Sort::REAL { ".0" } else { "" };
    let size = number.abs();
    let text = match size.is_integer() {
        true => format!("{size}{point}"),
        false => format!("(/ {}{point} {}{point})", size.numer(), size.denom()),
    };
    if number.is_negative() { format!("(- {text})") } else { text }
}

fn show_array(
    terms: &Terms,
    sort: Sort,
    (index, element): (Sort, Sort),
    array: &ArrayValue,
) -> String {
    let default = show_value(terms, element, &array.default);
    let mut text = format!("((as const {}) {default})", terms.show_sort(sort));
    for (place, value) in &array.entries {
        let (place, value) = (show_value(terms, index, place), show_value(terms, element, value));
        text = format!("(store {text} {place} {value})");
    }
    text
}

/// A model as an answer to `get-model`. What a division by zero gives belongs to it too, and
/// what SMT-LIB leaves open about floating-point numbers, if the model says so.
pub fn show_model(
    terms: &Terms,
    model: &Model,
    functions: impl Iterator<Item = Function>,
) -> String {
    let mut text = String::from("(\n");
    let by_zero = [Op::Div, Op::IntDiv, Op::Mod].map(|op| terms.known_by_zero(op));
    let by_zero = by_zero.into_iter().flatten().filter(|&one| model.function(one).is_some());
    let is_open_case = |one: &Function| terms.signature(*one).name.starts_with(Terms::OPEN_CASE);
    let mut open_cases: Vec<Function> = model.functions().filter(is_open_case).collect();
    open_cases.sort_unstable_by_key(|&one| &terms.signature(one).name);
    for function in functions.chain(by_zero).chain(open_cases) {
        let signature = terms.signature(function);
        let params: Vec<String> = (signature.params.iter().enumerate())
            .map(|(place, &sort)| format!("(x!{place} {})", terms.show_sort(sort)))
            .collect();
        let body = show_function(terms, model, function);
        writeln!(
            text,
            "  (define-fun {} ({}) {}\n    {body})",
            quoted(&signature.name),
            params.join(" "),
            terms.show_sort(signature.result)
        )
        .expect("writing to a string can't fail");
    }
    text.push(')');
    text
}

/// The body of a function's definition: one `ite` for each entry.
fn show_function(terms: &Terms, model: &Model, function: Function) -> String {
    let signature = terms.signature(function);
    let result = |value| show_value(terms, signature.result, value);
    let Some(value) = model.function(function) else {
        return result(&zorn_term::default_value(terms, signature.result));
    };
    if signature.params.is_empty() {
        return result(value.entries.values().next().unwrap_or(&value.default));
    }
    let mut text = String::new();
    for (args, value) in &value.entries {
        let equal: Vec<String> = (args.iter().zip(&signature.params).enumerate())
            .map(|(place, (arg, &sort))| format!("(= x!{place} {})", show_value(terms, sort, arg)))
            .collect();
        let condition = match &equal[..] {
            [one] => one.clone(),
            all => format!("(and {})", all.join(" ")),
        };
        write!(text, "(ite {condition} {}\n    ", result(value))
            .expect("writing to a string can't fail");
    }
    text + &result(&value.default) + &")".repeat(value.entries.len())
}
