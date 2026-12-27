//! Writing terms, values and models as SMT-LIB.

use std::fmt::Write;

use rustc_hash::{FxHashMap, FxHashSet};
use zorn_term::{
    ArrayValue, Function, Model, Op, Rational, Role, Signature, Sort, SortKind, Term, Terms, Value,
    quoted,
};

use crate::floats::{show_float, show_rounding};

/// A term as SMT-LIB writes it. Parts that occur more than once are written once,
/// with `let`.
pub fn show_term(terms: &Terms, root: Term) -> String {
    let mut text = String::new();
    write_shared(&mut text, terms, root, &mut FxHashMap::default());
    text
}

/// Add a term to a text, with a `let` for each part that occurs more than once and has no
/// name yet.
fn write_shared(text: &mut String, terms: &Terms, root: Term, names: &mut Names) {
    let mut uses: FxHashMap<Term, u32> = FxHashMap::default();
    let mut order = Vec::new();
    let is_new = |term| {
        let count = uses.entry(term).or_default();
        *count += 1;
        *count == 1 && !names.contains_key(&term)
    };
    terms.visit(&[root], is_new, |term| order.push(term));
    let is_shared = |term: &Term| *term != root && uses[term] > 1 && !terms.args(*term).is_empty();
    let shared: Vec<Term> = order.into_iter().filter(is_shared).collect();
    for &term in &shared {
        // SMT-LIB keeps names that start with a dot for solvers.
        let name = format!(".{}", names.len() + 1);
        write!(text, "(let (({name} ").expect("writing to a string can't fail");
        write_term(text, terms, term, names);
        text.push_str(")) ");
        names.insert(term, name);
    }
    write_term(text, terms, root, names);
    text.push_str(&")".repeat(shared.len()));
    shared.iter().for_each(|term| drop(names.remove(term)));
}

/// `(forall ((x Int)) body)`. What is shared inside of the body gets its names there, because
/// it may contain the variables.
fn write_quantifier(text: &mut String, terms: &Terms, term: Term, names: &mut Names) {
    let (vars, body, patterns) = terms.quantifier(term);
    let taken = names_inside(terms, term, names);
    write!(text, "({} (", terms.op(term).name()).expect("writing to a string can't fail");
    let mut hidden = Vec::new();
    for &var in vars {
        let name = variable_name(terms, var, &taken);
        let space = if var == vars[0] { "" } else { " " };
        write!(text, "{space}({name} {})", terms.show_sort(terms.sort(var)))
            .expect("writing to a string can't fail");
        hidden.push((var, names.insert(var, name)));
    }
    text.push_str(") ");
    if !patterns.is_empty() {
        text.push_str("(! ");
    }
    write_shared(text, terms, body, names);
    for &pattern in patterns {
        text.push_str(" :pattern (");
        terms.args(pattern).iter().for_each(|&term| write_term(text, terms, term, names));
        text.push(')');
    }
    text.push_str(if patterns.is_empty() { ")" } else { "))" });
    for (var, name) in hidden.into_iter().rev() {
        match name {
            Some(name) => names.insert(var, name),
            None => names.remove(&var),
        };
    }
}

/// The names of all that a quantifier mentions but doesn't bind.
fn names_inside(terms: &Terms, quantifier: Term, names: &Names) -> FxHashSet<String> {
    let (vars, ..) = terms.quantifier(quantifier);
    let (mut seen, mut found) = (FxHashSet::default(), FxHashSet::default());
    let is_new = |term| seen.insert(term);
    terms.visit_all(&[quantifier], is_new, |term| {
        if let Some(function) = terms.function(term) {
            found.insert(quoted(&terms.signature(function).name).to_string());
        } else if let (Op::Var, false, Some(name)) =
            (terms.op(term), vars.contains(&term), names.get(&term))
        {
            found.insert(name.clone());
        }
    });
    found
}

/// The name of a variable, with a number if something else has that name.
fn variable_name(terms: &Terms, var: Term, taken: &FxHashSet<String>) -> String {
    let name = terms.variable_name(var);
    let names = (0..).map(|number| match number {
        0 => quoted(name).to_string(),
        _ => quoted(&format!("{name}!{number}")).to_string(),
    });
    let mut free = names.filter(|name| !taken.contains(name));
    free.next().expect("there are more names than terms")
}

/// How terms are written that have a name.
type Names = FxHashMap<Term, String>;

/// Add a term to a text. Parts that have a name are written as that name.
// ponytail: this calls itself once for each quantifier around another one.
pub fn write_term(text: &mut String, terms: &Terms, term: Term, names: &mut Names) {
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
        if terms.is_quantifier(term) {
            write_quantifier(text, terms, term, names);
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
            let name = quoted(&terms.signature(function).name).to_string();
            match terms.role(function) {
                Some(Role::Tester(_)) => format!("(_ is {name})"),
                Some(Role::Constructor(_)) => qualified(terms, name, terms.sort(term)),
                _ => name,
            }
        }
        // Only somebody who looks into a quantifier meets a variable without a name.
        Op::Var => quoted(terms.variable_name(term)).to_string(),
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

/// The name of a constructor. If the datatype has parameters, the arguments don't always say
/// what they are.
fn qualified(terms: &Terms, name: String, sort: Sort) -> String {
    match terms.sort_kind(sort) {
        SortKind::Datatype { args, .. } if !args.is_empty() => {
            format!("(as {name} {})", terms.show_sort(sort))
        }
        _ => name,
    }
}

/// A value as SMT-LIB writes it.
pub fn show_value(terms: &Terms, sort: Sort, value: &Value) -> String {
    match (value, terms.sort_kind(sort)) {
        (Value::Bool(value), _) => value.to_string(),
        (Value::Bits(bits), _) => bits.to_string(),
        (Value::Number(number), _) => show_number(sort, number),
        (Value::Rounding(value), _) => show_rounding(*value).to_string(),
        (Value::Float(value), _) => show_float(value),
        (Value::Element(number), SortKind::Uninterpreted { name, .. }) => {
            format!("(as {} {})", quoted(&format!("@{name}_{number}")), terms.show_sort(sort))
        }
        (Value::Array(array), &SortKind::Array { index, element }) => {
            show_array(terms, sort, (index, element), array)
        }
        (Value::Data(place, args), _) => show_data(terms, sort, *place as usize, args),
        (value, kind) => panic!("{value:?} isn't a value of {kind:?}"),
    }
}

/// What a constructor makes of these arguments.
fn show_data(terms: &Terms, sort: Sort, place: usize, args: &[Value]) -> String {
    let Signature { name, params, .. } = terms.signature(terms.constructors(sort)[place].function);
    let name = qualified(terms, quoted(name).to_string(), sort);
    let args = params.iter().zip(args);
    let args: Vec<String> = args.map(|(&sort, arg)| show_value(terms, sort, arg)).collect();
    if args.is_empty() { name } else { format!("({name} {})", args.join(" ")) }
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
/// what SMT-LIB leaves open about floating-point numbers, if the model says so. The sizes of the
/// sorts are comments, because SMT-LIB has no command for them.
pub fn show_model(
    terms: &Terms,
    model: &Model,
    functions: impl Iterator<Item = Function>,
) -> String {
    let mut text = String::from("(\n");
    // Without quantifiers, elements that nothing names make no difference.
    for (sort, size) in model.sizes().filter(|_| terms.has_quantifiers()) {
        writeln!(text, "  ; cardinality of {} is {size}", terms.show_sort(sort))
            .expect("writing to a string can't fail");
    }
    let by_zero = [Op::Div, Op::IntDiv, Op::Mod].map(|op| terms.known_by_zero(op));
    let by_zero = by_zero.into_iter().flatten().filter(|&one| model.function(one).is_some());
    let is_open_case = |one: &Function| terms.signature(*one).name.starts_with(Terms::OPEN_CASE);
    let mut open_cases: Vec<Function> = model.functions().filter(is_open_case).collect();
    open_cases.sort_unstable_by_key(|&one| &terms.signature(one).name);
    let is_field = |one: &Function| matches!(terms.role(*one), Some(Role::Field(..)));
    let fields = model.functions().filter(is_field);
    // The declaration of a datatype says what its functions are.
    let functions = functions.filter(|&function| terms.role(function).is_none());
    for function in functions.chain(by_zero).chain(open_cases).chain(fields) {
        text += &show_definition(terms, model, function);
    }
    text.push(')');
    text
}

/// What functions mean, as an answer to `get-model`. Some have a formula about constants for
/// their parameters, which are called `x!0`, `x!1` and so on. The others can mean anything.
pub fn show_predicates(
    terms: &Terms,
    meanings: &FxHashMap<Function, Term>,
    functions: impl Iterator<Item = Function>,
) -> String {
    let mut text = String::from("(\n");
    for function in functions {
        if let Some(&meaning) = meanings.get(&function) {
            text += &format!("{}    {})\n", show_head(terms, function), show_term(terms, meaning));
        } else if terms.role(function).is_none() {
            // The declaration of a datatype says what the others are.
            text += &show_definition(terms, &Model::default(), function);
        }
    }
    text.push(')');
    text
}

/// The first line of a function's definition, with parameters that are called `x!0` and so on.
fn show_head(terms: &Terms, function: Function) -> String {
    let signature = terms.signature(function);
    let name = match terms.role(function) {
        Some(Role::Field(..)) => terms.field_name(function),
        _ => signature.name.to_string(),
    };
    let params: Vec<String> = (signature.params.iter().enumerate())
        .map(|(place, &sort)| format!("(x!{place} {})", terms.show_sort(sort)))
        .collect();
    let result = terms.show_sort(signature.result);
    format!("  (define-fun {} ({}) {result}\n", quoted(&name), params.join(" "))
}

fn show_definition(terms: &Terms, model: &Model, function: Function) -> String {
    let body = show_function(terms, model, function);
    format!("{}    {body})\n", show_head(terms, function))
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
