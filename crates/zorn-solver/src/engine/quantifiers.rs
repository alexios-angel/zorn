//! Quantified formulas: trying them for values until a model makes them true.
//!
//! For the search, `(forall x body)` is a letter. If it's false, there is an example for which
//! the body is false, and that gets a name. If it's true, so is the body for every value. The
//! model says for which values it isn't, and those instances become lemmas.

use rustc_hash::{FxHashMap, FxHashSet};
use zorn_array::Lemma;
use zorn_bv::Circuits;
use zorn_proof::Context;
use zorn_quant::{Ground, Tables, choose, has_elements_as_places, triggers};
use zorn_term::{Evaluator, Model, Op, Sort, SortKind, Term, Terms, Value};

use super::Engine;
use crate::answer::Reason;
use crate::simplify::Simplifier;

/// How many steps matching may take for one trigger and one model.
const MAX_WORK: usize = 200_000;
/// How many instances may be added for one model.
const MAX_INSTANCES: usize = 1000;

/// A `forall` that the search has to deal with.
pub(super) struct Quantifier {
    term: Term,
    triggers: Vec<Vec<Term>>,
    /// The values that it was tried for.
    instances: FxHashSet<Vec<Term>>,
    /// Whether there is a name for an example that makes it false.
    has_example: bool,
    /// Whether there are other quantifiers in its body.
    is_nested: bool,
}

impl Quantifier {
    pub(super) fn new(terms: &Terms, term: Term) -> Quantifier {
        let mut triggers = triggers(terms, term);
        // A formula in a trigger can have quantifiers, whose values nobody knows yet.
        triggers.retain(|trigger| !has_quantifier(terms, trigger));
        let instances = FxHashSet::default();
        let is_nested = has_quantifier(terms, &[terms.quantifier(term).1]);
        Quantifier { term, triggers, instances, has_example: false, is_nested }
    }
}

/// Whether there is a quantifier in these terms.
pub(crate) fn has_quantifier(terms: &Terms, roots: &[Term]) -> bool {
    !quantifiers_in(terms, roots).is_empty()
}

/// The outermost quantifiers in some terms.
fn quantifiers_in(terms: &Terms, roots: &[Term]) -> Vec<Term> {
    let (mut seen, mut found) = (FxHashSet::default(), Vec::new());
    let is_new = |term| seen.insert(term);
    terms.visit(roots, is_new, |term| found.extend(terms.is_quantifier(term).then_some(term)));
    found
}

/// What a model says about the terms of a question.
#[derive(Default)]
struct Known {
    model: Model,
    ground: Ground,
    /// A term for each value that has one.
    names: FxHashMap<(Sort, Value), Term>,
    /// The quantifiers that the question depends on, and whether they are true.
    quantifiers: Vec<(usize, bool)>,
    /// Values that the model doesn't have: those of quantifiers, and of the places where two
    /// arrays differ.
    others: Vec<(Term, Value)>,
}

impl Known {
    /// Add a term that isn't a quantifier.
    fn add(&mut self, terms: &Terms, values: &mut Evaluator<'_>, term: Term) {
        let args: Vec<Value> = terms.args(term).iter().map(|&arg| values.value(arg)).collect();
        let value = values.value(term);
        let all = terms.args(term).iter().zip(&args).chain([(&term, &value)]);
        for (&term, value) in all {
            self.names.entry((terms.sort(term), value.clone())).or_insert(term);
        }
        if terms.op(term) == Op::ArrayDiff {
            self.others.push((term, value.clone()));
        }
        self.ground.add(terms, term, args, value);
    }

    /// Terms with these values for the variables of a quantifier: the good ones, if there are
    /// any, or those that the question has.
    fn terms(
        &self,
        terms: &mut Terms,
        quantifier: Term,
        values: &[Value],
        good: &[Option<Term>],
    ) -> Result<Vec<Term>, Reason> {
        let vars = terms.quantifier(quantifier).0.to_vec();
        let mut chosen = Vec::new();
        for (place, (&var, value)) in vars.iter().zip(values).enumerate() {
            let sort = terms.sort(var);
            let name = self.names.get(&(sort, value.clone())).copied();
            // A truth value says as much as its name, and the name can be a whole formula.
            let name = name.filter(|_| sort != Sort::BOOL);
            chosen.push(match good.get(place).copied().flatten().or(name) {
                Some(term) => term,
                None => literal(terms, sort, value)?,
            });
        }
        // A good term can have variables that got none.
        let all = vars.into_iter().zip(chosen.iter().copied()).collect();
        Ok(terms.substitute_all(&chosen, &all))
    }
}

impl Engine<Circuits> {
    /// What the model that the search found says.
    fn known(&self, terms: &Terms) -> Known {
        let nothing = Model::default();
        let (mut values, arrays) = self.values(terms, &nothing).expect("the model is right");
        let model = self.fill_model(terms, &mut values, &arrays);
        let mut known = Known { model, ..Known::default() };
        for &term in self.unknowns.iter().chain(&self.parts.arrays) {
            if self.is_relevant(term) && !terms.is_quantifier(term) {
                known.add(terms, &mut values, term);
            }
        }
        for (place, quantifier) in self.quantifiers.iter().enumerate() {
            if self.is_relevant(quantifier.term) {
                let value = values.value(quantifier.term);
                known.quantifiers.push((place, value.as_bool()));
                known.others.push((quantifier.term, value));
            }
        }
        known
    }

    /// Add lemmas for the quantifiers that the model doesn't fit. Returns their formulas, or
    /// nothing if the model is right.
    pub(super) fn instantiate(&mut self, cx: &mut Context<'_>) -> Result<Vec<Term>, Reason> {
        if self.quantifiers.is_empty() {
            return Ok(Vec::new());
        }
        let known = self.known(cx.terms);
        let mut formulas = Vec::new();
        for &(place, is_true) in &known.quantifiers {
            if !is_true && !self.quantifiers[place].has_example {
                formulas.push(self.add_example(cx, place)?);
            }
        }
        if !formulas.is_empty() {
            return Ok(formulas);
        }
        let is_true = known.quantifiers.iter().filter(|(_, is_true)| *is_true);
        let places: Vec<usize> = is_true.map(|&(place, _)| place).collect();
        for &place in &places {
            for values in self.matches(cx, place, &known)? {
                let chosen = known.terms(cx.terms, self.quantifiers[place].term, &values, &[])?;
                formulas.extend(self.add_instance(cx, place, chosen)?);
            }
            if formulas.len() >= MAX_INSTANCES {
                break;
            }
        }
        if !formulas.is_empty() || places.is_empty() {
            return Ok(formulas);
        }
        self.refuse_places(cx.terms)?;
        let mut tables = Tables::new(&known.model);
        let mut is_wrong = false;
        for &place in &places {
            if let Some(values) = self.counterexample(cx, place, &mut tables)? {
                is_wrong = true;
                formulas.extend(self.add_counterexample(cx, place, &known, &values)?);
            }
        }
        match is_wrong && formulas.is_empty() {
            true => Err(Reason::WrongInstance),
            false => Ok(formulas),
        }
    }

    /// Add an instance that is false in the model, as it is for these values. There is none if
    /// it was added before. Then a quantifier in it is false, and that one gets an instance.
    fn add_counterexample(
        &mut self,
        cx: &mut Context<'_>,
        place: usize,
        known: &Known,
        values: &[Value],
    ) -> Result<Option<Term>, Reason> {
        let term = self.quantifiers[place].term;
        // What a function is applied to matters more than what it's compared with.
        if self.quantifiers[place].triggers.is_empty()
            && let Some(formula) = self.add_good_instance(cx, place, known, values)?
        {
            return Ok(Some(formula));
        }
        let chosen = known.terms(cx.terms, term, values, &[])?;
        if let Some(formula) = self.add_instance(cx, place, chosen)? {
            return Ok(Some(formula));
        }
        let vars = cx.terms.quantifier(term).0.to_vec();
        let literals = vars.into_iter().zip(values).map(|(var, value)| {
            let sort = cx.terms.sort(var);
            literal(cx.terms, sort, value)
        });
        let literals = literals.collect::<Result<Vec<Term>, Reason>>()?;
        self.add_instance(cx, place, literals)
    }

    /// Add an instance for terms that stand for many values, if it is false in the model.
    fn add_good_instance(
        &mut self,
        cx: &mut Context<'_>,
        place: usize,
        known: &Known,
        values: &[Value],
    ) -> Result<Option<Term>, Reason> {
        let term = self.quantifiers[place].term;
        let (vars, body, _) = cx.terms.quantifier(term);
        let vars = vars.to_vec();
        let good = choose(cx.terms, &known.model, body, &vars, values, &known.others);
        let chosen = known.terms(cx.terms, term, values, &good)?;
        let body = cx.terms.instantiate(term, &chosen);
        let mut evaluator = Evaluator::new(cx.terms, &known.model);
        for (term, value) in &known.others {
            evaluator.set(*term, value.clone());
        }
        match !self.quantifiers[place].is_nested && evaluator.value(body).as_bool() {
            true => Ok(None),
            false => self.add_instance(cx, place, chosen),
        }
    }

    /// A model has as many elements of a sort as the question names. But two arrays may be
    /// different only at a place that has no name.
    fn refuse_places(&self, terms: &Terms) -> Result<(), Reason> {
        let is_wrong = |&&equation: &&Term| {
            self.is_relevant(equation)
                && has_elements_as_places(terms, terms.sort(terms.args(equation)[0]))
        };
        match self.parts.equations.iter().find(is_wrong) {
            Some(_) => Err(Reason::Unsupported(
                "quantifiers together with an equation between arrays whose indices are of an \
                 uninterpreted sort"
                    .into(),
            )),
            None => Ok(()),
        }
    }

    /// Name values for which a quantified formula is false, if it is false at all.
    fn add_example(&mut self, cx: &mut Context<'_>, place: usize) -> Result<Term, Reason> {
        let term = self.quantifiers[place].term;
        self.quantifiers[place].has_example = true;
        let vars = cx.terms.quantifier(term).0.to_vec();
        let mut names = Vec::new();
        for var in vars {
            let name = format!("@{}", cx.terms.variable_name(var));
            names.push(cx.terms.fresh(&name, cx.terms.sort(var)));
        }
        let body = cx.terms.instantiate(term, &names);
        let is_false = cx.terms.make(Op::Not, &[body]);
        self.add_quantifier_lemma(cx, term, vec![term, is_false], "forall_example")
    }

    /// Add a lemma about a quantifier. The second formula of the clause is what it says.
    fn add_quantifier_lemma(
        &mut self,
        cx: &mut Context<'_>,
        quantifier: Term,
        clause: Vec<Term>,
        rule: &'static str,
    ) -> Result<Term, Reason> {
        let meaning = cx.rewriter.rewrite(cx.terms, clause[1]);
        self.meanings.entry(quantifier).or_default().push(meaning);
        self.num_lemmas += 1;
        self.add_lemma(cx, &Lemma { rule, clause }, true)?;
        self.meet_leaves(cx)?;
        Ok(meaning)
    }

    /// The values of the variables for which a trigger matches and the body isn't true.
    fn matches(
        &self,
        cx: &mut Context<'_>,
        place: usize,
        known: &Known,
    ) -> Result<Vec<Vec<Value>>, Reason> {
        let Quantifier { term, triggers, is_nested, .. } = &self.quantifiers[place];
        let vars = cx.terms.quantifier(*term).0;
        let (mut seen, mut found) = (FxHashSet::default(), Vec::new());
        for trigger in triggers {
            let mut all = known.ground.matches(cx.terms, &known.model, vars, trigger, MAX_WORK);
            cx.budget.spend(all.len() as u64, || cx.terms.bytes())?;
            all.retain(|values| seen.insert(values.clone()));
            // Nobody knows yet what the quantifiers in the body are.
            all.retain(|values| *is_nested || !is_true_for(cx.terms, &known.model, *term, values));
            found.extend(all);
        }
        Ok(found)
    }

    /// Say that a quantified formula is true for these terms, if it is true at all. Returns
    /// what that means, unless it was said before.
    fn add_instance(
        &mut self,
        cx: &mut Context<'_>,
        place: usize,
        chosen: Vec<Term>,
    ) -> Result<Option<Term>, Reason> {
        let term = self.quantifiers[place].term;
        if !self.quantifiers[place].instances.insert(chosen.clone()) {
            return Ok(None);
        }
        let body = cx.terms.instantiate(term, &chosen);
        let unless = cx.terms.make(Op::Not, &[term]);
        self.add_quantifier_lemma(cx, term, vec![unless, body], "forall_inst").map(Some)
    }

    /// Values for which a quantified formula is false in the model, if there are any.
    fn counterexample(
        &self,
        cx: &mut Context<'_>,
        place: usize,
        tables: &mut Tables<'_>,
    ) -> Result<Option<Vec<Value>>, Reason> {
        let (vars, body, _) = cx.terms.quantifier(self.quantifiers[place].term);
        let vars = vars.to_vec();
        let (unknowns, mut facts) = unknowns(cx, tables, &vars)?;
        let replaced: Vec<(Term, Term)> = vars.into_iter().zip(unknowns).collect();
        let body = put_in(cx, tables, body, &replaced)?;
        facts.push(cx.terms.make(Op::Not, &[body]));
        let Some(model) = find_model(cx, &facts)? else { return Ok(None) };
        let value = |(var, unknown)| {
            let function = cx.terms.function(unknown).expect("a constant is a function");
            let value = model.apply(cx.terms, function, &[]);
            element_of(cx.terms, cx.terms.sort(var), value)
        };
        Ok(Some(replaced.into_iter().map(value).collect()))
    }
}

/// Whether the body of a quantifier is true for these values.
fn is_true_for(terms: &Terms, model: &Model, quantifier: Term, values: &[Value]) -> bool {
    let (vars, body, _) = terms.quantifier(quantifier);
    let mut evaluator = Evaluator::new(terms, model);
    for (&var, value) in vars.iter().zip(values) {
        evaluator.set(var, value.clone());
    }
    evaluator.value(body).as_bool()
}

/// Unknowns for the variables of a quantifier, and what limits them.
fn unknowns(
    cx: &mut Context<'_>,
    tables: &Tables<'_>,
    vars: &[Term],
) -> Result<(Vec<Term>, Vec<Term>), Reason> {
    let (mut unknowns, mut limits) = (Vec::new(), Vec::new());
    for (number, &var) in vars.iter().enumerate() {
        let original = cx.terms.sort(var);
        let sort = tables.sort(cx.terms, original).map_err(Reason::Unsupported)?;
        let unknown = cx.terms.constant(&format!("@value{number}"), sort);
        limits.extend(tables.limit(cx.terms, original, unknown).map_err(Reason::Unsupported)?);
        unknowns.push(unknown);
    }
    Ok((unknowns, limits))
}

/// Put a model into a formula and simplify it.
fn put_in(
    cx: &mut Context<'_>,
    tables: &mut Tables<'_>,
    formula: Term,
    others: &[(Term, Term)],
) -> Result<Term, Reason> {
    let before = cx.terms.len();
    let rewriter = &mut *cx.rewriter;
    let simplify = &mut |terms: &mut Terms, term| rewriter.rewrite(terms, term);
    let result = tables.put_in(cx.terms, formula, others, simplify).map_err(Reason::Unsupported)?;
    cx.budget.spend((cx.terms.len() - before) as u64, || cx.terms.bytes())?;
    Ok(result)
}

/// The element that a number of a few bits stands for, if the original sort is uninterpreted.
fn element_of(terms: &Terms, sort: Sort, value: Value) -> Value {
    match (terms.sort_kind(sort), &value) {
        (SortKind::Uninterpreted { .. }, Value::Bits(bits)) => {
            Value::Element(bits.to_u64().expect("there are fewer elements") as u32)
        }
        _ => value,
    }
}

/// A term that always has this value.
fn literal(terms: &mut Terms, sort: Sort, value: &Value) -> Result<Term, Reason> {
    match value {
        // The sort has no other element that the question names.
        Value::Element(_) => Ok(terms.fresh("@element", sort)),
        _ => Tables::new(&Model::default()).value(terms, sort, value).map_err(Reason::Unsupported),
    }
}

/// Look for a model of some formulas in a search of its own.
fn find_model(cx: &mut Context<'_>, formulas: &[Term]) -> Result<Option<Model>, Reason> {
    let mut simplifier = Simplifier::default();
    let facts = simplifier.add(cx, formulas)?;
    let mut engine = Engine::<Circuits>::default();
    for fact in facts {
        engine.assert(cx, fact, None)?;
    }
    if !engine.solve(cx, &[])? {
        return Ok(None);
    }
    let mut model = engine.model(cx.terms);
    simplifier.complete(cx.terms, &mut model);
    Ok(Some(model))
}

/// Whether each quantifier in these formulas is true in a model that has a value for
/// everything else.
pub(crate) fn work_out(
    cx: &mut Context<'_>,
    model: &Model,
    formulas: &[Term],
) -> Result<Vec<(Term, bool)>, Reason> {
    let mut tables = Tables::new(model);
    let mut known = Vec::new();
    for quantifier in quantifiers_in(cx.terms, formulas) {
        let formula = put_in(cx, &mut tables, quantifier, &[])?;
        let is_false = cx.terms.make(Op::Not, &[formula]);
        known.push((quantifier, find_model(cx, &[is_false])?.is_none()));
    }
    Ok(known)
}
