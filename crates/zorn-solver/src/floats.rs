//! Bit-vectors in place of floating-point numbers, with and without a proof.

use rustc_hash::{FxHashMap, FxHashSet};
use zorn_fp::Floats;
use zorn_proof::{Context, StepId, Textbook};
use zorn_term::{Op, SortKind, Term, Terms};

use crate::answer::Reason;

/// The formula with bit-vectors in place of its floating-point numbers.
pub(crate) fn without_floats(
    floats: &mut Floats,
    cx: &mut Context<'_>,
    formula: Term,
) -> Result<Term, Reason> {
    let before = cx.terms.len();
    let result = floats.translate(cx.terms, cx.rewriter, formula).map_err(Reason::Unsupported)?;
    cx.budget.spend((cx.terms.len() - before) as u64, || cx.terms.bytes())?;
    Ok(result)
}

/// The same for facts of a proof. Only the smallest formulas are translated at once, and the
/// proof says what each part of them became. What is around them follows from that.
pub(crate) fn facts_without_floats(
    cx: &mut Context<'_>,
    proof: &mut Textbook,
    facts: &[Term],
) -> Result<Vec<Term>, Reason> {
    if !cx.terms.has_floats() {
        return Ok(facts.to_vec());
    }
    let (mut floats, mut translated) = (Floats::default(), FxHashMap::default());
    proof.forget_definitions();
    for formula in smallest_formulas(cx.terms, facts) {
        let result = without_floats(&mut floats, cx, formula)?;
        if result == formula {
            continue;
        }
        translated.insert(formula, result);
    }
    explain(cx.terms, proof, &floats, translated.keys().copied().collect())?;
    let results = facts.iter().map(|&fact| proof.simplify_fact(cx, fact, &translated)).collect();
    proof.forget_definitions();
    Ok(results)
}

const OPEN_QUANTIFIER: &str = "a proof about a quantifier between floating-point numbers";

/// Refuse to use instances of these quantifiers in a proof if there are floating-point numbers
/// inside.
pub(crate) fn refuse_floats(terms: &Terms, quantifiers: &[Term]) -> Result<(), Reason> {
    let (mut seen, mut is_found) = (FxHashSet::default(), false);
    let is_float =
        |term| matches!(terms.sort_kind(terms.sort(term)), SortKind::Rounding | SortKind::Float(_));
    terms.visit_all(quantifiers, |term| seen.insert(term), |term| is_found |= is_float(term));
    if is_found { Err(Reason::Unsupported(OPEN_QUANTIFIER.into())) } else { Ok(()) }
}

/// The formulas in these that aren't made of others, inside of quantifiers too.
fn smallest_formulas(terms: &Terms, roots: &[Term]) -> Vec<Term> {
    let (mut seen, mut found) = (FxHashSet::default(), Vec::new());
    let mut open = roots.to_vec();
    while let Some(formula) = open.pop() {
        if !seen.insert(formula) {
            continue;
        }
        let args = terms.args(formula);
        match terms.op(formula) {
            Op::Not | Op::And | Op::Or | Op::Xor | Op::Implies | Op::Ite => open.extend(args),
            Op::Eq | Op::Distinct if terms.is_bool(args[0]) => open.extend(args),
            Op::Forall | Op::Exists => open.push(terms.quantifier(formula).1),
            _ => found.push(formula),
        }
    }
    found
}

/// Say for each part of these formulas which bit-vector stands for it. The formulas alone would
/// hide most mistakes in the numbers that they compare.
fn explain(
    terms: &mut Terms,
    proof: &mut Textbook,
    floats: &Floats,
    mut formulas: Vec<Term>,
) -> Result<(), Reason> {
    formulas.sort_unstable();
    let (mut seen, mut parts) = (FxHashSet::default(), Vec::new());
    terms.visit(&formulas, |term| seen.insert(term), |term| parts.push(term));
    // The checker takes any truth value for a quantifier. That has to be the same one afterwards.
    if parts.iter().any(|&term| terms.is_quantifier(term) && floats.bits(term) != Some(term)) {
        return Err(Reason::Unsupported(OPEN_QUANTIFIER.into()));
    }
    // The steps for a term, or for its arguments if it has none itself.
    let mut steps: FxHashMap<Term, Vec<StepId>> = FxHashMap::default();
    for term in parts {
        // A quantifier has no floating-point numbers in it, or it would have been refused.
        let args = if terms.is_quantifier(term) { &[] } else { terms.args(term) };
        let mut premises: Vec<StepId> = args.iter().flat_map(|arg| &steps[arg]).copied().collect();
        premises.sort_unstable();
        premises.dedup();
        if let Some(bits) = bits_of(terms, floats, term) {
            premises = vec![proof.translate(terms, term, bits, premises)];
        }
        steps.insert(term, premises);
    }
    Ok(())
}

/// What a term is equal to that has only bit-vectors inside, if a proof can say that and if it
/// isn't the same term.
fn bits_of(terms: &mut Terms, floats: &Floats, term: Term) -> Option<Term> {
    let bits = floats.bits(term)?;
    let result = match *terms.sort_kind(terms.sort(term)) {
        SortKind::Float(format) if !terms.args(term).is_empty() => {
            terms.make_indexed(Op::ToFp, &[format.exponent, format.digits], &[bits])
        }
        // No term says which way of rounding, or which array, has these bits.
        SortKind::Float(_) | SortKind::Rounding => return None,
        SortKind::Array { .. } if terms.sort(bits) != terms.sort(term) => return None,
        _ => bits,
    };
    (result != term).then_some(result)
}
