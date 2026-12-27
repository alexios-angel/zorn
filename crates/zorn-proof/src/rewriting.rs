//! Steps for what the rewriter did.

use std::slice;

use zorn_rewrite::{RULES, Reason, known_value, letters};
use zorn_term::{Op, Term, Terms};

use crate::proof::{Arg, Step, StepId};
use crate::textbook::{Context, Textbook};

impl Textbook {
    /// The step that says that a term is equal to its simplest form. There is none if the
    /// term has that form already.
    pub(crate) fn simplest(&mut self, cx: &mut Context<'_>, root: Term) -> Option<StepId> {
        cx.rewriter.rewrite(cx.terms, root);
        let mut open = vec![root];
        while let Some(&term) = open.last() {
            if self.rewritten.contains_key(&term) {
                open.pop();
                continue;
            }
            let Some((reason, next)) = cx.rewriter.steps(term).next() else {
                self.rewritten.insert(term, None);
                continue;
            };
            let before = open.len();
            let args = if reason == Reason::Arguments { cx.terms.args(term) } else { &[] };
            let needed = args.iter().chain([&next]);
            open.extend(needed.filter(|term| !self.rewritten.contains_key(term)));
            if open.len() == before {
                let first = self.rewriting(cx.terms, term, reason, next);
                let step = match self.rewritten[&next] {
                    None => first,
                    Some(rest) => {
                        let simplest = cx.rewriter.rewrite(cx.terms, next);
                        self.equation(cx.terms, "trans", (term, simplest), vec![first, rest])
                    }
                };
                self.rewritten.insert(term, Some(step));
            }
        }
        self.rewritten[&root]
    }

    /// One step of the rewriter.
    pub(crate) fn rewriting(
        &mut self,
        terms: &mut Terms,
        term: Term,
        reason: Reason,
        next: Term,
    ) -> StepId {
        let (mut premises, mut args) = (Vec::new(), Vec::new());
        let rule = match reason {
            Reason::Arguments => {
                premises.extend(meant(terms, term).iter().filter_map(|arg| self.rewritten[arg]));
                "cong"
            }
            Reason::Rule(rule) => {
                args.push(Arg::Name(RULES[rule as usize].0));
                args.extend(letters(terms, rule, term).into_iter().map(Arg::Term));
                "rewrite"
            }
            Reason::Value => "evaluate",
            Reason::Definition => "define",
            Reason::Conjunction => "conjunction",
            Reason::Sum | Reason::Product => "polynomial",
            Reason::Order => "commute",
            Reason::Quantifier => {
                let known = known_value(terms, term);
                args.extend(known.into_iter().flat_map(<[Term; 2]>::from).map(Arg::Term));
                "quantifier"
            }
            Reason::Number => "number",
            Reason::Data => "dt_simplify",
        };
        let equation = terms.make(Op::Eq, &[term, next]);
        self.proof.add(Step { clause: vec![equation], rule, premises, args })
    }
}

/// The arguments that a term gets its meaning from. A quantifier's variables stay as they are,
/// and its patterns mean nothing.
pub(crate) fn meant(terms: &Terms, term: Term) -> &[Term] {
    if terms.is_quantifier(term) {
        slice::from_ref(&terms.args(term)[terms.param(term, 0) as usize])
    } else {
        terms.args(term)
    }
}
