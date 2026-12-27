//! What every part of the solver needs while it works on a question.

use zorn_rewrite::Rewriter;
use zorn_sat::Budget;
use zorn_term::Terms;

pub(crate) struct Context<'a> {
    pub(crate) terms: &'a mut Terms,
    pub(crate) rewriter: &'a mut Rewriter,
    pub(crate) budget: &'a mut Budget,
}
