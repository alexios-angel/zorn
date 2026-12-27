//! The largest value of a term.

use zorn_sat::Budget;
use zorn_solver::{Answer, Reason, Room, Solver};
use zorn_term::{Bits, Evaluator, Model, Op, Rational, Sort, SortKind, Term, Value};

use crate::goals::{Optimum, above, at_least};

/// Without knowing where a number ends, look twice as far away each time. A number that is
/// this many times larger has no use, and there may be no end.
const MAX_JUMPS: u32 = 300;

/// If a goal has no end, or only comes close to it, no model is the best. The goals after it then
/// have to do with models in which it's at least this far, or within one part in this many.
const FAR: i64 = 1 << 40;

/// A search for better models in a level of its own.
pub(crate) struct Search<'a> {
    pub(crate) solver: &'a mut Solver,
    pub(crate) assumptions: &'a [Term],
    pub(crate) budget: &'a mut Budget,
    /// The best model until now.
    pub(crate) model: Model,
}

impl Search<'_> {
    /// Is there a model in which these formulas are true too? If so, it's the best one now.
    pub(crate) fn ask(&mut self, formulas: &[Term]) -> Result<bool, Reason> {
        let all = [self.assumptions, formulas].concat();
        match self.solver.check_within(&all, self.budget) {
            Answer::Sat => {
                self.model = self.solver.model().expect("the answer was sat").clone();
                Ok(true)
            }
            Answer::Unsat => Ok(false),
            Answer::Unknown(reason) => Err(reason),
        }
    }

    pub(crate) fn values(&self, all: &[Term]) -> Vec<Value> {
        let mut values = Evaluator::new(self.solver.terms(), &self.model);
        all.iter().map(|&term| values.value(term)).collect()
    }

    /// The largest value of a term. After that, no model of the search has a smaller one. If
    /// there is always a larger one, the others are far enough for the goals that follow.
    pub(crate) fn largest(&mut self, term: Term, is_last: bool) -> Result<Optimum, Reason> {
        let terms = self.solver.terms();
        if let SortKind::BitVec(width) = *terms.sort_kind(terms.sort(term)) {
            return self.largest_bits(term, width).map(Optimum::Bits);
        }
        let optimum = self.largest_number(term)?;
        let far = match &optimum {
            Optimum::Infinity if !is_last => Some(Rational::from(FAR)),
            Optimum::Below(end) if !is_last => Some(end - &(&Rational::ONE / &FAR.into())),
            _ => None,
        };
        let best = self.values(&[term])[0].as_number().clone();
        let stays = at_least(self.solver.terms_mut(), term, &Value::Number(far.unwrap_or(best)));
        self.solver.assert(stays);
        if !is_last && !self.ask(&[])? {
            return Err(Reason::WrongUnsat);
        }
        Ok(optimum)
    }

    /// Decide one bit after the other, from the highest one on.
    fn largest_bits(&mut self, term: Term, width: u32) -> Result<Bits, Reason> {
        for place in (0..width).rev() {
            let terms = self.solver.terms_mut();
            let bit = terms.make_indexed(Op::Extract, &[place, place], &[term]);
            let [is_set, is_clear] = [Bits::one(1), Bits::zero(1)].map(|value| {
                let value = terms.bits(&value);
                terms.make(Op::Eq, &[bit, value])
            });
            let can_be_set = self.values(&[is_set])[0].as_bool() || self.ask(&[is_set])?;
            self.solver.assert(if can_be_set { is_set } else { is_clear });
        }
        match self.values(&[term]).remove(0) {
            Value::Bits(bits) => Ok(bits),
            _ => unreachable!("the term is a bit-vector"),
        }
    }

    /// Is there a model in which a number is at least this large?
    fn reaches(&mut self, term: Term, number: Rational) -> Result<bool, Reason> {
        let formula = at_least(self.solver.terms_mut(), term, &Value::Number(number));
        self.ask(&[formula])
    }

    /// Is there a model in which a number is larger than this?
    fn passes(&mut self, term: Term, number: Rational) -> Result<bool, Reason> {
        let formula = above(self.solver.terms_mut(), term, &Value::Number(number));
        self.ask(&[formula])
    }

    /// After each model, see how far the number can go while no comparison changes, and ask
    /// for that much. This is from Bjørner, Phan and Fleckenstein, "νZ - An Optimizing SMT
    /// Solver", TACAS 2015.
    fn largest_number(&mut self, term: Term) -> Result<Optimum, Reason> {
        let is_whole = self.solver.terms().sort(term) == Sort::INT;
        let best = self.values(&[term])[0].as_number().clone();
        // The solver only knows how far a number can go if a question was about it.
        let mut is_new = self.reaches(term, best.clone())?;
        let mut climb = Climb { is_whole, best, refused: None, jumps: 0 };
        loop {
            climb.best = self.values(&[term])[0].as_number().clone();
            let room = if is_new { self.solver.room(term, self.budget)? } else { None };
            match climb.next(room)? {
                Next::Stop(optimum) => return Ok(optimum),
                Next::Reach(target) => {
                    is_new = self.reaches(term, target.clone())?;
                    climb.refused = if is_new { climb.refused } else { Some(target) };
                }
                Next::ReachEnd(end) if !self.reaches(term, end.clone())? => {
                    // There is no best model, so take one that is close.
                    let half = &Rational::ONE / &Rational::from(2);
                    self.reaches(term, (&end - &half).max(&(&climb.best + &end) * &half))?;
                    return Ok(Optimum::Below(end));
                }
                Next::ReachEnd(_) => {}
                Next::Pass if !self.passes(term, climb.best.clone())? => {
                    return Ok(Optimum::Number(climb.best));
                }
                Next::Pass => is_new = true,
            }
        }
    }
}

/// What is known about the largest value of a number.
struct Climb {
    is_whole: bool,
    /// The value in the best model until now.
    best: Rational,
    /// No model reaches this.
    refused: Option<Rational>,
    jumps: u32,
}

/// What to do after a model.
enum Next {
    Stop(Optimum),
    /// Ask for at least this much.
    Reach(Rational),
    /// The number comes as close to this as one likes. It's the end if no model reaches it.
    ReachEnd(Rational),
    /// Ask for more than the best model has.
    Pass,
}

impl Climb {
    fn next(&mut self, room: Option<Room>) -> Result<Next, Reason> {
        let is_open = |most: &Rational| self.refused.as_ref().is_none_or(|refused| most < refused);
        Ok(match (room, &self.refused) {
            (Some(Room::Endless), _) => Next::Stop(Optimum::Infinity),
            (Some(Room::Below(end)), _) => Next::ReachEnd(end),
            (Some(Room::UpTo(most)), _) if most > self.best && is_open(&most) => Next::Reach(most),
            (_, Some(refused)) if self.is_whole => {
                if &self.best + &Rational::ONE >= *refused {
                    return Ok(Next::Stop(Optimum::Number(self.best.clone())));
                }
                Next::Reach((&(&self.best + refused) / &Rational::from(2)).floor())
            }
            (None, None) if self.jumps < MAX_JUMPS => {
                let distance = (0..self.jumps).fold(Rational::ONE, |sum, _| &sum + &sum);
                self.jumps += 1;
                Next::Reach(&self.best + &distance)
            }
            (None, None) => {
                let what = "finding out whether this goal has an end";
                return Err(Reason::Unsupported(what.into()));
            }
            _ => Next::Pass,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Between a number that is reached and one that isn't, every whole number counts.
    #[test]
    fn no_whole_number_is_left_out() {
        for (best, refused, target) in [(1, 2, None), (1, 3, Some(2)), (-4, 1, Some(-2))] {
            let refused = Some(Rational::from(refused));
            let mut climb = Climb { is_whole: true, best: best.into(), refused, jumps: 0 };
            let next = match climb.next(None).unwrap() {
                Next::Stop(Optimum::Number(number)) if number == best.into() => None,
                Next::Reach(number) => Some(number),
                _ => panic!("it has to go on, or to stop at the best number"),
            };
            assert_eq!(next, target.map(Rational::from));
        }
    }
}
