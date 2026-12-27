//! How far a number can go from a model, while no comparison changes.

use rustc_hash::FxHashSet;
use zorn_arith::{Growth, Path, Unknown, comparison};
use zorn_bv::Circuits;
use zorn_proof::Context;
use zorn_term::{Linear, Op, Rational, Sort, Term, Terms};

use super::Engine;
use crate::answer::Reason;

/// How far a number can go from a model, while no comparison changes.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Room {
    /// To this number, if nothing else keeps it from getting there.
    UpTo(Rational),
    /// To every number below this one.
    Below(Rational),
    /// There are models with larger and larger numbers.
    Endless,
}

impl Engine<Circuits> {
    /// How far a simplified term can go from the model that was just found. Returns nothing if
    /// that isn't clear.
    pub(crate) fn room(
        &mut self,
        cx: &mut Context<'_>,
        term: Term,
    ) -> Result<Option<Room>, Reason> {
        let sort = cx.terms.sort(term);
        let zero = cx.terms.number(sort, &Rational::ZERO);
        let formula = cx.terms.make(Op::Le, &[term, zero]);
        let (parts, limit) = comparison(cx.terms, formula);
        if parts.is_empty()
            || parts.iter().any(|&(part, _)| self.numbers.unknown(cx.terms, part).is_none())
        {
            return Ok(None);
        }
        let sum = self.numbers.sum(&mut self.theories.numbers, parts);
        let here = self.theories.numbers.here();
        let room = self.room_of(cx, sum, &here, sort == Sort::INT);
        self.theories.numbers.go_to(&here, &Rational::ZERO);
        // The sum is the term without its constant part, and that is what the limit has.
        Ok(room?.map(|room| match room {
            Room::UpTo(most) => Room::UpTo(&most - &limit.number),
            Room::Below(most) => Room::Below(&most - &limit.number),
            Room::Endless => Room::Endless,
        }))
    }

    fn room_of(
        &mut self,
        cx: &mut Context<'_>,
        sum: Unknown,
        here: &Path,
        is_whole: bool,
    ) -> Result<Option<Room>, Reason> {
        let growth = self.theories.numbers.grow(sum, false, cx.budget)?;
        match growth {
            Growth::Endless(path) => {
                return Ok(self.is_right_far_out(cx.terms, &path).then_some(Room::Endless));
            }
            Growth::UpTo(most) if is_whole => return Ok(Some(Room::UpTo(most.floor()))),
            Growth::Below(most, _) if is_whole => {
                return Ok(Some(Room::UpTo(&most.ceil() - &Rational::ONE)));
            }
            // These may need whole numbers that aren't whole. So let those stay as they are.
            Growth::UpTo(_) | Growth::Below(..) => {}
        }
        self.theories.numbers.go_to(here, &Rational::ZERO);
        Ok(match self.theories.numbers.grow(sum, true, cx.budget)? {
            Growth::UpTo(most) => Some(Room::UpTo(most)),
            Growth::Below(most, path) if self.is_right_nearby(cx.terms, &path) => {
                Some(Room::Below(most))
            }
            _ => None,
        })
    }

    /// Whether all numbers on a path belong to models, from some place on.
    fn is_right_far_out(&mut self, terms: &mut Terms, path: &Path) -> bool {
        let Some((starts, ways)) = self.parts_on(terms, path) else { return false };
        // Numbers `a + b * t` with different `b` are different if `t` is large.
        let t = &Rational::ONE / &safe_distance(ways, &starts);
        self.is_right_at(terms, path, &t.ceil())
    }

    /// Whether all numbers on a path belong to models, if `t` is small enough.
    fn is_right_nearby(&mut self, terms: &mut Terms, path: &Path) -> bool {
        let Some((starts, ways)) = self.parts_on(terms, path) else { return false };
        let t = safe_distance(starts, &ways).min(self.theories.numbers.step());
        self.is_right_at(terms, path, &t)
    }

    /// Functions, arrays and datatypes only care which numbers are equal. If they are right for
    /// one `t` beyond the last place where that changes, they are right for all of these.
    fn is_right_at(&mut self, terms: &mut Terms, path: &Path, t: &Rational) -> bool {
        self.theories.numbers.go_to(path, t);
        self.broken_lemmas(terms).is_ok_and(|broken| broken.is_empty())
    }

    /// The starts and the ways of all numbers that functions, arrays and datatypes may compare.
    /// Returns nothing if one of them doesn't change evenly, or if there are quantifiers, which
    /// may speak about any number.
    fn parts_on(&self, terms: &Terms, path: &Path) -> Option<(Vec<Rational>, Vec<Rational>)> {
        if self.has_relevant_quantifiers() {
            return None;
        }
        let roots = self.only_relevant(&[&self.unknowns[..], &self.parts.arrays].concat());
        let (mut seen, mut numbers) = (FxHashSet::default(), Vec::new());
        terms.visit_all(&roots, |term| seen.insert(term), |term| numbers.push(term));
        numbers.retain(|&term| matches!(terms.sort(term), Sort::INT | Sort::REAL));
        let parts = numbers.into_iter().map(|term| self.part_on(terms, path, term));
        parts.collect::<Option<Vec<_>>>().map(|parts| parts.into_iter().unzip())
    }

    fn part_on(&self, terms: &Terms, path: &Path, term: Term) -> Option<(Rational, Rational)> {
        let linear = Linear::of(terms, term);
        let (mut start, mut way) = (linear.constant.clone(), Rational::ZERO);
        for (part, factor) in &linear.parts {
            let (first, change) = path.part(self.numbers.unknown(terms, *part)?);
            start = &start + &(first * factor);
            way = &way + &(change * factor);
        }
        Some((start, way))
    }
}

/// A number `t` so small that for all smaller ones, `a + b * t` is in the same order as `a`
/// wherever the numbers `a` are different.
fn safe_distance(mut a: Vec<Rational>, b: &[Rational]) -> Rational {
    a.sort_unstable();
    a.dedup();
    let gaps = a.windows(2).map(|pair| &pair[1] - &pair[0]);
    let gap = gaps.min().unwrap_or(Rational::ONE);
    let largest = b.iter().map(Rational::abs).max().unwrap_or(Rational::ZERO);
    let distance = &gap / &(&(&largest + &largest) + &Rational::ONE);
    distance.min(Rational::ONE)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The order of `a + b * t` doesn't change any more for smaller `t`.
    #[test]
    fn a_safe_distance_keeps_the_order() {
        let numbers =
            |numbers: &[i64]| numbers.iter().map(|&n| n.into()).collect::<Vec<Rational>>();
        let (a, b) = (numbers(&[3, 1, 7, 1, 2]), numbers(&[-9, 40, 0, 41, -3]));
        let t = safe_distance(a.clone(), &b);
        let at = |place: usize, t: &Rational| &a[place] + &(&b[place] * t);
        for (one, other) in (0..5).flat_map(|one| (0..5).map(move |other| (one, other))) {
            let order = |t: &Rational| at(one, t).cmp(&at(other, t));
            assert_eq!(order(&t), order(&(&t / &Rational::from(1000))), "{one} {other}");
        }
    }
}
