//! The store of all clauses that have two literals or more.
//!
//! Every clause lives in one long array, one after the other. That keeps a
//! clause's literals next to each other in memory, which is what propagation
//! needs most, and it lets a clause be named by one 32-bit number.

use crate::lit::Lit;

/// How many words come before a clause's literals: its length, its flags, its
/// proof id, and where the last search for a new watch stopped.
const HEADER: usize = 4;
const LENGTH: usize = 0;
const FLAGS: usize = 1;
const ID: usize = 2;
const SEARCHED: usize = 3;

const LEARNED: u32 = 1;
const GARBAGE: u32 = 1 << 1;
const USED_SHIFT: u32 = 8;
const USED_MASK: u32 = 0xff << USED_SHIFT;
const GLUE_SHIFT: u32 = 16;
const MAX_GLUE: u32 = 0xffff;

/// Where a clause starts in the store.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) struct ClauseRef(pub(crate) u32);

/// All clauses with two literals or more.
#[derive(Clone, Default)]
pub(crate) struct Clauses {
    words: Vec<Lit>,
    /// Words that belong to clauses marked as garbage, or that were cut off.
    pub(crate) wasted: usize,
}

impl Clauses {
    /// References are 31 bits long, because a watch uses the last bit.
    const MAX_WORDS: usize = 1 << 31;

    pub(crate) fn add(&mut self, lits: &[Lit], learned: bool, glue: u32, id: u32) -> ClauseRef {
        debug_assert!(lits.len() >= 2);
        let start = self.words.len();
        assert!(start + HEADER + lits.len() < Self::MAX_WORDS, "the clause store is full");
        let flags = (u32::from(learned) * LEARNED) | (glue.min(MAX_GLUE) << GLUE_SHIFT);
        self.words.extend([lits.len() as u32, flags, id, 2].map(Lit::from_raw));
        self.words.extend_from_slice(lits);
        ClauseRef(start as u32)
    }

    fn word(&self, clause: ClauseRef, which: usize) -> u32 {
        self.words[clause.0 as usize + which].raw()
    }

    fn set_word(&mut self, clause: ClauseRef, which: usize, value: u32) {
        self.words[clause.0 as usize + which] = Lit::from_raw(value);
    }

    pub(crate) fn len(&self, clause: ClauseRef) -> usize {
        self.word(clause, LENGTH) as usize
    }

    pub(crate) fn lits(&self, clause: ClauseRef) -> &[Lit] {
        let start = clause.0 as usize + HEADER;
        &self.words[start..start + self.len(clause)]
    }

    pub(crate) fn lits_mut(&mut self, clause: ClauseRef) -> &mut [Lit] {
        let start = clause.0 as usize + HEADER;
        let len = self.len(clause);
        &mut self.words[start..start + len]
    }

    /// The literals, and the place where the last search for a new watch
    /// stopped. Starting the next search there avoids walking over the same
    /// false literals again (Gent, "Optimal Implementation of Watched Literals
    /// and More General Techniques", JAIR 2013).
    pub(crate) fn lits_and_searched(&mut self, clause: ClauseRef) -> (&mut [Lit], &mut Lit) {
        let start = clause.0 as usize;
        let len = self.words[start + LENGTH].raw() as usize;
        let (header, lits) = self.words[start..start + HEADER + len].split_at_mut(HEADER);
        (lits, &mut header[SEARCHED])
    }

    pub(crate) fn id(&self, clause: ClauseRef) -> u32 {
        self.word(clause, ID)
    }

    pub(crate) fn set_id(&mut self, clause: ClauseRef, id: u32) {
        self.set_word(clause, ID, id);
    }

    fn flag(&self, clause: ClauseRef, flag: u32) -> bool {
        self.word(clause, FLAGS) & flag != 0
    }

    fn set_flag(&mut self, clause: ClauseRef, flag: u32, on: bool) {
        let flags = self.word(clause, FLAGS);
        self.set_word(clause, FLAGS, if on { flags | flag } else { flags & !flag });
    }

    /// Learned clauses follow from the others, so they may be thrown away.
    pub(crate) fn is_learned(&self, clause: ClauseRef) -> bool {
        self.flag(clause, LEARNED)
    }

    pub(crate) fn is_garbage(&self, clause: ClauseRef) -> bool {
        self.flag(clause, GARBAGE)
    }

    pub(crate) fn mark_garbage(&mut self, clause: ClauseRef) {
        debug_assert!(!self.is_garbage(clause));
        self.wasted += HEADER + self.len(clause);
        self.set_flag(clause, GARBAGE, true);
    }

    /// How recently a conflict used this clause. Each reduction counts it down.
    pub(crate) fn used(&self, clause: ClauseRef) -> u32 {
        (self.word(clause, FLAGS) & USED_MASK) >> USED_SHIFT
    }

    pub(crate) fn set_used(&mut self, clause: ClauseRef, used: u32) {
        let flags = self.word(clause, FLAGS) & !USED_MASK;
        self.set_word(clause, FLAGS, flags | used << USED_SHIFT);
    }

    /// The number of decision levels among the clause's literals when it was
    /// learned. A low number means a useful clause (Audemard and Simon,
    /// "Predicting Learnt Clauses Quality in Modern SAT Solvers", IJCAI 2009).
    pub(crate) fn glue(&self, clause: ClauseRef) -> u32 {
        self.word(clause, FLAGS) >> GLUE_SHIFT
    }

    pub(crate) fn set_glue(&mut self, clause: ClauseRef, glue: u32) {
        let flags = self.word(clause, FLAGS) & !(MAX_GLUE << GLUE_SHIFT);
        self.set_word(clause, FLAGS, flags | glue.min(MAX_GLUE) << GLUE_SHIFT);
    }

    /// Cut the clause down to its first `len` literals.
    pub(crate) fn shrink(&mut self, clause: ClauseRef, len: usize) {
        debug_assert!(2 <= len && len <= self.len(clause));
        self.wasted += self.len(clause) - len;
        self.set_word(clause, LENGTH, len as u32);
        self.set_word(clause, SEARCHED, 2);
        self.set_glue(clause, self.glue(clause).min(len as u32 - 1));
    }

    /// Keep only these clauses, and write their new places back into `keep`. All
    /// other references are worthless afterwards.
    pub(crate) fn compact(&mut self, keep: &mut [ClauseRef]) {
        let mut words = Vec::with_capacity(self.words.len() - self.wasted.min(self.words.len()));
        for clause in keep {
            let start = clause.0 as usize;
            let end = start + HEADER + self.len(*clause);
            *clause = ClauseRef(words.len() as u32);
            words.extend_from_slice(&self.words[start..end]);
        }
        self.words = words;
        self.wasted = 0;
    }

    /// How many bytes the store takes.
    pub(crate) fn bytes(&self) -> usize {
        self.words.capacity() * size_of::<Lit>()
    }
}

/// An entry in the list of clauses that watch a literal.
///
/// `blocker` is another literal of the clause. While it is true the clause is
/// satisfied, and propagation doesn't have to touch the clause itself.
#[derive(Clone, Copy)]
pub(crate) struct Watch {
    pub(crate) blocker: Lit,
    /// The clause, with the lowest bit set when it has only two literals. The
    /// blocker then is the whole rest of the clause.
    clause_and_binary: u32,
}

impl Watch {
    pub(crate) fn new(blocker: Lit, clause: ClauseRef, binary: bool) -> Watch {
        Watch { blocker, clause_and_binary: clause.0 << 1 | u32::from(binary) }
    }

    pub(crate) fn clause(self) -> ClauseRef {
        ClauseRef(self.clause_and_binary >> 1)
    }

    pub(crate) fn is_binary(self) -> bool {
        self.clause_and_binary & 1 == 1
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lit::Var;

    fn lits(numbers: &[usize]) -> Vec<Lit> {
        numbers.iter().map(|&n| Var::new(n).positive()).collect()
    }

    #[test]
    fn a_clause_keeps_its_parts() {
        let mut clauses = Clauses::default();
        let first = clauses.add(&lits(&[1, 2]), false, 0, 7);
        let second = clauses.add(&lits(&[3, 4, 5]), true, 2, 8);
        clauses.set_used(second, 3);
        clauses.set_glue(second, 1);
        assert_eq!(clauses.lits(first), lits(&[1, 2]));
        assert_eq!(clauses.lits(second), lits(&[3, 4, 5]));
        assert_eq!((clauses.id(second), clauses.glue(second), clauses.used(second)), (8, 1, 3));
        assert!(clauses.is_learned(second) && !clauses.is_learned(first));
    }

    #[test]
    fn compacting_drops_garbage() {
        let mut clauses = Clauses::default();
        let first = clauses.add(&lits(&[1, 2, 3]), false, 0, 1);
        let second = clauses.add(&lits(&[4, 5, 6, 7]), true, 2, 2);
        clauses.mark_garbage(first);
        clauses.shrink(second, 3);
        let mut keep = [second];
        clauses.compact(&mut keep);
        assert_eq!(clauses.lits(keep[0]), lits(&[4, 5, 6]));
        assert_eq!(clauses.words.len(), HEADER + 3);
    }
}
