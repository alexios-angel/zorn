//! Gates, each one stored once and simplified while it is built.

use std::hash::{Hash, Hasher};
use std::ops::Not;

use hashbrown::HashTable;
use hashbrown::hash_table::Entry;
use rustc_hash::FxHasher;

/// One bit: what a gate puts out, or its negation.
///
/// Stored as `2 * gate + negated`, so negating a wire costs nothing.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Wire(u32);

impl Wire {
    /// The bit that is always false.
    pub const FALSE: Wire = Wire(0);
    /// The bit that is always true.
    pub const TRUE: Wire = Wire(1);

    /// The number of the gate, for use as an index.
    pub fn gate(self) -> usize {
        (self.0 >> 1) as usize
    }

    /// Whether the wire is the negation of what the gate puts out.
    pub fn is_negated(self) -> bool {
        self.0 & 1 == 1
    }

    /// The wire without a negation.
    fn positive(self) -> Wire {
        Wire(self.0 & !1)
    }

    /// Negate the wire if the condition holds.
    pub(crate) fn negate_if(self, condition: bool) -> Wire {
        Wire(self.0 ^ u32::from(condition))
    }
}

impl Not for Wire {
    type Output = Wire;

    fn not(self) -> Wire {
        Wire(self.0 ^ 1)
    }
}

impl From<bool> for Wire {
    fn from(value: bool) -> Wire {
        Wire::FALSE.negate_if(value)
    }
}

/// What a gate computes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Gate {
    /// The gate with the number 0: always false.
    False,
    /// A bit that nothing is known about.
    Input,
    /// Both are true.
    And(Wire, Wire),
    /// The two differ. Neither is negated.
    Xor(Wire, Wire),
    /// If the first, then the second, else the third. The first two aren't negated.
    Ite(Wire, Wire, Wire),
}

/// The gates of all circuits so far. A gate only uses gates with lower numbers.
#[derive(Clone)]
pub struct Graph {
    gates: Vec<Gate>,
    /// For each gate, how many others use it. It stops counting at 255.
    uses: Vec<u8>,
    table: HashTable<u32>,
}

/// What a conjunction can be replaced by.
#[derive(Clone)]
enum Step {
    Is(Wire),
    And(Wire, Wire),
    NotIte(Wire, Wire, Wire),
}

impl Default for Graph {
    fn default() -> Graph {
        Graph { gates: vec![Gate::False], uses: vec![0], table: HashTable::new() }
    }
}

impl Graph {
    /// How many gates there are.
    pub fn num_gates(&self) -> usize {
        self.gates.len()
    }

    /// Roughly how many bytes the graph takes.
    pub fn bytes(&self) -> usize {
        self.gates.capacity() * (size_of::<Gate>() + 1) + self.table.capacity() * 5
    }

    /// What the gate behind this wire computes.
    pub fn gate(&self, wire: Wire) -> Gate {
        self.gates[wire.gate()]
    }

    /// Whether exactly one other gate uses this one.
    pub fn is_used_once(&self, wire: Wire) -> bool {
        self.uses[wire.gate()] == 1
    }

    /// A new bit that nothing is known about.
    pub fn input(&mut self) -> Wire {
        self.push(Gate::Input)
    }

    fn push(&mut self, gate: Gate) -> Wire {
        let number = self.gates.len();
        assert!(number < 1 << 31, "a graph holds at most 2^31 gates");
        self.gates.push(gate);
        self.uses.push(0);
        Wire((number as u32) << 1)
    }

    fn store(&mut self, gate: Gate) -> Wire {
        let gates = &self.gates;
        let rehash = |&other: &u32| hash(gates[other as usize]);
        match self.table.entry(hash(gate), |&other| gates[other as usize] == gate, rehash) {
            Entry::Occupied(entry) => Wire(entry.get() << 1),
            Entry::Vacant(entry) => {
                entry.insert(gates.len() as u32);
                for input in gate.inputs() {
                    let uses = &mut self.uses[input.gate()];
                    *uses = uses.saturating_add(1);
                }
                self.push(gate)
            }
        }
    }

    /// Both are true.
    ///
    /// The rules look two gates deep, and never add more gates than they replace
    /// (Brummayer and Biere, "Local Two-Level And-Inverter Graph Minimization
    /// without Blowup", MEMICS 2006).
    pub fn and(&mut self, mut a: Wire, mut b: Wire) -> Wire {
        loop {
            match self.simplify_and(a, b) {
                Some(Step::Is(wire)) => return wire,
                Some(Step::And(c, d)) => (a, b) = (c, d),
                Some(Step::NotIte(condition, then, other)) => {
                    return !self.ite(condition, then, other);
                }
                None => return self.store(Gate::And(a.min(b), a.max(b))),
            }
        }
    }

    fn simplify_and(&self, a: Wire, b: Wire) -> Option<Step> {
        if a == Wire::FALSE || b == Wire::FALSE || a == !b {
            return Some(Step::Is(Wire::FALSE));
        }
        if a == Wire::TRUE || a == b {
            return Some(Step::Is(b));
        }
        if b == Wire::TRUE {
            return Some(Step::Is(a));
        }
        self.look_into(a, b)
            .or_else(|| self.look_into(b, a))
            .or_else(|| self.look_into_both(a, b))
            .or_else(|| self.look_into_both(b, a))
    }

    /// Rules for a conjunction of a conjunction `a`, which may be negated, and `b`.
    fn look_into(&self, a: Wire, b: Wire) -> Option<Step> {
        let Gate::And(c, d) = self.gate(a) else { return None };
        match a.is_negated() {
            _ if b == !c || b == !d => Some(Step::Is(if a.is_negated() { b } else { Wire::FALSE })),
            false if b == c || b == d => Some(Step::Is(a)),
            true if b == c => Some(Step::And(!d, b)),
            true if b == d => Some(Step::And(!c, b)),
            _ => None,
        }
    }

    /// Rules for two conjunctions, each of which may be negated.
    fn look_into_both(&self, a: Wire, b: Wire) -> Option<Step> {
        let (Gate::And(a0, a1), Gate::And(b0, b1)) = (self.gate(a), self.gate(b)) else {
            return None;
        };
        let mut pairs =
            [(a0, a1, b0, b1), (a0, a1, b1, b0), (a1, a0, b0, b1), (a1, a0, b1, b0)].into_iter();
        match (a.is_negated(), b.is_negated()) {
            (false, false) => pairs.find_map(|(x, _, y, other)| match () {
                _ if x == !y => Some(Step::Is(Wire::FALSE)),
                _ if x == y => Some(Step::And(a, other)),
                _ => None,
            }),
            (true, false) => pairs.find_map(|(x, other, y, _)| match () {
                _ if x == !y => Some(Step::Is(b)),
                _ if x == y => Some(Step::And(!other, b)),
                _ => None,
            }),
            // The caller tries the other order too.
            (false, true) => None,
            (true, true) => pairs.find_map(|(x, y, u, v)| match () {
                _ if x == u && y == !v => Some(Step::Is(!x)),
                _ if x == !u => Some(Step::NotIte(x, y, v)),
                _ => None,
            }),
        }
    }

    /// At least one is true.
    pub fn or(&mut self, a: Wire, b: Wire) -> Wire {
        !self.and(!a, !b)
    }

    /// The two differ.
    pub fn xor(&mut self, a: Wire, b: Wire) -> Wire {
        let negated = a.is_negated() != b.is_negated();
        let (a, b) = (a.positive(), b.positive());
        let same = match (self.gate(a), self.gate(b)) {
            _ if a == b => Some(Wire::FALSE),
            (Gate::False, _) => Some(b),
            (_, Gate::False) => Some(a),
            // `(x ^ y) ^ y` is `x`.
            (Gate::Xor(x, y), _) if y == b => Some(x),
            (Gate::Xor(x, y), _) if x == b => Some(y),
            (_, Gate::Xor(x, y)) if y == a => Some(x),
            (_, Gate::Xor(x, y)) if x == a => Some(y),
            _ => None,
        };
        same.unwrap_or_else(|| self.store(Gate::Xor(a.min(b), a.max(b)))).negate_if(negated)
    }

    /// If the condition holds `then`, else `other`.
    pub fn ite(&mut self, condition: Wire, then: Wire, other: Wire) -> Wire {
        if condition.is_negated() {
            return self.ite(!condition, other, then);
        }
        match () {
            _ if condition == Wire::FALSE || then == other => other,
            _ if then == !other => !self.xor(condition, then),
            _ if then == condition || then == Wire::TRUE => self.or(condition, other),
            _ if then == !condition || then == Wire::FALSE => self.and(!condition, other),
            _ if other == condition || other == Wire::FALSE => self.and(condition, then),
            _ if other == !condition || other == Wire::TRUE => self.or(!condition, then),
            _ => {
                let negated = then.is_negated();
                let (then, other) = (then.negate_if(negated), other.negate_if(negated));
                self.store(Gate::Ite(condition, then, other)).negate_if(negated)
            }
        }
    }
}

impl Gate {
    /// The wires that go into the gate.
    pub fn inputs(self) -> impl Iterator<Item = Wire> {
        let (inputs, count) = match self {
            Gate::False | Gate::Input => ([Wire::FALSE; 3], 0),
            Gate::And(a, b) | Gate::Xor(a, b) => ([a, b, Wire::FALSE], 2),
            Gate::Ite(condition, then, other) => ([condition, then, other], 3),
        };
        inputs.into_iter().take(count)
    }
}

fn hash(gate: Gate) -> u64 {
    let mut hasher = FxHasher::default();
    gate.hash(&mut hasher);
    hasher.finish()
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    impl Graph {
        /// The value of every gate, when the inputs have these values in order.
        pub(crate) fn simulate(&self, inputs: impl IntoIterator<Item = bool>) -> Vec<bool> {
            let mut inputs = inputs.into_iter();
            let mut values: Vec<bool> = Vec::with_capacity(self.num_gates());
            for &gate in &self.gates {
                let value = |wire: Wire| values[wire.gate()] != wire.is_negated();
                let result = match gate {
                    Gate::False => false,
                    Gate::Input => inputs.next().expect("a value for each input"),
                    Gate::And(a, b) => value(a) && value(b),
                    Gate::Xor(a, b) => value(a) != value(b),
                    Gate::Ite(condition, then, other) => {
                        value(if value(condition) { then } else { other })
                    }
                };
                values.push(result);
            }
            values
        }
    }

    /// Every way to join two gates over three inputs, for all values of the inputs.
    #[test]
    fn simplified_gates_compute_the_same() {
        let mut graph = Graph::default();
        let inputs = [graph.input(), graph.input(), graph.input()];
        let is_true = |wire: Wire, values: &[bool]| values[wire.gate()] != wire.is_negated();
        // Each wire is kept with what it should be for the eight inputs, as a mask.
        let mut wires: Vec<(Wire, u8)> =
            vec![(Wire::FALSE, 0), (inputs[0], 0xaa), (inputs[1], 0xcc), (inputs[2], 0xf0)];
        for round in 0..2 {
            let signed: Vec<(Wire, u8)> =
                wires.iter().flat_map(|&(wire, mask)| [(wire, mask), (!wire, !mask)]).collect();
            for &(a, a_mask) in &signed {
                for &(b, b_mask) in &signed {
                    wires.push((graph.and(a, b), a_mask & b_mask));
                    wires.push((graph.xor(a, b), a_mask ^ b_mask));
                    if round == 0 {
                        for &(c, c_mask) in &signed {
                            let mask = a_mask & b_mask | !a_mask & c_mask;
                            wires.push((graph.ite(a, b, c), mask));
                        }
                    }
                }
            }
            wires.sort_unstable();
            wires.dedup();
        }
        for row in 0..8 {
            let values = graph.simulate((0..3).map(|input| row >> input & 1 == 1));
            for &(wire, mask) in &wires {
                assert_eq!(is_true(wire, &values), mask >> row & 1 == 1, "{:?}", graph.gate(wire));
            }
        }
    }

    #[test]
    fn known_gates_are_found_again() {
        let mut graph = Graph::default();
        let (a, b, c) = (graph.input(), graph.input(), graph.input());
        let both = graph.and(a, b);
        assert_eq!(graph.and(b, a), both);
        // Written with `and` alone, this is still a choice, and this a difference.
        let (then, other) = (graph.and(a, b), graph.and(!a, c));
        let choice = graph.ite(a, b, c);
        assert_eq!(graph.or(then, other), choice);
        let (only_a, only_b) = (graph.and(a, !b), graph.and(!a, b));
        let differ = graph.xor(a, b);
        assert_eq!(graph.or(only_a, only_b), differ);
        // A gate over `a`, `b` and the conjunction of both adds nothing.
        let before = graph.num_gates();
        assert_eq!(graph.and(both, a), both);
        assert_eq!(graph.and(!both, a), only_a);
        assert_eq!(graph.xor(differ, b), a);
        assert_eq!(graph.num_gates(), before);
    }
}
