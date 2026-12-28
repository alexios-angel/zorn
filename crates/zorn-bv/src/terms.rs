//! Circuits for terms.

use std::mem;

use zorn_sat::{Budget, Lit, Solver, Stop};
use zorn_term::{Bits, Op, SortKind, Term, Terms, Value};

use crate::circuits::{constant, not};
use crate::graph::{Gate, Graph, Wire};

/// The circuits of all terms that were asked for. Wide products and quotients are left open:
/// they are leaves, until [`Circuits::close_product`] says what they are.
#[derive(Clone, Default)]
pub struct Circuits {
    pub(crate) graph: Graph,
    /// For each term, one more than the place of its first bit in `wires`, or 0.
    places: Vec<u32>,
    wires: Vec<Wire>,
    /// Terms that aren't circuits, such as constants and function applications.
    new_leaves: Vec<Term>,
    /// For each gate, its variable in the SAT solver.
    pub(crate) lits: Vec<Option<Lit>>,
    /// Whether all products and quotients get their circuits at once.
    has_products: bool,
}

/// Narrower products have small circuits. Bitwuzla draws the line at the same width. Tests
/// have it much lower, because they can only try all values of narrow ones.
const OPEN_FROM: u32 = if cfg!(debug_assertions) { 3 } else { 33 };

/// Roughly what a gate takes, with its clauses.
const BYTES_PER_GATE: usize = 100;

impl Circuits {
    /// Circuits that leave nothing open.
    pub fn with_products() -> Circuits {
        Circuits { has_products: true, ..Circuits::default() }
    }

    /// Whether this term is a product or a quotient that is left open.
    pub fn is_open(&self, terms: &Terms, term: Term) -> bool {
        let is_value = |&arg: &Term| terms.op(arg) == Op::BvValue;
        let is_hard = match terms.op(term) {
            Op::BvMul => !terms.args(term).iter().any(is_value),
            Op::BvUdiv | Op::BvUrem => true,
            _ => return false,
        };
        is_hard && !self.has_products && terms.width(term) >= OPEN_FROM
    }

    /// Say what an open product or quotient is. Its arguments have circuits already.
    pub fn close_product(
        &mut self,
        terms: &Terms,
        solver: &mut Solver,
        term: Term,
        budget: &mut Budget,
    ) -> Result<(), Stop> {
        let gates = cost(terms, term);
        budget.spend(gates as u64, || terms.bytes() + self.bytes() + gates * BYTES_PER_GATE)?;
        let circuit = self.circuit(terms, term, terms.args(term));
        let leaf = self.wires(terms, term).expect("it was met").to_vec();
        for (left, right) in leaf.into_iter().zip(circuit) {
            let equal = self.graph.equal(&[left], &[right]);
            self.assert(solver, equal, None);
        }
        Ok(())
    }

    /// Roughly how many bytes the circuits take.
    pub fn bytes(&self) -> usize {
        self.graph.bytes()
            + (self.places.capacity() + self.wires.capacity()) * size_of::<u32>()
            + self.lits.capacity() * size_of::<Option<Lit>>()
    }

    /// The gates behind the wires.
    pub fn graph(&self) -> &Graph {
        &self.graph
    }

    /// The bits of a term, the lowest first, if it has a circuit.
    pub fn wires(&self, terms: &Terms, term: Term) -> Option<&[Wire]> {
        let place = self.places.get(term.index()).copied().unwrap_or(0).checked_sub(1)? as usize;
        Some(&self.wires[place..place + num_wires(terms, term)])
    }

    /// The leaves that were met since the last call: terms that can have any value
    /// as far as the circuits know.
    pub fn take_leaves(&mut self) -> Vec<Term> {
        mem::take(&mut self.new_leaves)
    }

    /// Build the circuit of a formula.
    pub fn formula(
        &mut self,
        terms: &Terms,
        formula: Term,
        budget: &mut Budget,
    ) -> Result<Wire, Stop> {
        assert!(terms.is_bool(formula));
        self.build(terms, formula, budget)?;
        Ok(self.wires(terms, formula).expect("it was just built")[0])
    }

    /// Build the circuit of a formula or a bit-vector, and of all its parts.
    pub fn build(&mut self, terms: &Terms, root: Term, budget: &mut Budget) -> Result<(), Stop> {
        self.places.resize(terms.len().max(self.places.len()), 0);
        let mut open = vec![root];
        while let Some(&term) = open.last() {
            if self.places[term.index()] != 0 {
                open.pop();
                continue;
            }
            let before = open.len();
            let is_missing = |part: &Term| self.places[part.index()] == 0;
            open.extend(self.parts(terms, term).into_iter().filter(is_missing));
            if open.len() == before {
                let gates = cost(terms, term);
                let bytes = || terms.bytes() + self.bytes() + gates * BYTES_PER_GATE;
                budget.spend(gates as u64, bytes)?;
                let wires = self.apply(terms, term);
                assert_eq!(wires.len(), num_wires(terms, term));
                let place = self.wires.len() + 1;
                self.places[term.index()] = u32::try_from(place).expect("at most 2^32 bits");
                self.wires.extend(wires);
                open.pop();
            }
        }
        Ok(())
    }

    /// The bits of a term whose parts have circuits.
    fn apply(&mut self, terms: &Terms, term: Term) -> Vec<Wire> {
        if self.is_open(terms, term) || is_leaf(terms, term) {
            self.new_leaves.push(term);
            return (0..num_wires(terms, term)).map(|_| self.graph.input()).collect();
        }
        self.circuit(terms, term, &parts(terms, term))
    }

    /// The terms whose bits go into the circuit of this one, if it isn't left open.
    fn parts(&self, terms: &Terms, term: Term) -> Vec<Term> {
        if self.is_open(terms, term) { Vec::new() } else { parts(terms, term) }
    }

    /// Build the circuit of a term from those of its parts.
    fn circuit(&mut self, terms: &Terms, term: Term, parts: &[Term]) -> Vec<Wire> {
        let parts: Vec<Vec<Wire>> = parts
            .iter()
            .map(|&part| self.wires(terms, part).expect("parts come first").to_vec())
            .collect();
        let (graph, bits) = (&mut self.graph, |index: usize| &parts[index][..]);
        let bit = |index: usize| parts[index][0];
        match terms.op(term) {
            Op::True => vec![Wire::TRUE],
            Op::False => vec![Wire::FALSE],
            Op::BvValue => constant(&terms.bits_of(term).expect("a value")),
            Op::Not | Op::BvNot => not(bits(0)),
            Op::And => {
                vec![(0..parts.len()).fold(Wire::TRUE, |all, index| graph.and(all, bit(index)))]
            }
            Op::Eq => vec![graph.equal(bits(0), bits(1))],
            Op::Ite => graph.choose(bit(0), bits(1), bits(2)),
            Op::BvAnd => bits(0).iter().zip(bits(1)).map(|(&a, &b)| graph.and(a, b)).collect(),
            Op::BvXor => bits(0).iter().zip(bits(1)).map(|(&a, &b)| graph.xor(a, b)).collect(),
            Op::BvAdd if terms.difference(term).is_some() => graph.subtract(bits(0), bits(1)),
            Op::BvAdd => graph.add(bits(0), bits(1), Wire::FALSE),
            Op::BvMul => graph.multiply(bits(0), bits(1)),
            Op::BvUdiv => graph.divide(bits(0), bits(1)).0,
            Op::BvUrem => graph.divide(bits(0), bits(1)).1,
            Op::BvShl => graph.shift_left(bits(0), bits(1)),
            Op::BvLshr => graph.shift_right(bits(0), bits(1), Wire::FALSE),
            Op::BvAshr => graph.shift_right(bits(0), bits(1), *bits(0).last().expect("a sign")),
            Op::Concat => [bits(1), bits(0)].concat(),
            Op::Extract => {
                bits(0)[terms.param(term, 1) as usize..=terms.param(term, 0) as usize].to_vec()
            }
            Op::SignExtend => {
                let mut extended = bits(0).to_vec();
                extended.resize(num_wires(terms, term), *bits(0).last().expect("a sign"));
                extended
            }
            Op::BvUlt => vec![graph.less(bits(0), bits(1))],
            Op::BvSlt => vec![graph.less_signed(bits(0), bits(1))],
            op => unreachable!("{} is rewritten before", op.name()),
        }
    }

    /// The value of a term in the model that the SAT solver just found. Bits that no
    /// question asked for are false.
    pub fn value(&self, terms: &Terms, term: Term, solver: &Solver) -> Option<Value> {
        let wires = self.wires(terms, term)?;
        let is_true = |&wire: &Wire| {
            let value = match self.graph.gate(wire) {
                Gate::False => Some(false),
                _ => self.lit(wire).and_then(|lit| solver.value(lit)),
            };
            // The literal of a wire has its sign already.
            value.unwrap_or(false) != (wire == Wire::TRUE)
        };
        let bits: Vec<bool> = wires.iter().map(is_true).collect();
        Some(if terms.is_bool(term) {
            Value::Bool(bits[0])
        } else {
            Value::Bits(Bits::from_bits(&bits))
        })
    }
}

/// How many bits a formula or a bit-vector has.
fn num_wires(terms: &Terms, term: Term) -> usize {
    if terms.is_bool(term) { 1 } else { terms.width(term) as usize }
}

/// Whether a term is a new bit-vector or truth value for the circuits.
fn is_leaf(terms: &Terms, term: Term) -> bool {
    match terms.op(term) {
        Op::Apply | Op::Select | Op::ArrayDiff | Op::Le | Op::Lt | Op::Forall => true,
        Op::Eq => {
            let sort = terms.sort(terms.args(term)[0]);
            !matches!(terms.sort_kind(sort), SortKind::Bool | SortKind::BitVec(_))
        }
        _ => false,
    }
}

/// The terms whose bits go into the circuit of this one.
fn parts(terms: &Terms, term: Term) -> Vec<Term> {
    match terms.op(term) {
        _ if is_leaf(terms, term) => Vec::new(),
        Op::BvAdd => match terms.difference(term) {
            Some((a, b)) => vec![a, b],
            None => terms.args(term).to_vec(),
        },
        _ => terms.args(term).to_vec(),
    }
}

/// Roughly how many gates the circuit of a term has, without those of its parts.
fn cost(terms: &Terms, term: Term) -> usize {
    let widest = terms.args(term).iter().map(|&arg| match *terms.sort_kind(terms.sort(arg)) {
        SortKind::BitVec(width) => width as usize,
        _ => 1,
    });
    let width = widest.max().unwrap_or(1);
    match terms.op(term) {
        Op::BvMul => {
            let is_value = terms.op(terms.args(term)[1]) == Op::BvValue;
            width.saturating_mul(if is_value { 3 } else { width * 2 })
        }
        Op::BvUdiv | Op::BvUrem => width.saturating_mul(width * 2),
        Op::BvShl | Op::BvLshr | Op::BvAshr => width * (width.ilog2() as usize + 1),
        _ => width * terms.args(term).len() + 1,
    }
}
