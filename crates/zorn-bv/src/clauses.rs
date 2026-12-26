//! Clauses for gates (Tseitin, "On the Complexity of Derivation in Propositional
//! Calculus", 1968).

use zorn_sat::{Lit, Solver, Var};

use crate::graph::{Gate, Wire};
use crate::terms::Circuits;

impl Circuits {
    /// The literal of a wire, if it has one yet.
    pub fn lit(&self, wire: Wire) -> Option<Lit> {
        let lit = self.lits.get(wire.gate()).copied().flatten()?;
        Some(if wire.is_negated() { !lit } else { lit })
    }

    /// The literal of a wire. Adds the clauses that say what it means, for its gate
    /// and for all gates below that have none yet.
    pub fn literal(&mut self, solver: &mut Solver, wire: Wire) -> Lit {
        self.lits.resize(self.graph.num_gates().max(self.lits.len()), None);
        let mut open = vec![wire];
        while let Some(&next) = open.last() {
            if self.lits[next.gate()].is_some() {
                open.pop();
                continue;
            }
            let inputs = self.inputs(next);
            let before = open.len();
            open.extend(inputs.iter().filter(|input| self.lits[input.gate()].is_none()));
            if open.len() == before {
                self.define(solver, next, &inputs);
                open.pop();
            }
        }
        self.lit(wire).expect("it was just defined")
    }

    /// The wires that the clauses of a gate mention. A conjunction that only this
    /// conjunction uses becomes a part of it, so that it needs no variable.
    fn inputs(&self, wire: Wire) -> Vec<Wire> {
        let gate = self.graph.gate(wire);
        if !matches!(gate, Gate::And(..)) {
            return gate.inputs().collect();
        }
        let mut inputs = Vec::new();
        let mut open: Vec<Wire> = gate.inputs().collect();
        while let Some(input) = open.pop() {
            match self.graph.gate(input) {
                Gate::And(a, b) if self.is_part(input) => open.extend([a, b]),
                _ => inputs.push(input),
            }
        }
        inputs
    }

    /// Whether a conjunction inside another one can do without a literal.
    fn is_part(&self, input: Wire) -> bool {
        !input.is_negated() && self.graph.is_used_once(input) && self.lit(input).is_none()
    }

    /// Give the gate a variable, and say what it means.
    fn define(&mut self, solver: &mut Solver, wire: Wire, inputs: &[Wire]) {
        let gate = solver.new_var().positive();
        self.lits[wire.gate()] = Some(gate);
        let lits: Vec<Lit> =
            inputs.iter().map(|&input| self.lit(input).expect("inputs come first")).collect();
        match (self.graph.gate(wire), &lits[..]) {
            (Gate::False, _) => {
                solver.add_clause(&[!gate]);
            }
            (Gate::Input, _) => {}
            (Gate::And(..), lits) => {
                lits.iter().for_each(|&lit| _ = solver.add_clause(&[!gate, lit]));
                let mut all: Vec<Lit> = lits.iter().map(|&lit| !lit).collect();
                all.push(gate);
                solver.add_clause(&all);
            }
            (Gate::Xor(..), &[a, b]) => {
                for clause in [[!gate, a, b], [!gate, !a, !b], [gate, !a, b], [gate, a, !b]] {
                    solver.add_clause(&clause);
                }
            }
            (Gate::Ite(..), &[condition, then, other]) => {
                for clause in [
                    [!condition, !then, gate],
                    [!condition, then, !gate],
                    [condition, !other, gate],
                    [condition, other, !gate],
                    // These two follow from the others, and imply more.
                    [!then, !other, gate],
                    [then, other, !gate],
                ] {
                    solver.add_clause(&clause);
                }
            }
            _ => unreachable!("a gate has as many literals as inputs"),
        }
    }

    /// Say that a wire is true, or that it follows from `condition`.
    pub fn assert(&mut self, solver: &mut Solver, wire: Wire, condition: Option<Lit>) {
        self.lits.resize(self.graph.num_gates().max(self.lits.len()), None);
        let mut open = vec![wire];
        while let Some(wire) = open.pop() {
            if wire == Wire::TRUE {
                continue;
            }
            let mut clause: Vec<Lit> = condition.iter().map(|&lit| !lit).collect();
            match self.graph.gate(wire) {
                Gate::And(a, b) if !wire.is_negated() => {
                    open.extend([b, a]);
                    continue;
                }
                Gate::And(..) => {
                    for input in self.inputs(wire) {
                        clause.push(!self.literal(solver, input));
                    }
                }
                Gate::False => {}
                _ => clause.push(self.literal(solver, wire)),
            }
            solver.add_clause(&clause);
        }
    }

    /// Visit the variables that the values of these wires depend on. `is_new` is
    /// asked for each gate, and returns true at most once for each.
    pub fn visit_vars(
        &self,
        wires: &[Wire],
        mut is_new: impl FnMut(usize) -> bool,
        mut visit: impl FnMut(Var),
    ) {
        let mut open: Vec<Wire> = wires.to_vec();
        while let Some(wire) = open.pop() {
            if is_new(wire.gate()) {
                if let Some(lit) = self.lit(wire) {
                    visit(lit.var());
                }
                open.extend(self.graph.gate(wire).inputs());
            }
        }
    }
}
