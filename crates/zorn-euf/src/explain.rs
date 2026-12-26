//! Which literals make two terms equal.
//!
//! Each class is a tree, whose edges are the reasons for which it grew. The path
//! between two members holds everything that made them equal. It never changes while
//! the class grows, so a question about an earlier moment has the same answer later.

use std::mem;

use zorn_sat::Lit;

use crate::classes::{Congruence, Node};

/// Why two nodes were joined.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Why {
    /// This literal is true. The nodes are its formula and that formula's value, or the
    /// two sides if it says that they are equal.
    Literal(Lit),
    /// The same function, with equal arguments. If `swapped`, an equation has the
    /// sides of the other one in the other order.
    Congruence { swapped: bool },
    /// One node is true, and the other is an equation between equal sides.
    SameSides,
}

/// A step towards the root of the tree.
#[derive(Clone, Copy)]
pub(crate) struct Edge {
    to: Node,
    why: Why,
}

impl Congruence {
    /// Join two trees by an edge from `a` to `b`. The path from `a` to its root turns
    /// around, so that `a` becomes the root of its tree first.
    pub(crate) fn connect(&mut self, a: Node, b: Node, why: Why) {
        let (mut node, mut edge) = (a, Edge { to: b, why });
        while let Some(old) = self.edges[node as usize].replace(edge) {
            edge = Edge { to: node, why: old.why };
            node = old.to;
        }
    }

    /// Remove the edge between two nodes. It may have been turned around since.
    pub(crate) fn disconnect(&mut self, a: Node, b: Node) {
        let is_forward = self.edges[a as usize].is_some_and(|edge| edge.to == b);
        let start = if is_forward { a } else { b };
        debug_assert!(self.edges[start as usize].is_some_and(|edge| edge.to == a || edge.to == b));
        self.edges[start as usize] = None;
    }

    /// The literals that make two members of a class equal.
    pub(crate) fn why_equal(&mut self, a: Node, b: Node) -> Vec<Lit> {
        self.stamps[0] += 1;
        let explained = self.stamps[0];
        let mut lits = Vec::new();
        let mut open = vec![(a, b)];
        while let Some((a, b)) = open.pop() {
            let meeting = self.meeting(a, b);
            for start in [a, b] {
                let mut node = start;
                while node != meeting {
                    let edge = self.edges[node as usize].expect("both are in one tree");
                    // An edge can be on several paths, and one reason is enough.
                    if mem::replace(&mut self.marks[node as usize][0], explained) != explained {
                        self.explain_edge(node, edge, &mut lits, &mut open);
                    }
                    node = edge.to;
                }
            }
        }
        lits
    }

    fn explain_edge(
        &self,
        node: Node,
        Edge { to, why }: Edge,
        lits: &mut Vec<Lit>,
        open: &mut Vec<(Node, Node)>,
    ) {
        let args = |node: Node| self.entries[node as usize].args.iter().copied();
        match why {
            Why::Literal(lit) => lits.push(lit),
            Why::Congruence { swapped: false } => open.extend(args(node).zip(args(to))),
            Why::Congruence { swapped: true } => open.extend(args(node).zip(args(to).rev())),
            Why::SameSides => {
                let equation = if args(node).len() == 2 { node } else { to };
                let sides = &self.entries[equation as usize].args;
                open.push((sides[0], sides[1]));
            }
        }
    }

    /// The node where the paths from `a` and `b` to the root meet.
    fn meeting(&mut self, a: Node, b: Node) -> Node {
        if a == b {
            return a;
        }
        self.stamps[1] += 1;
        let on_path = self.stamps[1];
        let mut node = a;
        self.marks[node as usize][1] = on_path;
        while let Some(edge) = self.edges[node as usize] {
            node = edge.to;
            self.marks[node as usize][1] = on_path;
        }
        let mut node = b;
        while self.marks[node as usize][1] != on_path {
            node = self.edges[node as usize].expect("both are in one tree").to;
        }
        node
    }
}
