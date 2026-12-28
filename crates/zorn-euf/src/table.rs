//! Finding the nodes that apply a function to equal arguments.

use std::hash::Hasher;

use hashbrown::HashTable;
use hashbrown::hash_table::Entry as Slot;
use rustc_hash::FxHasher;

use crate::classes::{Entry, Node};

/// What a node applies to its arguments.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Label {
    /// Nothing is known about the node but its name.
    Opaque,
    /// An equation between its two arguments, in any order.
    Equation,
    /// The declared function with this number.
    Function(u32),
}

/// One node for each function with the classes of its arguments.
#[derive(Clone, Default)]
pub(crate) struct Table {
    nodes: HashTable<Node>,
}

impl Table {
    /// Put the node into the table, or return the node that has its place. The node
    /// itself may be there already.
    pub(crate) fn enter(&mut self, entries: &[Entry], node: Node) -> Option<Node> {
        let slot = self.nodes.entry(
            hash(entries, node),
            |&other| matches(entries, node, other),
            |&other| hash(entries, other),
        );
        match slot {
            Slot::Occupied(slot) => Some(*slot.get()),
            Slot::Vacant(slot) => {
                slot.insert(node);
                None
            }
        }
    }

    /// Take the node out. Returns whether it was there.
    pub(crate) fn leave(&mut self, entries: &[Entry], node: Node) -> bool {
        match self.nodes.find_entry(hash(entries, node), |&other| other == node) {
            Ok(slot) => {
                slot.remove();
                true
            }
            Err(_) => false,
        }
    }
}

/// The classes of the arguments. Those of an equation are sorted.
fn classes(entries: &[Entry], node: Node) -> impl Iterator<Item = Node> {
    let Entry { label, args, .. } = &entries[node as usize];
    let class = |place: usize| entries[args[place] as usize].class;
    let is_swapped = *label == Label::Equation && class(0) > class(1);
    (0..args.len()).map(move |place| class(if is_swapped { 1 - place } else { place }))
}

fn matches(entries: &[Entry], a: Node, b: Node) -> bool {
    a == b
        || entries[a as usize].label == entries[b as usize].label
            && classes(entries, a).eq(classes(entries, b))
}

fn hash(entries: &[Entry], node: Node) -> u64 {
    let mut hasher = FxHasher::default();
    hasher.write_u32(match entries[node as usize].label {
        Label::Opaque => unreachable!("only applications enter the table"),
        Label::Equation => u32::MAX,
        Label::Function(function) => function,
    });
    classes(entries, node).for_each(|class| hasher.write_u32(class));
    hasher.finish()
}
