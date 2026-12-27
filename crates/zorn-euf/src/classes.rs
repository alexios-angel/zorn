//! Classes of equal terms, and how they are joined and taken apart.

use std::mem;

use zorn_sat::{Budget, Halt, Lit, Theory, Var};
use zorn_term::{Op, Term, Terms};

use crate::explain::{Edge, Why};
use crate::table::{Label, Table};

/// A term, as this crate numbers them.
pub(crate) type Node = u32;

/// The nodes of the terms `true` and `false`.
const TRUE: Node = 0;
const FALSE: Node = 1;
const NONE: Node = Node::MAX;

pub(crate) struct Entry {
    /// The class that the node is in, named by one of its members.
    pub(crate) class: Node,
    /// The members of a class form a ring.
    next: Node,
    /// How many members the class with this name has.
    size: u32,
    pub(crate) label: Label,
    pub(crate) args: Box<[Node]>,
    /// The literal of a formula.
    lit: Option<Lit>,
    /// The next node with a literal of the same variable.
    same_var: Node,
}

/// What is needed to take a join apart again.
struct Join {
    from: Node,
    into: Node,
    /// The nodes that the join was made for.
    edge: (Node, Node),
    /// How many users `into` had before.
    users: usize,
    /// Where the nodes start in `moved` that left the table, and those that entered.
    left: usize,
    entered: usize,
}

/// How much had happened when a decision level began.
struct Level {
    joins: usize,
    causes: usize,
}

/// Which node implied a literal. The literal may also have come from outside.
const FROM_OUTSIDE: Node = NONE - 1;

/// Classes of equal terms.
pub struct Congruence {
    pub(crate) entries: Vec<Entry>,
    /// For each term, its node or `NONE`.
    nodes: Vec<Node>,
    /// For each class, the nodes that have a member as an argument.
    users: Vec<Vec<Node>>,
    table: Table,
    pub(crate) edges: Vec<Option<Edge>>,
    /// Two marks for each node that [`Congruence::why_equal`] needs.
    pub(crate) marks: Vec<[u32; 2]>,
    pub(crate) stamps: [u32; 2],

    /// For each variable, the first node that has its literal.
    first_with_var: Vec<Node>,
    /// For each variable that has a value, the node that implied it.
    causes: Vec<Node>,
    caused: Vec<Var>,
    /// Literals that followed when nobody asked.
    late: Vec<Lit>,

    pending: Vec<(Node, Node, Why)>,
    joins: Vec<Join>,
    moved: Vec<Node>,
    levels: Vec<Level>,
}

impl Default for Congruence {
    fn default() -> Congruence {
        let mut congruence = Congruence {
            entries: Vec::new(),
            nodes: Vec::new(),
            users: Vec::new(),
            table: Table::default(),
            edges: Vec::new(),
            marks: Vec::new(),
            stamps: [0; 2],
            first_with_var: Vec::new(),
            causes: Vec::new(),
            caused: Vec::new(),
            late: Vec::new(),
            pending: Vec::new(),
            joins: Vec::new(),
            moved: Vec::new(),
            levels: Vec::new(),
        };
        congruence.push(Label::Opaque, [].into());
        congruence.push(Label::Opaque, [].into());
        congruence
    }
}

impl Congruence {
    /// Roughly how many bytes the tables take.
    pub fn bytes(&self) -> usize {
        // An entry has about two arguments and two users.
        self.entries.capacity() * (size_of::<Entry>() + 80)
            + (self.nodes.capacity() + self.first_with_var.capacity() * 2) * size_of::<Node>()
    }

    /// Whether the term was added.
    pub fn contains(&self, term: Term) -> bool {
        self.nodes.get(term.index()).is_some_and(|&node| node != NONE)
    }

    /// Add a function application or an equation, whose arguments were added before.
    pub fn add(&mut self, terms: &Terms, term: Term) {
        let label = match terms.function(term) {
            Some(_) => Label::Function(terms.param(term, 0)),
            None => {
                assert_eq!(terms.op(term), Op::Eq);
                Label::Equation
            }
        };
        let args = terms.args(term).iter().map(|&arg| self.node(arg)).collect();
        self.add_node(term, label, args);
    }

    /// Add a term of which the classes only know its name.
    pub fn add_opaque(&mut self, terms: &Terms, term: Term) {
        match terms.op(term) {
            Op::True => self.set_node(term, TRUE),
            Op::False => self.set_node(term, FALSE),
            _ => self.add_node(term, Label::Opaque, [].into()),
        }
    }

    fn add_node(&mut self, term: Term, label: Label, args: Box<[Node]>) {
        assert!(self.levels.is_empty(), "terms are only added on level 0");
        if self.contains(term) {
            return;
        }
        let node = self.push(label, args);
        self.set_node(term, node);
        if label == Label::Opaque {
            return;
        }
        for index in 0..self.entries[node as usize].args.len() {
            let class = self.class_of(self.entries[node as usize].args[index]);
            self.users[class as usize].push(node);
        }
        // Nothing uses the node yet, so nothing else can follow from this.
        if let Some((other, why)) = self.enter_table(node) {
            let implied = &mut Vec::new();
            self.join(node, other, why, implied).expect("a new term contradicts nothing");
            debug_assert!(implied.is_empty());
        }
    }

    fn push(&mut self, label: Label, args: Box<[Node]>) -> Node {
        let node = self.entries.len() as Node;
        self.entries.push(Entry {
            class: node,
            next: node,
            size: 1,
            label,
            args,
            lit: None,
            same_var: NONE,
        });
        self.users.push(Vec::new());
        self.edges.push(None);
        self.marks.push([0; 2]);
        node
    }

    fn set_node(&mut self, term: Term, node: Node) {
        self.nodes.resize(self.nodes.len().max(term.index() + 1), NONE);
        self.nodes[term.index()] = node;
    }

    fn node(&self, term: Term) -> Node {
        assert!(self.contains(term), "the term wasn't added");
        self.nodes[term.index()]
    }

    /// Say which literal a formula has. The search has to observe its variable after
    /// this, so that a value that it already has is heard.
    pub fn bind(&mut self, term: Term, lit: Lit) {
        assert!(self.levels.is_empty(), "literals are only added on level 0");
        let (node, var) = (self.node(term), lit.var().index());
        if node == TRUE || node == FALSE || self.entries[node as usize].lit.is_some() {
            return;
        }
        self.first_with_var.resize(self.first_with_var.len().max(var + 1), NONE);
        self.causes.resize(self.first_with_var.len(), NONE);
        let before = mem::replace(&mut self.first_with_var[var], node);
        let entry = &mut self.entries[node as usize];
        (entry.lit, entry.same_var) = (Some(lit), before);
        if let Some(value) = self.truth(self.class_of(node)) {
            let mut late = mem::take(&mut self.late);
            self.imply(node, value, &mut late);
            self.late = late;
        }
    }

    /// The number of the term's class. Terms are equal in the current state if they
    /// have the same one.
    pub fn class(&self, term: Term) -> Option<u32> {
        self.contains(term).then(|| self.class_of(self.node(term)))
    }

    /// The truth value of a formula in the current state.
    pub fn value(&self, term: Term) -> Option<bool> {
        self.class(term).and_then(|class| self.truth(class))
    }

    pub(crate) fn class_of(&self, node: Node) -> Node {
        self.entries[node as usize].class
    }

    /// The value of a class of formulas.
    fn truth(&self, class: Node) -> Option<bool> {
        match () {
            _ if class == self.class_of(TRUE) => Some(true),
            _ if class == self.class_of(FALSE) => Some(false),
            _ => None,
        }
    }

    /// Put a node into the table. If it is known to equal another one, say why.
    fn enter_table(&mut self, node: Node) -> Option<(Node, Why)> {
        let entry = &self.entries[node as usize];
        if entry.label == Label::Equation
            && self.class_of(entry.args[0]) == self.class_of(entry.args[1])
        {
            return Some((TRUE, Why::SameSides));
        }
        let other = self.table.enter(&self.entries, node)?;
        // Later on the sides may be equal in both orders, and then nobody can tell
        // which order was the reason.
        let sides = |node: Node| self.class_of(self.entries[node as usize].args[0]);
        let swapped = entry.label == Label::Equation && sides(node) != sides(other);
        Some((other, Why::Congruence { swapped }))
    }

    /// Join the classes of two nodes. If one is true and the other false, returns the
    /// clause that says which literals can't be true together.
    fn join(
        &mut self,
        mut a: Node,
        mut b: Node,
        why: Why,
        implied: &mut Vec<Lit>,
    ) -> Result<(), Vec<Lit>> {
        let (mut from, mut into) = (self.class_of(a), self.class_of(b));
        if from == into {
            return Ok(());
        }
        if self.entries[from as usize].size > self.entries[into as usize].size {
            (a, b, from, into) = (b, a, into, from);
        }
        self.connect(a, b, why);
        match (self.truth(from), self.truth(into)) {
            (Some(_), Some(_)) => {
                let reasons = self.why_equal(TRUE, FALSE);
                self.disconnect(a, b);
                return Err(reasons.into_iter().map(|lit| !lit).collect());
            }
            (Some(value), None) => self.imply_class(into, value, implied),
            (None, Some(value)) => self.imply_class(from, value, implied),
            (None, None) => {}
        }
        self.move_users(from, into, (a, b));
        Ok(())
    }

    /// Move the members of a class into another, and look for users of both that
    /// became equal by this.
    fn move_users(&mut self, from: Node, into: Node, edge: (Node, Node)) {
        let mut join = Join {
            from,
            into,
            edge,
            users: self.users[into as usize].len(),
            left: self.moved.len(),
            entered: 0,
        };
        let users = mem::take(&mut self.users[from as usize]);
        for &user in &users {
            if self.table.leave(&self.entries, user) {
                self.moved.push(user);
            }
        }
        join.entered = self.moved.len();
        self.rename(from, into);
        self.swap_next(from, into);
        self.entries[into as usize].size += self.entries[from as usize].size;
        for &user in &users {
            match self.enter_table(user) {
                None => self.moved.push(user),
                Some((other, _)) if self.class_of(other) == self.class_of(user) => {}
                Some((other, why)) => self.pending.push((user, other, why)),
            }
        }
        self.users[into as usize].extend(&users);
        self.users[from as usize] = users;
        if self.levels.is_empty() {
            // Nothing goes back below level 0.
            self.moved.clear();
        } else {
            self.joins.push(join);
        }
    }

    /// Give all nodes of a ring another class.
    fn rename(&mut self, class: Node, new: Node) {
        let mut member = class;
        loop {
            let entry = &mut self.entries[member as usize];
            entry.class = new;
            member = entry.next;
            if member == class {
                break;
            }
        }
    }

    /// Make one ring of two, or two of one.
    fn swap_next(&mut self, a: Node, b: Node) {
        let next = self.entries[a as usize].next;
        self.entries[a as usize].next = mem::replace(&mut self.entries[b as usize].next, next);
    }

    fn undo(&mut self, join: Join) {
        let Join { from, into, edge: (a, b), users, left, entered } = join;
        for node in self.moved.drain(entered..) {
            self.table.leave(&self.entries, node);
        }
        self.users[into as usize].truncate(users);
        self.swap_next(from, into);
        self.entries[into as usize].size -= self.entries[from as usize].size;
        self.rename(from, from);
        for node in self.moved.drain(left..) {
            self.table.enter(&self.entries, node);
        }
        self.disconnect(a, b);
    }

    /// All formulas of a class have this value now.
    fn imply_class(&mut self, class: Node, value: bool, implied: &mut Vec<Lit>) {
        let mut member = class;
        loop {
            self.imply(member, value, implied);
            member = self.entries[member as usize].next;
            if member == class {
                break;
            }
        }
    }

    fn imply(&mut self, node: Node, value: bool, implied: &mut Vec<Lit>) {
        let Some(lit) = self.entries[node as usize].lit else { return };
        if self.causes[lit.var().index()] == NONE {
            self.set_cause(lit.var(), node);
            implied.push(if value { lit } else { !lit });
        }
    }

    fn set_cause(&mut self, var: Var, node: Node) {
        self.causes[var.index()] = node;
        if !self.levels.is_empty() {
            self.caused.push(var);
        }
    }
}

impl Theory for Congruence {
    fn assign(&mut self, lit: Lit, level: u32) {
        while self.levels.len() < level as usize {
            self.levels.push(Level { joins: self.joins.len(), causes: self.caused.len() });
        }
        let var = lit.var();
        let Some(&first) = self.first_with_var.get(var.index()) else { return };
        if self.causes[var.index()] == NONE {
            self.set_cause(var, FROM_OUTSIDE);
        }
        let mut node = first;
        while node != NONE {
            let entry = &self.entries[node as usize];
            let (a, b) = match (entry.lit == Some(lit), entry.label) {
                // The equation itself becomes true when its sides are equal.
                (true, Label::Equation) => (entry.args[0], entry.args[1]),
                (is_true, _) => (node, if is_true { TRUE } else { FALSE }),
            };
            self.pending.push((a, b, Why::Literal(lit)));
            node = entry.same_var;
        }
    }

    fn backtrack(&mut self, level: u32) {
        let Some(&Level { joins, causes }) = self.levels.get(level as usize) else { return };
        self.levels.truncate(level as usize);
        while self.joins.len() > joins {
            let join = self.joins.pop().expect("there are more joins");
            self.undo(join);
        }
        for var in self.caused.drain(causes..) {
            self.causes[var.index()] = NONE;
        }
        self.pending.clear();
    }

    fn propagate(&mut self, implied: &mut Vec<Lit>, _: &mut Budget) -> Result<(), Halt> {
        implied.append(&mut self.late);
        let mut next = 0;
        while let Some(&(a, b, why)) = self.pending.get(next) {
            next += 1;
            if let Err(clause) = self.join(a, b, why, implied) {
                self.pending.clear();
                return Err(Halt::Conflict(clause));
            }
        }
        self.pending.clear();
        Ok(())
    }

    fn explain(&mut self, lit: Lit) -> Vec<Lit> {
        let node = self.causes[lit.var().index()];
        let is_true = self.entries[node as usize].lit == Some(lit);
        let reasons = self.why_equal(node, if is_true { TRUE } else { FALSE });
        std::iter::once(lit).chain(reasons.into_iter().map(|lit| !lit)).collect()
    }
}
