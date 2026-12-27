//! Proving clauses that hold because equality does what it does.
//!
//! The search only says which literals can't be false together. This finds out why, by
//! joining classes of equal terms again, in the simplest way. The steps are the axioms of
//! equality for the terms at hand (Nieuwenhuis and Oliveras, "Proof-Producing Congruence
//! Closure", RTA 2005).

use std::collections::VecDeque;
use std::collections::hash_map::Entry;

use rustc_hash::{FxHashMap, FxHashSet};
use zorn_term::{Op, SortKind, Term, Terms};

/// A clause that is true by a rule without premises.
pub(crate) struct Axiom {
    pub(crate) rule: &'static str,
    pub(crate) clause: Vec<Term>,
    /// The place of the formula that has to be true because the others are false. The
    /// last axiom has none, as all of its formulas are false.
    fact: Option<usize>,
}

/// Axioms that together say that one of these formulas is true. Assume that all are false:
/// then each axiom gives a new fact, and the last one a contradiction. Returns nothing if
/// equality isn't the reason.
pub(crate) fn explain(terms: &mut Terms, clause: &[Term]) -> Option<Vec<Axiom>> {
    let mut closure = Closure::new(terms, clause);
    let (yes, no) = (closure.yes, closure.no);
    while closure.find(yes) != closure.find(no) {
        if !closure.grow() {
            return None;
        }
    }
    let equal = closure.equation(yes, no);
    let clause = vec![closure.not(equal), closure.not(yes), no];
    closure.axioms.push(Axiom { rule: "equiv_pos2", clause, fact: None });
    Some(needed(closure.terms, closure.axioms))
}

/// Leave out the axioms whose facts no other one needs.
fn needed(terms: &Terms, axioms: Vec<Axiom>) -> Vec<Axiom> {
    let mut wanted = FxHashSet::default();
    let mut kept = Vec::new();
    for axiom in axioms.into_iter().rev() {
        let is_wanted = |place: usize| wanted.contains(&signed(terms, axiom.clause[place]));
        if axiom.fact.is_none_or(is_wanted) {
            for (place, &formula) in axiom.clause.iter().enumerate() {
                let (term, is_true) = signed(terms, formula);
                if Some(place) != axiom.fact {
                    wanted.insert((term, !is_true));
                }
            }
            kept.push(axiom);
        }
    }
    kept.reverse();
    kept
}

/// A formula without the negations around it, and the value that makes it true.
pub(crate) fn signed(terms: &Terms, mut formula: Term) -> (Term, bool) {
    let mut is_true = true;
    while terms.op(formula) == Op::Not {
        (formula, is_true) = (terms.args(formula)[0], !is_true);
    }
    (formula, is_true)
}

struct Closure<'a> {
    terms: &'a mut Terms,
    yes: Term,
    no: Term,
    /// All terms that matter, arguments first.
    all: Vec<Term>,
    /// For each term that isn't alone, a member of its class.
    classes: FxHashMap<Term, Term>,
    /// For each term, others that it is equal to, with the equation that is known.
    edges: FxHashMap<Term, Vec<(Term, Term)>>,
    /// Formulas, without negations around them, and whether they are true.
    facts: FxHashSet<(Term, bool)>,
    axioms: Vec<Axiom>,
}

impl Closure<'_> {
    fn new<'a>(terms: &'a mut Terms, clause: &[Term]) -> Closure<'a> {
        let (mut seen, mut all) = (FxHashSet::default(), Vec::new());
        // Inside of bit-vectors and arrays, equality has other reasons.
        let matters = |term| {
            let sort = terms.sort_kind(terms.sort(term));
            matches!(sort, SortKind::Bool | SortKind::Uninterpreted { .. }) && seen.insert(term)
        };
        terms.visit(clause, matters, |term| all.push(term));
        let (yes, no) = (terms.bool(true), terms.bool(false));
        let refuted = clause.iter().map(|&formula| signed(terms, formula));
        let facts = refuted.map(|(formula, is_true)| (formula, !is_true)).collect();
        let mut closure = Closure {
            terms,
            yes,
            no,
            all,
            classes: FxHashMap::default(),
            edges: FxHashMap::default(),
            facts,
            axioms: Vec::new(),
        };
        let not_no = closure.not(no);
        closure.derive("true", vec![yes], 0);
        closure.derive("false", vec![not_no], 0);
        closure.turn_equations_around();
        for &formula in clause {
            closure.refute(formula);
        }
        closure
    }

    fn not(&mut self, formula: Term) -> Term {
        self.terms.make(Op::Not, &[formula])
    }

    fn equal(&mut self, a: Term, b: Term) -> Term {
        self.terms.make(Op::Eq, &[a, b])
    }

    /// Add an axiom, if its fact is new.
    fn derive(&mut self, rule: &'static str, clause: Vec<Term>, fact: usize) {
        if self.facts.insert(signed(self.terms, clause[fact])) {
            self.axioms.push(Axiom { rule, clause, fact: Some(fact) });
        }
    }

    /// An equation says the same with its sides exchanged.
    fn turn_equations_around(&mut self) {
        for place in 0..self.all.len() {
            let term = self.all[place];
            if let (Op::Eq, &[a, b]) = (self.terms.op(term), self.terms.args(term)) {
                let other = self.equal(b, a);
                self.all.push(other);
                let equation = self.equal(term, other);
                self.derive("eq_symmetric", vec![equation], 0);
                self.connect(term, other, equation);
            }
        }
    }

    /// Use that a formula of the clause is false.
    fn refute(&mut self, formula: Term) {
        match signed(self.terms, formula) {
            (term, true) => self.make_false(term),
            (term, false) => self.make_true(term),
        }
    }

    /// Use that a formula is true, which has to be a fact.
    fn make_true(&mut self, formula: Term) {
        let equation = self.equal(formula, self.yes);
        let clause = vec![equation, self.not(formula), self.not(self.yes)];
        self.derive("equiv_neg1", clause, 0);
        self.connect(formula, self.yes, equation);
        if let (Op::Eq, &[a, b]) = (self.terms.op(formula), self.terms.args(formula)) {
            self.connect(a, b, formula);
        }
    }

    /// Use that a formula is false, which has to be a fact.
    fn make_false(&mut self, formula: Term) {
        let equation = self.equal(formula, self.no);
        self.derive("equiv_neg2", vec![equation, formula, self.no], 0);
        self.connect(formula, self.no, equation);
    }

    /// Two terms are equal, because an equation is a fact.
    fn connect(&mut self, a: Term, b: Term, equation: Term) {
        let (from, into) = (self.find(a), self.find(b));
        if from == into {
            return;
        }
        self.edges.entry(a).or_default().push((b, equation));
        self.edges.entry(b).or_default().push((a, equation));
        self.classes.insert(from, into);
    }

    fn find(&self, mut term: Term) -> Term {
        while let Some(&next) = self.classes.get(&term) {
            term = next;
        }
        term
    }

    /// Look at each term once. Returns whether classes were joined.
    fn grow(&mut self) -> bool {
        let mut has_grown = false;
        let mut seen = FxHashMap::default();
        for place in 0..self.all.len() {
            let term = self.all[place];
            let (op, args) = (self.terms.op(term), self.terms.args(term).to_vec());
            if args.is_empty() {
                continue;
            }
            let params: Vec<u32> = self.terms.params(term).collect();
            let classes: Vec<Term> = args.iter().map(|&arg| self.find(arg)).collect();
            let value = self.find(term);
            let (yes, no) = (self.find(self.yes), self.find(self.no));
            if op == Op::Eq && classes[0] == classes[1] && value != yes {
                self.equation(args[0], args[1]);
                self.make_true(term);
                has_grown = true;
            }
            if op == Op::Not
                && (classes[0] == yes && value != no || classes[0] == no && value != yes)
            {
                self.negate(term, args[0], classes[0] == yes);
                has_grown = true;
            }
            match seen.entry((op, params, classes)) {
                Entry::Vacant(entry) => _ = entry.insert(term),
                Entry::Occupied(entry) if self.find(*entry.get()) != self.find(term) => {
                    self.join_applications(*entry.get(), term);
                    has_grown = true;
                }
                Entry::Occupied(_) => {}
            }
        }
        has_grown
    }

    /// Use the value of a formula for its negation.
    fn negate(&mut self, negation: Term, formula: Term, is_true: bool) {
        let value = if is_true { self.yes } else { self.no };
        let equation = self.equation(formula, value);
        let not_equal = self.not(equation);
        if is_true {
            let not_yes = self.not(self.yes);
            self.derive("equiv_pos1", vec![not_equal, formula, not_yes], 1);
            self.make_false(negation);
        } else {
            self.derive("equiv_pos2", vec![not_equal, negation, self.no], 1);
            self.make_true(negation);
        }
    }

    /// The same operator with equal arguments gives equal results.
    fn join_applications(&mut self, a: Term, b: Term) {
        let args: Vec<(Term, Term)> =
            self.terms.args(a).iter().copied().zip(self.terms.args(b).iter().copied()).collect();
        let mut clause = Vec::new();
        for (a, b) in args {
            let equation = self.equation(a, b);
            clause.push(self.not(equation));
        }
        let equation = self.equal(a, b);
        clause.push(equation);
        self.derive("eq_congruent", clause, self.terms.args(a).len());
        self.connect(a, b, equation);
    }

    /// Derive exactly the equation `(= a b)` for two members of a class.
    fn equation(&mut self, a: Term, b: Term) -> Term {
        let equation = self.equal(a, b);
        let path = self.path(a, b);
        let path_len = path.len();
        if path == [equation] {
            return equation;
        }
        let rule = if a == b { "eq_reflexive" } else { "eq_transitive" };
        let mut clause: Vec<Term> = path.into_iter().map(|known| self.not(known)).collect();
        clause.push(equation);
        self.derive(rule, clause, path_len);
        equation
    }

    /// The known equations that lead from one member of a class to another.
    fn path(&self, start: Term, end: Term) -> Vec<Term> {
        let mut before = FxHashMap::default();
        let mut open = VecDeque::from([start]);
        while !before.contains_key(&end) && start != end {
            let term = open.pop_front().expect("both are in one class");
            for &(next, equation) in &self.edges[&term] {
                if next != start && !before.contains_key(&next) {
                    before.insert(next, (term, equation));
                    open.push_back(next);
                }
            }
        }
        let mut path = Vec::new();
        let mut term = end;
        while term != start {
            let (next, equation) = before[&term];
            path.push(equation);
            term = next;
        }
        path.reverse();
        path
    }
}
