//! The sorts of terms.

use rustc_hash::FxHashMap;

use crate::float::Format;

/// A sort, as a number that only means something to one [`Terms`](crate::Terms).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Sort(pub(crate) u32);

impl Sort {
    /// The sort of formulas.
    pub const BOOL: Sort = Sort(0);
    /// The sort of whole numbers.
    pub const INT: Sort = Sort(1);
    /// The sort of real numbers.
    pub const REAL: Sort = Sort(2);
    /// The sort of the ways to round. [`Terms::rounding_sort`](crate::Terms::rounding_sort)
    /// says that somebody uses it.
    pub const ROUNDING: Sort = Sort(3);

    /// The sort's number, which is the parameter of `Op::ConstArray`.
    pub fn index(self) -> u32 {
        self.0
    }
}

/// What a sort is made of.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum SortKind {
    /// `Bool`
    Bool,
    /// `(_ BitVec width)`
    BitVec(u32),
    /// `Int`
    Int,
    /// `Real`
    Real,
    /// `RoundingMode`
    Rounding,
    /// `(_ FloatingPoint exponent digits)`
    Float(Format),
    /// `(Array index element)`
    Array {
        /// The sort of the places.
        index: Sort,
        /// The sort of the values.
        element: Sort,
    },
    /// A sort from `declare-sort`. Nothing is known about its elements.
    Uninterpreted {
        /// The declared name.
        name: Box<str>,
        /// The sorts that it was applied to.
        args: Box<[Sort]>,
    },
    /// A sort from `declare-datatype`, whose values are built by constructors.
    Datatype {
        /// The declared name.
        name: Box<str>,
        /// The sorts that it was applied to.
        args: Box<[Sort]>,
        /// Tells two datatypes with the same name apart.
        number: u32,
    },
}

/// All sorts that were used so far, each one once.
#[derive(Clone)]
pub(crate) struct Sorts {
    kinds: Vec<SortKind>,
    numbers: FxHashMap<SortKind, Sort>,
}

impl Default for Sorts {
    fn default() -> Sorts {
        let mut sorts = Sorts { kinds: Vec::new(), numbers: FxHashMap::default() };
        assert_eq!(sorts.add(SortKind::Bool), Sort::BOOL);
        assert_eq!(sorts.add(SortKind::Int), Sort::INT);
        assert_eq!(sorts.add(SortKind::Real), Sort::REAL);
        assert_eq!(sorts.add(SortKind::Rounding), Sort::ROUNDING);
        sorts
    }
}

impl Sorts {
    pub(crate) fn add(&mut self, kind: SortKind) -> Sort {
        if let Some(&sort) = self.numbers.get(&kind) {
            return sort;
        }
        let sort = Sort(self.kinds.len() as u32);
        self.kinds.push(kind.clone());
        self.numbers.insert(kind, sort);
        sort
    }

    pub(crate) fn kind(&self, sort: Sort) -> &SortKind {
        &self.kinds[sort.0 as usize]
    }
}
