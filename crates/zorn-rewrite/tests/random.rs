//! Random terms keep their value when they are rewritten.

use zorn_rewrite::{RULES, Reason, Rewriter, letters};
use zorn_term::{
    Bits, Evaluator, Model, Op, Rational, Sort, SortKind, Term, Terms, Value, values_equal,
};

/// A small random number generator (Steele and others, "Fast Splittable Pseudorandom
/// Number Generators", 2014).
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut mixed = self.0;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ (mixed >> 31)
    }

    fn below(&mut self, limit: usize) -> usize {
        (self.next() % limit as u64) as usize
    }

    /// A small number, which is often whole.
    fn fraction(&mut self) -> Rational {
        let (numer, denom) = (self.below(15) as i64 - 7, self.pick(&[1, 1, 2, 3]));
        Rational::new(numer.into(), i64::into(denom))
    }

    fn pick<T: Copy>(&mut self, from: &[T]) -> T {
        from[self.below(from.len())]
    }
}

/// The widths of a test: small ones, where numbers often meet, or those of real programs.
const WIDTHS: [[u32; 5]; 2] = [[1, 2, 3, 5, 8], [1, 8, 31, 32, 64]];

/// Terms to build others from, and the constants among them.
struct Pool {
    widths: [u32; 5],
    terms: Terms,
    pool: Vec<Term>,
    constants: Vec<Term>,
}

impl Pool {
    fn new(random: &mut Random) -> Pool {
        let mut terms = Terms::new();
        let widths = random.pick(&WIDTHS);
        let sorts = widths.map(|width| terms.bit_vec_sort(width));
        let array = terms.array_sort(sorts[1], sorts[2]);
        let mut constants = Vec::new();
        for (place, sort) in sorts.into_iter().chain([Sort::BOOL, array]).enumerate() {
            constants.push(terms.constant(&format!("x{place}"), sort));
            constants.push(terms.constant(&format!("y{place}"), sort));
        }
        let mut pool = constants.clone();
        for width in widths {
            let interesting = [0, 1, u64::MAX, 1 << (width - 1), random.next()];
            pool.extend(interesting.map(|number| terms.bits(&Bits::new(width, number))));
        }
        Pool { widths, terms, pool, constants }
    }

    /// Whole numbers and real ones in place of bit-vectors.
    fn of_numbers(random: &mut Random) -> Pool {
        let mut terms = Terms::new();
        let mut constants = Vec::new();
        for (name, sort) in [("n", Sort::INT), ("x", Sort::REAL), ("p", Sort::BOOL)] {
            let numbered = ["1", "2", "3"].map(|number| [name, number].concat());
            constants.extend(numbered.iter().map(|name| terms.constant(name, sort)));
        }
        let mut pool = constants.clone();
        for number in [0, 1, 2, -3].map(Rational::from) {
            pool.extend([Sort::INT, Sort::REAL].map(|sort| terms.number(sort, &number)));
        }
        pool.push(terms.number(Sort::REAL, &random.fraction()));
        Pool { widths: [1; 5], terms, pool, constants }
    }

    /// Add a term with a random operator. Most attempts don't fit.
    fn grow(&mut self, random: &mut Random) {
        // New terms are used more often, so that deep ones appear.
        let recent = self.pool.len().saturating_sub(12);
        loop {
            let op = random.pick(Op::ALL);
            // Values and applications are in the pool already.
            let is_known = matches!(
                op,
                Op::Apply | Op::BvValue | Op::NumValue | Op::ConstArray | Op::Var | Op::Pattern
            );
            // This one would bring numbers into a pool of bit-vectors.
            if is_known || op.is_for_proofs() || op == Op::FpToReal {
                continue;
            }
            let params: Vec<u32> = (0..op.num_params()).map(|_| random.below(6) as u32).collect();
            let count = 1 + random.below(3) + usize::from(random.below(4) == 0);
            let args: Vec<Term> = (0..count)
                .map(|_| match random.below(3) {
                    0 => self.pool[recent + random.below(self.pool.len() - recent)],
                    _ => random.pick(&self.pool),
                })
                .collect();
            if let Ok(term) = self.terms.add(op, &params, &args) {
                let sort = self.terms.sort(term);
                if !matches!(self.terms.sort_kind(sort), SortKind::BitVec(width) if *width > 2 * self.widths[4])
                {
                    self.pool.push(term);
                    return;
                }
            }
        }
    }

    fn random_model(&self, random: &mut Random) -> Model {
        let mut model = Model::default();
        for op in [Op::Div, Op::IntDiv, Op::Mod] {
            // Rewriting may have asked for this function, and then it has to mean the same.
            let Some(function) = self.terms.known_by_zero(op) else { continue };
            for number in (-3..4).map(|number| Value::Number(number.into())) {
                let result = Value::Number(Rational::from(random.below(5) as i64));
                model.set(&self.terms, function, vec![number], result);
            }
        }
        for &constant in &self.constants {
            // Numbers near 0 and near the largest one find what others don't.
            let mut bits = |width| {
                let number = random.next() >> random.pick(&[0, 0, width - 1, 60]);
                Value::Bits(Bits::new(width, if random.below(4) == 0 { !number } else { number }))
            };
            let sort = self.terms.sort(constant);
            if sort == Sort::INT || sort == Sort::REAL {
                let number = random.fraction();
                let number = if sort == Sort::INT { number.floor() } else { number };
                let function = self.terms.function(constant).unwrap();
                model.set(&self.terms, function, vec![], Value::Number(number));
                continue;
            }
            let value = match *self.terms.sort_kind(sort) {
                SortKind::Bool => Value::Bool(bits(1).as_bits().is_one()),
                SortKind::BitVec(width) => bits(width),
                _ => (0..4).fold(zorn_term::default_value(&self.terms, sort), |array, _| {
                    Value::Array(
                        array.as_array().store(bits(self.widths[1]), bits(self.widths[2])).into(),
                    )
                }),
            };
            let function = self.terms.function(constant).unwrap();
            model.set(&self.terms, function, vec![], value);
        }
        model
    }
}

/// How many random cases to try. `ZORN_SEEDS=50000 cargo test` tries more.
fn num_seeds(default: u64) -> u64 {
    std::env::var("ZORN_SEEDS").map_or(default, |seeds| seeds.parse().expect("a number"))
}

#[test]
fn rewriting_keeps_the_value() {
    let changed = count_changes(Pool::new);
    assert!(changed > 10_000, "only {changed} terms changed");
}

#[test]
fn rewriting_keeps_numbers() {
    let changed = count_changes(Pool::of_numbers);
    assert!(changed > 10_000, "only {changed} terms changed");
}

/// Compare terms with their simplest forms. Returns how many weren't simple yet.
fn count_changes(new_pool: fn(&mut Random) -> Pool) -> usize {
    let mut changed = 0;
    for seed in 0..num_seeds(400) {
        let mut random = Random(seed);
        let mut pool = new_pool(&mut random);
        (0..60).for_each(|_| pool.grow(&mut random));
        let mut rewriter = Rewriter::new();
        let roots = pool.pool.clone();
        let results = rewrite_all(&mut rewriter, &mut pool.terms, &roots);
        for _ in 0..30 {
            let model = pool.random_model(&mut random);
            let mut evaluator = Evaluator::new(&pool.terms, &model);
            compare_values(&pool.terms, &mut evaluator, &roots, &results, &format!("seed {seed}"));
        }
        changed += roots.iter().zip(&results).filter(|(root, result)| root != result).count();
        assert_eq!(rewrite_all(&mut rewriter, &mut pool.terms, &results), results, "seed {seed}");
    }
    changed
}

fn rewrite_all(rewriter: &mut Rewriter, terms: &mut Terms, roots: &[Term]) -> Vec<Term> {
    roots.iter().map(|&root| rewriter.rewrite(terms, root)).collect()
}

/// Each term has to have the value of the one that it became.
fn compare_values(
    terms: &Terms,
    evaluator: &mut Evaluator,
    roots: &[Term],
    results: &[Term],
    place: &str,
) {
    for (&root, &result) in roots.iter().zip(results) {
        let (before, after) = (evaluator.value(root), evaluator.value(result));
        assert!(
            values_equal(terms, terms.sort(root), &before, &after),
            "{place}: {before:?} became {after:?} for {:?}, now {:?}",
            terms.op(root),
            terms.op(result)
        );
    }
}

/// Two texts that must become the same term. The letters are 8 bits wide.
fn become_equal(build: impl Fn(&mut Terms, [Term; 3]) -> [Term; 2]) -> bool {
    let mut terms = Terms::new();
    let byte = terms.bit_vec_sort(8);
    let letters = ["x", "y", "z"].map(|name| terms.constant(name, byte));
    let [a, b] = build(&mut terms, letters);
    let mut rewriter = Rewriter::new();
    rewriter.rewrite(&mut terms, a) == rewriter.rewrite(&mut terms, b)
}

#[test]
fn like_terms_are_collected() {
    use Op::*;
    let number = |terms: &mut Terms, number| terms.bits(&Bits::new(8, number));
    assert!(become_equal(|terms, [x, y, z]| {
        // (x + y) + z - y and z + x
        let sum = terms.make(BvAdd, &[x, y, z]);
        [terms.make(BvSub, &[sum, y]), terms.make(BvAdd, &[z, x])]
    }));
    assert!(become_equal(|terms, [x, _, _]| {
        // 3x + (x << 2) and 7x
        let (two, three, seven) = (number(terms, 2), number(terms, 3), number(terms, 7));
        let (triple, shifted) = (terms.make(BvMul, &[three, x]), terms.make(BvShl, &[x, two]));
        [terms.make(BvAdd, &[triple, shifted]), terms.make(BvMul, &[x, seven])]
    }));
    assert!(become_equal(|terms, [x, y, z]| {
        // (x * y) * z and z * (y * x)
        let (left, right) = (terms.make(BvMul, &[x, y]), terms.make(BvMul, &[y, x]));
        [terms.make(BvMul, &[left, z]), terms.make(BvMul, &[z, right])]
    }));
}

#[test]
fn equations_are_solved() {
    use Op::*;
    let number = |terms: &mut Terms, number| terms.bits(&Bits::new(8, number));
    assert!(become_equal(|terms, [x, y, _]| {
        // 3x + y = y + 9 and x = 3
        let (three, nine) = (number(terms, 3), number(terms, 9));
        let triple = terms.make(BvMul, &[three, x]);
        let (left, right) = (terms.make(BvAdd, &[triple, y]), terms.make(BvAdd, &[y, nine]));
        [terms.make(Eq, &[left, right]), terms.make(Eq, &[x, three])]
    }));
    assert!(become_equal(|terms, [x, _, _]| {
        // An even number isn't odd.
        let (six, nine) = (number(terms, 6), number(terms, 9));
        let product = terms.make(BvMul, &[six, x]);
        [terms.make(Eq, &[product, nine]), terms.bool(false)]
    }));
    assert!(become_equal(|terms, [x, y, z]| {
        // x - y = z and x = z + y
        let (difference, sum) = (terms.make(BvSub, &[x, y]), terms.make(BvAdd, &[z, y]));
        [terms.make(Eq, &[difference, z]), terms.make(Eq, &[x, sum])]
    }));
}

#[test]
fn only_true_shifts_count_as_factors() {
    // The low four bits of x, then zeros: 16x. Other bits of x, or a longer x, aren't.
    let mut terms = Terms::new();
    let (byte, word) = (terms.bit_vec_sort(8), terms.bit_vec_sort(16));
    let (x, long) = (terms.constant("x", byte), terms.constant("long", word));
    let (zeros, sixteen) = (terms.bits(&Bits::new(4, 0)), terms.bits(&Bits::new(8, 16)));
    let mut rewriter = Rewriter::new();
    let mut difference = |terms: &mut Terms, from: Term, high: u32, times: Term| {
        let bits = terms.make_indexed(Op::Extract, &[high, high - 3], &[from]);
        let shifted = terms.make(Op::Concat, &[bits, zeros]);
        let product = terms.make(Op::BvMul, &[times, sixteen]);
        let difference = terms.make(Op::BvSub, &[shifted, product]);
        let result = rewriter.rewrite(terms, difference);
        terms.bits_of(result).is_some_and(|bits| bits.is_zero())
    };
    let low = terms.make_indexed(Op::Extract, &[7, 0], &[long]);
    assert!(difference(&mut terms, x, 3, x));
    assert!(!difference(&mut terms, x, 5, x));
    assert!(!difference(&mut terms, long, 9, low));
}

/// The operators that are left after rewriting, as the table of rules promises.
fn is_left(op: Op) -> bool {
    use Op::*;
    let of_booleans = matches!(op, True | False | Not | And | Eq | Ite | BvUlt | BvSlt | Apply);
    let of_bits = matches!(op, BvNot | BvAnd | BvXor | BvAdd | BvMul | BvUdiv | BvUrem | BvShl);
    let of_parts = matches!(op, BvLshr | BvAshr | Concat | Extract | SignExtend | BvValue);
    of_booleans || of_bits || of_parts || matches!(op, Select | Store | ConstArray)
}

#[test]
fn few_operators_are_left() {
    for seed in 0..num_seeds(400) {
        let mut random = Random(seed);
        let mut pool = Pool::new(&mut random);
        (0..60).for_each(|_| pool.grow(&mut random));
        let mut rewriter = Rewriter::new();
        for root in pool.pool.clone() {
            let result = rewriter.rewrite(&mut pool.terms, root);
            let (terms, mut seen) = (&pool.terms, Vec::new());
            let mut parts = Vec::new();
            let is_new = |term| !seen.contains(&term) && (seen.push(term), true).1;
            terms.visit(&[result], is_new, |term| parts.push(term));
            // Floating-point numbers become bit-vectors later.
            if parts.iter().any(|&term| terms.op(term).is_about_floats()) {
                continue;
            }
            for term in parts {
                let (op, args) = (terms.op(term), terms.args(term));
                assert!(is_left(op), "seed {seed}: {op:?} is left");
                assert!(args.len() <= 2 || matches!(op, Op::And | Op::Ite | Op::Store));
                if op == Op::Extract {
                    let taken_apart = matches!(
                        terms.op(args[0]),
                        Op::Extract | Op::Concat | Op::SignExtend | Op::BvValue
                    );
                    assert!(!taken_apart, "seed {seed}: bits of {:?} are left", terms.op(args[0]));
                }
            }
        }
    }
}

#[test]
fn comparisons_have_one_form() {
    let mut terms = Terms::new();
    let parts = ["n", "m"].map(|name| terms.constant(name, Sort::INT));
    let mut rewriter = Rewriter::new();
    let mut simplest = |op, numbers| {
        let formula = comparison(&mut terms, op, parts, numbers);
        rewriter.rewrite(&mut terms, formula)
    };
    let expected = simplest(Op::Le, [1, 2, 3]);
    assert_eq!(simplest(Op::Le, [2, 4, 7]), expected);
    assert_eq!(simplest(Op::Lt, [2, 4, 7]), expected);
    assert_eq!(simplest(Op::Ge, [-1, -2, -3]), expected);
    assert_eq!(simplest(Op::Eq, [-2, 6, 8]), simplest(Op::Eq, [1, -3, -4]));
    let no = simplest(Op::Eq, [2, 4, 7]);
    assert_eq!(no, simplest(Op::Lt, [0, 0, 0]));
}

/// `a * n + b * m`, compared with `c`.
fn comparison(terms: &mut Terms, op: Op, [n, m]: [Term; 2], numbers: [i64; 3]) -> Term {
    let [a, b, c] = numbers.map(|number| terms.number(Sort::INT, &number.into()));
    let products = [[b, m], [n, a]].map(|factors| terms.make(Op::Mul, &factors));
    let sum = terms.make(Op::Add, &products);
    terms.make(op, &[sum, c])
}

/// Real numbers that are whole are compared as whole ones, also when their parts come in
/// another order.
#[test]
fn converted_numbers_are_compared_as_whole_ones() {
    let mut terms = Terms::new();
    let [n, m] = ["n", "m"].map(|name| terms.constant(name, Sort::INT));
    let [real_m, real_n] = [m, n].map(|whole| terms.make(Op::ToReal, &[whole]));
    let mut rewriter = Rewriter::new();
    let [whole, real] = [[n, m], [real_n, real_m]].map(|parts| {
        let formula = terms.make(Op::Le, &parts);
        rewriter.rewrite(&mut terms, formula)
    });
    assert_eq!(whole, real);
}

/// Quotients, remainders and whole parts of `a * n + c`. What comes out of a division depends
/// on how the numbers fit together, and random terms seldom hit that.
#[test]
fn whole_parts_keep_their_value() {
    let range = || -4..=4;
    let cases = range().flat_map(|a| range().map(move |c| (a, c)));
    for (a, c) in cases {
        for by in [-3, -2, 2, 3] {
            check_whole_parts(a, c, by);
        }
    }
}

fn check_whole_parts(a: i64, c: i64, by: i64) {
    let mut terms = Terms::new();
    let n = terms.constant("n", Sort::INT);
    let roots = whole_parts(&mut terms, n, [a, c, by]);
    let results = rewrite_all(&mut Rewriter::new(), &mut terms, &roots);
    let model = Model::default();
    for number in -7..=7 {
        let mut evaluator = Evaluator::new(&terms, &model);
        evaluator.set(n, Value::Number(number.into()));
        let place = format!("n = {number}, a = {a}, c = {c}, by = {by}");
        compare_values(&terms, &mut evaluator, &roots, &results, &place);
    }
}

fn whole_parts(terms: &mut Terms, n: Term, [a, c, by]: [i64; 3]) -> Vec<Term> {
    let real = terms.make(Op::ToReal, &[n]);
    let half =
        line(terms, real, Rational::new(a.into(), 2.into()), Rational::new(c.into(), 3.into()));
    let sum = line(terms, n, a.into(), c.into());
    let [divisor, two] = [by, 2].map(|number| terms.number(Sort::INT, &number.into()));
    let quotient = terms.make(Op::IntDiv, &[sum, divisor]);
    let next = line(terms, quotient, Rational::ONE, Rational::ONE);
    vec![
        quotient,
        terms.make(Op::ToInt, &[half]),
        terms.make(Op::Mod, &[sum, divisor]),
        terms.make(Op::IntDiv, &[quotient, two]),
        terms.make(Op::IntDiv, &[next, two]),
    ]
}

/// `factor * term + constant`.
fn line(terms: &mut Terms, term: Term, factor: Rational, constant: Rational) -> Term {
    let sort = terms.sort(term);
    let [factor, constant] = [factor, constant].map(|number| terms.number(sort, &number));
    let product = terms.make(Op::Mul, &[factor, term]);
    terms.make(Op::Add, &[product, constant])
}

/// Each kind of number has few operators left, and they are always in the same places.
#[test]
fn few_operators_on_numbers_are_left() {
    for seed in 0..num_seeds(400) {
        let mut random = Random(seed);
        let mut pool = Pool::of_numbers(&mut random);
        (0..60).for_each(|_| pool.grow(&mut random));
        let mut rewriter = Rewriter::new();
        let roots = pool.pool.clone();
        let results: Vec<Term> =
            roots.iter().map(|&root| rewriter.rewrite(&mut pool.terms, root)).collect();
        let (terms, mut parts) = (&pool.terms, Vec::new());
        let mut seen = std::collections::HashSet::new();
        terms.visit(&results, |term| seen.insert(term), |term| parts.push(term));
        parts.iter().for_each(|&term| check_number(terms, term));
    }
}

fn check_number(terms: &Terms, term: Term) {
    use Op::*;
    let is = |arg: Term, ops: &[Op]| ops.contains(&terms.op(arg));
    let args = terms.args(term);
    let is_fine = match terms.op(term) {
        Add => args.iter().all(|&arg| !is(arg, &[Add])),
        Mul if is(args[0], &[NumValue]) => !is(args[1], &[Add, NumValue]),
        Mul => args.iter().all(|&arg| !is(arg, &[Mul, NumValue])),
        Le | Lt => args.len() == 2 && is(args[1], &[NumValue]),
        Div | IntDiv | Mod => args.len() == 2,
        ToReal => !is(args[0], &[Add, NumValue]),
        op => !matches!(op, Sub | Ge | Gt | Abs | IsInt | Divisible),
    };
    let ops: Vec<Op> = args.iter().map(|&arg| terms.op(arg)).collect();
    assert!(is_fine, "{:?} of {ops:?} is left", terms.op(term));
}

#[test]
fn contradictions_are_seen() {
    let mut terms = Terms::new();
    let [a, b, c] = ["a", "b", "c"].map(|name| terms.constant(name, Sort::BOOL));
    let not_a = terms.make(Op::Not, &[a]);
    let inner = terms.make(Op::And, &[c, not_a]);
    let outer = terms.make(Op::And, &[a, b, inner]);
    let doubled = terms.make(Op::And, &[a, b, a]);
    let (no, once) = (terms.bool(false), terms.make(Op::And, &[a, b]));
    let mut rewriter = Rewriter::new();
    assert_eq!(rewriter.rewrite(&mut terms, outer), no);
    assert_eq!(rewriter.rewrite(&mut terms, doubled), once);
}

#[test]
fn letters_come_in_the_order_of_the_pattern() {
    let mut terms = Terms::new();
    let byte = terms.bit_vec_sort(8);
    let (x, y) = (terms.constant("x", byte), terms.constant("y", byte));
    let pair = terms.make(Op::Concat, &[y, x]);
    let low = terms.make_indexed(Op::Extract, &[5, 2], &[pair]);
    let mut rewriter = Rewriter::new();
    let result = rewriter.rewrite(&mut terms, low);
    assert_eq!(result, terms.make_indexed(Op::Extract, &[5, 2], &[x]));
    let Some((Reason::Rule(rule), _)) = rewriter.steps(low).next() else { panic!("no rule") };
    assert_eq!(RULES[rule as usize].0, "extract-concat-low");
    assert_eq!(letters(&terms, rule, low), [y, x]);
}
