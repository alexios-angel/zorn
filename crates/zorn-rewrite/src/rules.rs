//! The table of rewrite rules.
//!
//! A rule has a name, a pattern, a result, and a condition that may be empty. To add
//! one, add a line. The tests read this table: they try each rule for all inputs at
//! small widths, and fail if a rule is wrong or never applies.
//!
//! - `a` to `h` and `s` to `z` stand for any term, and `#c` only for a value.
//! - `0`, `1` and `-1` are bit-vectors of the width that fits. Where the place
//!   doesn't say the width, write `(bits 0 width)`.
//! - `i` to `n` are the numbers of an indexed operator, as in `(extract i j x)`.
//!   They can be computed with `+`, `-`, `mod`, `(width x)`, `(value #c)`,
//!   `(log2 #c)`, which is -1 if `#c` isn't a power of two, and `(runs #c)`, the
//!   number of blocks of equal bits. `(zeros #c)` and `(ones #c)` count the equal
//!   bits at the high end, and `(low-zeros #c)` those at the low end.
//! - Conditions compare numbers with `<`, `<=` and `=`. `(differ x y)` says that two
//!   terms can't be equal, and `(before x y)` puts terms in an order.
//! - The arguments of commutative operators match in either order.
//!
//! After all rules, only these operators are left: `not`, `and`, `=`, `ite`,
//! `bvnot`, `bvand`, `bvxor`, `bvadd`, `bvmul`, `bvudiv`, `bvurem`, `bvshl`,
//! `bvlshr`, `bvashr`, `concat`, `extract`, `sign_extend`, `bvult`, `bvslt`,
//! `select`, `store`, `const` and declared functions.
//!
//! The rules on bit-vectors are mostly those that Bitwuzla found useful (Niemetz and
//! Preiner, "Bitwuzla", CAV 2023; its source is under the MIT licence).

/// Name, pattern, result and condition.
pub type RuleText = (&'static str, &'static str, &'static str, &'static str);

/// All rules.
pub const RULES: &[RuleText] = &[
    // Operators that are defined by others.
    ("implies", "(=> a b)", "(not (and a (not b)))", ""),
    ("or", "(or a b)", "(not (and (not a) (not b)))", ""),
    ("xor", "(xor a b)", "(not (= a b))", ""),
    ("bvnand", "(bvnand x y)", "(bvnot (bvand x y))", ""),
    ("bvnor", "(bvnor x y)", "(bvand (bvnot x) (bvnot y))", ""),
    ("bvor", "(bvor x y)", "(bvnot (bvand (bvnot x) (bvnot y)))", ""),
    ("bvxnor", "(bvxnor x y)", "(bvnot (bvxor x y))", ""),
    ("bvneg", "(bvneg x)", "(bvmul -1 x)", ""),
    ("bvsub", "(bvsub x y)", "(bvadd x (bvmul -1 y))", ""),
    ("bvcomp", "(bvcomp x y)", "(ite (= x y) 1 0)", ""),
    ("bvugt", "(bvugt x y)", "(bvult y x)", ""),
    ("bvuge", "(bvuge x y)", "(not (bvult x y))", ""),
    ("bvule", "(bvule x y)", "(not (bvult y x))", ""),
    ("bvsgt", "(bvsgt x y)", "(bvslt y x)", ""),
    ("bvsge", "(bvsge x y)", "(not (bvslt x y))", ""),
    ("bvsle", "(bvsle x y)", "(not (bvslt y x))", ""),
    ("zero-extend", "(zero_extend n x)", "(concat (bits 0 n) x)", "(< 0 n)"),
    ("zero-extend-0", "(zero_extend 0 x)", "x", ""),
    ("repeat-1", "(repeat 1 x)", "x", ""),
    ("repeat", "(repeat n x)", "(concat x (repeat (- n 1) x))", "(< 1 n)"),
    (
        "rotate-left",
        "(rotate_left n x)",
        "(concat (extract (- (- (width x) 1) (mod n (width x))) 0 x)
                 (extract (- (width x) 1) (- (width x) (mod n (width x))) x))",
        "(< 0 (mod n (width x)))",
    ),
    ("rotate-left-0", "(rotate_left n x)", "x", "(= 0 (mod n (width x)))"),
    ("rotate-right", "(rotate_right n x)", "(rotate_left (- (width x) (mod n (width x))) x)", ""),
    // One division instead of the four in the definition of SMT-LIB.
    (
        "bvsdiv",
        "(bvsdiv x y)",
        "(ite (= (bvslt x 0) (bvslt y 0))
           (bvudiv (ite (bvslt x 0) (bvneg x) x) (ite (bvslt y 0) (bvneg y) y))
           (bvneg (bvudiv (ite (bvslt x 0) (bvneg x) x) (ite (bvslt y 0) (bvneg y) y))))",
        "",
    ),
    (
        "bvsrem",
        "(bvsrem x y)",
        "(ite (bvslt x 0)
           (bvneg (bvurem (bvneg x) (ite (bvslt y 0) (bvneg y) y)))
           (bvurem x (ite (bvslt y 0) (bvneg y) y)))",
        "",
    ),
    (
        "bvsmod",
        "(bvsmod x y)",
        "(ite (or (= (bvsrem x y) 0) (= (bvslt x 0) (bvslt y 0)))
           (bvsrem x y)
           (bvadd (bvsrem x y) y))",
        "",
    ),
    ("bvnego", "(bvnego x)", "(and (bvslt x 0) (= x (bvneg x)))", ""),
    ("bvuaddo", "(bvuaddo x y)", "(bvult (bvadd x y) x)", ""),
    ("bvusubo", "(bvusubo x y)", "(bvult x y)", ""),
    (
        "bvumulo",
        "(bvumulo x y)",
        "(not (= (extract (- (+ (width x) (width x)) 1) (width x)
                   (bvmul (zero_extend (width x) x) (zero_extend (width x) y)))
                 (bits 0 (width x))))",
        "",
    ),
    (
        "bvsaddo",
        "(bvsaddo x y)",
        "(not (= (bvadd (sign_extend 1 x) (sign_extend 1 y)) (sign_extend 1 (bvadd x y))))",
        "",
    ),
    (
        "bvssubo",
        "(bvssubo x y)",
        "(not (= (bvsub (sign_extend 1 x) (sign_extend 1 y)) (sign_extend 1 (bvsub x y))))",
        "",
    ),
    (
        "bvsmulo",
        "(bvsmulo x y)",
        "(not (= (bvmul (sign_extend (width x) x) (sign_extend (width x) y))
                 (sign_extend (width x) (bvmul x y))))",
        "",
    ),
    ("bvsdivo", "(bvsdivo x y)", "(and (bvnego x) (= y -1))", ""),
    // Truth values.
    ("not-not", "(not (not a))", "a", ""),
    // One bit of a sum or of a comparison, as the usual circuits have it. A choice implies
    // more, and the next bit is easier to compare with others.
    ("carry", "(not (and (not (and a b)) (not (and (not (= a b)) c))))", "(ite (= a b) a c)", ""),
    (
        "carry-nots",
        "(not (and (not (and (not a) (not b))) (not (and (not (= a b)) c))))",
        "(ite (= a b) (not a) c)",
        "",
    ),
    (
        "carry-differ",
        "(not (and (not (and (not a) b)) (not (and (= a b) c))))",
        "(ite (= a b) c b)",
        "",
    ),
    ("eq-true", "(= a true)", "a", ""),
    ("eq-false", "(= a false)", "(not a)", ""),
    ("eq-not", "(= (not a) b)", "(not (= a b))", ""),
    // Equality.
    ("eq-same", "(= x x)", "true", ""),
    ("eq-bvnot", "(= (bvnot x) (bvnot y))", "(= x y)", ""),
    ("eq-bvnot-value", "(= (bvnot x) #c)", "(= x (bvnot #c))", ""),
    ("eq-bvnot-self", "(= x (bvnot x))", "false", ""),
    ("eq-bvnot-bit", "(= (bvnot x) y)", "(not (= x y))", "(= (width x) 1)"),
    ("eq-bit", "(= x 0)", "(not (= x 1))", "(= (width x) 1)"),
    ("eq-xor-bit", "(= (bvxor x y) 1)", "(not (= x y))", "(= (width x) 1)"),
    ("eq-xor", "(= (bvxor x y) 0)", "(= x y)", ""),
    ("eq-xor-value", "(= (bvxor x #c) #d)", "(= x (bvxor #c #d))", ""),
    ("eq-xor-self", "(= (bvxor x y) x)", "(= y 0)", ""),
    ("eq-xor-xor", "(= (bvxor x y) (bvxor x z))", "(= y z)", ""),
    ("eq-and-ones", "(= (bvand x y) -1)", "(and (= x -1) (= y -1))", ""),
    (
        "eq-concat-value",
        "(= (concat x y) #c)",
        "(and (= x (extract (- (width #c) 1) (width y) #c))
              (= y (extract (- (width y) 1) 0 #c)))",
        "",
    ),
    (
        "eq-concat",
        "(= (concat x y) (concat u v))",
        "(and (= x (extract (- (+ (width x) (width y)) 1) (width y) (concat u v)))
              (= y (extract (- (width y) 1) 0 (concat u v))))",
        "",
    ),
    ("eq-sign-extend", "(= (sign_extend n x) (sign_extend n y))", "(= x y)", ""),
    (
        "eq-sign-extend-value",
        "(= (sign_extend n x) #c)",
        "(and (= x (extract (- (width x) 1) 0 #c))
              (= #c (sign_extend n (extract (- (width x) 1) 0 #c))))",
        "",
    ),
    ("eq-ite-then", "(= (ite a x y) x)", "(not (and (not a) (not (= x y))))", ""),
    ("eq-ite-else", "(= (ite a x y) y)", "(not (and a (not (= x y))))", ""),
    ("eq-ite-not-then", "(= (ite a x y) z)", "(and (not a) (= y z))", "(differ x z)"),
    ("eq-ite-not-else", "(= (ite a x y) z)", "(and a (= x z))", "(differ y z)"),
    ("eq-ite-ite", "(= (ite a x y) (ite a u v))", "(ite a (= x u) (= y v))", ""),
    // Choices.
    ("ite-true", "(ite true x y)", "x", ""),
    ("ite-false", "(ite false x y)", "y", ""),
    ("ite-same", "(ite a x x)", "x", ""),
    ("ite-not", "(ite (not a) x y)", "(ite a y x)", ""),
    ("ite-then-true", "(ite a true b)", "(not (and (not a) (not b)))", ""),
    ("ite-then-false", "(ite a false b)", "(and (not a) b)", ""),
    ("ite-else-true", "(ite a b true)", "(not (and a (not b)))", ""),
    ("ite-else-false", "(ite a b false)", "(and a b)", ""),
    ("ite-then-cond", "(ite a a b)", "(not (and (not a) (not b)))", ""),
    ("ite-else-cond", "(ite a b a)", "(and a b)", ""),
    ("ite-negated", "(ite a b (not b))", "(= a b)", ""),
    ("ite-negated-then", "(ite a (not b) b)", "(not (= a b))", ""),
    ("ite-nots", "(ite a (not b) (not c))", "(not (ite a b c))", ""),
    ("ite-then-ite", "(ite a (ite a x y) z)", "(ite a x z)", ""),
    ("ite-else-ite", "(ite a x (ite a y z))", "(ite a x z)", ""),
    ("ite-join-then-then", "(ite a (ite b x y) y)", "(ite (and a b) x y)", ""),
    ("ite-join-then-else", "(ite a (ite b x y) x)", "(ite (and a (not b)) y x)", ""),
    ("ite-join-else-then", "(ite a x (ite b x y))", "(ite (and (not a) (not b)) y x)", ""),
    ("ite-join-else-else", "(ite a x (ite b y x))", "(ite (and (not a) b) y x)", ""),
    ("ite-eq-then", "(ite (= x y) x y)", "y", ""),
    (
        "ite-bit",
        "(ite (= x 1) #c 0)",
        "x",
        "(and (= (width x) 1) (= (width #c) 1) (= (value #c) 1))",
    ),
    (
        "ite-bit-not",
        "(ite (= x 1) 0 #c)",
        "(bvnot x)",
        "(and (= (width x) 1) (= (width #c) 1) (= (value #c) 1))",
    ),
    (
        "ite-bit-wide",
        "(ite (= x 1) #c 0)",
        "(concat (bits 0 (- (width #c) 1)) x)",
        "(and (= (width x) 1) (< 1 (width #c)) (= (value #c) 1))",
    ),
    ("ite-bvnots", "(ite a (bvnot x) (bvnot y))", "(bvnot (ite a x y))", ""),
    ("ite-concat-high", "(ite a (concat x y) (concat x z))", "(concat x (ite a y z))", ""),
    ("ite-concat-low", "(ite a (concat x y) (concat z y))", "(concat (ite a x z) y)", ""),
    ("ite-mul", "(ite a (bvmul x y) (bvmul x z))", "(bvmul x (ite a y z))", ""),
    ("ite-udiv", "(ite a (bvudiv x y) (bvudiv u z))", "(bvudiv (ite a x u) (ite a y z))", ""),
    ("ite-urem", "(ite a (bvurem x y) (bvurem u z))", "(bvurem (ite a x u) (ite a y z))", ""),
    // Bits, one by one.
    ("bvnot-bvnot", "(bvnot (bvnot x))", "x", ""),
    ("bvnot-concat", "(bvnot (concat x y))", "(concat (bvnot x) (bvnot y))", ""),
    ("bvnot-sign-extend", "(bvnot (sign_extend n x))", "(sign_extend n (bvnot x))", ""),
    ("bvnot-ite-then", "(bvnot (ite a #c x))", "(ite a (bvnot #c) (bvnot x))", ""),
    ("bvnot-ite-else", "(bvnot (ite a x #c))", "(ite a (bvnot x) (bvnot #c))", ""),
    ("bvand-same", "(bvand x x)", "x", ""),
    ("bvand-0", "(bvand x 0)", "0", ""),
    ("bvand-ones", "(bvand x -1)", "x", ""),
    ("bvand-not", "(bvand x (bvnot x))", "0", ""),
    ("bvand-values", "(bvand #c (bvand #d x))", "(bvand (bvand #c #d) x)", ""),
    ("bvand-again", "(bvand x (bvand x y))", "(bvand x y)", ""),
    ("bvand-not-again", "(bvand (bvnot x) (bvand x y))", "0", ""),
    ("bvand-not-and", "(bvand x (bvnot (bvand x y)))", "(bvand x (bvnot y))", ""),
    ("bvand-absorb", "(bvand x (bvnot (bvand (bvnot x) y)))", "x", ""),
    (
        "bvand-concat",
        "(bvand (concat x y) (concat u v))",
        "(concat (bvand x (extract (- (+ (width x) (width y)) 1) (width y) (concat u v)))
                 (bvand y (extract (- (width y) 1) 0 (concat u v))))",
        "",
    ),
    (
        "bvand-concat-value",
        "(bvand (concat x y) #c)",
        "(concat (bvand x (extract (- (width #c) 1) (width y) #c))
                 (bvand y (extract (- (width y) 1) 0 #c)))",
        "",
    ),
    // A mask with few blocks takes some bits and leaves out others.
    (
        "bvand-high-zeros",
        "(bvand x #c)",
        "(concat (bits 0 (zeros #c))
                 (bvand (extract (- (- (width x) (zeros #c)) 1) 0 x)
                        (extract (- (- (width x) (zeros #c)) 1) 0 #c)))",
        "(and (< 0 (zeros #c)) (< (zeros #c) (width x)) (< (runs #c) 4))",
    ),
    (
        "bvand-high-ones",
        "(bvand x #c)",
        "(concat (extract (- (width x) 1) (- (width x) (ones #c)) x)
                 (bvand (extract (- (- (width x) (ones #c)) 1) 0 x)
                        (extract (- (- (width x) (ones #c)) 1) 0 #c)))",
        "(and (< 0 (ones #c)) (< (ones #c) (width x)) (< (runs #c) 4))",
    ),
    ("bvxor-same", "(bvxor x x)", "0", ""),
    ("bvxor-0", "(bvxor x 0)", "x", ""),
    ("bvxor-ones", "(bvxor x -1)", "(bvnot x)", ""),
    ("bvxor-not", "(bvxor (bvnot x) y)", "(bvnot (bvxor x y))", ""),
    ("bvxor-values", "(bvxor #c (bvxor #d x))", "(bvxor (bvxor #c #d) x)", ""),
    ("bvxor-again", "(bvxor x (bvxor x y))", "y", ""),
    (
        "bvxor-concat",
        "(bvxor (concat x y) (concat u v))",
        "(concat (bvxor x (extract (- (+ (width x) (width y)) 1) (width y) (concat u v)))
                 (bvxor y (extract (- (width y) 1) 0 (concat u v))))",
        "",
    ),
    (
        "bvxor-concat-value",
        "(bvxor (concat x y) #c)",
        "(concat (bvxor x (extract (- (width #c) 1) (width y) #c))
                 (bvxor y (extract (- (width y) 1) 0 #c)))",
        "",
    ),
    // Putting together and taking apart.
    ("concat-concat", "(concat (concat x y) z)", "(concat x (concat y z))", ""),
    ("concat-values", "(concat #c (concat #d x))", "(concat (concat #c #d) x)", ""),
    (
        "concat-extracts",
        "(concat (extract i j x) (extract k l x))",
        "(extract i l x)",
        "(= j (+ k 1))",
    ),
    (
        "concat-extracts-more",
        "(concat (extract i j x) (concat (extract k l x) y))",
        "(concat (extract i l x) y)",
        "(= j (+ k 1))",
    ),
    ("extract-all", "(extract i 0 x)", "x", "(= i (- (width x) 1))"),
    ("extract-extract", "(extract i j (extract k l x))", "(extract (+ i l) (+ j l) x)", ""),
    ("extract-concat-low", "(extract i j (concat x y))", "(extract i j y)", "(< i (width y))"),
    (
        "extract-concat-high",
        "(extract i j (concat x y))",
        "(extract (- i (width y)) (- j (width y)) x)",
        "(<= (width y) j)",
    ),
    (
        "extract-concat-both",
        "(extract i j (concat x y))",
        "(concat (extract (- i (width y)) 0 x) (extract (- (width y) 1) j y))",
        "(and (< j (width y)) (<= (width y) i))",
    ),
    ("extract-sign-low", "(extract i j (sign_extend n x))", "(extract i j x)", "(< i (width x))"),
    (
        "extract-sign-high",
        "(extract i j (sign_extend n x))",
        "(sign_extend (- i j) (extract (- (width x) 1) (- (width x) 1) x))",
        "(<= (width x) j)",
    ),
    (
        "extract-sign-both",
        "(extract i j (sign_extend n x))",
        "(sign_extend (- i (- (width x) 1)) (extract (- (width x) 1) j x))",
        "(and (< j (width x)) (<= (width x) i))",
    ),
    ("extract-bvnot", "(extract i j (bvnot x))", "(bvnot (extract i j x))", ""),
    ("extract-bvand", "(extract i j (bvand x #c))", "(bvand (extract i j x) (extract i j #c))", ""),
    ("extract-bvxor", "(extract i j (bvxor x #c))", "(bvxor (extract i j x) (extract i j #c))", ""),
    (
        "extract-ite-then",
        "(extract i j (ite a #c x))",
        "(ite a (extract i j #c) (extract i j x))",
        "",
    ),
    (
        "extract-ite-else",
        "(extract i j (ite a x #c))",
        "(ite a (extract i j x) (extract i j #c))",
        "",
    ),
    // The low bits of a sum only depend on the low bits of its parts.
    ("extract-bvadd", "(extract i 0 (bvadd x y))", "(bvadd (extract i 0 x) (extract i 0 y))", ""),
    ("extract-bvmul", "(extract i 0 (bvmul x y))", "(bvmul (extract i 0 x) (extract i 0 y))", ""),
    ("sign-extend-0", "(sign_extend 0 x)", "x", ""),
    ("sign-extend-twice", "(sign_extend n (sign_extend m x))", "(sign_extend (+ n m) x)", ""),
    // A number that starts with 0 has the sign 0.
    (
        "sign-extend-concat-value",
        "(sign_extend n (concat #c x))",
        "(concat (sign_extend n #c) x)",
        "",
    ),
    // Shifts.
    ("bvshl-0", "(bvshl x 0)", "x", ""),
    ("bvlshr-0", "(bvlshr x 0)", "x", ""),
    ("bvashr-0", "(bvashr x 0)", "x", ""),
    (
        "bvshl-value",
        "(bvshl x #c)",
        "(concat (extract (- (- (width x) (value #c)) 1) 0 x) (bits 0 (value #c)))",
        "(and (< 0 (value #c)) (< (value #c) (width x)))",
    ),
    (
        "bvlshr-value",
        "(bvlshr x #c)",
        "(concat (bits 0 (value #c)) (extract (- (width x) 1) (value #c) x))",
        "(and (< 0 (value #c)) (< (value #c) (width x)))",
    ),
    (
        "bvashr-value",
        "(bvashr x #c)",
        "(sign_extend (value #c) (extract (- (width x) 1) (value #c) x))",
        "(and (< 0 (value #c)) (< (value #c) (width x)))",
    ),
    ("bvshl-far", "(bvshl x #c)", "0", "(<= (width x) (value #c))"),
    ("bvlshr-far", "(bvlshr x #c)", "0", "(<= (width x) (value #c))"),
    (
        "bvashr-far",
        "(bvashr x #c)",
        "(sign_extend (- (width x) 1) (extract (- (width x) 1) (- (width x) 1) x))",
        "(<= (width x) (value #c))",
    ),
    ("bvshl-of-0", "(bvshl 0 x)", "0", ""),
    ("bvlshr-of-0", "(bvlshr 0 x)", "0", ""),
    ("bvashr-of-0", "(bvashr 0 x)", "0", ""),
    ("bvashr-of-ones", "(bvashr -1 x)", "-1", ""),
    ("bvlshr-same", "(bvlshr x x)", "0", ""),
    // Division.
    ("bvudiv-by-0", "(bvudiv x 0)", "-1", ""),
    ("bvudiv-by-1", "(bvudiv x 1)", "x", ""),
    ("bvudiv-of-0", "(bvudiv 0 x)", "(ite (= x 0) -1 0)", ""),
    ("bvudiv-same", "(bvudiv x x)", "(ite (= x 0) -1 1)", ""),
    (
        "bvudiv-power",
        "(bvudiv x #c)",
        "(concat (bits 0 (log2 #c)) (extract (- (width x) 1) (log2 #c) x))",
        "(< 0 (log2 #c))",
    ),
    (
        "bvudiv-narrow",
        "(bvudiv (concat #c x) (concat #d y))",
        "(concat (ite (= y 0) (bits -1 (width #c)) (bits 0 (width #c))) (bvudiv x y))",
        "(and (= (zeros #c) (width #c)) (= (zeros #d) (width #c)) (= (width #c) (width #d)))",
    ),
    ("bvurem-by-0", "(bvurem x 0)", "x", ""),
    ("bvurem-by-1", "(bvurem x 1)", "0", ""),
    ("bvurem-of-0", "(bvurem 0 x)", "0", ""),
    ("bvurem-same", "(bvurem x x)", "0", ""),
    (
        "bvurem-power",
        "(bvurem x #c)",
        "(concat (bits 0 (- (width x) (log2 #c))) (extract (- (log2 #c) 1) 0 x))",
        "(< 0 (log2 #c))",
    ),
    (
        "bvurem-narrow",
        "(bvurem (concat #c x) (concat #d y))",
        "(concat #c (bvurem x y))",
        "(and (= (zeros #c) (width #c)) (= (zeros #d) (width #c)) (= (width #c) (width #d)))",
    ),
    // Order.
    ("bvult-same", "(bvult x x)", "false", ""),
    ("bvult-0", "(bvult x 0)", "false", ""),
    ("bvult-1", "(bvult x 1)", "(= x 0)", ""),
    ("bvult-ones", "(bvult x -1)", "(not (= x -1))", ""),
    ("bvult-of-0", "(bvult 0 x)", "(not (= x 0))", ""),
    ("bvult-of-ones", "(bvult -1 x)", "false", ""),
    (
        "bvult-almost-ones",
        "(bvult #c x)",
        "(= x -1)",
        "(and (= (ones #c) (- (width x) 1)) (= (low-zeros #c) 1))",
    ),
    ("bvult-bvnots", "(bvult (bvnot x) (bvnot y))", "(bvult y x)", ""),
    ("bvult-concat-high", "(bvult (concat x y) (concat x z))", "(bvult y z)", ""),
    ("bvult-concat-low", "(bvult (concat y x) (concat z x))", "(bvult y z)", ""),
    (
        "bvult-concat-value",
        "(bvult (concat #c x) #d)",
        "(ite (= #c (extract (- (width #d) 1) (width x) #d))
              (bvult x (extract (- (width x) 1) 0 #d))
              (bvult #c (extract (- (width #d) 1) (width x) #d)))",
        "",
    ),
    (
        "bvult-value-concat",
        "(bvult #d (concat #c x))",
        "(ite (= #c (extract (- (width #d) 1) (width x) #d))
              (bvult (extract (- (width x) 1) 0 #d) x)
              (bvult (extract (- (width #d) 1) (width x) #d) #c))",
        "",
    ),
    ("bvult-bit", "(bvult x y)", "(and (= x 0) (= y 1))", "(= (width x) 1)"),
    ("bvslt-same", "(bvslt x x)", "false", ""),
    ("bvslt-bit", "(bvslt x y)", "(and (= x 1) (= y 0))", "(= (width x) 1)"),
    ("bvslt-0", "(bvslt x 0)", "(= (extract (- (width x) 1) (- (width x) 1) x) 1)", ""),
    ("bvslt-of-ones", "(bvslt -1 x)", "(= (extract (- (width x) 1) (- (width x) 1) x) 0)", ""),
    ("bvslt-bvnots", "(bvslt (bvnot x) (bvnot y))", "(bvslt y x)", ""),
    ("bvslt-concat-high", "(bvslt (concat x y) (concat x z))", "(bvult y z)", ""),
    ("bvslt-concat-low", "(bvslt (concat y x) (concat z x))", "(bvslt y z)", ""),
    ("bvslt-sign-extends", "(bvslt (sign_extend n x) (sign_extend n y))", "(bvslt x y)", ""),
    (
        "bvslt-concat-value",
        "(bvslt (concat #c x) #d)",
        "(ite (= #c (extract (- (width #d) 1) (width x) #d))
              (bvult x (extract (- (width x) 1) 0 #d))
              (bvslt #c (extract (- (width #d) 1) (width x) #d)))",
        "",
    ),
    (
        "bvslt-value-concat",
        "(bvslt #d (concat #c x))",
        "(ite (= #c (extract (- (width #d) 1) (width x) #d))
              (bvult (extract (- (width x) 1) 0 #d) x)
              (bvslt (extract (- (width #d) 1) (width x) #d) #c))",
        "",
    ),
    // Arrays.
    ("select-store", "(select (store x y z) y)", "z", ""),
    ("select-store-other", "(select (store x y z) u)", "(select x u)", "(differ y u)"),
    ("select-const", "(select (const n x) y)", "x", ""),
    ("store-store", "(store (store x y z) y u)", "(store x y u)", ""),
    ("store-select", "(store x y (select x y))", "x", ""),
    ("store-const", "(store (const n x) y x)", "(const n x)", ""),
    (
        "store-order",
        "(store (store x y z) u v)",
        "(store (store x u v) y z)",
        "(and (differ y u) (before u y))",
    ),
    ("eq-store", "(= (store x y z) x)", "(= (select x y) z)", ""),
    ("eq-store-store", "(= (store x y z) (store x y u))", "(= z u)", ""),
];
