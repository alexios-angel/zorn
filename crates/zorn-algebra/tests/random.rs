//! Random polynomials, compared with calculations that are easy to understand.

use std::cmp::Ordering;

use zorn_algebra::{
    Poly, Rational, Real, Var, between, content, gcd, real_roots, resultant, roots_at, sign,
    square_free,
};
use zorn_budget::Budget;

/// A small random number generator, the same one in every run.
struct Random(u64);

impl Random {
    fn below(&mut self, limit: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % limit
    }

    fn number(&mut self, size: i64) -> Rational {
        (self.below(2 * size as u64 + 1) as i64 - size).into()
    }

    /// A product of a number and powers of the variables below this one.
    fn product(&mut self, vars: Var) -> Poly {
        let mut product = Poly::Number(self.number(5));
        for var in 0..vars {
            for _ in 0..self.below(3) {
                product = &product * &Poly::var(var);
            }
        }
        product
    }

    /// A polynomial in the variables below this one.
    fn poly(&mut self, vars: Var) -> Poly {
        (0..1 + self.below(4)).fold(Poly::ZERO, |sum, _| &sum + &self.product(vars))
    }
}

/// The value at a point with rational numbers.
fn value(poly: &Poly, point: &[Rational]) -> Rational {
    let places = point.iter().enumerate();
    let number = places.fold(poly.clone(), |poly, (var, value)| {
        poly.with(var as Var, &Poly::Number(value.clone()))
    });
    number.number().expect("all variables have a value").clone()
}

fn free() -> Budget {
    Budget::unlimited()
}

#[test]
fn operators_agree_with_the_values() {
    let mut random = Random(1);
    for _ in 0..500 {
        let (a, b) = (random.poly(3), random.poly(3));
        let point: Vec<Rational> = (0..3).map(|_| random.number(4)).collect();
        let [x, y] = [&a, &b].map(|poly| value(poly, &point));
        assert_eq!(value(&(&a + &b), &point), &x + &y);
        assert_eq!(value(&(&a - &b), &point), &x - &y);
        assert_eq!(value(&(&a * &b), &point), &x * &y);
        assert_eq!(value(&-&a, &point), -&x);
        assert_eq!(
            (&a - &a, a.clone().normal()),
            (Poly::ZERO, a.scale(&Rational::from(-6)).normal())
        );
    }
}

#[test]
fn another_polynomial_can_take_the_place_of_a_variable() {
    let mut random = Random(6);
    for _ in 0..500 {
        let (a, other) = (random.poly(3), random.poly(2));
        let point: Vec<Rational> = (0..3).map(|_| random.number(4)).collect();
        let moved = [point[0].clone(), value(&other, &point), point[2].clone()];
        assert_eq!(value(&a.with(1, &other), &point), value(&a, &moved));
        let powers = a.collect(1).into_iter().rev();
        let sum = powers.fold(Poly::ZERO, |sum, factor| &(&sum * &Poly::var(1)) + &factor);
        assert_eq!(sum, a);
    }
}

#[test]
fn products_can_be_divided_and_have_a_derivative() {
    let mut random = Random(7);
    for _ in 0..500 {
        let (a, b) = (random.poly(3), random.poly(3));
        // The product rule.
        if a.top() == b.top() {
            let both = &(&a.derivative() * &b) + &(&a * &b.derivative());
            assert_eq!((&a * &b).derivative(), both);
        }
        if !b.is_zero() {
            assert_eq!((&a * &b).divide(&b), Some(a.clone()));
            let one = &(&a * &b) + &Poly::ONE;
            assert_eq!(one.divide(&b).is_some(), b.number().is_some());
        }
    }
}

#[test]
fn common_divisors_are_the_greatest() {
    let mut random = Random(2);
    let mut found = 0;
    for _ in 0..300 {
        let common = random.poly(3);
        let [left, right] = [(); 2].map(|()| &random.poly(3) * &common);
        let divisor = gcd(&left, &right, &mut free()).unwrap();
        if divisor.is_zero() {
            assert!(left.is_zero() && right.is_zero());
            continue;
        }
        let rests = [&left, &right].map(|poly| poly.divide(&divisor).expect("it divides both"));
        assert!(divisor.divide(&common).is_some() || common.is_zero());
        assert_eq!(gcd(&rests[0], &rests[1], &mut free()).unwrap(), Poly::ONE);
        if left.is_zero() || right.is_zero() {
            continue;
        }
        // Without a common divisor, the resultant isn't zero.
        for var in 0..3 {
            let [x, y] = [&rests[0], &rests[1]].map(|poly| Poly::from_powers(3, poly.collect(var)));
            assert!(!resultant(&x, &y, 3, &mut free()).unwrap().is_zero());
        }
        found += usize::from(divisor.number().is_none());
    }
    assert!(found > 100, "{found}");
}

/// Some lines such as `3x - 2`.
fn lines(random: &mut Random) -> Vec<Poly> {
    let count = random.below(4) + 1;
    let line = |_| &Poly::var(0).scale(&random.number(3)) + &Poly::Number(random.number(3));
    (0..count).map(line).collect()
}

/// The polynomial in the variable `y` with these roots.
fn with_roots(roots: &[Poly]) -> Poly {
    roots.iter().fold(Poly::ONE, |all, root| &all * &(&Poly::var(1) - root))
}

#[test]
fn a_resultant_is_the_product_of_all_differences_of_roots() {
    let mut random = Random(3);
    for _ in 0..200 {
        let (left, right) = (lines(&mut random), lines(&mut random));
        let result = resultant(&with_roots(&left), &with_roots(&right), 1, &mut free()).unwrap();
        let mut expected = Poly::ONE;
        for (a, b) in left.iter().flat_map(|a| right.iter().map(move |b| (a, b))) {
            expected = &expected * &(a - b);
        }
        assert!(result == expected || result == -&expected, "{result:?} {expected:?}");
    }
}

#[test]
fn repeated_factors_occur_once() {
    let mut random = Random(4);
    for _ in 0..200 {
        let (a, b) = (random.poly(2), random.poly(2));
        let poly = &(&(&a * &a) * &a) * &b;
        if poly.top() != Some(1) {
            continue;
        }
        let once = square_free(&poly, &mut free()).unwrap();
        assert!(poly.divide(&once).is_some());
        assert_eq!(content(&once, 1, &mut free()).unwrap(), Poly::ONE);
        let twice = gcd(&once, &once.derivative(), &mut free()).unwrap();
        assert_eq!(twice, Poly::ONE);
        // It has all roots at places where the polynomial isn't zero altogether.
        let at = Poly::Number(random.number(9));
        let [all, some] = [&poly, &once].map(|poly| poly.with(0, &at));
        if !all.is_zero() {
            assert_eq!(real_roots(&all), real_roots(&some));
        }
    }
}

#[test]
fn all_real_roots_are_found_in_their_order() {
    let mut random = Random(5);
    let x = Poly::var(0);
    for _ in 0..200 {
        let (mut poly, mut expected) = (Poly::ONE, Vec::new());
        for _ in 0..random.below(4) {
            // A quotient, some of them close to each other.
            let root = &random.number(9) + &(&random.number(3) / &1000.into());
            poly = &poly * &(&x - &Poly::Number(root.clone()));
            expected.push(f64_of(&root));
        }
        for _ in 0..random.below(4) {
            // `(x - a)^2 = b` has irrational roots, or none if b is negative.
            let (a, b) = (random.number(5), &random.number(20) * &2.into());
            let shifted = &x - &Poly::Number(a.clone());
            poly = &poly * &(&(&shifted * &shifted) - &Poly::Number(b.clone()));
            let root = f64_of(&b).sqrt();
            expected.extend([f64_of(&a) - root, f64_of(&a) + root]);
        }
        expected.retain(|root| !root.is_nan());
        expected.sort_by(f64::total_cmp);
        expected.dedup_by(|a, b| (*a - *b).abs() < 1e-9);
        let roots = real_roots(&poly);
        assert_eq!(roots.len(), expected.len(), "{poly:?}: {roots:?} {expected:?}");
        for (root, expected) in roots.iter().zip(expected) {
            assert!((root.to_f64() - expected).abs() < 1e-9, "{root:?} isn't {expected}");
            assert_eq!(sign(&poly, &mut [root.clone()], &mut free()), Ok(Ordering::Equal));
        }
        check_order(&roots);
    }
}

/// Roots are in their order, and there is always a rational number between two of them.
fn check_order(roots: &[Real]) {
    for pair in roots.windows(2) {
        assert!(pair[0] < pair[1]);
        let middle = Real::from(between(Some(&pair[0]), Some(&pair[1])));
        assert!(pair[0] < middle && middle < pair[1]);
    }
}

fn f64_of(number: &Rational) -> f64 {
    Real::from(number.clone()).to_f64()
}

/// The square root of a number that isn't a square.
fn root(number: i64) -> Real {
    let square = &(&Poly::var(0) * &Poly::var(0)) - &Poly::Number(number.into());
    real_roots(&square).pop().unwrap()
}

#[test]
fn irrational_numbers_are_exact() {
    let [two, three, six] = [2, 3, 6].map(root);
    assert_eq!(two.times(&three, &mut free()).unwrap(), six);
    assert_eq!(two.times(&two, &mut free()).unwrap(), Rational::from(2).into());
    let sum = two.plus(&three, &mut free()).unwrap();
    let square = sum.times(&sum, &mut free()).unwrap();
    let double = six.plus(&six, &mut free()).unwrap();
    assert_eq!(square, double.plus(&Rational::from(5).into(), &mut free()).unwrap());
    assert_eq!(sum.over(&three, &mut free()).unwrap().decimal(8), "1.81649658");
    assert_eq!(sum.over(&sum, &mut free()).unwrap(), Rational::ONE.into());
    let none = sum.plus(&sum.negated(), &mut free()).unwrap();
    assert_eq!(none, Rational::ZERO.into());
    assert_eq!((two.negated().decimal(5), two.floor()), ("-1.41421".into(), 1.into()));
    assert!(two.negated() < Rational::from(-1).into() && two.negated() > three.negated());
}

#[test]
fn numbers_that_are_nearly_equal_are_told_apart() {
    let two = root(2);
    // The best quotient with this denominator, and the root.
    let near = Rational::new(6625109.into(), 4684659.into());
    let difference = &Poly::var(0) - &Poly::Number(near);
    assert_ne!(sign(&difference, &mut [two], &mut free()), Ok(Ordering::Equal));
    // Two sums of roots that agree in ten digits (Graham's question about sums of roots).
    let sums = [[10, 11], [5, 18]].map(|pair| {
        let [a, b] = pair.map(root);
        a.plus(&b, &mut free()).unwrap()
    });
    assert!(sums[0] > sums[1]);
}

#[test]
fn roots_depend_on_the_point() {
    let [x, y] = [0, 1].map(Poly::var);
    // On a circle, y is the root of 2 if x is.
    let circle = &(&square(&x) + &square(&y)) - &Poly::Number(4.into());
    let mut point = vec![root(2)];
    let roots = roots_at(&circle, &mut point, &mut free()).unwrap().unwrap();
    assert_eq!(roots, [root(2).negated(), root(2)]);
    // Here it's zero everywhere, and there nowhere.
    let line = &(&square(&x) - &Poly::Number(2.into())) * &y;
    assert_eq!(roots_at(&line, &mut point, &mut free()), Ok(None));
    assert_eq!(roots_at(&(&line + &Poly::ONE), &mut point, &mut free()), Ok(Some(Vec::new())));
}

fn square(poly: &Poly) -> Poly {
    poly * poly
}

#[test]
fn roots_depend_on_all_numbers_of_the_point() {
    let [x, y, z] = [0, 1, 2].map(Poly::var);
    // `z^2 = x*y` with the roots of 2 and 8 is 4, which only shows with both of them.
    let mut point = vec![root(2), root(8)];
    let mean = &square(&z) - &(&x * &y);
    let roots = roots_at(&mean, &mut point, &mut free()).unwrap().unwrap();
    assert_eq!(roots, [-2, 2].map(|root| Rational::from(root).into()));
    // `(y - 2x) * z` is zero for all z at this point, though not for other roots.
    let flat = &(&y - &x.scale(&2.into())) * &z;
    assert_eq!(roots_at(&flat, &mut point, &mut free()), Ok(None));
    let touching = &square(&(&z - &(&x + &y))) * &(&z - &x);
    let roots = roots_at(&touching, &mut point, &mut free()).unwrap().unwrap();
    assert_eq!(roots, [root(2), root(18)]);
}
