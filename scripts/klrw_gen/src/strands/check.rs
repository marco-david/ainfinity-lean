//! A test of a retract, independent of the way in which it was found: the identities that Lean
//! tests (`RawRetract.Equations` in `KLRW/Certificate/Strand/RawRetract.lean`), modulo the prime.

use super::block::{add_to, Block, Calculus, Line};
use super::cancel::Retract;
use super::modular::fraction;
use crate::types::{Elt, Strand};
use rayon::prelude::*;
use std::ops::AddAssign;

/// The size of the products in the tests: products of entries, and pairs of a term of the first
/// factor and a term of the second.
#[derive(Clone, Copy, Default, Debug)]
pub struct Cost {
    /// The products of two entries.
    pub products: u64,
    /// The pairs of terms.
    pub pairs: u64,
}

impl AddAssign for Cost {
    fn add_assign(&mut self, other: Cost) {
        self.products += other.products;
        self.pairs += other.pairs;
    }
}

/// A row times a matrix, added to `out` with the sign `c`.
fn multiply(
    calc: &mut Calculus,
    st: &[Strand],
    row: &Line,
    matrix: &dyn Fn(u32) -> Line,
    (out, c): (&mut Line, i64),
    cost: &mut Cost,
) {
    for (&b, x) in row {
        let other = matrix(b);
        cost.products += other.len() as u64;
        cost.pairs += x.len() as u64 * other.values().map(|y| y.len() as u64).sum::<u64>();
        calc.mul_line(st, x, &other, out, c);
    }
}

/// The matrix with the idempotents of a block on the diagonal.
fn diagonal(m: &Block) -> impl Fn(u32) -> Line + '_ {
    |a| Line::from([(a, m.summands[a as usize].idem.clone())])
}

/// A column with the key 0 for the one target.
fn column(x: &Line) -> impl Fn(u32) -> Line + '_ {
    |a| x.get(&a).map(|x| Line::from([(0, x.clone())])).unwrap_or_default()
}

/// Tests one equation: the sum of the products `x ; y` with their signs, and of the row `x` if
/// there is no `y`, is 0.
struct Test<'a> {
    calc: &'a mut Calculus,
    cost: Cost,
}

type Term<'a> = (&'a Line, Option<&'a dyn Fn(u32) -> Line>, i64);

impl Test<'_> {
    fn zero(&mut self, name: &str, a: usize, st: &[Strand], terms: &[Term]) -> Result<(), String> {
        let mut sum = Line::new();
        for (x, y, c) in terms {
            match y {
                Some(y) => multiply(self.calc, st, x, y, (&mut sum, *c), &mut self.cost),
                None => x.iter().for_each(|(&b, x)| add_to(&mut sum, b, x.clone(), *c)),
            }
        }
        if sum.is_empty() {
            Ok(())
        } else {
            Err(format!("{name}: wrong in the row {a}"))
        }
    }
}

/// Runs `f` for all rows in parallel and adds up the costs.
fn all_rows(
    calc: &Calculus,
    n: usize,
    f: impl Fn(&mut Test, usize) -> Result<(), String> + Sync,
) -> Result<Cost, String> {
    let parts = (0..n).into_par_iter().map_init(
        || calc.fresh(),
        |calc, a| {
            let mut test = Test { calc, cost: Cost::default() };
            f(&mut test, a).map(|()| test.cost)
        },
    );
    parts.try_reduce(Cost::default, |mut a, b| {
        a += b;
        Ok(a)
    })
}

/// Tests that `r` is a retract of `big`, and returns the size of the products.
pub fn retract(calc: &Calculus, big: &Block, r: &Retract) -> Result<Cost, String> {
    let (small, unit) = (&r.small, |a: usize| a as u32);
    let (e, e2) = (diagonal(small), diagonal(big));
    let (d, d2) = (|a: u32| small.d[a as usize].clone(), |a: u32| big.d[a as usize].clone());
    let (f, g) = (|a: u32| r.f[a as usize].clone(), |a: u32| r.g[a as usize].clone());
    let mut cost = all_rows(calc, small.len(), |test, a| {
        let st = &small.summands[a].state;
        let (row, dm, own) = (&r.f[a], &small.d[a], e(unit(a)));
        test.zero("f ; 1 = f", a, st, &[(row, Some(&e2), 1), (row, None, -1)])?;
        test.zero("1 ; f = f", a, st, &[(&own, Some(&f), 1), (row, None, -1)])?;
        test.zero("f ; d = d ; f", a, st, &[(row, Some(&d2), 1), (dm, Some(&f), -1)])?;
        test.zero("f ; g = 1", a, st, &[(row, Some(&g), 1), (&own, None, -1)])?;
        test.zero("d ; 1 = d", a, st, &[(dm, Some(&e), 1), (dm, None, -1)])?;
        let u = column(&small.u)(unit(a));
        test.zero("u = f ; u", a, st, &[(row, Some(&column(&big.u)), 1), (&u, None, -1)])
    })?;
    cost += all_rows(calc, big.len(), |test, a| {
        let st = &big.summands[a].state;
        let (row, dk, own) = (&r.g[a], &big.d[a], e2(unit(a)));
        test.zero("g ; 1 = g", a, st, &[(row, Some(&e), 1), (row, None, -1)])?;
        test.zero("1 ; g = g", a, st, &[(&own, Some(&g), 1), (row, None, -1)])?;
        test.zero("g ; d = d ; g", a, st, &[(row, Some(&d), 1), (dk, Some(&g), -1)])
    })?;
    cost += all_rows(calc, 1, |test, a| {
        let st = &big.point;
        test.zero("v ; 1 = v", a, st, &[(&small.v, Some(&e), 1), (&small.v, None, -1)])?;
        test.zero("h ; 1 = h", a, st, &[(&r.h, Some(&e2), 1), (&r.h, None, -1)])?;
        let terms: [Term; 3] = [(&small.v, Some(&f), 1), (&r.h, Some(&d2), 1), (&big.v, None, -1)];
        test.zero("v ; f + h ; d = v", a, st, &terms)
    })?;
    Ok(cost)
}

/// Tests that `f` is a chain map from `left` to `right`, with idempotents absorbed.
pub fn chain_map(calc: &Calculus, left: &Block, right: &Block, f: &[Line]) -> Result<Cost, String> {
    let (e, e2) = (diagonal(left), diagonal(right));
    let (d, map) = (|a: u32| right.d[a as usize].clone(), |a: u32| f[a as usize].clone());
    all_rows(calc, left.len(), |test, a| {
        let (st, row, own) = (&left.summands[a].state, &f[a], e(a as u32));
        test.zero("map ; 1 = map", a, st, &[(row, Some(&e2), 1), (row, None, -1)])?;
        test.zero("1 ; map = map", a, st, &[(&own, Some(&map), 1), (row, None, -1)])?;
        test.zero("map ; d = d ; map", a, st, &[(row, Some(&d), 1), (&left.d[a], Some(&map), -1)])
    })
}

/// The least common multiple of the denominators of the numbers, and the largest numerator; `None`
/// if a number is not a fraction that the prime can represent.
pub fn denominators<'a>(elements: impl IntoIterator<Item = &'a Elt>) -> Option<(i64, i64)> {
    let (mut all, mut most) = (1, 0);
    for (_, c) in elements.into_iter().flatten() {
        let (n, d) = fraction(*c)?;
        let (mut a, mut b) = (all, d);
        while b != 0 {
            (a, b) = (b, a % b);
        }
        all = all / a * d;
        most = most.max(n.abs());
    }
    Some((all, most))
}
