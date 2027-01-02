//! Objects as sums of shifted runs with coefficients, and the numbers of their endomorphisms.
//!
//! What is left of an object after some pieces are split off is the object minus the pieces.  The
//! basis of the morphisms between two lists of runs gives their number in every degree, so the
//! number of the endomorphisms of a difference is known without a computation with diagrams.

use super::block::Calculus;
use super::thick::{arranged, Cosets, Runs};
use crate::types::Strand;
use std::collections::BTreeMap;
use std::ops::RangeInclusive;

/// A sum of shifted runs: the coefficients by the runs and the shifts.  An object `x` has the
/// summand `k` with the shift `d` if the map from `x` to `k` has the normalized degree `d`.
#[derive(Clone, Default)]
pub struct Class(BTreeMap<Runs, BTreeMap<i32, i64>>);

impl Class {
    /// The object of some runs.
    pub fn of_runs(runs: Runs) -> Class {
        Class(BTreeMap::from([(runs, BTreeMap::from([(0, 1)]))]))
    }

    fn add_runs(&mut self, runs: &Runs, shift: i32, c: i64) {
        if !self.0.contains_key(runs) {
            self.0.insert(runs.clone(), BTreeMap::new());
        }
        let own = self.0.get_mut(runs).expect("it was inserted");
        let value = own.entry(shift).or_insert(0);
        *value += c;
        if *value == 0 {
            own.remove(&shift);
            if own.is_empty() {
                self.0.remove(runs);
            }
        }
    }

    /// The runs with their shifts and coefficients.
    fn terms(&self) -> impl Iterator<Item = (&Runs, i32, i64)> {
        self.0.iter().flat_map(|(runs, own)| own.iter().map(move |(&shift, &c)| (runs, shift, c)))
    }

    /// Subtracts `x` with a shift.
    pub fn subtract(&mut self, x: &Class, by: i32) {
        x.terms().for_each(|(runs, shift, c)| self.add_runs(runs, shift + by, -c));
    }

    /// The sum with other runs for each of its runs.
    pub fn map(&self, new: impl Fn(&Runs) -> Runs) -> Class {
        let mut out = Class::default();
        self.terms().for_each(|(runs, shift, c)| out.add_runs(&new(runs), shift, c));
        out
    }

    /// The sum with isomorphic runs written in the same way.
    pub fn arranged(&self, calc: &Calculus) -> Class {
        self.map(|runs| arranged(calc, runs))
    }

    /// The objects side by side, where all runs of `second` begin with the same `by` strands that
    /// are not there.
    pub fn product(&self, second: &Class, by: usize) -> Class {
        let mut out = Class::default();
        for (x, d, a) in self.terms() {
            for (y, e, b) in second.terms() {
                out.add_runs(&[&x[..], &y[by..]].concat(), d + e, a * b);
            }
        }
        out
    }

    /// The sum with other names of the strands.
    pub fn renamed(&self, name: impl Fn(Strand) -> Strand) -> Class {
        self.map(|runs| runs.iter().map(|&(s, m)| (name(s), m)).collect())
    }

    /// For every given degree the number of elements of a basis of the morphisms to `y` with at
    /// most this normalized degree.
    fn numbers(&self, calc: &Calculus, y: &Class, degrees: RangeInclusive<i32>) -> Vec<i64> {
        let mut out = vec![0; degrees.clone().count()];
        for (r, a) in &self.0 {
            for (s, b) in &y.0 {
                // from `r` with the shift `d` to `s` with the shift `e` the degree changes by
                // `e - d`
                let shifts =
                    || a.iter().flat_map(|(d, x)| b.iter().map(move |(e, y)| (e - d, x * y)));
                let most = shifts().map(|p| p.0).max().expect("there are no empty sums");
                let cosets = Cosets::new(calc, r, s);
                let numbers = cosets.numbers(most + degrees.end());
                let up_to = |d: i32| match d - cosets.least() {
                    above if above < 0 => 0,
                    above => numbers[above as usize / 2],
                };
                for (n, degree) in out.iter_mut().zip(degrees.clone()) {
                    *n += shifts().map(|(d, c)| c * up_to(degree + d)).sum::<i64>();
                }
            }
        }
        out
    }

    /// The dimensions of the spaces of morphisms to `y` of the given normalized degrees.
    pub fn dimensions(&self, calc: &Calculus, y: &Class, d: RangeInclusive<i32>) -> Vec<i64> {
        let numbers = self.numbers(calc, y, d.start() - 1..=*d.end());
        numbers.windows(2).map(|n| n[1] - n[0]).collect()
    }

    /// The least normalized degree of a morphism to the object of some runs.
    pub fn least(&self, calc: &Calculus, runs: &Runs) -> i32 {
        let own = |(r, a): (&Runs, &BTreeMap<i32, i64>)| {
            let shift = a.keys().next().expect("there are no empty sums");
            Cosets::new(calc, r, runs).least() + shift
        };
        let first = self.0.iter().map(own).min().expect("the object is not 0");
        let y = Class::of_runs(runs.clone());
        // in the lowest degrees the terms can cancel
        let found = (first..).step_by(4).find_map(|start| {
            let numbers = self.numbers(calc, &y, start..=start + 3);
            Some(start + numbers.iter().position(|&n| n != 0)? as i32)
        });
        found.expect("there are morphisms to all runs of the strands")
    }

    /// The number of elements of a basis of the endomorphisms of degree at most 0.  It is 0 for the
    /// object 0 and 1 for a kind, and greater for all other objects.
    pub fn size(&self, calc: &Calculus) -> i64 {
        self.numbers(calc, self, 0..=0)[0]
    }

    /// How much smaller the size is without the kind `k` with the shift `by`.
    pub fn share(&self, calc: &Calculus, k: &Class, by: i32) -> i64 {
        self.numbers(calc, k, by..=by)[0] + k.numbers(calc, self, -by..=-by)[0] - 1
    }

    /// Whether there are morphisms of degree at most 0 to the kind `k`.  Otherwise `k` does not
    /// occur: with a shift it also occurs with the opposite one.
    pub fn may_contain(&self, calc: &Calculus, k: &Class) -> bool {
        self.numbers(calc, k, 0..=0)[0] != 0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dynkin::cup_data;
    use Strand::{Black, Red};

    /// `D4, w1`.
    fn calculus() -> Calculus {
        let tokens = ["W1", "V1", "V2", "V3", "V4", "V2", "V1", "W1"];
        let (wt, _) = cup_data('D', 4, Some(1), &tokens).unwrap();
        Calculus::new(&wt, [wt.dual, wt.k])
    }

    /// Two strands with the same label are two copies of their divided power.
    #[test]
    fn differences() {
        let calc = calculus();
        let mut x = Class::of_runs(vec![(Red(0), 1), (Black(2), 1), (Black(2), 1)]);
        let k = Class::of_runs(vec![(Red(0), 1), (Black(2), 2)]);
        // the crossing, and in degree 0 the identity and the two dots on the crossing
        assert_eq!(x.dimensions(&calc, &x, -3..=0), [0, 1, 0, 3]);
        assert_eq!(x.dimensions(&calc, &k, -2..=2), [0, 1, 0, 2, 0]);
        assert_eq!([k.size(&calc), x.size(&calc), x.share(&calc, &k, 1)], [1, 4, 3]);
        x.subtract(&k, 1);
        // now `x` is `k` with the shift -1
        assert!(x.size(&calc) == 1 && x.may_contain(&calc, &k));
        assert_eq!(x.dimensions(&calc, &k, -2..=0), [0, 1, 0]);
        assert_eq!(x.least(&calc, &vec![(Red(0), 1), (Black(2), 2)]), -1);
        assert_eq!(x.share(&calc, &k, -1), 1);
        x.subtract(&k, -1);
        assert_eq!(x.numbers(&calc, &k, 9..=9), [0]);
        assert!(x.size(&calc) == 0 && !x.may_contain(&calc, &k));
    }

    /// The numbers of basis elements are those of the words that are listed.
    #[test]
    fn numbers_of_words() {
        let calc = calculus();
        let strands = |s: &[(u8, u8)]| -> Runs {
            std::iter::once((Red(0), 1)).chain(s.iter().map(|&(c, m)| (Black(c), m))).collect()
        };
        let x = strands(&[(2, 1), (1, 1), (3, 1), (2, 2), (4, 1), (1, 1)]);
        let y = strands(&[(2, 2), (1, 2), (4, 1), (2, 1), (3, 1)]);
        for (x, y) in [(&x, &x), (&x, &y), (&y, &x), (&y, &y)] {
            let cosets = Cosets::new(&calc, x, y);
            let (least, mut sum) = (cosets.least(), 0);
            let numbers = cosets.numbers(least + 9);
            assert_eq!(numbers.len(), 5);
            for (d, n) in (least..).step_by(2).zip(numbers) {
                sum += cosets.words(d).len() as i64;
                assert_eq!(n, sum);
            }
            assert!(sum > 100 && cosets.numbers(least - 1).is_empty());
        }
    }
}
