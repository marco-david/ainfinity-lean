//! Checks of the algebra with 18 and 29 strands that do not need the Python reference: the
//! product of three pseudo-random words is associative, homogeneous and in normal form.

use klrw_gen::*;

/// A linear congruential generator, to have the same inputs in every run.
struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) as usize % n
    }
}

/// Some dots on black strands, then `swaps` crossings, none of them of two red strands.
fn random_word(rnd: &mut Random, src: &[Strand], swaps: usize) -> Word {
    let mut out = Word::new();
    let mut st = src.to_vec();
    for i in 0..swaps {
        let k = rnd.below(src.len() - 1);
        if i % 12 == 0 && !st[k].is_red() {
            out.push(Op::dot(k));
        }
        if !(st[k].is_red() && st[k + 1].is_red()) {
            out.push(Op::cross(k));
            st.swap(k, k + 1);
        }
    }
    out
}

fn check(typ: char, rank: usize, k: usize, count: usize, swaps: usize) {
    let wt = MinusculeWeight::new(typ, rank, k).unwrap();
    let labels = [wt.k, wt.dual];
    let mut src = vec![Strand::Red(0)];
    src.extend(wt.chain_down(&wt.top).into_iter().map(Strand::Black));
    src.push(Strand::Red(1));
    let mut alg = Algebra::new(&wt.diagram, &labels);
    let grad = Multigrading::new(&wt, &labels);
    let mut rnd = Random(17);
    let (mut nonzero, mut long) = (0, 0);
    for _ in 0..count {
        let words = {
            let mut st = src.clone();
            [0; 3].map(|_| {
                let w = random_word(&mut rnd, &st, swaps);
                let end = end_state(&st, &w);
                let from = std::mem::replace(&mut st, end);
                (from, w)
            })
        };
        let [x, y, z] = words.clone().map(|(st, w)| alg.nf(&st, &w));
        let word: Vec<Op> = words.iter().flat_map(|(_, w)| w.iter().copied()).collect();
        let all = alg.nf(&src, &word);
        let (xy, yz) = (alg.mul(&src, &x, &y), alg.mul(&words[1].0, &y, &z));
        assert_eq!(alg.mul(&src, &xy, &z), all);
        assert_eq!(alg.mul(&src, &x, &yz), all);
        let deg = grad.ops(&src, &word);
        for (w, c) in &all {
            assert!(grad.monomial_exists(&(grad.ops(&src, w) - deg)));
            assert_eq!(alg.nf(&src, w).terms(), &[(w.clone(), 1)]);
            assert_ne!(*c, 0);
        }
        nonzero += !all.is_empty() as usize;
        long += (all.len() > 10) as usize;
    }
    assert!(nonzero > count / 4 && long > 0, "{nonzero} products, {long} with many terms");
}

#[test]
fn eighteen_strands() {
    check('E', 6, 1, 100, 24);
}

#[test]
fn twenty_nine_strands() {
    check('E', 7, 7, 100, 24);
}
