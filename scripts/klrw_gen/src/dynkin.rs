//! Dynkin diagrams, the weights of a minuscule representation, and cup sequences.

use rustc_hash::FxHashMap;
use smallvec::SmallVec;

/// A weight in the coordinates of the fundamental weights (index `c - 1` for the colour `c`).
pub type Weight = SmallVec<[i8; 10]>;

/// The largest rank of a [`MinusculeWeight`]: a multidegree has at most 32 entries, and a diagram
/// of rank `n` with two different red labels needs `3 n + 2`.
pub const MAX_RANK: usize = 10;

/// A simply laced Dynkin diagram with Bourbaki labels `1..=rank`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagram {
    /// The letter `A`, `D` or `E`.
    pub typ: char,
    /// The number of vertices.
    pub rank: usize,
    /// The edges `(a, b)` with `a < b`, sorted.
    pub edges: Vec<(u8, u8)>,
}

impl Diagram {
    /// The diagram of type `A_n`, `D_n` or `E_6`, `E_7`, `E_8`; `ref.dynkin_edges` in Python.
    pub fn new(typ: char, n: usize) -> Result<Diagram, String> {
        let step = |i: usize| (i as u8, i as u8 + 1);
        let mut edges: Vec<(u8, u8)> = match typ {
            'A' if n >= 1 => (1..n).map(step).collect(),
            'D' if n >= 3 => {
                let mut e: Vec<_> = (1..n - 1).map(step).collect();
                e.push((n as u8 - 2, n as u8));
                e
            }
            'E' if (6..=8).contains(&n) => {
                let mut e = vec![(1, 3), (2, 4)];
                e.extend((3..n).map(step));
                e
            }
            _ => return Err(format!("unsupported type {typ}{n}")),
        };
        edges.sort_unstable();
        Ok(Diagram { typ, rank: n, edges })
    }

    /// Whether two colours are joined by an edge.
    pub fn adjacent(&self, a: u8, b: u8) -> bool {
        self.edges.contains(&(a.min(b), a.max(b)))
    }

    /// The colours joined to `c`, sorted.
    fn neighbours(&self, c: u8) -> impl Iterator<Item = u8> + '_ {
        (1..=self.rank as u8).filter(move |&d| self.adjacent(c, d))
    }

    /// The positive roots in the coordinates of the simple roots, in no particular order;
    /// `MinusculeWeight.positive_roots` in Python.
    fn positive_roots(&self) -> Vec<Vec<i32>> {
        let n = self.rank;
        let mut roots: Vec<Vec<i32>> =
            (0..n).map(|j| (0..n).map(|i| (i == j) as i32).collect()).collect();
        let mut next = 0;
        while next < roots.len() {
            let beta = roots[next].clone();
            next += 1;
            for j in 1..=n {
                let around: i32 = self.neighbours(j as u8).map(|d| beta[d as usize - 1]).sum();
                if 2 * beta[j - 1] - around == -1 {
                    let mut new = beta.clone();
                    new[j - 1] += 1;
                    if !roots.contains(&new) {
                        roots.push(new);
                    }
                }
            }
        }
        roots
    }
}

/// The weights of the minuscule representation of the fundamental weight `omega_k`, with the
/// covers `mu > mu - alpha_c` for `<mu, alpha_c> = 1`; `MinusculeWeight` in Python.
#[derive(Clone, Debug)]
pub struct MinusculeWeight {
    /// The Dynkin diagram.
    pub diagram: Diagram,
    /// The index of the fundamental weight.
    pub k: u8,
    /// The highest weight `omega_k`.
    pub top: Weight,
    /// The lowest weight `-omega_(k*)`.
    pub bottom: Weight,
    /// The index `k*` of the dual fundamental weight.
    pub dual: u8,
    /// The weights with their heights (the sum of the coefficients of `omega_k - mu` in the
    /// simple roots), in the insertion order of the Python dict `weights`.
    pub weights: Vec<(Weight, u32)>,
}

impl MinusculeWeight {
    /// The weights of `omega_k`; an error if `omega_k` is not minuscule or the rank is larger than
    /// [`MAX_RANK`].
    pub fn new(typ: char, rank: usize, k: usize) -> Result<MinusculeWeight, String> {
        if rank > MAX_RANK {
            return Err(format!("the rank {rank} is larger than {MAX_RANK}"));
        }
        let diagram = Diagram::new(typ, rank)?;
        if k == 0 || k > rank || diagram.positive_roots().iter().any(|r| r[k - 1] > 1) {
            return Err(format!("the weight omega_{k} of {typ}{rank} is not minuscule"));
        }
        let top: Weight = (1..=rank).map(|c| (c == k) as i8).collect();
        let mut out = MinusculeWeight {
            diagram,
            k: k as u8,
            bottom: top.clone(),
            top: top.clone(),
            dual: 0,
            weights: vec![(top.clone(), 0)],
        };
        let mut heights = FxHashMap::from_iter([(top.clone(), 0)]);
        let mut todo = vec![top];
        while let Some(mu) = todo.pop() {
            let height = heights[&mu] + 1;
            for c in 1..=rank as u8 {
                if mu[c as usize - 1] == 1 {
                    let nu = out.lower(&mu, c);
                    if !heights.contains_key(&nu) {
                        heights.insert(nu.clone(), height);
                        out.weights.push((nu.clone(), height));
                        todo.push(nu);
                    }
                }
            }
        }
        let mut low = out.weights.iter().filter(|(mu, _)| mu.iter().all(|&v| v <= 0));
        let bottom = low.next().ok_or("no lowest weight")?.0.clone();
        if low.next().is_some() {
            return Err("the lowest weight is not unique".into());
        }
        out.dual = bottom.iter().position(|&v| v == -1).ok_or("no dual weight")? as u8 + 1;
        out.bottom = bottom;
        Ok(out)
    }

    fn add_root(&self, mu: &Weight, c: u8, sign: i8) -> Weight {
        let mut out = mu.clone();
        out[c as usize - 1] += 2 * sign;
        for d in self.diagram.neighbours(c) {
            out[d as usize - 1] -= sign;
        }
        out
    }

    /// `mu - alpha_c`.
    fn lower(&self, mu: &Weight, c: u8) -> Weight {
        self.add_root(mu, c, -1)
    }

    /// `mu + alpha_c`; `raise_` in Python.
    fn raise(&self, mu: &Weight, c: u8) -> Weight {
        self.add_root(mu, c, 1)
    }

    /// The weights along the colours `seq` going down from `mu`, or `None` if a step is not a
    /// cover of the weight poset.
    fn path(&self, mu: &Weight, seq: &[u8]) -> Option<Vec<Weight>> {
        let mut out = vec![mu.clone()];
        for &c in seq {
            let last = &out[out.len() - 1];
            if last[c as usize - 1] != 1 {
                return None;
            }
            out.push(self.lower(last, c));
        }
        Some(out)
    }

    fn first_colour(mu: &Weight, value: i8) -> u8 {
        mu.iter().position(|&v| v == value).expect("not a weight of the representation") as u8 + 1
    }

    /// The colours of the maximal chain from `mu` down to the lowest weight that always takes
    /// the smallest colour.
    pub fn chain_down(&self, mu: &Weight) -> Vec<u8> {
        let (mut mu, mut seq) = (mu.clone(), Vec::new());
        while mu != self.bottom {
            let c = Self::first_colour(&mu, 1);
            seq.push(c);
            mu = self.lower(&mu, c);
        }
        seq
    }

    /// The colours of a maximal chain from the highest weight down to `mu` (built from `mu`
    /// upwards, always with the smallest colour).
    pub fn chain_up(&self, mu: &Weight) -> Vec<u8> {
        let (mut mu, mut seq) = (mu.clone(), Vec::new());
        while mu != self.top {
            let c = Self::first_colour(&mu, -1);
            seq.push(c);
            mu = self.raise(&mu, c);
        }
        seq.reverse();
        seq
    }

    /// The weights in an order in which a larger weight comes first: by height, then by the
    /// negated coordinates.
    pub fn linear_extension(&self) -> Vec<Weight> {
        let mut out: Vec<(u32, Weight, Weight)> = self
            .weights
            .iter()
            .map(|(mu, h)| (*h, mu.iter().map(|v| -v).collect(), mu.clone()))
            .collect();
        out.sort();
        out.into_iter().map(|t| t.2).collect()
    }
}

/// Checks that the tokens (`W2`, `V1`, ...) are a cup state of a minuscule weight: `W_k`, black
/// strands along a maximal chain from `omega_k` down to `-omega_(k*)`, `W_(k*)`.  Returns the
/// weights and the colours of the black strands; `cup_data` in Python.
pub fn cup_data(
    typ: char,
    rank: usize,
    case_weight: Option<usize>,
    tokens: &[&str],
) -> Result<(MinusculeWeight, Vec<u8>), String> {
    let label = |tok: &str| -> Result<usize, String> {
        tok.get(1..).and_then(|s| s.parse().ok()).ok_or(format!("not a strand: {tok}"))
    };
    let last = tokens.len().wrapping_sub(1);
    let reds: Vec<usize> = (0..tokens.len()).filter(|&i| tokens[i].starts_with('W')).collect();
    if reds != [0, last] {
        return Err("not a cup state: the general method needs exactly two red strands, the \
                    first and the last strand"
            .into());
    }
    let (k, dual) = (label(tokens[0])?, label(tokens[last])?);
    if let Some(w) = case_weight.filter(|&w| w != k) {
        return Err(format!(
            "the case names the weight omega_{w}, but the first red strand is labeled W{k}"
        ));
    }
    let wt = MinusculeWeight::new(typ, rank, k)?;
    if dual != wt.dual as usize {
        return Err(format!(
            "not a cup state: the last red strand must be labeled W{}, not W{dual}",
            wt.dual
        ));
    }
    let mut seq = Vec::new();
    for tok in &tokens[1..last] {
        match label(tok)? {
            c if (1..=rank).contains(&c) => seq.push(c as u8),
            _ => return Err(format!("no such colour: {tok}")),
        }
    }
    match wt.path(&wt.top, &seq) {
        Some(walk) if walk[walk.len() - 1] == wt.bottom => Ok((wt, seq)),
        _ => {
            Err("not a cup state: the black strands are not the colours of a maximal chain".into())
        }
    }
}

/// The left and the right sequence of a weight, see [`sequences`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WeightSequences {
    /// The weight `mu`.
    pub weight: Weight,
    /// The colours of a maximal chain from the highest weight down to `mu`.
    pub left: Vec<u8>,
    /// The colours of a maximal chain from `mu` down to the lowest weight.
    pub right: Vec<u8>,
}

/// The left and right sequences of every weight, in the order of `wt.weights`: for a weight on
/// the chain `seq` its two halves, else `chain_up` and `chain_down`; `sequences` in Python.
/// Panics if `seq` is not a chain of covers from the highest weight.
pub fn sequences(wt: &MinusculeWeight, seq: &[u8]) -> Vec<WeightSequences> {
    let walk = wt.path(&wt.top, seq).expect("the sequence is not a chain of the weight poset");
    wt.weights
        .iter()
        .map(|(mu, _)| {
            let (left, right) = match walk.iter().position(|nu| nu == mu) {
                Some(j) => (seq[..j].to_vec(), seq[j..].to_vec()),
                None => (wt.chain_up(mu), wt.chain_down(mu)),
            };
            WeightSequences { weight: mu.clone(), left, right }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::grading::Multigrading;

    #[test]
    fn dimensions_of_minuscule_representations() {
        let dim = |t, n, k| MinusculeWeight::new(t, n, k).unwrap().weights.len();
        assert_eq!(dim('A', 5, 3), 20);
        assert_eq!(dim('D', 5, 1), 10);
        assert_eq!(dim('D', 5, 5), 16);
        assert_eq!(dim('E', 6, 1), 27);
        assert_eq!(dim('E', 7, 7), 56);
        assert!(MinusculeWeight::new('E', 8, 8).is_err());
        assert!(MinusculeWeight::new('D', 4, 2).is_err());
        assert_eq!(MinusculeWeight::new('E', 6, 1).unwrap().dual, 6);
        assert_eq!(MinusculeWeight::new('D', 5, 5).unwrap().dual, 4);
    }

    #[test]
    fn cup_states() {
        let (wt, seq) = cup_data('A', 3, Some(2), &["W2", "V2", "V1", "V3", "V2", "W2"]).unwrap();
        assert_eq!(seq, [2, 1, 3, 2]);
        assert_eq!(wt.chain_down(&wt.top), [2, 1, 3, 2]);
        assert!(cup_data('A', 3, None, &["W2", "V2", "V1", "V2", "V3", "W2"]).is_err());
        assert!(cup_data('A', 3, None, &["W1", "V1", "V2", "V3", "W1"]).is_err());
        let error = cup_data('A', 3, Some(1), &["W2", "V2", "V1", "V3", "V2", "W2"]).unwrap_err();
        assert!(error.contains("omega_1") && error.contains("W2"), "{error}");
    }

    #[test]
    fn the_rank_is_bounded() {
        // the largest rank has a multigrading for two different red labels, a larger one an error
        let wt = MinusculeWeight::new('A', MAX_RANK, 1).unwrap();
        assert_eq!(Multigrading::new(&wt, &[wt.k, wt.dual]).size(), 32);
        assert!(MinusculeWeight::new('A', MAX_RANK + 1, 1).is_err());
        assert!(MinusculeWeight::new('D', 300, 1).is_err());
    }
}
