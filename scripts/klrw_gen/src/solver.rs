//! Exact sparse linear algebra over the integers: a column echelon form with solutions and
//! kernel.
//!
//! The arithmetic is checked.  A computation starts with 64-bit integers ([`IntSolver`]) or with
//! 32-bit integers (the functions) and is done again with a wider type, at most 128 bits, if a
//! number does not fit.  The functions panic if 128 bits do not suffice, or if an entry of an
//! answer does not fit into 64 bits.

use std::cell::OnceCell;
use std::cmp::Ordering;

/// A sparse vector: pairs of an index and a nonzero value, sorted by the index.
pub type Sparse = Vec<(u32, i64)>;

/// A number does not fit into the integer type; then the wider type is tried.
#[derive(Debug)]
pub(crate) struct Overflow;

/// Integers with checked operations.
pub(crate) trait Int: Copy + Ord + Default {
    fn from_i64(v: i64) -> Result<Self, Overflow>;
    fn to_i64(self) -> Option<i64>;
    fn is_zero(self) -> bool;
    fn sub(self, other: Self) -> Result<Self, Overflow>;
    fn mul(self, other: Self) -> Result<Self, Overflow>;
    fn abs(self) -> Result<Self, Overflow>;
    /// Quotient rounded down and whether the division is exact, as `//` and `%` in Python.
    fn div_floor(self, other: Self) -> Result<(Self, bool), Overflow>;
}

macro_rules! int {
    ($t:ty) => {
        impl Int for $t {
            #[inline]
            fn from_i64(v: i64) -> Result<$t, Overflow> {
                <$t>::try_from(v).map_err(|_| Overflow)
            }
            fn to_i64(self) -> Option<i64> {
                self.try_into().ok()
            }
            #[inline]
            fn is_zero(self) -> bool {
                self == 0
            }
            #[inline]
            fn sub(self, other: $t) -> Result<$t, Overflow> {
                self.checked_sub(other).ok_or(Overflow)
            }
            #[inline]
            fn mul(self, other: $t) -> Result<$t, Overflow> {
                self.checked_mul(other).ok_or(Overflow)
            }
            #[inline]
            fn abs(self) -> Result<$t, Overflow> {
                self.checked_abs().ok_or(Overflow)
            }
            #[inline]
            fn div_floor(self, other: $t) -> Result<($t, bool), Overflow> {
                let q = self.checked_div(other).ok_or(Overflow)?;
                let r = self - q * other;
                Ok((q - (r != 0 && (r < 0) != (other < 0)) as $t, r == 0))
            }
        }
    };
}
int!(i32);
int!(i64);
int!(i128);

type Column<T> = Vec<(u32, T)>;

/// The columns with entries of another integer type, without zeros.
fn convert<T: Int>(columns: &[Sparse]) -> Result<Vec<Column<T>>, Overflow> {
    let column = |c: &Sparse| {
        c.iter().filter(|e| e.1 != 0).map(|&(r, v)| Ok((r, T::from_i64(v)?))).collect()
    };
    columns.iter().map(column).collect()
}

/// The number of rows of a matrix: one more than the largest row of an entry.
fn row_count<T>(columns: &[Column<T>]) -> usize {
    columns.iter().filter_map(|c| c.last()).map(|e| e.0 as usize + 1).max().unwrap_or(0)
}

/// Panics if the entries of a column are not sorted by the row.
fn assert_sorted(columns: &[Sparse]) {
    let sorted = columns.iter().all(|c| c.windows(2).all(|w| w[0].0 < w[1].0));
    assert!(sorted, "the entries of a column must be sorted by the row");
}

/// A right side as a dense vector with `rows` entries; `None` if it has a nonzero entry beyond.
fn dense<T: Int>(rows: usize, rhs: &[(u32, i64)]) -> Result<Option<Vec<T>>, Overflow> {
    let mut out = vec![T::default(); rows];
    for &(r, v) in rhs.iter().filter(|e| e.1 != 0) {
        match out.get_mut(r as usize) {
            Some(x) => *x = T::from_i64(v)?,
            None => return Ok(None),
        }
    }
    Ok(Some(out))
}

/// The first of the columns `cand` whose leading entry has the least absolute value, as `min` in
/// Python.  There must be a candidate, and all must have their leading entry in the same row.
fn smallest<T: Int>(l: &[Column<T>], cand: &[u32]) -> Result<u32, Overflow> {
    let mut best: Option<(T, u32)> = None;
    for &j in cand {
        let v = l[j as usize][0].1.abs()?;
        if best.is_none_or(|b| v < b.0) {
            best = Some((v, j));
        }
    }
    Ok(best.expect("a candidate").1)
}

/// `x - t * k`, written to `x`, for a dense vector `x` and a sparse vector `k`.
fn sub_sparse<T: Int>(x: &mut [T], k: &[(u32, T)], t: T) -> Result<(), Overflow> {
    for &(j, v) in k {
        x[j as usize] = x[j as usize].sub(t.mul(v)?)?;
    }
    Ok(())
}

/// The sum of the absolute values and the number of the nonzero entries of `x - t * k` at the
/// support of `k`; the other entries do not change.
fn size_after<T: Int>(x: &[T], k: &[(u32, T)], t: T) -> Result<(T, usize), Overflow> {
    // `minus` is the negated sum, since `sub` is the only addition of `Int`
    let (mut minus, mut len) = (T::default(), 0);
    for &(j, v) in k {
        let y = x[j as usize].sub(t.mul(v)?)?;
        if !y.is_zero() {
            minus = minus.sub(y.abs()?)?;
            len += 1;
        }
    }
    Ok((T::default().sub(minus)?, len))
}

/// The multiples `t` of `k` that [`shorten`] tries, as sorted pairs `(|t|, t)`: `1`, `-1` and the
/// quotients of the entries of `x` by those of `k`, rounded down and up (0 can be among them).
fn multiples<T: Int>(x: &[T], k: &[(u32, T)]) -> Result<Vec<(T, T)>, Overflow> {
    let (zero, one) = (T::default(), T::from_i64(1)?);
    let mut out = vec![(one, one), (one, zero.sub(one)?)];
    for &(j, v) in k {
        let value = x[j as usize];
        if !value.is_zero() {
            let down = value.div_floor(v)?.0;
            let up = zero.sub(zero.sub(value)?.div_floor(v)?.0)?;
            out.push((down.abs()?, down));
            out.push((up.abs()?, up));
        }
    }
    out.sort_unstable();
    out.dedup();
    Ok(out)
}

/// Subtracts from `x` the multiple of the kernel vector `k` that makes it smallest, see
/// [`size_after`]; returns whether `x` changed.
fn shorten<T: Int>(x: &mut [T], k: &[(u32, T)]) -> Result<bool, Overflow> {
    if k.iter().all(|&(j, _)| x[j as usize].is_zero()) {
        // every multiple of `k` would make `x` larger
        return Ok(false);
    }
    let (mut best, mut arg) = (size_after(x, k, T::default())?, None);
    for (_, t) in multiples(x, k)?.into_iter().filter(|t| !t.1.is_zero()) {
        let new = size_after(x, k, t)?;
        if new < best {
            (best, arg) = (new, Some(t));
        }
    }
    let Some(t) = arg else { return Ok(false) };
    sub_sparse(x, k, t)?;
    Ok(true)
}

/// `x - k * y` for sorted sparse vectors, written to `out`; `fresh` is called for the indices
/// that `x` does not have.
fn sub_multiple<T: Int>(
    x: &[(u32, T)],
    y: &[(u32, T)],
    k: T,
    out: &mut Column<T>,
    mut fresh: impl FnMut(u32),
) -> Result<(), Overflow> {
    out.clear();
    out.reserve(x.len() + y.len());
    let (mut i, mut j) = (0, 0);
    while i < x.len() && j < y.len() {
        match x[i].0.cmp(&y[j].0) {
            Ordering::Less => {
                out.push(x[i]);
                i += 1;
            }
            Ordering::Greater => {
                out.push((y[j].0, T::default().sub(k.mul(y[j].1)?)?));
                fresh(y[j].0);
                j += 1;
            }
            Ordering::Equal => {
                let v = x[i].1.sub(k.mul(y[j].1)?)?;
                if !v.is_zero() {
                    out.push((x[i].0, v));
                }
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&x[i..]);
    for &(r, v) in &y[j..] {
        out.push((r, T::default().sub(k.mul(v)?)?));
        fresh(r);
    }
    Ok(())
}

/// The column echelon form `L = A U` with `U` unimodular.
struct Core<T> {
    l: Vec<Column<T>>,
    u: Vec<Column<T>>,
    /// The pivots `(row, column)` in the order of the rows.
    pivots: Vec<(u32, u32)>,
    is_pivot: Vec<bool>,
    rows: usize,
}

impl<T: Int> Core<T> {
    fn new(columns: &[Sparse]) -> Result<Core<T>, Overflow> {
        let l: Vec<Column<T>> = convert(columns)?;
        let one = T::from_i64(1)?;
        let u = (0..l.len()).map(|j| vec![(j as u32, one)]).collect();
        let rows = row_count(&l);
        let is_pivot = vec![false; l.len()];
        let mut core = Core { l, u, pivots: Vec::new(), is_pivot, rows };
        core.reduce()?;
        Ok(core)
    }

    fn reduce(&mut self) -> Result<(), Overflow> {
        // for each row the columns that had a nonzero entry there at some time
        let mut occ: Vec<Vec<u32>> = vec![Vec::new(); self.rows];
        for (j, c) in self.l.iter().enumerate() {
            for e in c {
                occ[e.0 as usize].push(j as u32);
            }
        }
        let mut buffer = Vec::new();
        for r in 0..self.rows {
            let mut cand = std::mem::take(&mut occ[r]);
            cand.sort_unstable();
            cand.dedup();
            // a column that is not a pivot column is zero in the rows before `r`
            let in_row =
                |l: &[Column<T>], j: u32| l[j as usize].first().is_some_and(|e| e.0 as usize == r);
            cand.retain(|&j| !self.is_pivot[j as usize] && in_row(&self.l, j));
            while cand.len() > 1 {
                let p = smallest(&self.l, &cand)?;
                let (lp, up) = (
                    std::mem::take(&mut self.l[p as usize]),
                    std::mem::take(&mut self.u[p as usize]),
                );
                for &q in cand.iter().filter(|&&q| q != p) {
                    let (lq, uq) = (&mut self.l[q as usize], &mut self.u[q as usize]);
                    let k = lq[0].1.div_floor(lp[0].1)?.0;
                    sub_multiple(lq, &lp, k, &mut buffer, |row| occ[row as usize].push(q))?;
                    std::mem::swap(lq, &mut buffer);
                    sub_multiple(uq, &up, k, &mut buffer, |_| ())?;
                    std::mem::swap(uq, &mut buffer);
                }
                self.l[p as usize] = lp;
                self.u[p as usize] = up;
                cand.retain(|&j| in_row(&self.l, j));
            }
            if let Some(&p) = cand.first() {
                self.pivots.push((r as u32, p));
                self.is_pivot[p as usize] = true;
            }
        }
        Ok(())
    }

    fn kernel(&self) -> impl Iterator<Item = &Column<T>> {
        (0..self.l.len()).filter(|&j| !self.is_pivot[j]).map(|j| &self.u[j])
    }

    /// A solution as a dense vector.
    fn solve(&self, rhs: &[(u32, i64)]) -> Result<Option<Vec<T>>, Overflow> {
        let Some(mut res) = dense::<T>(self.rows, rhs)? else { return Ok(None) };
        // first the combination of the columns of `L` alone: if there is no solution, the numbers
        // can become large before this is seen
        let mut combination = Vec::new();
        for &(r, p) in &self.pivots {
            let val = res[r as usize];
            if val.is_zero() {
                continue;
            }
            let column = &self.l[p as usize];
            let (t, exact) = val.div_floor(column[0].1)?;
            if !exact {
                return Ok(None);
            }
            sub_sparse(&mut res, column, t)?;
            combination.push((p, t));
        }
        if !res.iter().all(|v| v.is_zero()) {
            return Ok(None);
        }
        let mut x = vec![T::default(); self.l.len()];
        for (p, t) in combination {
            sub_sparse(&mut x, &self.u[p as usize], T::default().sub(t)?)?;
        }
        Ok(Some(x))
    }

    /// The solution of [`Core::solve`], made smaller with the kernel vectors in at most 20 rounds.
    fn solve_reduced(&self, rhs: &[(u32, i64)]) -> Result<Option<Vec<T>>, Overflow> {
        let Some(mut x) = self.solve(rhs)? else { return Ok(None) };
        self.reduce_size(&mut x)?;
        Ok(Some(x))
    }

    /// Makes the solution `x` smaller with the kernel vectors in at most 20 rounds.
    fn reduce_size(&self, x: &mut [T]) -> Result<(), Overflow> {
        for _ in 0..20 {
            let mut better = false;
            for k in self.kernel() {
                better |= shorten(x, k)?;
            }
            if !better {
                break;
            }
        }
        Ok(())
    }
}

/// The elimination of [`Core::reduce`] without the matrix `U`, one row after the other: the
/// column operations are recorded instead, and a pivot column is given away when it is found.
struct Elimination<T> {
    l: Vec<Column<T>>,
    /// The columns that are not pivot columns, by the row of their first entry.
    leading: Vec<Vec<u32>>,
    /// The operations `(q, p, k)`: `column q -= k * column p`, if they are recorded.
    operations: Vec<(u32, u32, T)>,
    /// Whether the operations are recorded.
    record: bool,
    buffer: Column<T>,
}

impl<T: Int> Elimination<T> {
    fn new(columns: &[Sparse], rows: usize, record: bool) -> Result<Elimination<T>, Overflow> {
        let l: Vec<Column<T>> = convert(columns)?;
        let mut leading: Vec<Vec<u32>> = vec![Vec::new(); rows];
        for (j, c) in l.iter().enumerate() {
            if let Some(e) = c.first() {
                leading[e.0 as usize].push(j as u32);
            }
        }
        Ok(Elimination { l, leading, operations: Vec::new(), record, buffer: Vec::new() })
    }

    /// Reduces the columns with an entry in the row `r` until at most one is left, the pivot
    /// column of the row, and returns it with its number.  The earlier rows must be done.
    fn pivot(&mut self, r: usize) -> Result<Option<(u32, Column<T>)>, Overflow> {
        // these are all columns with an entry in the row: those of the earlier pivots are gone,
        // and the others are zero in the rows before `r`
        let mut cand = std::mem::take(&mut self.leading[r]);
        cand.sort_unstable();
        while cand.len() > 1 {
            let p = smallest(&self.l, &cand)?;
            let lp = std::mem::take(&mut self.l[p as usize]);
            for &q in cand.iter().filter(|&&q| q != p) {
                self.subtract(q, p, &lp)?;
            }
            self.l[p as usize] = lp;
            cand.retain(|&j| match self.l[j as usize].first() {
                Some(e) if e.0 as usize == r => true,
                Some(e) => {
                    self.leading[e.0 as usize].push(j);
                    false
                }
                None => false,
            });
        }
        Ok(cand.first().map(|&p| (p, std::mem::take(&mut self.l[p as usize]))))
    }

    /// Subtracts from the column `q` the multiple of the column `p`, given as `lp`, that leaves
    /// the remainder of the division of their leading entries, and records this if asked.
    fn subtract(&mut self, q: u32, p: u32, lp: &Column<T>) -> Result<(), Overflow> {
        let lq = &mut self.l[q as usize];
        let k = lq[0].1.div_floor(lp[0].1)?.0;
        sub_multiple(lq, lp, k, &mut self.buffer, |_| ())?;
        // a copy without spare room
        lq.clear();
        lq.shrink_to(self.buffer.len());
        lq.extend_from_slice(&self.buffer);
        if self.record {
            self.operations.push((q, p, k));
        }
        Ok(())
    }

    /// Turns the coefficients `x` of the pivot columns into those of the original columns: the
    /// operations are applied in the reversed order.
    fn apply_operations(&self, x: &mut [T]) -> Result<(), Overflow> {
        for &(q, p, k) in self.operations.iter().rev() {
            if !x[q as usize].is_zero() {
                x[p as usize] = x[p as usize].sub(k.mul(x[q as usize])?)?;
            }
        }
        Ok(())
    }
}

/// A right side in the pivot columns of an [`Elimination`]: the coefficients, and the elimination.
type Reduced<T> = (Vec<T>, Elimination<T>);

/// Reduces the right side along with the columns, see [`Elimination`]; `None` if it cannot be
/// reduced to 0, which means that there is no solution.  With `record` the column operations are
/// kept, which turn the coefficients of the pivot columns into a solution.
///
/// A pivot column can be forgotten as soon as it is found, and the elimination ends when the right
/// side is 0 (the later pivot columns have the coefficient 0) or cannot be reduced at a row.
fn eliminate<T: Int>(
    columns: &[Sparse],
    rhs: &[(u32, i64)],
    record: bool,
) -> Result<Option<Reduced<T>>, Overflow> {
    let rows = row_count(columns);
    let Some(mut res) = dense::<T>(rows, rhs)? else { return Ok(None) };
    // the number of nonzero entries of the right side
    let mut left = res.iter().filter(|v| !v.is_zero()).count();
    let mut elimination = Elimination::new(columns, rows, record)?;
    let mut x = vec![T::default(); columns.len()];
    for r in 0..rows {
        if left == 0 {
            break;
        }
        let pivot = elimination.pivot(r)?;
        if res[r].is_zero() {
            continue;
        }
        let Some((p, column)) = pivot else { return Ok(None) };
        let (t, exact) = res[r].div_floor(column[0].1)?;
        if !exact {
            return Ok(None);
        }
        for (r, v) in column {
            let entry = &mut res[r as usize];
            let before = entry.is_zero();
            *entry = entry.sub(t.mul(v)?)?;
            left = left + before as usize - entry.is_zero() as usize;
        }
        x[p as usize] = t;
    }
    Ok((left == 0).then_some((x, elimination)))
}

/// The solution of [`IntSolver::solve`] for one right side, as a dense vector, with less memory.
fn solve_once<T: Int>(columns: &[Sparse], rhs: &[(u32, i64)]) -> Result<Option<Vec<T>>, Overflow> {
    let Some((mut x, elimination)) = eliminate::<T>(columns, rhs, true)? else { return Ok(None) };
    elimination.apply_operations(&mut x)?;
    Ok(Some(x))
}

impl Core<i64> {
    fn widen(&self) -> Core<i128> {
        let wide = |cs: &[Column<i64>]| {
            cs.iter().map(|c| c.iter().map(|&(r, v)| (r, v as i128)).collect()).collect()
        };
        Core {
            l: wide(&self.l),
            u: wide(&self.u),
            pivots: self.pivots.clone(),
            is_pivot: self.is_pivot.clone(),
            rows: self.rows,
        }
    }
}

fn entry<T: Int>(j: usize, v: T) -> (u32, i64) {
    (j as u32, v.to_i64().expect("klrw_gen: an entry of a solution or kernel exceeds 64 bits"))
}

fn sparse<T: Int>(x: &[T]) -> Sparse {
    x.iter().enumerate().filter(|e| !e.1.is_zero()).map(|(j, &v)| entry(j, v)).collect()
}

pub(crate) fn checked<R>(x: Result<R, Overflow>) -> R {
    x.unwrap_or_else(|_| panic!("klrw_gen: a number in the integer solver exceeds 128 bits"))
}

/// The column echelon form of an integer matrix by integer column operations, with the pivot
/// choices of `IntSolver` in `scripts/klrw_linalg.py`.
pub struct IntSolver {
    narrow: Option<Core<i64>>,
    wide: OnceCell<Core<i128>>,
}

impl IntSolver {
    /// The echelon form of the matrix with the given columns, each sorted by the row.  The
    /// rows are treated in the order of their indices: these must be the ranks of the row keys
    /// in the order of Python's `sorted`.  Panics if a column is not sorted.
    pub fn new(columns: &[Sparse]) -> IntSolver {
        assert_sorted(columns);
        match Core::new(columns) {
            Ok(core) => IntSolver { narrow: Some(core), wide: OnceCell::new() },
            Err(Overflow) => {
                IntSolver { narrow: None, wide: OnceCell::from(checked(Core::new(columns))) }
            }
        }
    }

    fn wide(&self) -> &Core<i128> {
        self.wide.get_or_init(|| self.narrow.as_ref().expect("one of the two forms").widen())
    }

    /// An integer solution `x` of `A x = rhs`, or `None` if there is none; `IntSolver.solve` in
    /// Python.  `rhs` need not be sorted, but must not have repeated rows.
    pub fn solve(&self, rhs: &[(u32, i64)]) -> Option<Sparse> {
        if let Some(Ok(x)) = self.narrow.as_ref().map(|c| c.solve(rhs)) {
            return x.map(|x| sparse(&x));
        }
        checked(self.wide().solve(rhs)).map(|x| sparse(&x))
    }

    /// A basis of the lattice of the integer solutions of `A x = 0`, in the order of
    /// `IntSolver.kernel` in Python.
    pub fn kernel(&self) -> Vec<Sparse> {
        fn list<T: Int>(core: &Core<T>) -> Vec<Sparse> {
            let column = |c: &Column<T>| c.iter().map(|&(j, v)| entry(j as usize, v)).collect();
            core.kernel().map(column).collect()
        }
        self.narrow.as_ref().map_or_else(|| list(self.wide()), list)
    }

    /// The solution of [`IntSolver::solve`], made smaller with the kernel: for each kernel
    /// vector the multiple that lowers the sum of the absolute values (then the number of
    /// entries) most is subtracted, in at most 20 rounds.
    pub fn solve_reduced(&self, rhs: &[(u32, i64)]) -> Option<Sparse> {
        if let Some(Ok(x)) = self.narrow.as_ref().map(|c| c.solve_reduced(rhs)) {
            return x.map(|x| sparse(&x));
        }
        checked(self.wide().solve_reduced(rhs)).map(|x| sparse(&x))
    }
}

/// The same as `IntSolver::new(columns).solve(rhs)`, with less memory and time.  Panics if a column
/// is not sorted.
pub fn solve(columns: &[Sparse], rhs: &[(u32, i64)]) -> Option<Sparse> {
    assert_sorted(columns);
    // 32 bits suffice in practice, and need half the memory
    if let Ok(x) = solve_once::<i32>(columns, rhs) {
        return x.map(|x| sparse(&x));
    }
    match solve_once::<i64>(columns, rhs) {
        Ok(x) => x.map(|x| sparse(&x)),
        Err(Overflow) => checked(solve_once::<i128>(columns, rhs)).map(|x| sparse(&x)),
    }
}

/// Whether `A x = rhs` has an integer solution: the elimination of [`solve`] without the solution,
/// whose numbers can be much larger than those of the elimination.  Panics if a column is not
/// sorted.
pub fn solvable(columns: &[Sparse], rhs: &[(u32, i64)]) -> bool {
    assert_sorted(columns);
    if let Ok(x) = eliminate::<i32>(columns, rhs, false) {
        return x.is_some();
    }
    match eliminate::<i64>(columns, rhs, false) {
        Ok(x) => x.is_some(),
        Err(Overflow) => checked(eliminate::<i128>(columns, rhs, false)).is_some(),
    }
}

/// A small integer solution of `A x = rhs`; `solve(columns, rhs, True)` of
/// `scripts/klrw_lift.py`.  Panics if a column is not sorted.
pub fn solve_reduced(columns: &[Sparse], rhs: &[(u32, i64)]) -> Option<Sparse> {
    assert_sorted(columns);
    // as in `solve`, first with 32 bits
    if let Ok(x) = Core::<i32>::new(columns).and_then(|c| c.solve_reduced(rhs)) {
        return x.map(|x| sparse(&x));
    }
    IntSolver::new(columns).solve_reduced(rhs)
}

/// The solution `x` of a system, made smaller with the kernel as in [`solve_reduced`]; its sum of
/// absolute values does not grow.  If the numbers of the elimination exceed 128 bits, the result
/// is `x` itself.  Panics if a column is not sorted.
pub fn shorten_solution(columns: &[Sparse], x: &[(u32, i64)]) -> Sparse {
    assert_sorted(columns);
    let wide = |_| shortened::<i128>(columns, x);
    let same = |_| x.iter().filter(|e| e.1 != 0).copied().collect();
    shortened::<i32>(columns, x).or_else(wide).unwrap_or_else(same)
}

/// The size reduction of [`shorten_solution`] with numbers of one width.
fn shortened<T: Int>(columns: &[Sparse], x: &[(u32, i64)]) -> Result<Sparse, Overflow> {
    let mut y = dense::<T>(columns.len(), x)?.expect("a solution of the system");
    Core::<T>::new(columns)?.reduce_size(&mut y)?;
    Ok(sparse(&y))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn small_systems() {
        // x + 2 y = b has the kernel (-2, 1)
        let columns = [vec![(0, 1)], vec![(0, 2)]];
        let solver = IntSolver::new(&columns);
        assert_eq!(solver.kernel(), [vec![(0, -2), (1, 1)]]);
        assert_eq!(solver.solve(&[(0, 4)]), Some(vec![(0, 4)]));
        assert_eq!(solver.solve_reduced(&[(0, 4)]), Some(vec![(1, 2)]));
        assert_eq!(solver.solve(&[(1, 4)]), None);
        assert_eq!(IntSolver::new(&columns[1..]).solve(&[(0, 3)]), None);
        assert_eq!(IntSolver::new(&columns[1..]).solve(&[]), Some(vec![]));
    }

    #[test]
    fn wide_numbers() {
        // the numbers of this system exceed 64 bits only on the way
        let big = 1i64 << 40;
        let columns = [vec![(0, 1), (1, big)], vec![(0, big), (1, 1)]];
        let solver = IntSolver::new(&columns);
        assert!(solver.narrow.is_none());
        assert_eq!(solver.solve(&[(0, 3), (1, 3 * big)]), Some(vec![(0, 3)]));
        assert_eq!(solver.solve(&[(0, big + 1), (1, big + 1)]), Some(vec![(0, 1), (1, 1)]));
        assert!(solver.kernel().is_empty());
    }

    #[test]
    fn floor_division() {
        assert_eq!(Int::div_floor(-7i64, 2).unwrap(), (-4, false));
        assert_eq!(Int::div_floor(7i64, -2).unwrap(), (-4, false));
        assert_eq!(Int::div_floor(-8i64, -2).unwrap(), (4, true));
    }

    #[test]
    fn one_right_side() {
        // pseudo-random sparse systems, with and without solutions
        let mut seed = 1u64;
        let mut random = |n: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        let mut count = [0, 0];
        for round in 0..4000 {
            let (rows, cols) = (1 + random(12) as u32, 1 + random(14));
            let mut columns: Vec<Sparse> = Vec::new();
            for _ in 0..cols {
                let entries = (0..rows).filter_map(|r| {
                    let v = if random(3) == 0 { random(7) as i64 - 3 } else { 0 };
                    (v != 0).then_some((r, v))
                });
                columns.push(entries.collect());
            }
            let mut dense = vec![0; rows as usize];
            for c in &columns {
                let t = random(5) as i64 - 2;
                c.iter().for_each(|e| dense[e.0 as usize] += t * e.1);
            }
            if round % 2 == 1 {
                dense[random(rows as u64) as usize] += 1;
            }
            let rhs: Vec<(u32, i64)> = (0..rows).zip(dense).filter(|e| e.1 != 0).collect();
            let expected = IntSolver::new(&columns).solve(&rhs);
            count[expected.is_some() as usize] += 1;
            assert_eq!(solve(&columns, &rhs), expected);
            assert_eq!(solvable(&columns, &rhs), expected.is_some());
        }
        // numbers that need more than 32 and 64 bits on the way
        for bits in [20, 40] {
            let big = 1i64 << bits;
            let columns = [vec![(0, 1), (1, big)], vec![(0, big), (1, 1)]];
            assert_eq!(solve(&columns, &[(0, 3), (1, 3 * big)]), Some(vec![(0, 3)]));
            let expected = Some(vec![(0, 1), (1, 1)]);
            assert_eq!(solve(&columns, &[(0, big + 1), (1, big + 1)]), expected);
        }
        assert!(count[0] > 500 && count[1] > 500, "{count:?}");
    }

    #[test]
    fn solvable_with_a_large_solution() {
        // the columns `e_0`, `2 e_(j-1) + e_j` and `e_n` with the right side `e_n`: the solution
        // that the elimination finds has the entries `2^j`, the reduced one is the last column
        for n in [20u32, 70, 100] {
            let chain = (1..=n).map(|j| vec![(j - 1, 2), (j, 1)]);
            let columns: Vec<Sparse> =
                [vec![(0, 1)]].into_iter().chain(chain).chain([vec![(n, 1)]]).collect();
            assert!(solvable(&columns, &[(n, 1)]));
            assert!(!solvable(&columns[..n as usize], &[(n, 1)]));
            assert_eq!(solve_reduced(&columns, &[(n, 1)]), Some(vec![(n + 1, 1)]));
        }
    }

    #[test]
    fn shorter_solutions() {
        // x + 2 y + 3 z = b: the solution (5, 0, 0) of b = 5 becomes (1, 2, 0); the kernel vectors
        // are used one after the other, so this is not the smallest solution (0, 1, 1)
        let columns = [vec![(0, 1)], vec![(0, 2)], vec![(0, 3)]];
        assert_eq!(shorten_solution(&columns, &[(0, 5)]), [(0, 1), (1, 2)]);
        // pseudo-random systems whose elimination exceeds 128 bits: the solution stays
        let mut seed = 5u64;
        let mut random = |n: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        let (mut kept, mut shorter) = (0, 0);
        for _ in 0..6 {
            let mut columns: Vec<Sparse> = Vec::new();
            for _ in 0..90 {
                let entry = |r| (random(5) == 0).then(|| (r, random(7) as i64 - 3));
                columns.push((0..60).filter_map(entry).filter(|e| e.1 != 0).collect());
            }
            let x: Sparse = (0..90).filter(|_| random(3) == 0).map(|j| (j, 1)).collect();
            let y = shorten_solution(&columns, &x);
            let image = |x: &Sparse| {
                let mut out = [0i64; 60];
                for &(j, v) in x {
                    columns[j as usize].iter().for_each(|e| out[e.0 as usize] += v * e.1);
                }
                out
            };
            let size = |x: &Sparse| x.iter().map(|e| e.1.abs()).sum::<i64>();
            assert!(image(&x) == image(&y) && size(&y) <= size(&x));
            // where the numbers exceed 128 bits the solution is the given one
            let over = shortened::<i128>(&columns, &x).is_err();
            assert!(!over || y == x);
            kept += over as usize;
            shorter += (size(&y) < size(&x)) as usize;
        }
        assert!(kept > 0, "{kept} {shorter}");
    }
}
