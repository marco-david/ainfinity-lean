"""Exact linear algebra on sparse matrices for the solver of witnesses
(`scripts/klrw_homotopy.py`): column echelon forms over the integers (`IntSolver`) and over the
rationals (`RatSolver`), ranks modulo a prime and torsion.  Vectors are dicts row -> int or
Fraction.  Standard library only."""
from collections import defaultdict
from fractions import Fraction


def exact(c):
    """A rational number as a Python int if it is an integer (`Fraction` otherwise)."""
    return c.numerator if c.denominator == 1 else c


def qdiv(a, b):
    """`a / b` for nonzero `b`, as an int if it is an integer."""
    if type(a) is int and type(b) is int and a % b == 0:
        return a // b
    return exact(Fraction(a) / b)


class IntSolver:
    """Column echelon form `L = A U` (U unimodular) of a sparse integer matrix given by columns
    (dicts row -> int), by integer column operations.  Solves `A x = b` over Z (or Q).

    `occ[r]` is the set of the columns of `L` that are not pivot columns yet and have a nonzero
    entry in the row `r`, so that the columns to treat at a row are found without a pass over
    all columns."""

    def __init__(self, cols):
        self.L = [dict(c) for c in cols]
        self.U = [{j: 1} for j in range(len(cols))]
        rows = sorted({r for c in cols for r in c})
        self._index()
        self.pivots = []
        for r in rows:
            cand = sorted(self.occ.get(r, ()))
            if cand:
                self._pivot(r, self._clear_row(r, cand))
        self.rank = len(self.pivots)
        del self.occ

    def _index(self):
        """Build `occ` from `L`."""
        self.occ = occ = {}
        for j, c in enumerate(self.L):
            for r, v in c.items():
                if v:
                    occ.setdefault(r, set()).add(j)

    def _clear_row(self, r, cand):
        """Column operations that leave one of the columns `cand` with an entry in the row `r`:
        returns that column."""
        while len(cand) > 1:
            p = min(cand, key=lambda j: abs(self.L[j][r]))
            for q in cand:
                if q != p:
                    self._sub(q, p, self.L[q][r] // self.L[p][r])
            cand = [j for j in cand if self.L[j].get(r)]
        return cand[0]

    def _quotient(self, a, b, rational):
        """`a / b`, or None if it is not an integer and `rational` is not set."""
        if rational:
            return Fraction(a, b)
        return None if a % b else a // b

    def _pivot(self, r, p):
        """Record the pivot of the row `r` in the column `p`, which leaves `occ`."""
        self.pivots.append((r, p))
        occ = self.occ
        for r2, v in self.L[p].items():
            if v:
                occ[r2].discard(p)

    def _sub(self, q, p, k):
        """column q -= k * column p (in L and U)."""
        cq, occ = self.L[q], self.occ
        for r, v in self.L[p].items():
            old = cq.get(r, 0)
            nv = old - k * v
            if nv:
                cq[r] = nv
                if not old:
                    occ.setdefault(r, set()).add(q)
            elif old:
                del cq[r]
                occ[r].discard(q)
            else:
                cq.pop(r, None)
        cq = self.U[q]
        for r, v in self.U[p].items():
            nv = cq.get(r, 0) - k * v
            if nv:
                cq[r] = nv
            else:
                cq.pop(r, None)

    def kernel(self):
        """A basis of the lattice of integer solutions of `A x = 0`: the columns of `U` at the
        columns of `L` that are zero."""
        piv = {j for _, j in self.pivots}
        return [self.U[j] for j in range(len(self.L)) if j not in piv]

    def reduce(self, b, rational=False):
        """`b` reduced modulo the columns of `L`: `(y, rest)` with `b` the sum of `rest` and of
        the pivot columns times the values of `y` (pivot column -> value).  The vector `b` is a
        combination of the columns iff `rest` is empty.  Over the integers the reduction stops
        at the first entry that its pivot does not divide."""
        rest = {r: v for r, v in b.items() if v}
        y = {}
        for r, p in self.pivots:
            val = rest.get(r, 0)
            if not val:
                continue
            t = self._quotient(val, self.L[p][r], rational)
            if t is None:
                break
            y[p] = t
            for r2, v2 in self.L[p].items():
                nv = rest.get(r2, 0) - t * v2
                if nv:
                    rest[r2] = nv
                else:
                    rest.pop(r2, None)
        return y, rest

    def coords(self, b, rational=False):
        """`{pivot column: value}` with `b` the combination of the pivot columns of `L`, or
        None."""
        y, rest = self.reduce(b, rational)
        return None if rest else y

    def solve(self, b, rational=False):
        """A solution `{column: value}` of `A x = b`, or None."""
        y = self.coords(b, rational)
        if y is None:
            return None
        x = defaultdict(int)
        for p, t in y.items():
            for j, u in self.U[p].items():
                x[j] += t * u
        return {j: exact(c) if type(c) is Fraction else c for j, c in x.items() if c}

    def only_rational(self, b):
        """For a `b` for which `solve(b)` is None: whether `A x = b` has a solution over Q."""
        return self.solve(b, rational=True) is not None


class RatSolver(IntSolver):
    """Column echelon form `L = A U` (U invertible over Q) of a sparse rational matrix given by
    columns (dicts row -> int or Fraction), by column operations over the field Q.  The same
    interface as `IntSolver`: `kernel` is a basis of the solutions over Q, and `coords` and
    `solve` find a rational solution whenever there is one.  Entries that are integers are
    kept as Python ints."""

    def _clear_row(self, r, cand):
        # prefer a pivot +-1, then a short column (fewer fractions, less fill-in)
        p = min(cand, key=lambda j: (abs(self.L[j][r]) != 1, len(self.L[j]), j))
        for q in cand:
            if q != p:
                self._sub(q, p, qdiv(self.L[q][r], self.L[p][r]))
        return p

    def _quotient(self, a, b, rational):
        return qdiv(a, b)

    def _sub(self, q, p, k):
        """column q -= k * column p (in L and U)."""
        cq, occ = self.L[q], self.occ
        for r, v in self.L[p].items():
            old = cq.get(r, 0)
            nv = old - k * v
            if nv:
                cq[r] = exact(nv) if type(nv) is Fraction else nv
                if not old:
                    occ.setdefault(r, set()).add(q)
            elif old:
                del cq[r]
                occ[r].discard(q)
            else:
                cq.pop(r, None)
        cq = self.U[q]
        for r, v in self.U[p].items():
            nv = cq.get(r, 0) - k * v
            if nv:
                cq[r] = exact(nv) if type(nv) is Fraction else nv
            else:
                cq.pop(r, None)

    def only_rational(self, b):
        """False: `solve` finds the rational solutions already."""
        return False


def rank_mod(cols, p):
    """The rank of a sparse integer matrix (columns as dicts) modulo the prime `p`."""
    pivots = {}
    for col in cols:
        c = {r: v % p for r, v in col.items() if v % p}
        while c:
            r = min(c)
            if r not in pivots:
                inv = pow(c[r], -1, p)
                pivots[r] = {k: v * inv % p for k, v in c.items()}
                break
            k = c[r]
            for r2, v2 in pivots[r].items():
                nv = (c.get(r2, 0) - k * v2) % p
                if nv:
                    c[r2] = nv
                else:
                    c.pop(r2, None)
    return len(pivots)


def prime_factors(n):
    """The prime factors of `n`, each once, sorted."""
    out, d = [], 2
    while d * d <= n:
        while n % d == 0:
            out.append(d)
            n //= d
        d += 1
    if n > 1:
        out.append(n)
    return sorted(set(out))


def torsion_primes(solver, cols):
    """The primes `p` at which the cokernel of the matrix has `p`-torsion.  The column echelon
    form has the same column lattice; if all its pivots are units, that lattice is saturated.
    Over Q (`RatSolver`) there is no torsion."""
    if isinstance(solver, RatSolver):
        return []
    primes = {p for r, j in solver.pivots for p in prime_factors(abs(solver.L[j][r]))}
    return [p for p in sorted(primes) if rank_mod(cols, p) < solver.rank]


def annihilator(cols, rows, solver=IntSolver):
    """A basis of the integer functionals on the free abelian group on `rows` that vanish on the
    columns `cols` (dicts row -> int): dicts row -> int.  Their common kernel is the saturation
    of the lattice of the columns.  With `solver=RatSolver`: rational functionals, whose common
    kernel is the span of the columns over Q."""
    index = {r: i for i, r in enumerate(rows)}
    tcols = [{} for _ in rows]
    for j, c in enumerate(cols):
        for r, v in c.items():
            tcols[index[r]][j] = v
    return [{rows[i]: u for i, u in f.items()} for f in solver(tcols).kernel()]
