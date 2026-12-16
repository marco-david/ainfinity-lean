#!/usr/bin/env python3
"""Compute contracting homotopies of a KLRW certificate complex, state by state, as data for the
Lean check `KLRW.Certificate.checkStateHomotopy` (`KLRW/Certificate/Homotopy.lean`).

Nothing here is trusted: Lean re-checks every entry by straightening.

Usage:
    python3 scripts/klrw_homotopy.py INPUT.json \
        --state "red 0, black 1, black 0, black 2, black 1, red 1" \
        [--lean OUT.lean] [--json-out OUT.json] [--validate]
    python3 scripts/klrw_homotopy.py INPUT.json --all [--json-out OUT.json] [--lean-dir DIR] \
        [--summary OUT.json] [--jobs N]

With `--all --json-dir DIR --lean-prefix KLRW.Certificate.Sl4Omega2`, with or without `--reduce`,
the script also writes into DIR the Lean modules `StatesNNN.lean` (one for each data file,
checking its witnesses with `native_decide`) and `Resolution.lean` (the checks of the reductions
and the projective resolution); DIR must be the folder of the modules `PREFIX.*`.  Chunk files
of an earlier run with more chunks are removed from DIR.  Lake does not track the data files, so
every generated module records the SHA-256 hash of its data.  Without `--reduce`,
`reductions.json` is the empty list and every state is a base state.

`--lean` writes a Lean scratch file defining `hom` and evaluating `checkStateHomotopy` (for the
`sl4 omega2` certificate `KLRW.Certificate.Sl4Omega2.cert`; contractible states only).
`--json-out FILE` and `--json-dir DIR --chunk N` (files `states_000.json`, ...) write the data in
the format read by `KLRW/Certificate/Json.lean`: `{"source", "states": [...]}`, each state with
`"strands"` (black label i -> i, red m -> -(m + 1)), `"kind"` (`"homotopy"`, `"comparison"` or
`"error"`), `"entries"` `[src, word, image, boundary]` (terms `[tgt, coeff, dots, word]`), and
for a comparison `"lift"` (`[J, terms]` for every set J of black positions) and `"proj"`
(`[src, word, [[J, [[coeff, dots], ...]], ...]]`).  These files are deterministic (sorted keys,
no timings).  `--summary` writes everything except the data.

At a state where no contracting homotopy exists (a cup state), the script builds instead a
comparison with the Koszul complex K of the dots (`KLRW/Certificate/Koszul.lean`): a generator
x0 of the homology in hdeg 0, a chain map g : K -> Q with g(e_[]) = x0, a chain map p : Q -> K
and h with D h + h D + g p = G, all by induction on hdeg with integer solves on slices, and
asserts the three identities in Python before writing.  A state whose first or last strand is
black is never given a comparison (kind `"error"` if it is not contractible).

`--reduce` (with `--all`) computes witnesses only at a set B of base states.  For every other
state Y it finds e_Y = sum_i c_i (v_i ; u_i), with v_i : Y -> Z_i and u_i : Z_i -> Y and Z_i in
B, by integer linear algebra in degree 0 of e_Y A e_Y: kind A when every Z_i has a contracting
homotopy, kind E (only for Y not violated) when some Z_i only has a Koszul comparison.  B is chosen
greedily over several orderings of the states (closure under factorizations, which compose,
then pruning), and the smallest is kept.  `reductions.json` holds `[strands, ELT]` for every
non-base state, `ELT` a list of terms `[coeff, strands, gens]` (gens in Lean list order:
crossing k -> k, dot p -> -(p + 1)).  `--reduce-estimate` runs only the selection, from the
algebra alone, counting every state outside the free-crossing class of the first state as
acyclic.

A state is given either in Lean syntax (`red m` / `black i`, Lean labels `i = colour - 1`, comma
separated, brackets and dots optional) or in the syntax of the data (`W2 V2 V1 V3 V2 W2`).

Mathematics (see the module docstring of `KLRW/Certificate/Homotopy.lean`).  Fix a state `Y`.
The complex at `Y` has, in the summand `a` (state `X_a`), the morphisms `Y -> X_a`, with the
basis `y^e psi_v` ("conormal basis"): dots `y^e` on the black strands of `Y`, then the crossings
of `v` read from left to right, where `v` runs over `basisWords X_a Y` (normal words, in Lean list
order, taking `X_a` to `Y`).  `D` composes with the components (`(D z)_b = sum_a z_a ; d_ab`) and
`G` with the idempotents; both commute with dots at `Y`.  With the internal degree
`|y^e psi_v at a| = qdeg + offset_a + hdeg_a`, `D` preserves degrees, so every linear system is
finite.  The homotopy `h` is built by induction on `hdeg`: for a basis element `b` (no dots) of
`hdeg n`, solve `D x = G b - h(D b)` over the integers in `hdeg n + 1`, same internal degree, and
put `h b = G x`.

Conventions.
* Python words (`scripts/klrw_reference_check.py`) are in TIME order (first generator applied
  first): ops `('d', p)`, `('c', k)`; states are tuples of `('r', m)` / `('b', colour)` with
  1-based colours.  The conormal basis element `y^e psi_v` is the time-order word
  `dots(e) + [('c', k) for k in v]` from `Y`.
* Lean words are in LIST order (head applied last).  `conormalWord Y ds v` has the generators
  `v.reverse.map cross ++ ds.map dot`: the same element.  Words `v` are written exactly as in
  `basisWords` (no conversion needed); dots are positions of `Y` (repeated for powers).
* Summand indices are positions in the JSON `summands` list = positions in `cert.summands`
  (`scripts/klrw_certificate_to_lean.py` uses the same order).
* The reference normalizer `Alg.normalize` does not produce the conormal basis.  `Conormal`
  converts: for each pair of states it normalizes every conormal basis element (without dots),
  whose leading term (most crossings) is a single normal-form word with coefficient 1, and then
  rewrites any normal-form element by triangular elimination on the number of crossings.
* Parameters are all `1` (`load(..., params_one=True)`), as in the Lean data.
"""
import argparse
import hashlib
import itertools
import json
import os
import re
import sys
import time
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_reference_check as ref  # noqa: E402
import klrw_certificate_to_lean as c2l  # noqa: E402


# ---------------------------------------------------------------------------------------------
# States and normal words (mirrors KLRW/Straightening/BasisWords.lean)
# ---------------------------------------------------------------------------------------------

def parse_state_arg(s):
    """A state from the command line: Lean syntax `red 0, black 1, ...` or data syntax
    `W2 V2 ...`.  Returns a tuple of ('r', m) / ('b', colour) with 1-based colours."""
    s = s.strip().strip('[]')
    if ',' in s or 'red' in s or 'black' in s:
        st = []
        for tok in s.split(','):
            kind, num = tok.replace('.', ' ').split()
            st.append(('r', int(num)) if kind == 'red' else ('b', int(num) + 1))
        return tuple(st)
    return ref.parse_state(s)


def lean_state(st):
    return c2l.lean_state(list(st))


def state_str(st):
    return ', '.join(('red %d' % d[1]) if d[0] == 'r' else ('black %d' % (d[1] - 1)) for d in st)


def is_red(st, p):
    return 0 <= p < len(st) and st[p][0] == 'r'


def cross_state(st, k):
    """`RawGen.apply (.cross k)`: a crossing of two red strands does not change the state."""
    if is_red(st, k) and is_red(st, k + 1):
        return st
    st = list(st)
    st[k], st[k + 1] = st[k + 1], st[k]
    return tuple(st)


def normal_words(m):
    """`normalWordsNat m`, in the same order."""
    if m == 0:
        return [[]]
    prev = normal_words(m - 1)
    return [list(range(j, m - 1)) + v for j in range(m) for v in prev]


def end_state_list(x, w):
    """`endState X (w.map .cross)`: the word applied right to left."""
    st = x
    for k in reversed(w):
        st = cross_state(st, k)
    return st


def is_crossable(x, w):
    """`isCrossableRaw X w`."""
    st = x
    for k in reversed(w):
        if is_red(st, k) and is_red(st, k + 1):
            return False
        st = cross_state(st, k)
    return True


class Words:
    """`basisWords X Y` for all pairs, grouped by end state."""

    def __init__(self, n):
        self.all = normal_words(n)
        self.cache = {}

    def basis(self, x, y):
        if x not in self.cache:
            groups = defaultdict(list)
            for w in self.all:
                if is_crossable(x, w):
                    groups[end_state_list(x, w)].append(tuple(w))
            self.cache[x] = groups
        return self.cache[x].get(y, [])


class FastWords:
    """`basisWords X Y` (in the order of `normalWordsNat`) through the permutations taking X to
    Y, for many strands: each permutation has one normal word."""

    def __init__(self, n):
        self.n = n
        self.all = normal_words(n)
        self.word_of = {}
        for idx, w in enumerate(self.all):
            perm = list(range(n))
            for k in reversed(w):
                perm[k], perm[k + 1] = perm[k + 1], perm[k]
            self.word_of[tuple(perm)] = (idx, tuple(w))

    def basis(self, x, y):
        choices = [[j for j in range(self.n) if x[j] == y[i]] for i in range(self.n)]
        out = []
        for p in itertools.product(*choices):
            if len(set(p)) == self.n:
                idx, w = self.word_of[p]
                if is_crossable(x, list(w)):
                    out.append((idx, w))
        return [w for _, w in sorted(out)]


def all_states(st):
    """All valid states with the strands of `st` (red strands in their order)."""
    blacks = [d for d in st if d[0] == 'b']
    reds = [d for d in st if d[0] == 'r']
    out = set()
    n = len(st)
    for redpos in itertools.combinations(range(n), len(reds)):
        rest = [p for p in range(n) if p not in redpos]
        for perm in set(itertools.permutations(blacks)):
            y = [None] * n
            for p, r in zip(redpos, reds):
                y[p] = r
            for p, b in zip(rest, perm):
                y[p] = b
            out.add(tuple(y))
    return sorted(out)


# ---------------------------------------------------------------------------------------------
# Elements: monomials, conormal words, conversion from the normalizer's normal form
# ---------------------------------------------------------------------------------------------

def mono_add(e, f):
    return tuple(a + b for a, b in zip(e, f))


def mono_dots(e):
    """Dot positions of the monomial `e` (a position repeated for powers)."""
    return [p for p, k in enumerate(e) for _ in range(k)]


def monomials(black, n, deg):
    """All exponent vectors of length `n`, supported on the positions `black`, of degree `deg`."""
    out = []
    for combo in itertools.combinations_with_replacement(black, deg):
        e = [0] * n
        for p in combo:
            e[p] += 1
        out.append(tuple(e))
    return out


def conormal_elt(y, w, e=None):
    """The Python (time-order) element `y^e psi_w` from `y`."""
    ops = [('d', p) for p in mono_dots(e)] if e else []
    ops += [('c', k) for k in w]
    return {(y, tuple(ops)): Fraction(1)}


def normal_terms(nf, n):
    """Split a normalized Python element into terms `(monomial, crossing word, int coeff)`."""
    out = []
    for (_, ops), c in nf.items():
        assert c.denominator == 1, 'non-integer coefficient'
        e = [0] * n
        j = 0
        while j < len(ops) and ops[j][0] == 'd':
            e[ops[j][1]] += 1
            j += 1
        assert all(op[0] == 'c' for op in ops[j:]), 'not a normal form'
        out.append((tuple(e), tuple(op[1] for op in ops[j:]), int(c)))
    return out


class Conormal:
    """Normalization into the conormal basis for morphisms from a fixed state `y`."""

    def __init__(self, alg, words, y):
        self.A, self.words, self.y, self.n = alg, words, y, len(y)
        self.tables = {}

    def table(self, x):
        """For the target state `x`: leading normal-form word -> (conormal word, its normal
        form as terms)."""
        if x not in self.tables:
            tab = {}
            for v in self.words.basis(x, self.y):
                terms = normal_terms(self.A.normalize(conormal_elt(self.y, v)), self.n)
                top = max(len(u) for _, u, _ in terms)
                lead = [t for t in terms if len(t[1]) == top]
                assert len(lead) == 1 and top == len(v), ('leading term', x, v, lead)
                e0, u0, c0 = lead[0]
                assert c0 == 1 and not any(e0), ('leading term', x, v, lead)
                assert u0 not in tab, 'two conormal words with the same leading term'
                tab[u0] = (v, terms)
            self.tables[x] = tab
        return self.tables[x]

    def convert(self, x, nf):
        """Expansion `{(word, monomial): coeff}` in the conormal basis of the normalized Python
        element `nf` from `y` to `x`."""
        tab = self.table(x)
        work = defaultdict(int)
        for e, u, c in normal_terms(nf, self.n):
            work[(e, u)] += c
        res = defaultdict(int)
        while True:
            live = [k for k, c in work.items() if c]
            if not live:
                break
            e, u = max(live, key=lambda k: len(k[1]))
            c = work[(e, u)]
            v, terms = tab[u]
            res[(v, e)] += c
            for e2, u2, c2 in terms:
                work[(mono_add(e, e2), u2)] -= c * c2
        return {k: c for k, c in res.items() if c}

    def element(self, x, expansion):
        """The Python element of a conormal expansion (for validation)."""
        out = defaultdict(Fraction)
        for (v, e), c in expansion.items():
            for k, c2 in conormal_elt(self.y, v, e).items():
                out[k] += c * c2
        return dict(out)


# ---------------------------------------------------------------------------------------------
# The certificate
# ---------------------------------------------------------------------------------------------

class Certificate:
    """Summands (in the order of the JSON = Lean `cert.summands`) and components."""

    def __init__(self, path):
        data = json.load(open(path))
        self.A, summ, comp = ref.load(path, params_one=True)
        index = {s['id']: i for i, s in enumerate(data['summands'])}
        self.states, self.hdeg, self.offset, self.idem = [], [], [], []
        for s in data['summands']:
            r = summ[s['id']]
            self.states.append(r['state'])
            self.hdeg.append(r['h'])
            self.offset.append(c2l.offset(list(r['state'])))
            self.idem.append(r['g'])
        self.out = defaultdict(list)
        for (a, b), x in comp.items():
            self.out[index[a]].append((index[b], x))
        self.size = len(self.states)
        self.words = Words(len(self.states[0]))

    def cross_degree(self, st, k):
        a, b = st[k], st[k + 1]
        if a[0] == 'b' and b[0] == 'b':
            return -2 if a == b else (1 if self.A.is_adj(a[1], b[1]) else 0)
        if a[0] == 'r' and b[0] == 'r':
            return 0
        red, black = (a, b) if a[0] == 'r' else (b, a)
        return self.A.red[red[1]].get(black[1], 0)

    def word_degree(self, y, w):
        """`q`-degree of the crossings `w` read in time order from `y`."""
        deg, st = 0, y
        for k in w:
            deg += self.cross_degree(st, k)
            st = cross_state(st, k)
        return deg


# ---------------------------------------------------------------------------------------------
# Exact integer linear algebra
# ---------------------------------------------------------------------------------------------

class IntSolver:
    """Column echelon form `L = A U` (U unimodular) of a sparse integer matrix given by columns
    (dicts row -> int), by integer column operations.  Solves `A x = b` over Z (or Q)."""

    def __init__(self, cols):
        self.L = [dict(c) for c in cols]
        self.U = [{j: 1} for j in range(len(cols))]
        rows = sorted({r for c in cols for r in c})
        active = set(range(len(cols)))
        self.pivots = []
        for r in rows:
            cand = [j for j in active if self.L[j].get(r)]
            while len(cand) > 1:
                p = min(cand, key=lambda j: abs(self.L[j][r]))
                for q in cand:
                    if q != p:
                        self._sub(q, p, self.L[q][r] // self.L[p][r])
                cand = [j for j in cand if self.L[j].get(r)]
            if cand:
                self.pivots.append((r, cand[0]))
                active.discard(cand[0])
        self.rank = len(self.pivots)

    def _sub(self, q, p, k):
        """column q -= k * column p (in L and U)."""
        for M in (self.L, self.U):
            cq = M[q]
            for r, v in M[p].items():
                nv = cq.get(r, 0) - k * v
                if nv:
                    cq[r] = nv
                else:
                    cq.pop(r, None)

    def solve(self, b, rational=False):
        """A solution `{column: value}` of `A x = b`, or None."""
        res = {r: v for r, v in b.items() if v}
        y = {}
        for r, p in self.pivots:
            val = res.get(r, 0)
            if not val:
                continue
            piv = self.L[p][r]
            if rational:
                t = Fraction(val, piv)
            elif val % piv:
                return None
            else:
                t = val // piv
            y[p] = t
            for r2, v2 in self.L[p].items():
                nv = res.get(r2, 0) - t * v2
                if nv:
                    res[r2] = nv
                else:
                    res.pop(r2, None)
        if res:
            return None
        x = defaultdict(int)
        for p, t in y.items():
            for j, u in self.U[p].items():
                x[j] += t * u
        return {j: c for j, c in x.items() if c}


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
    form has the same column lattice; if all its pivots are units, that lattice is saturated."""
    piv = 1
    for r, j in solver.pivots:
        piv *= abs(solver.L[j][r])
    return [p for p in prime_factors(piv) if rank_mod(cols, p) < solver.rank]


# ---------------------------------------------------------------------------------------------
# The complex at a state
# ---------------------------------------------------------------------------------------------

def add_into(acc, x, c=1, shift=None, tag=None):
    """acc += c * x, where keys of x are (word, monomial) (with `tag` the summand) or
    (summand, word, monomial); monomials shifted by `shift`."""
    for k, v in x.items():
        if tag is not None:
            k = (tag,) + k
        if shift is not None:
            k = (k[0], k[1], mono_add(k[2], shift))
        nv = acc.get(k, 0) + c * v
        if nv:
            acc[k] = nv
        else:
            acc.pop(k, None)
    return acc


class StateComplex:
    """The complex of morphisms from the state `y` into the certificate, in the conormal basis."""

    def __init__(self, cert, y):
        self.cert, self.y, self.n = cert, y, len(y)
        self.black = [p for p, d in enumerate(y) if d[0] == 'b']
        self.conv = Conormal(cert.A, cert.words, y)
        self.basis = [(a, v) for a in range(cert.size)
                      for v in cert.words.basis(cert.states[a], y)]
        self.D, self.G = {}, {}
        for a, v in self.basis:
            self.D[(a, v)] = self._compose(a, v, cert.out[a])
            self.G[(a, v)] = self._compose(a, v, [(a, cert.idem[a])])
        self.slices = {}

    def _compose(self, a, v, targets):
        """The family `psi_v ; x` over the targets `(b, x)`, in the conormal basis."""
        acc = {}
        src = conormal_elt(self.y, v)
        for b, x in targets:
            prod = self.cert.A.mul(src, x)
            assert prod, 'no composable term'
            exp = self.conv.convert(self.cert.states[b], self.cert.A.normalize(prod))
            add_into(acc, exp, tag=b)
        return acc

    def degree(self, a, v, e):
        """Internal degree `qdeg + offset + hdeg`."""
        return (2 * sum(e) + self.cert.word_degree(self.y, v) + self.cert.offset[a]
                + self.cert.hdeg[a])

    def apply(self, M, x):
        """Apply the map with values `M` on the basis (D or G, or h), commuting with dots."""
        acc = {}
        for (a, v, e), c in x.items():
            add_into(acc, M[(a, v)], c, shift=e)
        return acc

    def unknowns(self, hd, deg):
        """The basis of the slice of homological degree `hd` and internal degree `deg`."""
        out = []
        for a, v in self.basis:
            if self.cert.hdeg[a] != hd:
                continue
            k = deg - self.degree(a, v, (0,) * self.n)
            if k >= 0 and k % 2 == 0:
                out += [(a, v, e) for e in monomials(self.black, self.n, k // 2)]
        return out

    def slice(self, hd, deg):
        """Unknowns and solver for `D` on the slice (hd, deg)."""
        key = (hd, deg)
        if key not in self.slices:
            unk = self.unknowns(hd, deg)
            cols = [self.apply(self.D, {u: 1}) for u in unk]
            self.slices[key] = (unk, IntSolver(cols), cols)
        return self.slices[key]

    def check_degrees(self):
        for (a, v), x in self.D.items():
            d = self.degree(a, v, (0,) * self.n)
            for (b, w, e) in x:
                assert self.degree(b, w, e) == d, 'D does not preserve the internal degree'

    def homotopy(self, defect=None):
        """Build h by induction on hdeg, with `D h + h D + defect = G` on the basis (`defect`
        maps a dotless basis element to a family; None for a contracting homotopy).  Returns
        (h, None) or (partial h, failure dict)."""
        h = {}
        zero = (0,) * self.n
        for hd in sorted(set(self.cert.hdeg)):
            for a, v in self.basis:
                if self.cert.hdeg[a] != hd:
                    continue
                rhs = add_into(self.apply(self.G, {(a, v, zero): 1}),
                               self.apply(h, self.D[(a, v)]), -1)
                if defect is not None:
                    add_into(rhs, defect(a, v), -1)
                unk, solver, _ = self.slice(hd + 1, self.degree(a, v, zero))
                sol = solver.solve(rhs)
                if sol is None:
                    rat = solver.solve(rhs, rational=True) is not None
                    return h, dict(system='homotopy', hdeg=hd, summand=a, word=list(v),
                                   rational=rat)
                x = {unk[j]: c for j, c in sol.items()}
                h[(a, v)] = self.apply(self.G, x)
        return h, None

    def homology_ranks(self, hd, degs):
        """For each internal degree with nonzero homology in `hdeg = hd`: (rank over Z of the
        homology of the complex `G C`, the primes at which it has torsion), on the slices
        `degs`.  The homology is `(ker D ∩ im G) / im D`, of rank
        `rank G - rank D_out - rank D_in` (as `D = D G = G D`)."""
        out = {}
        for d in degs:
            unk = self.unknowns(hd, d)
            if not unk:
                continue
            rank_g = IntSolver([self.apply(self.G, {u: 1}) for u in unk]).rank
            _, s_out, _ = self.slice(hd, d)
            _, s_in, cols_in = self.slice(hd + 1, d)
            rank = rank_g - s_out.rank - s_in.rank
            tors = torsion_primes(s_in, cols_in)
            if rank or tors:
                out[d] = (rank, tors)
        return out


# ---------------------------------------------------------------------------------------------
# Comparison with the Koszul complex of the dots (KLRW/Certificate/Koszul.lean)
# ---------------------------------------------------------------------------------------------

def koszul_sign(i, rest):
    """`koszulSign i rest`: -1 to the number of elements of `rest` below `i`."""
    return -1 if sum(1 for j in rest if j < i) % 2 else 1


def unit(n, i):
    return tuple(1 if p == i else 0 for p in range(n))


def koszul_add(acc, x, c=1, shift=None):
    """acc += c * x for Koszul elements `{(J, monomial): coeff}`, monomials shifted by
    `shift`."""
    for (J, m), v in x.items():
        k = (J, mono_add(m, shift) if shift is not None else m)
        nv = acc.get(k, 0) + c * v
        if nv:
            acc[k] = nv
        else:
            acc.pop(k, None)
    return acc


def koszul_d(x, n):
    """`RawKoszulVec.applyD`: d(f e_J) = sum_{i in J} sign(i, J - i) y_i f e_{J - i}."""
    acc = {}
    for (J, m), c in x.items():
        for i in J:
            rest = tuple(j for j in J if j != i)
            koszul_add(acc, {(rest, m): koszul_sign(i, rest) * c}, shift=unit(n, i))
    return acc


class KoszulComparison:
    """The maps g : K -> Q (`lift`), p : Q -> K (`proj`) and h : Q -> Q with D h + h D + g p = G,
    at a state whose complex has homology Z in hdeg 0 and internal degree 0."""

    def __init__(self, sc):
        self.sc, self.n, self.B = sc, sc.n, sc.black
        self.zero = (0,) * sc.n
        self.subsets = [J for k in range(len(self.B) + 1)
                        for J in itertools.combinations(self.B, k)]
        self.kslices = {}

    def lift_rhs(self, g, J):
        """sum_{i in J} sign(i, J - i) y_i . g(e_{J - i})."""
        acc = {}
        for i in J:
            rest = tuple(j for j in J if j != i)
            add_into(acc, g[rest], koszul_sign(i, rest), shift=unit(self.n, i))
        return acc

    def apply_lift(self, g, x):
        acc = {}
        for (J, m), c in x.items():
            add_into(acc, g[J], c, shift=m)
        return acc

    def apply_proj(self, p, x):
        acc = {}
        for (b, w, e), c in x.items():
            koszul_add(acc, p[(b, w)], c, shift=e)
        return acc

    def generator(self):
        """A generator x0 of the homology in hdeg 0, internal degree 0, inside G Q, with the
        solver for `G b = c x0 + D u`; or (None, failure)."""
        sc = self.sc
        unk, _, _ = sc.slice(0, 0)
        _, s_in, cols_in = sc.slice(1, 0)
        for u in unk:
            x0 = sc.apply(sc.G, {u: 1})
            if not x0 or s_in.solve(x0, rational=True) is not None:
                continue
            aug = IntSolver([x0] + cols_in)
            if all(aug.solve(sc.apply(sc.G, {w: 1})) is not None for w in unk):
                return x0, aug
        return None, dict(system='generator', hdeg=0, degree=0)

    def build_lift(self, x0):
        sc = self.sc
        g = {(): x0}
        for J in self.subsets[1:]:
            k = len(J)
            rhs = self.lift_rhs(g, J)
            unk, solver, _ = sc.slice(k, 2 * k)
            sol = solver.solve(rhs)
            if sol is None:
                return g, dict(system='lift', J=list(J),
                               rational=solver.solve(rhs, rational=True) is not None)
            g[J] = sc.apply(sc.G, {unk[j]: c for j, c in sol.items()})
        return g, None

    def kslice(self, k, deg):
        """Unknowns `(J, monomial)` of K in homological degree k, internal degree deg, and the
        solver for the Koszul differential on them."""
        key = (k, deg)
        if key not in self.kslices:
            unk = []
            if deg - 2 * k >= 0 and (deg - 2 * k) % 2 == 0:
                unk = [(J, m) for J in self.subsets if len(J) == k
                       for m in monomials(self.B, self.n, (deg - 2 * k) // 2)]
            self.kslices[key] = (unk, IntSolver([koszul_d({u: 1}, self.n) for u in unk]))
        return self.kslices[key]

    def build_proj(self, x0, aug):
        sc = self.sc
        p = {}
        for hd in sorted(set(sc.cert.hdeg)):
            for a, v in sc.basis:
                if sc.cert.hdeg[a] != hd:
                    continue
                d = sc.degree(a, v, self.zero)
                if hd == 0:
                    p[(a, v)] = {}
                    if d == 0:
                        sol = aug.solve(sc.apply(sc.G, {(a, v, self.zero): 1}))
                        if sol is None:
                            return p, dict(system='proj', hdeg=0, summand=a, word=list(v))
                        if sol.get(0):
                            p[(a, v)] = {((), self.zero): sol[0]}
                    continue
                rhs = self.apply_proj(p, sc.D[(a, v)])
                unk, solver = self.kslice(hd, d)
                sol = solver.solve(rhs)
                if sol is None:
                    return p, dict(system='proj', hdeg=hd, summand=a, word=list(v),
                                   rational=solver.solve(rhs, rational=True) is not None)
                p[(a, v)] = {unk[j]: c for j, c in sol.items()}
        return p, None

    def build(self):
        """(g, p, h, None) or (.., failure)."""
        x0, aug = self.generator()
        if x0 is None:
            return None, None, None, aug
        g, fail = self.build_lift(x0)
        if fail:
            return g, None, None, fail
        p, fail = self.build_proj(x0, aug)
        if fail:
            return g, p, None, fail
        h, fail = self.sc.homotopy(lambda a, v: self.apply_lift(g, p[(a, v)]))
        return g, p, h, fail

    def verify(self, g, p, h):
        """Recompute both sides of (1) g chain map, (2) p chain map in the right degrees,
        (3) D h + h D + g p = G, on the basis."""
        sc = self.sc
        for J in self.subsets:
            assert sc.apply(sc.D, g[J]) == self.lift_rhs(g, J), ('lift', J)
        for a, v in sc.basis:
            x = p[(a, v)]
            assert all(len(J) == sc.cert.hdeg[a] for J, _ in x), ('proj degree', a, v)
            assert koszul_d(x, self.n) == self.apply_proj(p, sc.D[(a, v)]), ('proj', a, v)
            lhs = add_into(add_into(sc.apply(sc.D, h[(a, v)]), sc.apply(h, sc.D[(a, v)])),
                           self.apply_lift(g, x))
            assert lhs == sc.G[(a, v)], ('homotopy', a, v)


# ---------------------------------------------------------------------------------------------
# Factorizations of the differential into hdeg 0 through violated states
# (`isViolatedElt` in KLRW/Certificate/Resolution.lean)
# ---------------------------------------------------------------------------------------------

def passes_violated(src, ops):
    """`passesViolated`: some state along the time-order word (the source and the end state
    included) is violated."""
    st = src
    if is_violated(st):
        return True
    for op in ops:
        if op[0] == 'c':
            st = cross_state(st, op[1])
        if is_violated(st):
            return True
    return False


def ops_degree(cert, src, ops):
    """`q`-degree of a time-order word."""
    deg, st = 0, src
    for op in ops:
        if op[0] == 'd':
            deg += 2
        else:
            deg += cert.cross_degree(st, op[1])
            st = cross_state(st, op[1])
    return deg


def elt_to_int(x):
    out = {}
    for k, c in x.items():
        assert Fraction(c).denominator == 1, 'non-integer coefficient'
        if c:
            out[k] = int(c)
    return out


def factor_by_bigon(cert, a, x):
    """`(psi_k psi_k) ; x` for a crossing k from X_a to a violated state with psi_k psi_k = 1
    at X_a (checked by normalizing), or None."""
    A, src = cert.A, cert.states[a]
    for k in range(len(src) - 1):
        if not is_violated(cross_state(src, k)) or cross_state(src, k) == src:
            continue
        y = {(s, (('c', k), ('c', k)) + tuple(ops)): c for (s, ops), c in x.items()}
        if not ref.sub(A.normalize(y), A.normalize(x)):
            return elt_to_int(y), 'bigon at crossing %d' % k
    return None


def hom_basis(cert, x_st, z_st, max_deg):
    """Time-order words `y^e psi_w` from `x_st` to `z_st` (conormal basis) of degree at most
    `max_deg`, with their degrees."""
    black = [p for p, d in enumerate(x_st) if d[0] == 'b']
    out = []
    for w in cert.words.basis(z_st, x_st):
        dw = cert.word_degree(x_st, w)
        for k in range(0, (max_deg - dw) // 2 + 1):
            for e in monomials(black, len(x_st), k):
                ops = tuple(('d', p) for p in mono_dots(e)) + tuple(('c', q) for q in w)
                out.append((ops, dw + 2 * k))
    return out


def factor_general(cert, a, x, deg):
    """Integer solve of `x = sum c (u ; v)` over violated states Z and basis words u : X_a -> Z,
    v : Z -> X_0 with deg u + deg v = deg x.  Returns (element, method) or (None, failure)."""
    A, xa, x0 = cert.A, cert.states[a], cert.states[0]
    lo = -len(xa) * (len(xa) - 1)          # every crossing word has degree >= -2 per crossing
    prods = []
    for z in all_states(xa):
        if not is_violated(z):
            continue
        us = hom_basis(cert, xa, z, deg - lo)
        vs = hom_basis(cert, z, x0, deg - lo)
        for u, du in us:
            for v, dv in vs:
                if du + dv == deg:
                    prods.append(u + v)
    cols = [elt_to_int(A.normalize({(xa, w): Fraction(1)})) for w in prods]
    rhs = elt_to_int(A.normalize(x))
    solver = IntSolver(cols)
    sol = solver.solve(rhs)
    if sol is None:
        return None, dict(rational=solver.solve(rhs, rational=True) is not None,
                          products=len(prods))
    return {(xa, prods[j]): c for j, c in sol.items()}, 'general solve (%d products)' % len(prods)


def factorizations(cert, force_general=False):
    """For every summand of hdeg 1 at a non-violated state: (a, element, method) or
    (a, None, failure).  Every element is verified: same normal form as the entry of the
    differential to summand 0, and every word passes through a violated state."""
    out = []
    for a in range(cert.size):
        if cert.hdeg[a] != 1 or is_violated(cert.states[a]):
            continue
        x = {}
        for b, elt in cert.out[a]:
            if b == 0:
                for k, c in elt.items():
                    x[k] = x.get(k, 0) + c
        degs = {ops_degree(cert, s, ops) for (s, ops) in x}
        assert len(degs) <= 1, 'inhomogeneous entry'
        found = None if force_general else factor_by_bigon(cert, a, x)
        if found is None:
            if not x:
                found = ({}, 'zero entry')
            else:
                found = factor_general(cert, a, x, degs.pop())
        y, method = found
        if y is not None:
            assert not ref.sub(cert.A.normalize(y), cert.A.normalize(x)), 'wrong factorization'
            assert all(passes_violated(s, ops) for (s, ops) in y), 'word avoids violated states'
        out.append((a, y, method))
    return out


def lean_gens(ops):
    """Raw generators in Lean list order (head applied last): crossing k -> k, dot p ->
    -(p + 1)."""
    return [op[1] if op[0] == 'c' else -(op[1] + 1) for op in reversed(ops)]


def factorizations_json(facs):
    return [sorted([c, strands_json(s), lean_gens(ops)] for (s, ops), c in y.items())
            for _, y, _ in facs if y is not None]


def write_factorizations(path, facs):
    with open(path, 'w') as f:
        json.dump(dict(factorizations=factorizations_json(facs)), f, separators=(',', ':'),
                  sort_keys=True)
        f.write('\n')


# ---------------------------------------------------------------------------------------------
# Reduction of states: factorizations of identities through base states (`--reduce`)
# ---------------------------------------------------------------------------------------------

def dynkin_edges(typ, n):
    """Bourbaki labelling (as in `klrw_project`, `03_lib.py`), 1-based colours."""
    if typ == 'A':
        edges = [(i, i + 1) for i in range(1, n)]
    elif typ == 'D':
        edges = [(i, i + 1) for i in range(1, n - 1)] + [(n - 2, n)]
    else:
        raise ValueError('unsupported type %s' % typ)
    return {frozenset(e) for e in edges}


class Algebra:
    """The KLRW algebra of a certificate file alone (parameters 1), without the complex: the
    reference algebra with the Dynkin diagram of the `case` field (type A or D), the first
    state, normal words and degrees."""

    def __init__(self, path):
        data = json.load(open(path))
        typ, rank = data['case'][0], int(data['case'][1:].split('_')[0])
        adj = dynkin_edges(typ, rank)
        one = Fraction(1)
        tokens = data['summands'][0]['state'].split()
        red_labels = [{int(tok[1:]): 1} for tok in tokens if tok[0] == 'W']
        t = {}
        for e in adj:
            i, j = sorted(e)
            t[(i, j)] = t[(j, i)] = one
        self.A = ref.Alg(adj, red_labels, {i: one for i in range(1, rank + 1)}, t,
                         {i: one for i in range(1, rank + 1)})
        self.states = [ref.parse_state(data['summands'][0]['state'])]
        self.words = FastWords(len(self.states[0]))

    cross_degree = Certificate.cross_degree
    word_degree = Certificate.word_degree


def state_distance(alg, y, z):
    """The length of a shortest crossing word between the states (None if there is none)."""
    ws = alg.words.basis(z, y)
    return min(len(w) for w in ws) if ws else None


class Reducer:
    """Factorizations `e_Y = sum_i c_i (v_i ; u_i)` through given states Z, by integer linear
    algebra in degree 0 of `e_Y A e_Y` (normal forms of the reference normalizer).  A
    factorization is a list of terms `(c, v, u, z)`: time-order words `v` from Y to Z and `u`
    from Z back to Y."""

    def __init__(self, alg):
        self.alg, self.A = alg, alg.A
        self.nf_cache, self.near_cache, self.factor_cache = {}, {}, {}

    def nf(self, y, ops):
        key = (y, ops)
        if key not in self.nf_cache:
            self.nf_cache[key] = {o: c for (_, o), c in
                                  elt_to_int(self.A.normalize({(y, ops): Fraction(1)})).items()}
        return self.nf_cache[key]

    def words_with_dots(self, x, z, k):
        """Time-order words from `x` to `z`: `k` dots at `x`, then a conormal crossing word;
        with their degrees."""
        black = [p for p, d in enumerate(x) if d[0] == 'b']
        out = []
        for w in self.alg.words.basis(z, x):
            dw = self.alg.word_degree(x, w) + 2 * k
            for e in monomials(black, len(x), k):
                out.append((tuple(('d', p) for p in mono_dots(e)) + tuple(('c', q) for q in w),
                            dw))
        return out

    def products(self, y, z):
        """All pairs `(v, u)` (v : y -> z, u : z -> y, basis elements with dots) with
        `deg v + deg u = 0`.  The number of dots is bounded by the degrees of the words."""
        vw = self.alg.words.basis(z, y)
        uw = self.alg.words.basis(y, z)
        if not vw or not uw:
            return []
        dmin = (min(self.alg.word_degree(y, w) for w in vw)
                + min(self.alg.word_degree(z, w) for w in uw))
        out = []
        for kv in range(max(0, -dmin // 2) + 1):
            for ku in range(max(0, -dmin // 2) + 1 - kv):
                us = self.words_with_dots(z, y, ku)
                for v, dv in self.words_with_dots(y, z, kv):
                    out += [(v, u) for u, du in us if dv + du == 0]
        return out

    def free_double_crossing(self, y, allowed):
        """`psi_k psi_k = e_y` through an allowed neighbour, or None."""
        for k in range(len(y) - 1):
            z = cross_state(y, k)
            if z != y and z in allowed and self.nf(y, (('c', k), ('c', k))) == {(): 1}:
                return [(1, (('c', k),), (('c', k),), z)]
        return None

    def solve(self, y, zs):
        prods = [(v, u, z) for z in zs for v, u in self.products(y, z)]
        if not prods:
            return None
        solver = IntSolver([self.nf(y, v + u) for v, u, _ in prods])
        sol = solver.solve({(): 1})
        if sol is None:
            return None
        return sorted((c,) + prods[j] for j, c in sol.items())

    def near_states(self, y, near):
        """The states at distance 1 to `near` from y (adjacent swaps; cached)."""
        key = (y, near)
        if key not in self.near_cache:
            seen, layer = {y}, {y}
            for _ in range(near):
                layer = {cross_state(x, k) for x in layer for k in range(len(x) - 1)} - seen
                seen |= layer
            self.near_cache[key] = frozenset(seen - {y})
        return self.near_cache[key]

    def factor(self, y, allowed, near=2, full=True):
        """A factorization of e_y through the set `allowed`: a free double crossing, else a
        solve over the allowed states at distance <= `near`, else (if `full`) over all of them.
        Returns (terms, method) or None.  The first two stages are cached."""
        allowed = set(allowed) - {y}
        if not allowed:
            return None
        close = frozenset(allowed) & self.near_states(y, near)
        key = (y, close)
        if key not in self.factor_cache:
            f = self.free_double_crossing(y, close)
            if f:
                f = (f, 'free double crossing')
            elif close:
                f = self.solve(y, sorted(close))
                f = f and (f, 'solve, %d states at distance <= %d' % (len(close), near))
            self.factor_cache[key] = f or None
        f = self.factor_cache[key]
        if f is None and full and len(close) < len(allowed):
            zs = sorted(z for z in allowed if state_distance(self.alg, y, z) is not None)
            f = self.solve(y, zs)
            f = f and (f, 'solve, %d states' % len(zs))
        return f or None

    def verify(self, y, terms, allowed):
        """Normal form of the sum is e_y; every word returns to y and passes through an allowed
        state.  `terms` are pairs (c, time-order word)."""
        acc = {}
        for c, ops in terms:
            assert self.A.end(y, ops) == y, 'word does not return'
            st, seen = y, False
            for op in ops:
                st = self.A.after(st, op)
                seen = seen or st in allowed
            assert seen, 'word avoids the allowed states'
            for o, c2 in self.nf(y, ops).items():
                acc[o] = acc.get(o, 0) + c * c2
        assert {o: c for o, c in acc.items() if c} == {(): 1}, 'not a factorization of e_y'


def state_orders(states, seeds=(0, 1, 2)):
    """Orderings of the states, in which candidates for new base states are taken."""
    import random

    def adjacent_equal(y):
        return sum(1 for a, b in zip(y, y[1:]) if a[0] == 'b' and a == b)

    def black_run(y):
        best = run = 0
        for d in y:
            run = run + 1 if d[0] == 'b' else 0
            best = max(best, run)
        return best

    orders = {'sorted': list(states),
              'equal-adjacent-first': sorted(states, key=lambda y: -adjacent_equal(y)),
              'one-side-first': sorted(states, key=lambda y: -black_run(y)),
              'non-violated-first': sorted(states, key=is_violated)}
    for seed in seeds:
        sh = list(states)
        random.Random(seed).shuffle(sh)
        orders['random%d' % seed] = sh
    return orders


class Selection:
    """Selection of base states.  A state is *resolved* when its identity factors through
    resolved states (or it is a base state); since factorizations compose, it then factors
    through base states.  Resolved acyclically (kind A): through acyclic resolved states, the
    base states with a homotopy being acyclic.  Resolved exactly (kind E): the state is not
    violated and factors through any resolved states.  A state whose resolution is exact can
    later be upgraded to acyclic."""

    def __init__(self, reducer, states, kind_of, near=2, full=True, log=None):
        self.reducer, self.states, self.kind_of = reducer, states, kind_of
        self.near, self.full, self.log = near, full, log
        self.base = {}
        self.acyc, self.exact = set(), set()
        self.steps = {}

    def add_base(self, y):
        k = self.kind_of(y)
        assert k in ('homotopy', 'comparison'), ('no witness at a base state', y)
        self.base[y] = k
        self.steps.pop(y, None)
        if k == 'homotopy':
            self.acyc.add(y)
            self.exact.discard(y)
        else:
            self.exact.add(y)

    def close_pass(self, full, deadline):
        """One pass over the unresolved states.  Returns (changed, in time)."""
        changed = False
        for y in self.states:
            if deadline is not None and time.time() > deadline:
                return changed, False
            if y in self.acyc:
                continue
            f = self.reducer.factor(y, self.acyc, self.near, full)
            if f is not None:
                self.steps[y] = ('A',) + f
                self.acyc.add(y)
                self.exact.discard(y)
                changed = True
            elif y not in self.exact and not is_violated(y):
                f = self.reducer.factor(y, self.acyc | self.exact, self.near, full)
                if f is not None:
                    self.steps[y] = ('E',) + f
                    self.exact.add(y)
                    changed = True
        return changed, True

    def close(self, deadline=None):
        """Resolve states until nothing changes: passes with the cached near solves, then a
        pass with full solves (if enabled), repeated.  Returns False if the deadline passed."""
        while True:
            changed, ok = self.close_pass(False, deadline)
            if not ok:
                return False
            if changed:
                continue
            if not self.full:
                return True
            changed, ok = self.close_pass(True, deadline)
            if not ok:
                return False
            if not changed:
                return True

    def reset(self, base):
        self.base, self.acyc, self.exact, self.steps = {}, set(), set(), {}
        for y in base:
            self.add_base(y)

    def covers(self):
        return len(self.acyc | self.exact) == len(self.states)

    def prune(self):
        """Drop base states (latest first) while the closure of the others still resolves every
        state."""
        for b in list(self.base)[::-1]:
            keep = dict(self.base)
            self.reset([z for z in keep if z != b])
            self.close()
            if self.covers():
                if self.log:
                    self.log('pruned %s (%d base states)' % (state_str(b), len(self.base)))
            else:
                self.reset(list(keep))
                self.close()

    def run(self, order, time_limit=None):
        """Add base states from `order` until every state is resolved.  Returns whether it
        finished within the time limit."""
        deadline = None if time_limit is None else time.time() + time_limit
        t0 = time.time()
        for y in order:
            if y in self.acyc or y in self.exact:
                continue
            self.add_base(y)
            ok = self.close(deadline)
            if self.log:
                self.log('base %d: %-55s %-10s resolved %d/%d (%.0fs)' % (
                    len(self.base), state_str(y), self.base[y],
                    len(self.acyc | self.exact), len(self.states), time.time() - t0))
            if not ok:
                return False
        return True

    def expand(self, y, memo=None):
        """The factorization of e_y through base states, by composing the resolution steps:
        a dict (v, u) -> coeff with v from y to a base state and u back."""
        memo = {} if memo is None else memo
        if y not in memo:
            out = defaultdict(int)
            for c, v, u, z in self.steps[y][1]:
                if z in self.base:
                    out[(v, u)] += c
                else:
                    for (v2, u2), c2 in self.expand(z, memo).items():
                        out[(v + v2, u2 + u)] += c * c2
            memo[y] = {k: c for k, c in out.items() if c}
        return memo[y]

    def reductions(self):
        """state -> (kind, terms (c, word), method) for every non-base state, verified."""
        memo, out = {}, {}
        for y in self.states:
            if y in self.base:
                continue
            kind = self.steps[y][0]
            terms = sorted((c, v + u) for (v, u), c in self.expand(y, memo).items())
            allowed = {z for z, k in self.base.items() if kind == 'E' or k == 'homotopy'}
            self.reducer.verify(y, terms, allowed)
            out[y] = (kind, terms, self.steps[y][2])
        return out


def choose_base(reducer, states, kind_of, orders, near=2, full=True, prune=True,
                time_limit=None, log=print):
    """Run the selection for each ordering; keep the smallest base (then the fewest terms).
    Returns (selection, reductions, table of (name, size before pruning, size, seconds,
    finished))."""
    best, table = None, []
    for name, order in orders.items():
        t0 = time.time()
        sel = Selection(reducer, states, kind_of, near, full)
        done = sel.run(order, time_limit)
        n0 = len(sel.base)
        if done and prune:
            sel.prune()
        table.append((name, n0, len(sel.base), round(time.time() - t0, 1), done))
        log('ordering %-22s base %3d -> %3d  %6.1fs%s' % (
            name, n0, len(sel.base), time.time() - t0, '' if done else
            '  (time limit: %d of %d states resolved)' % (len(sel.acyc | sel.exact),
                                                          len(states))))
        if not done:
            continue
        reds = sel.reductions()
        key = (len(sel.base), sum(len(r[1]) for r in reds.values()))
        if best is None or key < best[0]:
            best = (key, sel, reds)
    if best is None:
        return None, None, table
    return best[1], best[2], table


def reductions_json(states, reds):
    out = []
    for y in states:
        if y in reds:
            out.append([strands_json(y), sorted([c, strands_json(y), lean_gens(ops)]
                                                for c, ops in reds[y][1])])
    return out


def write_reductions(path, states, reds):
    with open(path, 'w') as f:
        json.dump(dict(reductions=reductions_json(states, reds)), f, separators=(',', ':'),
                  sort_keys=True)
        f.write('\n')


def cup_class(alg, y0):
    """The states reachable from y0 by free double crossings (for the estimate mode)."""
    A = alg.A
    seen, todo = {y0}, [y0]
    while todo:
        y = todo.pop()
        for k in range(len(y) - 1):
            z = cross_state(y, k)
            if z not in seen and z != y and not ref.sub(
                    A.normalize({(y, (('c', k), ('c', k))): Fraction(1)}),
                    {(y, ()): Fraction(1)}):
                seen.add(z)
                todo.append(z)
    return seen


# ---------------------------------------------------------------------------------------------
# Output
# ---------------------------------------------------------------------------------------------

def terms(x):
    """Compact terms `[tgt, coeff, dots, word]` of a family, sorted."""
    return sorted([b, c, mono_dots(e), list(w)] for (b, w, e), c in x.items())


def entries(sc, h):
    return [[a, list(v), terms(h[(a, v)]), terms(sc.D[(a, v)])] for a, v in sc.basis]


def koszul_terms(x):
    """`[[J, [[coeff, dots], ...]], ...]` of a Koszul element, sorted."""
    byJ = defaultdict(list)
    for (J, m), c in x.items():
        byJ[J].append([c, mono_dots(m)])
    return [[list(J), sorted(byJ[J], key=lambda t: (t[1], t[0]))] for J in sorted(byJ)]


def strands_json(y):
    """The state for the Lean reader: black label i -> i, red m -> -(m + 1)."""
    return [-(d[1] + 1) if d[0] == 'r' else d[1] - 1 for d in y]


def is_violated(y):
    """A state whose first or last strand is black."""
    return y[0][0] == 'b' or y[-1][0] == 'b'


def lean_term(t):
    return '(%d, %d, [%s], [%s])' % (t[0], t[1], ', '.join(map(str, t[2])),
                                     ', '.join(map(str, t[3])))


def lean_entry(e):
    return '  (%d, [%s],\n    [%s],\n    [%s])' % (
        e[0], ', '.join(map(str, e[1])), ', '.join(lean_term(t) for t in e[2]),
        ', '.join(lean_term(t) for t in e[3]))


TERM_TYPE = 'ℕ × ℤ × List ℕ × List ℕ'
ENTRY_TYPE = 'ℕ × List ℕ × List (%s) × List (%s)' % (TERM_TYPE, TERM_TYPE)


def write_lean(path, y, ents, chunk_terms=150):
    lines = ['import KLRW.Certificate.Homotopy', 'import KLRW.Certificate.Sl4Omega2', '',
             '/-! Generated by `scripts/klrw_homotopy.py`: a contracting homotopy at the state',
             '`%s`. -/' % lean_state(y), '',
             'open KLRW KLRW.Straightening KLRW.Certificate KLRW.Certificate.Sl4Omega2', '',
             'namespace HomotopyData', '']
    chunks, cur, size = [], [], 0
    for e in ents:
        cur.append(e)
        size += len(e[2]) + len(e[3]) + 1
        if size >= chunk_terms:
            chunks.append(cur)
            cur, size = [], 0
    if cur:
        chunks.append(cur)
    for j, ch in enumerate(chunks):
        lines.append('def entries%d : List (%s) := [' % (j, ENTRY_TYPE))
        lines.append(',\n'.join(c2l.wrap(lean_entry(e)) for e in ch) + ']')
        lines.append('')
    lines.append('def state : List (StrandData (Fin 3) 2) := %s' % lean_state(y))
    lines.append('')
    lines.append('def hom : RawStateHomotopy ℤ (Fin 3) 2 := RawStateHomotopy.ofCompact state (')
    lines.append('  ' + ' ++\n  '.join('entries%d' % j for j in range(len(chunks))) + ')')
    lines.append('')
    lines.append('end HomotopyData')
    lines.append('')
    lines.append('#eval checkStateHomotopy paramsOne structureA3 fuel cert HomotopyData.hom')
    open(path, 'w').write('\n'.join(lines) + '\n')


# ---------------------------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------------------------

def degree_range(sc, extra=6):
    zero = (0,) * sc.n
    degs = [sc.degree(a, v, zero) for a, v in sc.basis]
    return range(min(degs), max(degs) + extra + 1)


def run_state(cert, y, validate=False, homology=True):
    """Everything about one state, as a JSON-able dict in the format of
    `KLRW/Certificate/Json.lean` (with the data if a homotopy or a comparison is found)."""
    t0 = time.time()
    sc = StateComplex(cert, y)
    sc.check_degrees()
    if validate:
        validate_conversion(sc)
    h, fail = sc.homotopy()
    res = dict(state=state_str(y), strands=strands_json(y), basis=len(sc.basis))
    if fail is None:
        ents = entries(sc, h)
        res.update(kind='homotopy', status='contractible', entries=ents,
                   num_terms=sum(len(e[2]) + len(e[3]) for e in ents))
    else:
        res.update(failure=fail)
        if homology:
            degs = degree_range(sc)
            res['degree_range'] = [degs.start, degs.stop - 1]
            res['homology'] = {}
            for hd in sorted(set(cert.hdeg)):
                hom = sc.homology_ranks(hd, degs)
                if hom:
                    res['homology'][str(hd)] = {str(d): list(v) for d, v in hom.items()}
        if is_violated(y):
            res.update(kind='error', status='violated state, not contractible')
        else:
            kc = KoszulComparison(sc)
            g, p, h2, fail2 = kc.build()
            if fail2 is not None:
                res.update(kind='error', status='comparison failed', comparison_failure=fail2)
            else:
                kc.verify(g, p, h2)
                ents = entries(sc, h2)
                lift = [[list(J), terms(g[J])] for J in kc.subsets]
                proj = [[a, list(v), koszul_terms(p[(a, v)])] for a, v in sc.basis]
                res.update(kind='comparison', status='comparison', entries=ents, lift=lift,
                           proj=proj,
                           num_terms=sum(len(e[2]) + len(e[3]) for e in ents),
                           lift_terms=sum(len(t[1]) for t in lift),
                           proj_terms=sum(len(f) for t in proj for _, f in t[2]))
    res['seconds'] = round(time.time() - t0, 2)
    return res, sc


DATA_KEYS = ('entries', 'lift', 'proj')


def data_state(res):
    """The state object for the data files: no timings."""
    return {k: v for k, v in res.items() if k != 'seconds'}


def write_json(path, source, results):
    with open(path, 'w') as f:
        json.dump(dict(source=source, states=[data_state(r) for r in results]), f,
                  separators=(',', ':'), sort_keys=True)
        f.write('\n')


# ---------------------------------------------------------------------------------------------
# Lean modules that check the data (`--lean-prefix`)
# ---------------------------------------------------------------------------------------------

LEAN_HEADER = """/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module
"""


def file_digest(path):
    """The SHA-256 hash of a file, for the generated modules: Lake does not track the data files,
    so a generated module records their hashes and is rebuilt when they change."""
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def lean_states_module(prefix, structure, title, nverts, nred, j, digest):
    """The Lean module that reads `states_NNN.json` and checks its witnesses."""
    name, data = 'States%03d' % j, 'states_%03d.json' % j
    return LEAN_HEADER + """
public import KLRW.Certificate.Json
public import {prefix}
meta import KLRW.Certificate.Json
meta import {prefix}

/-! # Exactness of the certificate for {title} at the states of `{data}`

GENERATED FILE, do not edit: produced by `scripts/klrw_homotopy.py`. The witnesses of exactness
at these states (contracting homotopies, or comparisons with the Koszul complex) are read from
the file `{data}`, next to this file, and checked in compiled code (`native_decide`): **the
theorem of this file depends on an axiom that `native_decide` adds for it**, that is, on the
correctness of the Lean compiler.

Lake does not track the data file. Its SHA-256 hash at the time of generation is recorded here,
so that this module is rebuilt when the data is regenerated:
`{digest}`
-/

@[expose] public section

namespace {prefix}.{name}

/-- The witnesses of exactness at the states of `{data}`. -/
def witnesses : List (RawStateWitness ℤ (Fin {nverts}) {nred}) :=
  witnessesOfString (finOfNat? {nverts}) (include_str "{data}")

/-- Every witness passes `checkStateWitness`. This is a compiled evaluation: it depends on an
axiom that `native_decide` adds for it. -/
theorem all_checkStateWitness_witnesses :
    witnesses.all (checkStateWitness paramsOne {structure} fuel cert) = true := by
  native_decide

end {prefix}.{name}
""".format(prefix=prefix, structure=structure, title=title, data=data, name=name,
           nverts=nverts, nred=nred, digest=digest)


def lean_resolution_module(prefix, structure, title, nverts, nred, first_state, nchunks, nstates,
                           nbase, digests):
    """The Lean module that assembles the checks into the projective resolution."""
    mods = ['%s.States%03d' % (prefix, j) for j in range(nchunks)]
    chunks = c2l.wrap('  [' + ', '.join('States%03d.witnesses' % j for j in range(nchunks)) + ']')
    thms = ',\n    '.join('List.all_eq_true.1 States%03d.all_checkStateWitness_witnesses w hw' % j
                          for j in range(nchunks))
    return LEAN_HEADER + """
{imports}
meta import KLRW.Certificate.Json
meta import {prefix}
{meta_imports}

/-! # The projective resolution of the certificate for {title}

GENERATED FILE, do not edit: produced by `scripts/klrw_homotopy.py`.

The certificate `cert` passes `RawCertificate.check` (`check_cert`), so it is a complex of
projective left modules over the KLRW algebra `A`. This file shows that this complex is a
projective resolution of `A e_X / A f A e_X`, where `X` is the object of the first summand
(`cupObject`) and `f` is the violated idempotent: the left ideal generated by `e_X` in the
quotient of `A` by the two-sided ideal of `f`.

There are {nstates} states. The witnesses of exactness (contracting homotopies, or comparisons
with the Koszul complex) are given at {nbase} base states only (in the modules `States000`,
...). At every other state, the file `reductions.json` gives a factorization of the identity
through base states (`KLRW/Certificate/StateReduction.lean`).

The proof evaluates, in compiled code (`native_decide`), the check `checkDegreeZero` (with the
factorizations of `factorizations.json`), the checks of the witnesses, the checks of the
reductions, and the test that the states of the witnesses and of the reductions are all the
states. **So `isExactAt_cert` and `projectiveResolution` depend on the axioms that
`native_decide` adds for these evaluations**, that is, on the correctness of the Lean
compiler.

Lake does not track the data files. The SHA-256 hashes of `factorizations.json` and of
`reductions.json` at the time of generation are recorded here, so that this module is rebuilt
when the data is regenerated:
`{digest_fac}`
`{digest_red}`
-/

@[expose] public section

namespace {prefix}

open KLRW KLRW.Straightening CategoryTheory

/-- The state of the first summand of the certificate. -/
def cupState : List (StrandData (Fin {nverts}) {nred}) :=
  {state}

theorem isValid_cupState : RawState.IsValid {structure} cupState = true := by decide +kernel

/-- The object of the first summand of the certificate. -/
def cupObject : KLRWObject {structure} := KLRWObject.ofList cupState isValid_cupState

/-- The factorizations through violated states of the entries of the differential from degree
`1` to degree `0`, read from the file `factorizations.json`. -/
def factorizations : List (RawElt ℤ (Fin {nverts}) {nred}) :=
  factorizationsOfString (finOfNat? {nverts}) (include_str "factorizations.json")

/-- The certificate passes `checkDegreeZero`. This is a compiled evaluation: it depends on an
axiom that `native_decide` adds for it. -/
theorem checkDegreeZero_cert :
    checkDegreeZero paramsOne {structure} fuel cert factorizations = true := by
  native_decide

/-- The lists of witnesses of exactness at the base states, one for each file of states. -/
def witnessChunks : List (List (RawStateWitness ℤ (Fin {nverts}) {nred})) :=
{chunks}

/-- The witnesses of exactness at the base states. -/
def witnesses : List (RawStateWitness ℤ (Fin {nverts}) {nred}) := witnessChunks.flatten

/-- The reductions of the other states to the base states, read from the file
`reductions.json`. -/
def reductions : List (RawStateReduction ℤ (Fin {nverts}) {nred}) :=
  reductionsOfString (finOfNat? {nverts}) (include_str "reductions.json")

/-- Every witness passes `checkStateWitness`. This depends on the `native_decide` axioms of the
modules `States000`, .... -/
theorem checkStateWitness_of_mem_witnesses :
    ∀ w ∈ witnesses, checkStateWitness paramsOne {structure} fuel cert w = true := by
  intro w hw
  obtain ⟨ws, hws, hw⟩ := List.mem_flatten.1 hw
  simp only [witnessChunks, List.mem_cons, List.not_mem_nil, or_false] at hws
  rcases hws with {rfls}
  exacts [{thms}]

/-- Every reduction passes `checkStateReduction`, through the base states. This is a compiled
evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem all_checkStateReduction_reductions :
    reductions.all (checkStateReduction paramsOne {structure} fuel (acyclicStates witnesses)
      (witnesses.map (·.state))) = true := by
  native_decide

/-- Every state with the strands of `cupState` has a witness or a reduction. This is a compiled
evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem all_allStates_witnesses_reductions : ((allStates {structure} cupState).all fun s =>
    (witnesses.map (·.state)).contains s || (reductions.map (·.state)).contains s) = true := by
  native_decide

/-- The complexes of morphisms from all objects into the complex of the certificate are exact
in positive degrees, and in degree `0` at the violated objects. This depends on `native_decide`
axioms (see the module docstring). -/
theorem isExactAt_cert (Y : KLRWObject {structure}) : cert.IsExactAt check_cert Y :=
  isExactAt_of_checkStateReductions check_cert checkStateWitness_of_mem_witnesses
    (List.all_eq_true.1 all_checkStateReduction_reductions) isValid_cupState
    all_allStates_witnesses_reductions Y

/-- **The projective resolution of the certificate for {title}.** The complex of projective
left modules of the certificate is a projective resolution of the left ideal generated by `e_X`
in `A / A f A`, for the object `X = cupObject` and the violated idempotent `f`, over `ℤ` with
all parameters equal to `1`. This depends on `native_decide` axioms (see the module
docstring). -/
noncomputable def projectiveResolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg paramsOne {structure})
      (Submodule.span (KLRWAlg paramsOne {structure})
        {{(Submodule.Quotient.mk (idemMorph paramsOne cupObject) :
          KLRWAlg paramsOne {structure} ⧸
            (TwoSidedIdeal.span {{violatedIdem paramsOne {structure}}}).asIdeal)}})) :=
  cert.projectiveResolutionAt check_cert checkDegreeZero_cert isExactAt_cert
    (by rw [cupObject, KLRWObject.toList_ofList]; decide +kernel)

/-- The complex of `projectiveResolution` is the complex of projective left modules of the
certificate. -/
theorem projectiveResolution_complex : projectiveResolution.complex =
    leftChainComplex (cert.toIdempotentSumComplexOfCheck paramsOne {structure} fuel check_cert) :=
  cert.projectiveResolutionAt_complex check_cert checkDegreeZero_cert isExactAt_cert _

end {prefix}
""".format(prefix=prefix, structure=structure, title=title, nverts=nverts, nred=nred,
           imports='\n'.join('public import ' + m for m in mods),
           meta_imports='\n'.join('meta import ' + m for m in mods),
           state=lean_state(first_state), chunks=chunks, thms=thms, nstates=nstates,
           nbase=nbase, rfls=' | '.join(['rfl'] * nchunks),
           digest_fac=digests[0], digest_red=digests[1])


def write_lean_modules(directory, prefix, structure, title, nverts, cert, nchunks, nstates,
                       nbase):
    """Write `StatesNNN.lean` for every chunk and `Resolution.lean` into `directory`, which
    already holds the data files. Chunk files of an earlier run with more chunks are removed."""
    nred = sum(1 for d in cert.states[0] if d[0] == 'r')
    for name in sorted(os.listdir(directory)):
        m = re.fullmatch(r'(?:states_(\d{3})\.json|States(\d{3})\.lean)', name)
        if m and int(m.group(1) or m.group(2)) >= nchunks:
            os.remove(os.path.join(directory, name))
            print('removed stale %s' % name)
    for j in range(nchunks):
        digest = file_digest(os.path.join(directory, 'states_%03d.json' % j))
        with open(os.path.join(directory, 'States%03d.lean' % j), 'w') as f:
            f.write(lean_states_module(prefix, structure, title, nverts, nred, j, digest))
    digests = [file_digest(os.path.join(directory, name))
               for name in ('factorizations.json', 'reductions.json')]
    text = lean_resolution_module(prefix, structure, title, nverts, nred, cert.states[0],
                                  nchunks, nstates, nbase, digests)
    for ln in text.split('\n'):
        assert len(ln) <= 100, 'line too long: ' + ln
    with open(os.path.join(directory, 'Resolution.lean'), 'w') as f:
        f.write(text)


def lean_modules_from_args(ap, args, cert, nbase, nstates):
    """`--lean-prefix`: write the Lean modules for the data in `--json-dir`."""
    if not args.json_dir:
        ap.error('--lean-prefix needs --json-dir')
    nverts = args.lean_vertices or max(d[1] for d in cert.states[0] if d[0] == 'b')
    write_lean_modules(args.json_dir, args.lean_prefix, args.lean_structure,
                       args.lean_title or args.lean_prefix.split('.')[-1], nverts, cert,
                       (nbase + args.chunk - 1) // args.chunk, nstates, nbase)


def validate_conversion(sc, samples=20, seed=0):
    """Check on random elements that the conormal expansion has the same normal form, and that
    dots at `y` commute with conversion."""
    import random
    rnd = random.Random(seed)
    A = sc.cert.A
    for _ in range(samples):
        a, v = rnd.choice(sc.basis)
        b, x = rnd.choice(sc.cert.out[a] or [(a, sc.cert.idem[a])])
        e = tuple(rnd.randint(0, 2) if p in sc.black else 0 for p in range(sc.n))
        elt = A.mul(conormal_elt(sc.y, v, e), x)
        nf = A.normalize(elt)
        exp = sc.conv.convert(sc.cert.states[b], nf)
        back = A.normalize(sc.conv.element(sc.cert.states[b], exp))
        assert not ref.sub(back, nf), 'conversion does not round-trip'
        plain = sc.conv.convert(sc.cert.states[b], A.normalize(A.mul(conormal_elt(sc.y, v), x)))
        shifted = {(w, mono_add(f, e)): c for (w, f), c in plain.items()}
        assert shifted == exp, 'dots do not commute with the conversion'


def _worker(args):
    path, y, homology = args
    cert = Certificate(path)
    res, _ = run_state(cert, y, homology=homology)
    return res


def selected_orders(args, states):
    orders = state_orders(states)
    if args.orders:
        orders = {k: orders[k] for k in args.orders.split(',')}
    return orders


def reduce_estimate(args):
    """`--reduce-estimate`: the selection of base states from the algebra alone."""
    t0 = time.time()
    alg = Algebra(args.json)
    states = all_states(alg.states[0])
    cups = cup_class(alg, alg.states[0])
    print('%d states; free-crossing class of the first state (counted as cup states): %d'
          % (len(states), len(cups)), flush=True)

    def kind_of(y):
        return 'comparison' if y in cups else 'homotopy'

    def log(msg):
        print('  [%.0fs] %s' % (time.time() - t0, msg), flush=True)

    reducer = Reducer(alg)
    for name, order in selected_orders(args, states).items():
        sel = Selection(reducer, states, kind_of, args.near, not args.near_only, log=log)
        done = sel.run(order, args.time_limit)
        print('ordering %s: %s, base %d, resolved %d of %d, %.0fs' % (
            name, 'finished' if done else 'time limit', len(sel.base),
            len(sel.acyc | sel.exact), len(states), time.time() - t0), flush=True)


def reduce_main(ap, args, cert):
    """`--reduce`: base states, their witnesses, and the reductions of all other states."""
    if not args.all:
        raise SystemExit('--reduce needs --all')
    t0 = time.time()
    alg = Algebra(args.json)
    states = all_states(cert.states[0])
    results = {}

    def kind_of(y):
        if y not in results:
            results[y] = run_state(cert, y, homology=not args.no_homology)[0]
        return results[y]['kind']

    sel, reds, table = choose_base(Reducer(alg), states, kind_of, selected_orders(args, states),
                                   args.near, not args.near_only, not args.no_prune,
                                   args.time_limit)
    if sel is None:
        raise SystemExit('no ordering finished')
    base = [y for y in states if y in sel.base]
    print('base (%d states):' % len(base))
    for y in base:
        print('  %-55s %s' % (state_str(y), sel.base[y]))
    kinds = defaultdict(int)
    for k, _, _ in reds.values():
        kinds[k] += 1
    print('reductions: %s; terms max %d, words max %d; total %.1fs' % (
        dict(kinds), max(len(r[1]) for r in reds.values()),
        max(len(o) for r in reds.values() for _, o in r[1]), time.time() - t0))
    source = os.path.basename(args.json)
    base_results = [results[y] for y in base]
    if args.reductions:
        write_reductions(args.reductions, states, reds)
    if args.json_out:
        write_json(args.json_out, source, base_results)
    if args.json_dir:
        os.makedirs(args.json_dir, exist_ok=True)
        write_factorizations(os.path.join(args.json_dir, 'factorizations.json'),
                             factorizations(cert))
        write_reductions(os.path.join(args.json_dir, 'reductions.json'), states, reds)
        for j in range(0, len(base_results), args.chunk):
            write_json(os.path.join(args.json_dir, 'states_%03d.json' % (j // args.chunk)),
                       source, base_results[j:j + args.chunk])
    if args.lean_prefix:
        lean_modules_from_args(ap, args, cert, len(base_results), len(states))
    if args.summary:
        summ = dict(orderings=[list(t) for t in table],
                    base=[[state_str(y), sel.base[y]] for y in base],
                    reductions=[[state_str(y), reds[y][0], len(reds[y][1]), reds[y][2]]
                                for y in states if y in reds],
                    witnesses=[{k: v for k, v in r.items() if k not in DATA_KEYS}
                               for r in base_results])
        json.dump(summ, open(args.summary, 'w'), indent=1)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('json')
    ap.add_argument('--state')
    ap.add_argument('--all', action='store_true')
    ap.add_argument('--lean', help='Lean scratch file (single state)')
    ap.add_argument('--lean-dir', help='directory for one Lean scratch file per state (--all)')
    ap.add_argument('--json-out', '--out', dest='json_out', help='JSON output with the data')
    ap.add_argument('--json-dir', help='directory for chunked JSON files states_NNN.json')
    ap.add_argument('--chunk', type=int, default=15, help='states per chunked JSON file')
    ap.add_argument('--summary', help='JSON summary without the data')
    ap.add_argument('--factorizations', help='JSON file with the factorizations through violated '
                    'states of the entries of the differential from hdeg 1 to summand 0')
    ap.add_argument('--force-general', action='store_true',
                    help='factorizations: skip the bigon shortcut (for testing)')
    ap.add_argument('--lean-prefix', help='with --json-dir: also write there the Lean modules '
                    'StatesNNN.lean and Resolution.lean that check the data; the name of the '
                    'module of the certificate, e.g. KLRW.Certificate.Sl4Omega2 (the modules are '
                    'PREFIX.StatesNNN and PREFIX.Resolution, so the directory is its folder)')
    ap.add_argument('--lean-structure', default='structureA3',
                    help='name of the KLRW structure in the namespace of the certificate')
    ap.add_argument('--lean-title', help='the case, for the docstrings, e.g. "`sl₄`, `ω₂`"')
    ap.add_argument('--lean-vertices', type=int, help='number of vertices of the Dynkin diagram '
                    '(default: the largest colour of a black strand)')
    ap.add_argument('--reduce', action='store_true',
                    help='with --all: select base states, compute witnesses only there, and '
                    'write reductions.json (factorizations of the other identities)')
    ap.add_argument('--reduce-estimate', action='store_true',
                    help='only the selection of base states, without the complex: every state '
                    'outside the free-crossing class of the first state counts as acyclic')
    ap.add_argument('--orders', help='comma-separated orderings for --reduce (default: all of '
                    'sorted, equal-adjacent-first, one-side-first, non-violated-first, '
                    'random0, random1, random2)')
    ap.add_argument('--near', type=int, default=2,
                    help='--reduce: first try base states within this crossing distance')
    ap.add_argument('--near-only', action='store_true',
                    help='--reduce: never solve over all base states at once')
    ap.add_argument('--no-prune', action='store_true', help='--reduce: skip pruning')
    ap.add_argument('--time-limit', type=float, help='--reduce: seconds per ordering')
    ap.add_argument('--reductions', help='JSON file for the reductions (also written as '
                    'reductions.json in --json-dir)')
    ap.add_argument('--validate', action='store_true', help='validate the basis conversion')
    ap.add_argument('--no-homology', action='store_true')
    ap.add_argument('--jobs', type=int, default=1)
    args = ap.parse_args()
    if args.reduce_estimate:
        return reduce_estimate(args)
    cert = Certificate(args.json)
    if args.reduce:
        return reduce_main(ap, args, cert)
    if args.factorizations or args.json_dir:
        facs = factorizations(cert, args.force_general)
        for a, y, method in facs:
            print('summand %d: %s' % (a, ('%d terms, %s' % (len(y), method)) if y is not None
                                      else 'NO factorization over Z: %s' % method))
        for path in ([args.factorizations] if args.factorizations else []) + \
                ([os.path.join(args.json_dir, 'factorizations.json')] if args.json_dir else []):
            os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
            write_factorizations(path, facs)
    if args.all:
        states = all_states(cert.states[0])
    elif args.state:
        states = [parse_state_arg(args.state)]
    elif args.factorizations:
        return
    else:
        ap.error('give --state or --all')
    t0 = time.time()
    if args.jobs > 1:
        from multiprocessing import Pool
        with Pool(args.jobs) as pool:
            results = pool.map(_worker, [(args.json, y, not args.no_homology) for y in states],
                               chunksize=1)
    else:
        results = [run_state(cert, y, validate=args.validate,
                             homology=not args.no_homology)[0] for y in states]
    for y, res in zip(states, results):
        line = '%-55s %-17s basis %3d  %6.1fs' % (res['state'], res['status'], res['basis'],
                                                 res['seconds'])
        if res['kind'] in ('homotopy', 'comparison'):
            line += '  terms %d' % res['num_terms']
        if res['kind'] == 'comparison':
            line += '  lift terms %d  proj terms %d' % (res['lift_terms'], res['proj_terms'])
        if res['kind'] != 'homotopy':
            line += '  failure %s homology %s' % (res['failure'], res.get('homology'))
        if res['kind'] == 'error':
            line += '  %s' % res.get('comparison_failure')
        print(line, flush=True)
        if res['status'] == 'contractible':
            if args.lean:
                write_lean(args.lean, y, res['entries'])
            if args.lean_dir:
                name = 'State_' + ''.join(('R%d' % d[1]) if d[0] == 'r' else ('B%d' % (d[1] - 1))
                                          for d in y)
                write_lean(os.path.join(args.lean_dir, name + '.lean'), y, res['entries'])
    print('total %.1fs' % (time.time() - t0))
    source = os.path.basename(args.json)
    if args.json_out:
        write_json(args.json_out, source, results)
    if args.json_dir:
        os.makedirs(args.json_dir, exist_ok=True)
        for j in range(0, len(results), args.chunk):
            write_json(os.path.join(args.json_dir, 'states_%03d.json' % (j // args.chunk)),
                       source, results[j:j + args.chunk])
        if args.all:
            write_reductions(os.path.join(args.json_dir, 'reductions.json'), states, {})
        if args.lean_prefix:
            if not args.all or any(r['kind'] == 'error' for r in results):
                ap.error('--lean-prefix needs --all and witnesses at all states')
            lean_modules_from_args(ap, args, cert, len(results), len(results))
    if args.summary:
        summ = [{k: v for k, v in r.items() if k not in DATA_KEYS} for r in results]
        json.dump(summ, open(args.summary, 'w'), indent=1)


if __name__ == '__main__':
    main()
