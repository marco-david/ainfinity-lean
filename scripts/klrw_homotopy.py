#!/usr/bin/env python3
"""Compute contracting homotopies of a KLRW certificate complex, state by state, as data for the
Lean check `KLRW.Certificate.checkStateHomotopy` (`KLRW/Certificate/Homotopy.lean`).

Nothing here is trusted: Lean re-checks every entry by straightening.

Usage:
    python3 scripts/klrw_homotopy.py INPUT.json[.gz] \
        --state "red 0, black 1, black 0, black 2, black 1, red 1" \
        [--json-out OUT.json] [--validate]
    python3 scripts/klrw_homotopy.py INPUT.json --all [--json-out OUT.json] \
        [--summary OUT.json] [--jobs N]
    python3 scripts/klrw_homotopy.py INPUT.json --all --reduce --json-dir DIR [--jobs N]

The last form writes everything that the Lean commands of `KLRW/Certificate/Command.lean` read:
the command `klrw_resolve`, in a Lean file next to DIR, checks the data and produces the
projective resolution (and runs this script itself if DIR has no data).  For a case with 1000
states or more, `--reduce` chooses `--orders non-violated-first --near-only --no-prune` unless
one of these options is given: its defaults do not finish for 8 strands.

For a large case, the checks should be spread over many Lean modules, which Lake builds in
parallel: with `--all --json-dir DIR --lean-prefix KLRW.Certificate.Sl5Omega2`, with or without
`--reduce`, the script also writes into DIR the Lean modules `StatesNNN.lean` (one for each data
file, checking its witnesses with the command `klrw_witnesses`) and `Resolution.lean` (the
command `klrw_resolution`: the checks of the reductions and the projective resolution).  DIR
must be the folder of the modules `PREFIX.*`, and the module `PREFIX` must define the certificate
with a proof `check_cert` of its check.  Chunk files of an earlier run with more chunks are
removed from DIR.  Lake does not track the data files, so every generated module records the
SHA-256 hash of its data.  Without `--reduce`, `reductions.json` is the empty list and every
state is a base state.  `--modules-only` computes nothing and writes these modules for the data
that DIR already holds.

`--json-out FILE` and `--json-dir DIR --chunk N` (files `states_000.json`, ...) write the data in
the format read by `KLRW/Certificate/Json.lean`: `{"source", "states": [...]}`, each state with
`"strands"` (black label i -> i, red m -> -(m + 1)), `"kind"` (`"homotopy"`, `"comparison"` or
`"error"`), `"entries"` `[src, word, image, boundary]` (terms `[tgt, coeff, dots, word]`), and
for a comparison `"lift"` (`[J, terms]` for every set J of black positions) and `"proj"`
(`[src, word, [[J, [[coeff, dots], ...]], ...]]`).  These files are deterministic (sorted keys,
no timings).  If a witness or a factorization is missing, the script names it and ends with a
non-zero exit code, and writes no data folder.  `reductions.json`, the mark of a complete folder,
is written last.  `--summary` writes everything except the data.  A coefficient `coeff` (here, and
in `factorizations.json` and `reductions.json` below) is a JSON integer if it is an integer, and
otherwise the array `[p, q]` for the rational number `p / q` in lowest terms, `q > 1`.

`--mod-dots` writes a contracting homotopy modulo the dots: kind `"homotopy_mod_dots"`, with
the same entries `[src, word, image, boundary]`, but of the images and boundaries only the terms
without dots, as `[tgt, coeff, word]`.  This is a contraction of the complex modulo the dots at
the state, which lifts to a contraction of the complex because it preserves the internal
degree (`KLRW/Certificate/HomotopyModDots.lean`: `checkStateHomotopyModDots`, which also tests
the degrees); the files are several times smaller (6 times fewer terms for `sl5`, `omega2`).
`--mod-dots-images` writes the entries `[src, word, image]`, without the boundaries, which
Lean then computes itself (`checkStateHomotopyModDotsAuto`): 21 times fewer terms for `sl5`,
`omega2`, and a slower check.  Comparisons are written as before.  With `--modules-only`,
`--mod-dots` first rewrites the data files that DIR holds in this form (the homotopies of an
earlier run need not be computed again).

At a state where no contracting homotopy exists (a cup state), the script builds instead a
comparison with the Koszul complex K of the dots (`KLRW/Certificate/Koszul.lean`): chain maps
g : K -> Q and p : Q -> K and h with D h + h D + g p = G, and asserts the three identities in
Python before writing.  A state whose first or last strand is black is never given a comparison
(kind `"error"` if it is not contractible).

Coefficients.  The input may be gzip-compressed (`.json.gz`).  If all coefficients of the
complex (differential and idempotents, at parameters 1) are integers, everything is computed over
Z.  Otherwise (e.g. `D4`, `omega1`, with coefficients `1/2`), or with `--rational`, every linear
solve of the complex (`RatSolver` instead of `IntSolver`) is over the field Q: there is no
torsion, the homology modulo the dots is a Q-vector space, and the change of basis to the Koszul
complex is rational; "integer" below then reads "rational".  The algebra itself, and so the
reductions (`--reduce`), are always over Z.

Method.  The complex at a state is free over the polynomial ring of the dots at the state, and
all the linear algebra is done modulo the dots, where it is a complex of free abelian groups of
small rank: a contraction of that complex (or a contraction onto its homology) is found by
integer solves, and lifted to the complex itself by a perturbation series (`DotComplex`,
`StateComplex.homotopy_series`, `KoszulComparison.build_series`).  `--echelon` uses instead
echelon forms of the differential on all elements of one homological and one internal degree,
with dots; that does not scale beyond 6 strands (`sl5`, `omega2` has slices with 17000 unknowns),
and neither does `--homology`, which reports the ranks of the homology at the states that are
not contractible.

`--reduce` (with `--all`) computes witnesses only at a set B of base states.  For every other
state Y it finds e_Y = sum_i c_i (v_i ; u_i), with v_i : Y -> Z_i and u_i : Z_i -> Y, by integer
linear algebra in degree 0 of e_Y A e_Y, where the Z_i are base states or states that were
reduced before: kind A when the complex is acyclic at every Z_i (a base state with a contracting
homotopy, or a state of kind A), kind E (only for Y not violated) otherwise.  B is chosen
greedily over several orderings of the states (closure under these steps, then pruning), and
the smallest is kept.  `reductions.json` holds `[strands, ELT]` for every state outside B, in an
order in which every step goes through B and earlier states (the Lean check is a chain), `ELT`
a list of terms `[coeff, strands, gens]` (gens in Lean list order: crossing k -> k, dot p ->
-(p + 1)).  The steps are short (often one double crossing); composed into factorizations
through B alone they have up to a thousand terms at 8 strands.  `--reduce-estimate` runs only
the selection, from the algebra alone, counting every state outside the free-crossing class of
the first state as acyclic.  The selection needs to know, for each base state, whether its
witness is a homotopy or a comparison.  With `--jobs 1` it computes each witness when the state
enters B.  With `--jobs N` it predicts the kind as `--reduce-estimate` does, computes the
witnesses of B in N processes afterwards, and stops if a prediction was wrong; when it does not
stop, the files are the same as with `--jobs 1`.

A state is given either in Lean syntax (`red m` / `black i`, Lean labels `i = colour - 1`, comma
separated, brackets and dots optional) or in the syntax of the data (`W2 V2 V1 V3 V2 W2`).

Mathematics (see the module docstring of `KLRW/Certificate/Homotopy.lean`).  Fix a state `Y`.
The complex at `Y` has, in the summand `a` (state `X_a`), the morphisms `Y -> X_a`, with the
basis `y^e psi_v` ("conormal basis"): dots `y^e` on the black strands of `Y`, then the crossings
of `v` read from left to right, where `v` runs over `basisWords X_a Y` (normal words, in Lean list
order, taking `X_a` to `Y`).  `D` composes with the components (`(D z)_b = sum_a z_a ; d_ab`) and
`G` with the idempotents; both commute with dots at `Y`.  With the internal degree
`|y^e psi_v at a| = qdeg + offset_a + hdeg_a`, `D` preserves degrees, so every linear system is
finite.  Modulo the dots, a contraction `h0` is built by induction on `hdeg`: for a basis
element `b` of `hdeg n`, solve `D0 x = G0 b - h0(D0 b)` over the integers in `hdeg n + 1`, same
internal degree, and put `h0 b = G0 x`.  Then `H = G h0 G` satisfies `D H + H D = G + N` with
`N` divisible by dots, and `h = H sum_k (-N)^k G` is a contracting homotopy (a finite sum, by
degrees).  At a cup state the same induction also finds cycles that span the homology modulo
the dots, and the perturbation lemma gives the comparison with a linear complex, which an
integer change of basis identifies with the Koszul complex.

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
import heapq
import itertools
import json
import os
import re
import shutil
import sys
import tempfile
import textwrap
import time
from collections import defaultdict
from contextlib import closing
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_reference_check as ref  # noqa: E402
import klrw_certificate_to_lean as c2l  # noqa: E402
import klrw_lean_module as lm  # noqa: E402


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
            if kind not in ('red', 'black'):
                raise ValueError('bad strand %r: expected `red m` or `black i`' % tok.strip())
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


def word_of_permutation(p):
    """The word of `normal_words(len(p))` whose permutation is `p` (`p[i]` is the position in
    the source of the strand at position `i` of the target), with its index in that list.  The
    largest value is at some position `j`: the word starts with `j, j + 1, ...`, and the rest
    is the word of `p` without that value.  (No table of all the permutations: 10 strands have
    3.6 million.)"""
    p = list(p)
    idx, word = 0, []
    for m in range(len(p), 0, -1):
        j = p.index(m - 1)
        idx += j * FACTORIALS[m - 1]
        word.extend(range(j, m - 1))
        del p[j]
    return idx, tuple(word)


FACTORIALS = [1]
for _m in range(1, 40):
    FACTORIALS.append(FACTORIALS[-1] * _m)


class FastWords:
    """`basisWords X Y` (in the order of `normalWordsNat`) through the permutations taking X to
    Y, for many strands: each permutation has one normal word."""

    def __init__(self, n):
        self.n = n

    def basis(self, x, y):
        places = defaultdict(list)
        for j, d in enumerate(x):
            places[d].append(j)
        targets = defaultdict(list)
        for i, d in enumerate(y):
            targets[d].append(i)
        if sorted(x) != sorted(y):
            return []
        labels = sorted(targets)
        out = []
        for choice in itertools.product(*(itertools.permutations(places[d]) for d in labels)):
            p = [None] * self.n
            for d, js in zip(labels, choice):
                for i, j in zip(targets[d], js):
                    p[i] = j
            idx, w = word_of_permutation(p)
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


def exact(c):
    """A rational number as a Python int if it is an integer (`Fraction` otherwise)."""
    return c.numerator if c.denominator == 1 else c


def normal_terms(nf, n, rational=False):
    """Split a normalized Python element into terms `(monomial, crossing word, coeff)`: the
    coefficients are ints, and over Q (`rational`) Fractions where they are not integers."""
    out = []
    for (_, ops), c in nf.items():
        assert rational or c.denominator == 1, 'non-integer coefficient'
        e = [0] * n
        j = 0
        while j < len(ops) and ops[j][0] == 'd':
            e[ops[j][1]] += 1
            j += 1
        assert all(op[0] == 'c' for op in ops[j:]), 'not a normal form'
        out.append((tuple(e), tuple(op[1] for op in ops[j:]), exact(c) if rational else int(c)))
    return out


class Conormal:
    """Normalization into the conormal basis for morphisms from a fixed state `y`."""

    def __init__(self, alg, words, y, rational=False):
        self.A, self.words, self.y, self.n = alg, words, y, len(y)
        self.rational = rational
        self.tables = {}

    def table(self, x):
        """For the target state `x`: leading normal-form word -> (conormal word, its normal
        form as terms)."""
        if x not in self.tables:
            tab = {}
            for v in self.words.basis(x, self.y):
                terms = normal_terms(self.A.normalize(conormal_elt(self.y, v)), self.n,
                                     self.rational)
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
        for e, u, c in normal_terms(nf, self.n, self.rational):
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
    """Summands (in the order of the JSON = Lean `cert.summands`) and components.  `rational`
    (all linear algebra over Q instead of Z, `RatSolver` instead of `IntSolver`): None to decide
    from the data, rational iff some coefficient of the differential or of the idempotents is
    not an integer."""

    def __init__(self, path, rational=None):
        data = ref.read_json(path)
        self.A, summ, comp = ref.load(path, params_one=True)
        if rational is None:
            elts = [r['g'] for r in summ.values()] + list(comp.values())
            rational = any(Fraction(c).denominator != 1 for x in elts for c in x.values())
        self.rational = rational
        self.Solver = RatSolver if rational else IntSolver
        index = {s['id']: i for i, s in enumerate(data['summands'])}
        self.states, self.hdeg, self.offset, self.idem = [], [], [], []
        for s in data['summands']:
            r = summ[s['id']]
            self.states.append(r['state'])
            self.hdeg.append(r['h'])
            self.offset.append(c2l.summand_offset(s, list(r['state'])))
            self.idem.append(r['g'])
        self.out = defaultdict(list)
        for (a, b), x in comp.items():
            self.out[index[a]].append((index[b], x))
        self.size = len(self.states)
        self.words = FastWords(len(self.states[0]))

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
            while len(cand) > 1:
                p = min(cand, key=lambda j: abs(self.L[j][r]))
                for q in cand:
                    if q != p:
                        self._sub(q, p, self.L[q][r] // self.L[p][r])
                cand = [j for j in cand if self.L[j].get(r)]
            if cand:
                self._pivot(r, cand[0])
        self.rank = len(self.pivots)
        del self.occ

    def _index(self):
        """Build `occ` from `L`."""
        self.occ = occ = {}
        for j, c in enumerate(self.L):
            for r, v in c.items():
                if v:
                    occ.setdefault(r, set()).add(j)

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

    def coords(self, b, rational=False):
        """`{pivot column: value}` with `b` the combination of the pivot columns of `L`, or
        None."""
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
        return None if res else y

    def solve(self, b, rational=False):
        """A solution `{column: value}` of `A x = b`, or None."""
        y = self.coords(b, rational)
        if y is None:
            return None
        x = defaultdict(int)
        for p, t in y.items():
            for j, u in self.U[p].items():
                x[j] += t * u
        return {j: c for j, c in x.items() if c}


def qdiv(a, b):
    """`a / b` for nonzero `b`, as an int if it is an integer."""
    if type(a) is int and type(b) is int and a % b == 0:
        return a // b
    return exact(Fraction(a) / b)


class RatSolver(IntSolver):
    """Column echelon form `L = A U` (U invertible over Q) of a sparse rational matrix given by
    columns (dicts row -> int or Fraction), by column operations over the field Q.  The same
    interface as `IntSolver`: `kernel` is a basis of the solutions over Q, and `coords` and
    `solve` find a rational solution whenever there is one.  Entries that are integers are
    kept as Python ints."""

    def __init__(self, cols):
        self.L = [dict(c) for c in cols]
        self.U = [{j: 1} for j in range(len(cols))]
        rows = sorted({r for c in cols for r in c})
        self._index()
        self.pivots = []
        for r in rows:
            cand = sorted(self.occ.get(r, ()))
            if not cand:
                continue
            # prefer a pivot +-1, then a short column (fewer fractions, less fill-in)
            p = min(cand, key=lambda j: (abs(self.L[j][r]) != 1, len(self.L[j]), j))
            for q in cand:
                if q != p:
                    self._sub(q, p, qdiv(self.L[q][r], self.L[p][r]))
            self._pivot(r, p)
        self.rank = len(self.pivots)
        del self.occ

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

    def coords(self, b, rational=True):
        """`{pivot column: value}` with `b` the combination of the pivot columns of `L`, or
        None."""
        res = {r: v for r, v in b.items() if v}
        y = {}
        for r, p in self.pivots:
            val = res.get(r, 0)
            if not val:
                continue
            t = qdiv(val, self.L[p][r])
            y[p] = t
            for r2, v2 in self.L[p].items():
                nv = res.get(r2, 0) - t * v2
                if nv:
                    res[r2] = nv
                else:
                    res.pop(r2, None)
        return None if res else y

    def solve(self, b, rational=True):
        """A solution `{column: value}` of `A x = b` over Q, or None."""
        y = self.coords(b)
        if y is None:
            return None
        x = defaultdict(int)
        for p, t in y.items():
            for j, u in self.U[p].items():
                x[j] += t * u
        return {j: exact(c) if type(c) is Fraction else c for j, c in x.items() if c}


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
    form has the same column lattice; if all its pivots are units, that lattice is saturated.
    Over Q (`RatSolver`) there is no torsion."""
    if isinstance(solver, RatSolver):
        return []
    piv = 1
    for r, j in solver.pivots:
        piv *= abs(solver.L[j][r])
    return [p for p in prime_factors(piv) if rank_mod(cols, p) < solver.rank]


# ---------------------------------------------------------------------------------------------
# The complex at a state
# ---------------------------------------------------------------------------------------------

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


class DotComplex:
    """A complex of graded free modules over the polynomial ring R of the dots at a state, with
    an idempotent endomorphism `G`: the basis elements `(a, v)` (`basis`), the R-linear maps
    `D` and `G` given by their values on the basis, families `{(a, v, monomial): coefficient}`,
    and the homological and internal degrees `hd(b)` and `deg0(b)` of the basis elements.
    `D` and `G` preserve the internal degree, in which a dot has degree 2."""

    by_degree = None
    dotless = None
    Solver = IntSolver

    def apply(self, M, x):
        """Apply the map with values `M` on the basis (D or G, or h), commuting with dots."""
        acc = {}
        for (a, v, e), c in x.items():
            add_into(acc, M[(a, v)], c, shift=e)
        return acc

    def dot_free(self, M):
        """The part without dots of a map given on the basis."""
        zero = (0,) * self.n
        return {k: {t: c for t, c in x.items() if t[2] == zero} for k, x in M.items()}

    def groups(self):
        """The basis elements by homological and internal degree (cached)."""
        if self.by_degree is None:
            self.by_degree = defaultdict(list)
            for b in self.basis:
                self.by_degree[(self.hd(b), self.deg0(b))].append(b)
        return self.by_degree

    def slice0(self, hd, deg):
        """Unknowns and solver for the part `D0` of `D` without dots, on the basis elements of
        homological degree `hd` and internal degree `deg`."""
        key = (hd, deg)
        if key not in self.slices0:
            zero = (0,) * self.n
            unk = [b + (zero,) for b in self.groups().get(key, [])]
            self.slices0[key] = (unk, self.Solver([self.D0[(a, v)] for a, v, _ in unk]))
        return self.slices0[key]

    def contraction0(self):
        """The complex modulo the dots, contracted onto its homology (cached).

        Modulo the dots, the complex is a complex of free abelian groups of finite rank, with
        the part `D0` of `D` without dots.  Returns `(h0, gens, p0, None)`: cycles `gens`
        (triples of hdeg, internal degree and the cycle) whose classes are a basis of the
        homology of the image of `G0`, and on the basis the maps `p0` (to combinations
        `{index of a generator: coefficient}`) and `h0` with

            D0 h0 + h0 D0 + g0 p0 = G0,        p0 D0 = 0,

        where `g0` sends the generators to their cycles.  By induction on hdeg: for a basis
        element `b`, the element `G0 b - h0 D0 b` is a cycle, and these cycles span the homology
        of the image of `G0`.  The systems have no dots: their unknowns are the basis elements
        of one homological and one internal degree.  If the homology has torsion, returns
        `(h0, gens, p0, failure dict)`."""
        if self.dotless is not None:
            return self.dotless
        zero = (0,) * self.n
        self.D0, self.G0, self.slices0 = self.dot_free(self.D), self.dot_free(self.G), {}
        h0, p0, gens, fail = {}, {}, [], None
        by = self.groups()
        for hd, deg in sorted(by):
            elts = by[(hd, deg)]
            unk, solver = self.slice0(hd + 1, deg)
            rhs = [add_into(dict(self.G0[b]), self.apply(h0, self.D0[b]), -1) for b in elts]
            sols = [solver.solve(r) for r in rhs]
            for b in elts:
                p0[b] = {}
            if any(sol is None for sol in sols):
                funcs = annihilator([self.D0[(a, v)] for a, v, _ in unk],
                                    [b + (zero,) for b in elts], self.Solver)

                def quot(x):
                    vals = [sum(c * x.get(r, 0) for r, c in f.items()) for f in funcs]
                    return {i: c for i, c in enumerate(vals) if c}

                lattice = self.Solver([quot(r) for r in rhs])
                first = len(gens)
                for _, j in lattice.pivots:
                    cyc = {}
                    for i, u in lattice.U[j].items():
                        add_into(cyc, rhs[i], u)
                    gens.append((hd, deg, cyc))
                for i, b in enumerate(elts):
                    y = lattice.coords(quot(rhs[i]))
                    r = dict(rhs[i])
                    for k, (_, j) in enumerate(lattice.pivots):
                        if y.get(j):
                            p0[b][first + k] = y[j]
                            add_into(r, gens[first + k][2], -y[j])
                    sols[i] = solver.solve(r)
                    if sols[i] is None and fail is None:
                        fail = dict(system='homology modulo dots (torsion)', hdeg=hd,
                                    degree=deg, summand=b[0], word=list(b[1]))
                if fail is not None:
                    break
            for b, sol in zip(elts, sols):
                h0[b] = self.apply(self.G0, {unk[j]: c for j, c in sol.items()})
        self.dotless = (h0, gens, p0, fail)
        return self.dotless

    def perturb(self, h0, gens, p0):
        """The perturbation lemma, from the complex modulo the dots to the complex itself, if
        `G` is the identity (as for `ImageComplex`).

        Extend the data `(g0, p0, h0)` of `contraction0` R-linearly, so that
        `D0 h0 + h0 D0 + g0 p0 = 1`, `D0 g0 = 0` and `p0 D0 = 0`, and write `D = D0 + delta`.
        With `A = sum_k (-delta h0)^k delta` (a finite sum on every element, since `delta h0`
        preserves the internal degree and raises the number of dots) put

            h = h0 - h0 A h0,    g = g0 - h0 A g0,    p = p0 - p0 A h0,    d = p0 A g0.

        Then `d d = 0`, `D g = g d`, `p D = d p` and `D h + h D + g p = 1`; no side conditions
        on `(g0, p0, h0)` are needed for this.  Returns `(h, g, p, d)`: `h` and `p` on the
        basis, `g` and `d` on the generators, where combinations of generators with dots are
        dicts `{(index, monomial): coefficient}`."""
        zero = (0,) * self.n
        delta = {b: {t: c for t, c in x.items() if any(t[2])} for b, x in self.D.items()}

        def series(x):
            t, acc, steps = self.apply(delta, x), {}, 0
            while t:
                add_into(acc, t)
                t = {k: -c for k, c in self.apply(delta, self.apply(h0, t)).items()}
                steps += 1
                assert steps < 1000, 'the perturbation series does not stop'
            return acc

        def proj(x, acc):
            for (a, v, e), c in x.items():
                for i, ci in p0[(a, v)].items():
                    nv = acc.get((i, e), 0) + c * ci
                    if nv:
                        acc[(i, e)] = nv
                    else:
                        acc.pop((i, e), None)
            return acc

        h, p, g, d = {}, {}, [], []
        for b in self.basis:
            y = {k: -c for k, c in series(h0[b]).items()}
            h[b] = add_into(dict(h0[b]), self.apply(h0, y))
            p[b] = proj(y, {(i, zero): c for i, c in p0[b].items()})
        for _, _, cyc in gens:
            y = series(cyc)
            g.append(add_into(dict(cyc), self.apply(h0, y), -1))
            d.append(proj(y, {}))
        return h, g, p, d


class ImageComplex(DotComplex):
    """The image of the idempotent `G` of a complex `sc`, with a basis.

    The image of `G` is a graded direct summand, so it is free, and by Nakayama's lemma a basis
    of it is given by lifts of a basis of the image modulo the dots.  That one is a lattice in a
    free abelian group of finite rank, spanned by the vectors `G0 b`.  The basis elements are
    `(i, ())`; `lift` gives them as elements of `sc`, `coords` the coordinates of an element of
    the image, and `D` is the differential in this basis.  Here `G` is the identity."""

    def __init__(self, sc):
        self.sc, self.n, self.Solver = sc, sc.n, sc.Solver
        zero = (0,) * sc.n
        G0 = sc.dot_free(sc.G)
        self.lift, self.degrees, self.lattices = {}, [], {}
        for key, elts in sorted(sc.groups().items()):
            lattice = self.Solver([G0[b] for b in elts])
            index = {}
            for _, j in lattice.pivots:
                index[j] = len(self.degrees)
                x = {elts[k] + (zero,): u for k, u in lattice.U[j].items()}
                self.lift[(index[j], ())] = sc.apply(sc.G, x)
                self.degrees.append(key)
            self.lattices[key] = (lattice, index)
        self.basis = sorted(self.lift)
        self.D = {b: self.coords(sc.apply(sc.D, self.lift[b])) for b in self.basis}
        self.G = {b: {b + (zero,): 1} for b in self.basis}

    def hd(self, b):
        return self.degrees[b[0]][0]

    def deg0(self, b):
        return self.degrees[b[0]][1]

    def coords(self, z):
        """The coordinates of an element `z` of the image of `G`: the terms of `z` with the
        fewest dots are combinations of the basis modulo the dots; subtract the lifts and go
        on with more dots."""
        zero = (0,) * self.n
        z, out = dict(z), {}
        while z:
            k = min(sum(e) for _, _, e in z)
            parts = defaultdict(dict)
            for (a, v, e), c in z.items():
                if sum(e) == k:
                    parts[(self.sc.hd((a, v)), self.sc.deg0((a, v)), e)][(a, v, zero)] = c
            for (hd, deg, e), vec in sorted(parts.items()):
                lattice, index = self.lattices[(hd, deg)]
                y = lattice.coords(vec)
                assert y is not None, 'not in the image of the idempotents'
                for j, t in y.items():
                    out[(index[j], (), e)] = t
                    add_into(z, self.lift[(index[j], ())], -t, shift=e)
        return out

    def embed(self, x):
        """An element given by its coordinates, as an element of `sc`."""
        return self.sc.apply(self.lift, x)


class StateComplex(DotComplex):
    """The complex of morphisms from the state `y` into the certificate, in the conormal basis."""

    def __init__(self, cert, y):
        self.cert, self.y, self.n, self.Solver = cert, y, len(y), cert.Solver
        self.black = [p for p, d in enumerate(y) if d[0] == 'b']
        self.conv = Conormal(cert.A, cert.words, y, cert.rational)
        self.basis = [(a, v) for a in range(cert.size)
                      for v in cert.words.basis(cert.states[a], y)]
        self.D, self.G = {}, {}
        for a, v in self.basis:
            self.D[(a, v)] = self._compose(a, v, cert.out[a])
            self.G[(a, v)] = self._compose(a, v, [(a, cert.idem[a])])
        self.slices = {}

    def hd(self, b):
        return self.cert.hdeg[b[0]]

    def deg0(self, b):
        return self.degree(b[0], b[1], (0,) * self.n)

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
            self.slices[key] = (unk, self.Solver(cols), cols)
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

    def homotopy_series(self):
        """A contracting homotopy by perturbation from the complex modulo the dots.

        The complex is free over the polynomial ring R of the dots at `y`, and `D`, `G` are
        R-linear and preserve the internal degree.  If the complex is contractible, so is the
        complex modulo the dots, and a contraction `h0` of that one is found by small integer
        solves (`contraction0`).  Extend `h0` R-linearly and put `H = G h0 G`.  Then
        `D H + H D = G + N` with `N = G N G` divisible by dots, and `N` commutes with `D`.  As
        `N` preserves the internal degree and raises the number of dots, `psi = sum_k (-N)^k G`
        is a finite sum, and `h = H psi` satisfies
        `D h + h D = (D H + H D) psi = (G + N) psi = G`.

        Returns (h, None), or (None, failure dict) if the complex modulo the dots is not
        contractible."""
        h0, gens, _, fail = self.contraction0()
        if fail is None and gens:
            fail = dict(system='homotopy modulo dots', hdeg=gens[0][0], degree=gens[0][1],
                        homology_rank=len(gens))
        if fail is not None:
            return None, fail
        H = {b: self.apply(self.G, self.apply(h0, self.G[b])) for b in self.basis}
        N = {}
        for b in self.basis:
            x = add_into(self.apply(self.D, H[b]), self.apply(H, self.D[b]))
            N[b] = add_into(x, self.G[b], -1)
            assert all(any(e) for _, _, e in N[b]), 'N is not divisible by dots'
        h = {}
        for b in self.basis:
            t, psi, steps = dict(self.G[b]), {}, 0
            while t:
                add_into(psi, t)
                t = {k: -c for k, c in self.apply(N, t).items()}
                steps += 1
                assert steps < 1000, 'the perturbation series does not stop'
            h[b] = self.apply(H, psi)
        return h, None

    def verify_homotopy(self, h):
        """`D h + h D = G` on the basis."""
        for b in self.basis:
            lhs = add_into(self.apply(self.D, h[b]), self.apply(h, self.D[b]))
            assert lhs == self.G[b], ('homotopy', b)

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
            rank_g = self.Solver([self.apply(self.G, {u: 1}) for u in unk]).rank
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
            aug = sc.Solver([x0] + cols_in)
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
            self.kslices[key] = (unk, self.sc.Solver([koszul_d({u: 1}, self.n) for u in unk]))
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

    def build_series(self):
        """(g, p, h, None) or (.., failure), by perturbation from the complex modulo the dots.

        Pass to the image of `G` with a basis (`ImageComplex`).  Modulo the dots the Koszul
        complex has no differential, so the homology of the image modulo the dots must be free
        of rank `binom(n, k)` in hdeg `k` and internal degree `2 k`.  The perturbation lemma
        (`DotComplex.perturb`) then gives maps `g1`, `p1`, `h1` between the image and the free
        module `L` on generators of that homology, with a differential `d1` on `L` that is
        linear in the dots.  A chain map `phi` from the Koszul complex to `(L, d1)` is found
        degree by degree, by integer solves in `binom(n, k)` unknowns; it has to be invertible.
        With the inclusion `i` of the image and the coordinates `c` of `G x`, the result is
        `g = i g1 phi`, `p = phi^{-1} p1 c` and `h = i h1 c`."""
        sc = self.sc
        img = ImageComplex(sc)
        h0, gens, p0, fail = img.contraction0()
        if fail is not None:
            return None, None, None, fail
        nb = len(self.B)
        byk = defaultdict(list)
        for i, (hd, deg, _) in enumerate(gens):
            if deg != 2 * hd or hd > nb:
                return None, None, None, dict(system='homology modulo dots', hdeg=hd, degree=deg)
            byk[hd].append(i)
        ranks = [len(byk[k]) for k in range(nb + 1)]
        subsets = [[J for J in self.subsets if len(J) == k] for k in range(nb + 1)]
        if ranks != [len(Js) for Js in subsets]:
            return None, None, None, dict(system='homology modulo dots', ranks=ranks)
        h1, g1, p1, d1 = img.perturb(h0, gens, p0)
        phi = {(): {byk[0][0]: 1}}
        inv = {byk[0][0]: {(): 1}}
        for k in range(1, nb + 1):
            solver = sc.Solver([d1[j] for j in byk[k]])
            for J in subsets[k]:
                rhs = defaultdict(int)
                for i in J:
                    rest = tuple(j for j in J if j != i)
                    for j, c in phi[rest].items():
                        rhs[(j, unit(self.n, i))] += koszul_sign(i, rest) * c
                sol = solver.solve(rhs)
                if sol is None:
                    return None, None, None, dict(system='chain map from the Koszul complex',
                                                  J=list(J))
                phi[J] = {byk[k][t]: c for t, c in sol.items()}
            inverse = sc.Solver([phi[J] for J in subsets[k]])
            for j in byk[k]:
                sol = inverse.solve({j: 1})
                if sol is None:
                    return None, None, None, dict(system='chain map from the Koszul complex',
                                                  hdeg=k, invertible=False)
                inv[j] = {subsets[k][t]: c for t, c in sol.items()}
        g, p, h = {}, {}, {}
        for J in self.subsets:
            x = {}
            for j, c in phi[J].items():
                add_into(x, g1[j], c)
            g[J] = img.embed(x)
        for b in sc.basis:
            x = img.coords(sc.G[b])
            h[b] = img.embed(img.apply(h1, x))
            p[b] = {}
            for (i, _, e), c in x.items():
                for (j, m), c2 in p1[(i, ())].items():
                    koszul_add(p[b], {(J, m): c3 for J, c3 in inv[j].items()}, c * c2, shift=e)
        return g, p, h, None

    def build(self, echelon=False):
        """(g, p, h, None) or (.., failure): by perturbation (`build_series`), or with `echelon`
        by echelon forms of the slices of `D`."""
        if not echelon:
            return self.build_series()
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


def elt_to_int(x, rational=False):
    """The coefficients of an element as ints; over Q (`rational`) the coefficients that are not
    integers stay Fractions."""
    out = {}
    for k, c in x.items():
        assert rational or Fraction(c).denominator == 1, 'non-integer coefficient'
        if c:
            out[k] = exact(Fraction(c)) if rational else int(c)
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
            return elt_to_int(y, cert.rational), 'bigon at crossing %d' % k
    return None


def factor_by_identity(cert, a, x):
    """`(sum_i c_i v_i ; u_i) ; x` for a factorization of the identity of X_a through violated
    states near X_a (`Reducer.factor`), or None."""
    src = cert.states[a]
    f = Reducer(cert).factor(src, {z for z in all_states(src) if is_violated(z)}, 2, False)
    if f is None:
        return None
    y = defaultdict(int)
    for c, v, u, _ in f[0]:
        for (s, ops), cx in x.items():
            y[(s, v + u + tuple(ops))] += c * cx
    return elt_to_int(y, cert.rational), 'identity through violated states (%s)' % f[1]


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
    """Integer (over Q: rational) solve of `x = sum c (u ; v)` over violated states Z and basis
    words u : X_a -> Z, v : Z -> X_0 with deg u + deg v = deg x.  Returns (element, method) or
    (None, failure)."""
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
    rhs = elt_to_int(A.normalize(x), cert.rational)
    solver = cert.Solver(cols)
    sol = solver.solve(rhs)
    if sol is None:
        return None, dict(rational=solver.solve(rhs, rational=True) is not None,
                          products=len(prods))
    return {(xa, prods[j]): c for j, c in sol.items()}, 'general solve (%d products)' % len(prods)


def factorizations(cert, force_general=False):
    """For every summand of hdeg 1 at a non-violated state: (a, element, method) or
    (a, None, failure).  Tried in this order: a double crossing through a violated state that
    is the identity, a factorization of the identity of the state through violated states
    nearby, the entry itself if its words pass through violated states already, and a general
    solve (which is only feasible for few strands).  Every element is verified: same normal form
    as the entry of the differential to summand 0, and every word passes through a violated
    state."""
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
        if found is None and x and not force_general:
            found = factor_by_identity(cert, a, x)
        if found is None:
            if not x:
                found = ({}, 'zero entry')
            elif not force_general and all(passes_violated(s, ops) for (s, ops) in x):
                found = elt_to_int(x, cert.rational), 'the entry itself'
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
    return [[[coeff_json(t[0])] + t[1:] for t in
             sorted([c, strands_json(s), lean_gens(ops)] for (s, ops), c in y.items())]
            for _, y, _ in facs]


def check_factorizations(facs):
    """Stop with an error that names the summands without a factorization, if there are any:
    the Lean check needs all of them."""
    bad = ['summand %d: %s' % (a, why) for a, y, why in facs if y is None]
    if bad:
        raise SystemExit('no factorization through violated states:\n' + '\n'.join(bad))


def write_factorizations(path, facs):
    """Write `factorizations.json`; stop before that if a factorization is missing."""
    check_factorizations(facs)
    with open(path, 'w') as f:
        json.dump(dict(factorizations=factorizations_json(facs)), f, separators=(',', ':'),
                  sort_keys=True)
        f.write('\n')


# ---------------------------------------------------------------------------------------------
# Reduction of states: factorizations of identities through base states (`--reduce`)
# ---------------------------------------------------------------------------------------------

class Algebra:
    """The KLRW algebra of a certificate file alone (parameters 1), without the complex: the
    reference algebra with the Dynkin diagram of the `case` field (type A, D or E), the first
    state, normal words and degrees.  Without a file: the same from a case name such as
    `A3_w2` and a first state in the syntax of the data (`scripts/klrw_complex.py`)."""

    def __init__(self, path, case=None, state=None):
        data = ref.read_json(path) if path else {'case': case, 'summands': [{'state': state}]}
        typ, rank = data['case'][0], int(data['case'][1:].split('_')[0])
        adj = ref.dynkin_edges(typ, rank)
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
        Returns (terms, method) or None.  The first two stages are cached.  (`allowed` may
        have hundreds of thousands of states: it is never copied.)"""
        others = len(allowed) - (y in allowed)
        if not others:
            return None
        close = frozenset(z for z in self.near_states(y, near) if z in allowed)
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
        if f is None and full and len(close) < others:
            zs = sorted(z for z in allowed
                        if z != y and state_distance(self.alg, y, z) is not None)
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
    resolved states (or it is a base state): its *step*.  The steps are not composed; the Lean
    check follows them in the order of `chain`.  Resolved acyclically (kind A): through
    acyclic resolved states, the base states with a homotopy being acyclic.  Resolved exactly
    (kind E): the state is not violated and factors through any resolved states.  A state
    whose resolution is exact can later be upgraded to acyclic.

    The passes over the states visit them in the order of `states`.  A pass with the near
    solves only looks at the *dirty* states: those with a state at distance at most `near`
    that was resolved, or upgraded, since they were last looked at.  For the other states
    the pass would find what it found before, so the result is the same as that of a pass
    over all the states; with 200 000 states, passes over all of them do not finish."""

    def __init__(self, reducer, states, kind_of, near=2, full=True, log=None):
        self.reducer, self.states, self.kind_of = reducer, states, kind_of
        self.near, self.full, self.log = near, full, log
        self.index = {y: i for i, y in enumerate(states)}
        self.base = {}
        self.acyc, self.exact, self.resolved = set(), set(), set()
        self.steps = {}
        self.dirty, self.heap, self.at = set(), None, -1

    def touch(self, y):
        """`y` was resolved or upgraded: the states near it have to be looked at again, in
        the running pass if it has not reached them yet."""
        for x in self.reducer.near_states(y, self.near):
            i = self.index.get(x)
            if i is None or x in self.acyc or i in self.dirty:
                continue
            self.dirty.add(i)
            if self.heap is not None and i > self.at:
                heapq.heappush(self.heap, i)

    def add_base(self, y):
        k = self.kind_of(y)
        if k not in ('homotopy', 'comparison'):
            raise SystemExit('no witness at the base state %s' % state_str(y))
        self.base[y] = k
        self.steps.pop(y, None)
        if k == 'homotopy':
            self.acyc.add(y)
            self.exact.discard(y)
        else:
            self.exact.add(y)
        self.resolved.add(y)
        self.touch(y)

    def look_at(self, y, full):
        """Try to resolve `y`, or to upgrade it.  Returns whether something changed."""
        if y in self.acyc:
            return False
        f = self.reducer.factor(y, self.acyc, self.near, full)
        if f is not None:
            self.steps[y] = ('A',) + f
            self.acyc.add(y)
            self.exact.discard(y)
        elif y not in self.exact and not is_violated(y):
            f = self.reducer.factor(y, self.resolved, self.near, full)
            if f is not None:
                self.steps[y] = ('E',) + f
                self.exact.add(y)
        if f is None:
            return False
        self.resolved.add(y)
        self.touch(y)
        return True

    def close_pass(self, full, deadline):
        """One pass over the unresolved states.  Returns (changed, in time)."""
        changed = False
        if full:
            for y in self.states:
                if deadline is not None and time.time() > deadline:
                    return changed, False
                changed = self.look_at(y, True) or changed
            return changed, True
        self.heap, self.at = sorted(self.dirty), -1
        while self.heap:
            if deadline is not None and time.time() > deadline:
                self.heap = None
                return changed, False
            self.at = heapq.heappop(self.heap)
            self.dirty.discard(self.at)
            changed = self.look_at(self.states[self.at], False) or changed
        self.heap = None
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
        self.resolved = set()
        for y in base:
            self.add_base(y)
        self.dirty = set(range(len(self.states)))

    def covers(self):
        return len(self.resolved) == len(self.states)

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
            if y in self.resolved:
                continue
            self.add_base(y)
            ok = self.close(deadline)
            if self.log:
                self.log('base %d: %-55s %-10s resolved %d/%d (%.0fs)' % (
                    len(self.base), state_str(y), self.base[y],
                    len(self.resolved), len(self.states), time.time() - t0))
            if not ok:
                return False
        return True

    def chain(self):
        """The states that are not base states, in an order in which the step of every state
        goes through base states and earlier states only (depth first along the steps)."""
        order, mark = [], {}

        def through(y):
            return iter(sorted({z for _, _, _, z in self.steps[y][1]}))

        for y0 in self.states:
            if y0 in self.base or y0 in mark:
                continue
            mark[y0], stack = 0, [(y0, through(y0))]
            while stack:
                y, it = stack[-1]
                for z in it:
                    if z in self.base or mark.get(z) == 1:
                        continue
                    assert z not in mark, 'the steps of the reductions form a cycle'
                    mark[z] = 0
                    stack.append((z, through(z)))
                    break
                else:
                    mark[y] = 1
                    order.append(y)
                    stack.pop()
        return order

    def reductions(self):
        """state -> (kind, terms (c, word), method) for every state that is not a base state,
        in the order of `chain`, verified: the step of a state of kind A goes through base
        states with a homotopy and earlier states of kind A, the step of a state of kind E
        through any base states and earlier states."""
        out = {}
        acyc = {z for z, k in self.base.items() if k == 'homotopy'}
        done = set(self.base)
        for y in self.chain():
            kind = self.steps[y][0]
            acc = defaultdict(int)
            for c, v, u, _ in self.steps[y][1]:
                acc[v + u] += c
            terms = sorted((c, w) for w, c in acc.items() if c)
            self.reducer.verify(y, terms, acyc if kind == 'A' else done)
            out[y] = (kind, terms, self.steps[y][2])
            done.add(y)
            if kind == 'A':
                acyc.add(y)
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
            '  (time limit: %d of %d states resolved)' % (len(sel.resolved),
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


def reductions_json(reds):
    """The reductions in the order of `reds` (the order of the chain, which the Lean check
    follows)."""
    return [[strands_json(y), [[coeff_json(t[0])] + t[1:] for t in
                               sorted([c, strands_json(y), lean_gens(ops)] for c, ops in r[1])]]
            for y, r in reds.items()]


def write_reductions(path, reds):
    with open(path, 'w') as f:
        json.dump(dict(reductions=reductions_json(reds)), f, separators=(',', ':'),
                  sort_keys=True)
        f.write('\n')


def cup_class(alg, y0):
    """The states reachable from `y0` by crossings `k` with `psi_k psi_k = 1` (the free-crossing
    class of `y0`)."""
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

def coeff_json(c):
    """A coefficient for the data files: an integer as a JSON integer, a rational number `p/q`
    that is not an integer (lowest terms, `q > 1`) as `[p, q]`."""
    if type(c) is int:
        return c
    c = Fraction(c)
    return c.numerator if c.denominator == 1 else [c.numerator, c.denominator]


def terms(x):
    """Compact terms `[tgt, coeff, dots, word]` of a family, sorted (by the value of coeff)."""
    return [[b, coeff_json(c), d, w] for b, c, d, w in
            sorted([b, c, mono_dots(e), list(w)] for (b, w, e), c in x.items())]


def entries(sc, h):
    return [[a, list(v), terms(h[(a, v)]), terms(sc.D[(a, v)])] for a, v in sc.basis]


def koszul_terms(x):
    """`[[J, [[coeff, dots], ...]], ...]` of a Koszul element, sorted."""
    byJ = defaultdict(list)
    for (J, m), c in x.items():
        byJ[J].append([c, mono_dots(m)])
    return [[list(J), [[coeff_json(c), d] for c, d in sorted(byJ[J], key=lambda t: (t[1], t[0]))]]
            for J in sorted(byJ)]


def strands_json(y):
    """The state for the Lean reader: black label i -> i, red m -> -(m + 1)."""
    return [-(d[1] + 1) if d[0] == 'r' else d[1] - 1 for d in y]


def is_violated(y):
    """A state whose first or last strand is black."""
    return y[0][0] == 'b' or y[-1][0] == 'b'


# ---------------------------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------------------------

def degree_range(sc, extra=6):
    zero = (0,) * sc.n
    degs = [sc.degree(a, v, zero) for a, v in sc.basis]
    return range(min(degs), max(degs) + extra + 1)


def run_state(cert, y, validate=False, homology=False, echelon=False):
    """Everything about one state, as a JSON-able dict in the format of
    `KLRW/Certificate/Json.lean` (with the data if a homotopy or a comparison is found).
    The homotopies are found by perturbation from the complex modulo the dots, or with
    `echelon` by echelon forms of the slices of the differential (slow beyond 6 strands, as is
    `homology`, the ranks of the homology of a complex that is not contractible)."""
    t0 = time.time()
    sc = StateComplex(cert, y)
    sc.check_degrees()
    if validate:
        validate_conversion(sc)
    h, fail = sc.homotopy() if echelon else sc.homotopy_series()
    if fail is None:
        sc.verify_homotopy(h)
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
            g, p, h2, fail2 = kc.build(echelon)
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


def mod_dots_state(res, mode='boundaries'):
    """The state object of a contracting homotopy, written modulo the dots (`--mod-dots`): kind
    `"homotopy_mod_dots"`, and of the images and boundaries only the terms without dots, as
    `[tgt, coeff, word]`.  A contracting homotopy commutes with the dots at the state, so these
    terms are a contraction of the complex modulo the dots; they are homogeneous because the
    homotopy is.  With the mode `'images'` the entries are `[src, word, image]`, without the
    boundaries (also for a state object that is already modulo the dots).  Other state objects
    are returned unchanged."""
    def drop(ts):
        return [[b, c, w] for b, c, d, w in ts if not d]

    if res.get('kind') == 'homotopy':
        ents = [[a, v, drop(im), drop(bd)] for a, v, im, bd in res['entries']]
    elif res.get('kind') == 'homotopy_mod_dots':
        ents = res['entries']
    else:
        return res
    if mode == 'images':
        ents = [e[:3] for e in ents]
    return dict(res, kind='homotopy_mod_dots', entries=ents,
                num_terms=sum(len(ts) for e in ents for ts in e[2:]))


def data_state(res, mod_dots=None):
    """The state object for the data files: no timings.  With `mod_dots` (`'boundaries'` or
    `'images'`), a contracting homotopy is written modulo the dots (`mod_dots_state`)."""
    if mod_dots:
        res = mod_dots_state(res, mod_dots)
    return {k: v for k, v in res.items() if k != 'seconds'}


def write_json(path, source, results, mod_dots=None):
    with open(path, 'w') as f:
        json.dump(dict(source=source, states=[data_state(r, mod_dots) for r in results]), f,
                  separators=(',', ':'), sort_keys=True)
        f.write('\n')


def write_data_folder(directory, source, chunks, facs, reds, mod_dots=None):
    """Write the data files of a case.  `chunks` gives the lists of the state objects, one list
    for each file `states_NNN.json`; `facs` and `reds` are the factorizations and the reductions.
    The file `reductions.json` marks complete data: the one of an earlier run is removed first,
    and the new one is written last, under another name, and then renamed.  Files
    `states_NNN.json` of an earlier run with more chunks are removed.  With `reds` None (a run
    for one state) the data is not complete: no such file is written, and none is removed."""
    check_factorizations(facs)
    os.makedirs(directory, exist_ok=True)
    mark = os.path.join(directory, 'reductions.json')
    if reds is not None and os.path.exists(mark):
        os.remove(mark)
    write_factorizations(os.path.join(directory, 'factorizations.json'), facs)
    count = 0
    for states in chunks:
        write_json(os.path.join(directory, 'states_%03d.json' % count), source, states, mod_dots)
        count += 1
    if reds is None:
        return
    for name in sorted(os.listdir(directory)):
        m = re.fullmatch(r'states_(\d{3,})\.json', name)
        if m and int(m.group(1)) >= count:
            os.remove(os.path.join(directory, name))
            print('removed stale %s' % name)
    write_reductions(mark + '.tmp', reds)
    os.replace(mark + '.tmp', mark)


# ---------------------------------------------------------------------------------------------
# Lean modules that check the data (`--lean-prefix`)
# ---------------------------------------------------------------------------------------------

def lean_names(prefix, cert=None, namespace=None, check=None):
    """What the generated modules of the folder of the module `prefix` call the module of the
    certificate, the namespace of their declarations and the proof of the check of the
    certificate.  By default the certificate is in the module `prefix`, in the namespace of the
    same name, and the proof is `check_cert`; `cert` is another module of the certificate, with
    its declarations in the namespace of its name."""
    cert, namespace = cert or prefix, namespace or prefix
    if check is None:
        check = 'check_cert' if cert == namespace else cert + '.check_cert'
    return cert, namespace, lean_short_name(namespace, check)


def lean_short_name(namespace, name):
    """A name as it is written inside a namespace."""
    return name[len(namespace) + 1:] if name.startswith(namespace + '.') else name


def lean_witness_module(prefix, title, stem, j, digest, text, cert=None, namespace=None,
                        check=None):
    """A Lean module that reads the file `STEM_NNN.json` of witnesses, `states` or `families`,
    and checks it with the command `klrw_witnesses` or `klrw_families` of
    `KLRW/Certificate/Command.lean`.  `text` is the paragraph on the witnesses; for `cert`,
    `namespace` and `check` see `lean_names`."""
    cert, namespace, check = lean_names(prefix, cert, namespace, check)
    name, data = '%s%03d' % (stem.capitalize(), j), '%s_%03d.json' % (stem, j)
    command = {'states': 'klrw_witnesses', 'families': 'klrw_families'}[stem]
    return lm.HEADER + """\
public import KLRW.Certificate.Command
public import {cert}
meta import KLRW.Certificate.Command
meta import {cert}

/-! # Exactness at the {stem} of `{data}`

{title}

{text}

Lake does not track the data file. Its SHA-256 hash at the time of generation is recorded here,
so that this module is rebuilt when the data is regenerated:
`{digest}`
-/

@[expose] public section

namespace {namespace}.{name}

{command} "{data}" for {check}

end {namespace}.{name}
""".format(namespace=namespace, title=lean_title(title), name=name, stem=stem, data=data,
           digest=digest, cert=cert, check=check, command=command, text=text.format(data=data))


def lean_title(title):
    """The first sentence of the generated modules, with the case `title`."""
    return 'The certificate is that of %s.' % lm.check_label('the title of the case', title)


def lean_states_module(prefix, title, j, digest, cert=None, namespace=None, check=None):
    """The Lean module that reads `states_NNN.json` and checks its witnesses, with the command
    `klrw_witnesses` of `KLRW/Certificate/Command.lean`.  For `cert`, `namespace` and `check`
    see `lean_names`."""
    return lean_witness_module(prefix, title, 'states', j, digest, """\
GENERATED FILE, do not edit: produced by `scripts/klrw_homotopy.py`. The command
`klrw_witnesses` (`KLRW/Certificate/Command.lean`) reads the witnesses of exactness at these
states (contracting homotopies, or comparisons with the Koszul complex) from the file
`{data}`, next to this file, lists their states (`states`, `acyclic`) and checks the
witnesses in compiled code (`native_decide`): **the theorem `hasWitnessesAtStates` of this
file depends on an axiom that `native_decide` adds for it**, that is, on the correctness of the
Lean compiler.""", cert, namespace, check)


def lean_resolution_module(prefix, title, nverts, nred, first_state, names, witnesses, digests,
                           heading='', script='klrw_homotopy.py', cert=None, namespace=None,
                           check=None, state=None):
    """The Lean module that assembles the checks of the modules `names` into the projective
    resolution, with the command `klrw_resolution` of `KLRW/Certificate/Command.lean`.
    `witnesses` is the paragraph on the witnesses.  For `cert`, `namespace` and `check` see
    `lean_names`.  `state` is the name of a definition of the first state in the module of the
    certificate; without it the module defines `cupState`."""
    of_cert = '' if cert in (None, prefix) else ' of `%s`' % cert
    cert, namespace, check = lean_names(prefix, cert, namespace, check)
    define_state = ''
    if not state:
        first = '  ' + lean_state(first_state)
        define_state = """
/-- The state of the first summand of the certificate. -/
def cupState : List (StrandData (Fin %d) %d) :=
%s
""" % (nverts, nred, first if len(first) <= lm.WIDTH else c2l.wrap(first))
    state = lean_short_name(namespace, state or 'cupState')
    command = 'klrw_resolution for %s at %s' % (check, state)
    if len(command) > lm.WIDTH:
        command = command.replace(' at ', '\n  at ')
    mods = ['%s.%s' % (prefix, n) for n in names]
    passes = textwrap.fill(
        'The certificate `cert`%s passes `RawCertificate.check` (`%s`), so it is a complex of '
        'projective left modules over the KLRW algebra `A`. The command `klrw_resolution`'
        % (of_cert, check), 90, break_long_words=False)
    return lm.HEADER + """\
{imports}
meta import KLRW.Certificate.Command
meta import {cert}
{meta_imports}

/-! # The projective resolution of the certificate{heading}

{title}

GENERATED FILE, do not edit: produced by `scripts/{script}`.

{passes}
(`KLRW/Certificate/Command.lean`) shows here that this complex is a projective resolution of
`A e_X / A f A e_X`, where `X` is the object of the first summand (`cupObject`) and `f` is the
violated idempotent: the left ideal generated by `e_X` in the quotient of `A` by the two-sided
ideal of `f`. The theorem is `exists_projectiveResolution`: there is a projective resolution of
this module whose complex is the complex of the certificate.

{witnesses}

The command evaluates its checks in compiled code (`native_decide`): `checkDegreeZero` (with the
factorizations of `factorizations.json`), the chain of reductions, the test that the witnesses
and the reductions cover all the states, and, where they apply, the tests of the
offsets and of minimality. **So `isExactAt_cert`, `projectiveResolution`,
`exists_projectiveResolution` and the theorems on base change, unit parameters, grading and
minimality that the
command declares (the docstring of `klrw_resolution` lists them) depend on the axioms that
`native_decide` adds for these evaluations and for the checks of the certificate and of the
witnesses**, that is, on the correctness of the Lean compiler.

Lake does not track the data files. The SHA-256 hashes of `factorizations.json` and of
`reductions.json` at the time of generation are recorded here, so that this module is rebuilt
when the data is regenerated:
`{digest_fac}`
`{digest_red}`
-/

@[expose] public section

namespace {namespace}

open KLRW
{define_state}
{command}
{chunks}
  with "reductions.json" "factorizations.json"

end {namespace}
""".format(namespace=namespace, title=lean_title(title), define_state=define_state,
           imports='\n'.join('public import ' + m for m in mods), command=command, cert=cert,
           meta_imports='\n'.join('meta import ' + m for m in mods), passes=passes,
           chunks=c2l.wrap('  from [' + ', '.join(names) + ']'), witnesses=witnesses,
           digest_fac=digests[0], digest_red=digests[1], heading=heading, script=script)


# The modules of a data folder, of this script and of `scripts/klrw_families.py`.
STALE_MODULES = r'(Families|States)\d{3,}\.lean'


def lean_modules(prefix, title, nverts, cert, nstates, nbase, state_digests, digests):
    """The Lean modules for a data folder: `StatesNNN.lean` for each of the hashes
    `state_digests` of its chunks, and `Resolution.lean`."""
    nred = sum(1 for d in cert.states[0] if d[0] == 'r')
    texts = {'States%03d.lean' % j: lean_states_module(prefix, title, j, digest)
             for j, digest in enumerate(state_digests)}
    texts['Resolution.lean'] = lean_resolution_module(
        prefix, title, nverts, nred, cert.states[0], [n[:-5] for n in texts], """\
There are %d states. The witnesses of exactness (contracting homotopies, or comparisons
with the Koszul complex) are given at %d base states only (in the modules `States000`,
...). At every other state, the file `reductions.json` gives a factorization of the identity
through base states and states that come earlier in the file
(`KLRW/Certificate/StateReduction.lean`).""" % (nstates, nbase), digests)
    return texts


def write_lean_modules(directory, prefix, title, nverts, cert, nchunks, nstates, nbase):
    """Write `StatesNNN.lean` for every chunk and `Resolution.lean` into `directory`, which
    already holds the data files. Generated modules of an earlier run that do not belong to the
    data are removed; the data files are never touched here."""
    names = ['states_%03d.json' % j for j in range(nchunks)]
    names += ['factorizations.json', 'reductions.json']
    digests = [lm.file_digest(os.path.join(directory, name)) for name in names]
    lm.write_modules(directory, lean_modules(prefix, title, nverts, cert, nstates, nbase,
                                             digests[:nchunks], digests[nchunks:]),
                     STALE_MODULES)


def lean_case(args, cert):
    """The name of the module, the title and the number of vertices of the case, from the
    options."""
    return (args.lean_prefix, args.lean_title or args.lean_prefix.split('.')[-1],
            args.lean_vertices or max(d[1] for d in cert.states[0] if d[0] == 'b'))


def check_lean_modules(args, cert):
    """Stop before the solve if the Lean modules for the data could not be written: the names are
    too long, or a file written by hand is in the way.  The modules are made up, with no data."""
    digest = lm.no_digest(None)
    lm.check_modules(args.json_dir, lean_modules(*lean_case(args, cert), cert, 0, 0,
                                                 [digest], (digest, digest)))


def check_no_families(directory):
    """Stop if the data folder holds witnesses of `scripts/klrw_families.py`: `klrw_resolve`
    would read them together with the data of this script, and they may be hours of work."""
    if os.path.isdir(directory) and any(re.fullmatch(r'families_\d{3,}\.json', name)
                                        for name in os.listdir(directory)):
        raise SystemExit('%s holds family witnesses (families_NNN.json) of '
                         'scripts/klrw_families.py: use another folder' % directory)


def lean_modules_from_args(args, cert, nbase, nstates):
    """`--lean-prefix`: write the Lean modules for the data in `--json-dir`."""
    write_lean_modules(args.json_dir, *lean_case(args, cert), cert,
                       (nbase + args.chunk - 1) // args.chunk, nstates, nbase)


def lean_modules_only(ap, args, cert):
    """`--modules-only`: write the Lean modules for the data that `--json-dir` already holds."""
    if not (args.json_dir and args.lean_prefix):
        ap.error('--modules-only needs --json-dir and --lean-prefix')
    names = sorted(n for n in os.listdir(args.json_dir) if re.fullmatch(r'states_\d{3}\.json', n))
    missing = sorted({'states_%03d.json' % j for j in range(int(names[-1][7:10]) + 1)}
                     - set(names)) if names else ['states_000.json']
    missing += [n for n in ('factorizations.json', 'reductions.json')
                if not os.path.exists(os.path.join(args.json_dir, n))]
    if missing:
        raise SystemExit('missing data files in %s: %s' % (args.json_dir, ', '.join(missing)))
    nbase = sum(len(ref.read_json(os.path.join(args.json_dir, n))['states']) for n in names)
    reds = ref.read_json(os.path.join(args.json_dir, 'reductions.json'))['reductions']
    nstates = len(all_states(cert.states[0]))
    if nbase + len(reds) != nstates:
        raise SystemExit('incomplete data in %s: %d witnesses and %d reductions for %d states'
                         % (args.json_dir, nbase, len(reds), nstates))
    if args.mod_dots:
        # after all tests: this drops terms of the data, and a folder that is refused stays as
        # it is
        for n in names:
            path = os.path.join(args.json_dir, n)
            d = ref.read_json(path)
            write_json(path + '.tmp', d['source'], d['states'], args.mod_dots)
            os.replace(path + '.tmp', path)
    write_lean_modules(args.json_dir, *lean_case(args, cert), cert,
                       len(names), nbase + len(reds), nbase)
    print('modules for %d files of witnesses (%d base states of %d states)'
          % (len(names), nbase, nbase + len(reds)))


def run_tasks(worker, tasks, jobs):
    """The results of `worker` on `tasks`, in their order, each when it and those before it are
    done.  With more than one job every task runs in a process of its own, `jobs` of them at a
    time, so that the memory of a task is returned when it ends (a solver process at 10 strands
    grows by gigabytes with each task).  If one of the processes dies, say for lack of memory,
    the run ends with an error; a `multiprocessing.Pool` would wait for ever.  A caller that may
    stop before the last result closes the generator (`contextlib.closing`): this ends the
    processes, which would otherwise finish their tasks, and some more, first."""
    if jobs <= 1 or len(tasks) <= 1:
        for t in tasks:
            yield worker(t)
        return
    from concurrent.futures import ProcessPoolExecutor
    from concurrent.futures.process import BrokenProcessPool
    with ProcessPoolExecutor(jobs, max_tasks_per_child=1) as pool:
        try:
            yield from pool.map(worker, tasks)
        except BrokenProcessPool:
            raise SystemExit('a process of the solver died (out of memory?): use fewer '
                             'processes') from None
        except BaseException:
            running = list((pool._processes or {}).values())
            pool.shutdown(wait=False, cancel_futures=True)
            for process in running:
                process.terminate()
            raise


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
    path, y, homology, echelon, rational = args
    cert = Certificate(path, rational)
    res, _ = run_state(cert, y, homology=homology, echelon=echelon)
    return res


def _spill_worker(args):
    """The witness at one state, written to a file; returns it without the data."""
    path, y, homology, echelon, rational, out = args
    res = _worker((path, y, homology, echelon, rational))
    with open(out, 'w') as f:
        json.dump(res, f, separators=(',', ':'))
    return {k: v for k, v in res.items() if k not in DATA_KEYS}


LARGE_CASE_STATES = 1000


def large_case_options(args, states):
    """The defaults of `--reduce` (all orderings, solves over all base states, pruning) do not
    finish for a case with 8 strands (5040 states).  Unless one of these options is given, a
    large case gets the options that were used for `sl₅`, `ω₂` and `so₈`, `ω₁`: one ordering,
    reductions through nearby base states only, no pruning."""
    if len(states) >= LARGE_CASE_STATES and not (args.orders or args.near_only or args.no_prune):
        args.orders, args.near_only, args.no_prune = 'non-violated-first', True, True
        print('large case (%d states): --orders non-violated-first --near-only --no-prune'
              % len(states), flush=True)


def selected_orders(args, states):
    large_case_options(args, states)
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
            len(sel.resolved), len(states), time.time() - t0), flush=True)


def reduce_main(args, cert):
    """`--reduce`: base states, their witnesses, and the reductions of all other states."""
    if not args.all:
        raise SystemExit('--reduce needs --all')
    t0 = time.time()
    alg = Algebra(args.json)
    states = all_states(cert.states[0])
    large_case_options(args, states)
    if args.json_dir:
        # first, so that a case without them fails before the long computation
        facs = factorizations(cert)
        check_factorizations(facs)
    # the data of a witness is large (megabytes at 8 strands): it is kept on disk
    spill = tempfile.mkdtemp(prefix='klrw_homotopy_')
    results = {}

    def note(y):
        res = results[y][0]
        print('witness %d: %-55s %-10s %6.1fs' % (len(results), res['state'], res['kind'],
                                                 res['seconds']), flush=True)

    def kind_of(y):
        if y not in results:
            path = os.path.join(spill, '%d.json' % len(results))
            results[y] = (_spill_worker((args.json, y, args.homology, args.echelon,
                                         cert.rational, path)), path)
            note(y)
        return results[y][0]['kind']

    def data(y):
        with open(results[y][1]) as f:
            return json.load(f)

    if args.jobs > 1:
        # The selection needs the kind of the witness at each base state.  With several jobs
        # the kinds are predicted as in `--reduce-estimate`, the witnesses are computed in
        # parallel after the selection, and the prediction is compared with them.
        cups = cup_class(alg, cert.states[0])
        predicted = lambda y: 'comparison' if y in cups else 'homotopy'
    sel, reds, table = choose_base(Reducer(alg), states, predicted if args.jobs > 1 else kind_of,
                                   selected_orders(args, states),
                                   args.near, not args.near_only, not args.no_prune,
                                   args.time_limit)
    if sel is None:
        raise SystemExit('no ordering finished')
    base = [y for y in states if y in sel.base]
    if args.jobs > 1:
        tasks = [(args.json, y, args.homology, args.echelon, cert.rational,
                  os.path.join(spill, '%d.json' % j)) for j, y in enumerate(base)]
        with closing(run_tasks(_spill_worker, tasks, args.jobs)) as found:
            for y, task, res in zip(base, tasks, found):
                results[y] = (res, task[5])
                note(y)
                if res['kind'] == 'error':
                    raise SystemExit('no witness at the state %s: %s'
                                     % (res['state'], res['status']))
                if res['kind'] != sel.base[y]:
                    raise SystemExit('the witness at %s is not a %s as predicted: run again '
                                     'with --jobs 1' % (res['state'], sel.base[y]))
    print('base (%d states):' % len(base))
    for y in base:
        print('  %-55s %s' % (state_str(y), sel.base[y]))
    kinds = defaultdict(int)
    for k, _, _ in reds.values():
        kinds[k] += 1
    print('reductions: %s; terms max %d, words max %d; total %.1fs' % (
        dict(kinds), max((len(r[1]) for r in reds.values()), default=0),
        max((len(o) for r in reds.values() for _, o in r[1]), default=0), time.time() - t0))
    source = os.path.basename(args.json)
    if args.reductions:
        write_reductions(args.reductions, reds)
    if args.json_out:
        write_json(args.json_out, source, [data(y) for y in base], args.mod_dots)
    if args.json_dir:
        chunks = ([data(y) for y in base[j:j + args.chunk]]
                  for j in range(0, len(base), args.chunk))
        write_data_folder(args.json_dir, source, chunks, facs, reds, args.mod_dots)
    if args.lean_prefix:
        lean_modules_from_args(args, cert, len(base), len(states))
    if args.summary:
        summ = dict(orderings=[list(t) for t in table],
                    base=[[state_str(y), sel.base[y]] for y in base],
                    reductions=[[state_str(y), r[0], len(r[1]), r[2]]
                                for y, r in reds.items()],
                    witnesses=[results[y][0] for y in base])
        json.dump(summ, open(args.summary, 'w'), indent=1)
    shutil.rmtree(spill)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('json')
    ap.add_argument('--state')
    ap.add_argument('--all', action='store_true')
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
    ap.add_argument('--modules-only', action='store_true', help='with --json-dir and '
                    '--lean-prefix: compute nothing, write the Lean modules for the data that '
                    'the directory already holds')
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
    ap.add_argument('--homology', action='store_true', help='also the ranks of the homology '
                    'at the states that are not contractible (slow beyond 6 strands)')
    ap.add_argument('--no-homology', action='store_true', help='the default; kept for old '
                    'command lines')
    ap.add_argument('--echelon', action='store_true', help='find the homotopies by echelon '
                    'forms of the slices of the differential instead of perturbation from the '
                    'complex modulo the dots (slow beyond 6 strands)')
    ap.add_argument('--mod-dots', action='store_const', const='boundaries', help='write the '
                    'contracting homotopies modulo the dots (kind "homotopy_mod_dots"); with '
                    '--modules-only, rewrite the data files of --json-dir in this form first')
    ap.add_argument('--mod-dots-images', dest='mod_dots', action='store_const', const='images',
                    help='as --mod-dots, without the boundaries: Lean computes them')
    ap.add_argument('--rational', action='store_true', help='all linear algebra over Q, even if '
                    'the coefficients of the certificate are integers (the default is over Q '
                    'exactly when some coefficient is not an integer)')
    ap.add_argument('--jobs', type=int, default=1,
                    help='processes for the witnesses (with --reduce: see the module '
                    'docstring)')
    args = ap.parse_args()
    if args.chunk < 1:
        ap.error('--chunk must be positive')
    if args.reduce_estimate:
        return reduce_estimate(args)
    if args.lean_prefix and not args.modules_only:
        if not args.json_dir:
            ap.error('--lean-prefix needs --json-dir')
        if not args.all:
            ap.error('--lean-prefix needs --all')
    cert = Certificate(args.json, True if args.rational else None)
    if args.modules_only:
        return lean_modules_only(ap, args, cert)
    if args.json_dir:
        check_no_families(args.json_dir)
        if args.lean_prefix:
            check_lean_modules(args, cert)
    if cert.rational:
        print('coefficients not all integers: linear algebra over Q', flush=True)
    if args.reduce:
        return reduce_main(args, cert)
    if args.factorizations or args.json_dir:
        facs = factorizations(cert, args.force_general)
        for a, y, method in facs:
            print('summand %d: %s' % (a, ('%d terms, %s' % (len(y), method)) if y is not None
                                      else 'NO factorization over Z: %s' % method))
        check_factorizations(facs)
        if args.factorizations:
            os.makedirs(os.path.dirname(os.path.abspath(args.factorizations)), exist_ok=True)
            write_factorizations(args.factorizations, facs)
    if args.all:
        states = all_states(cert.states[0])
    elif args.state:
        states = [parse_state_arg(args.state)]
        x, y = cert.states[0], states[0]
        if sorted(x) != sorted(y) or \
                [d for d in x if d[0] == 'r'] != [d for d in y if d[0] == 'r']:
            ap.error('--state: [%s] does not have the strands of the complex, [%s]'
                     % (state_str(y), state_str(x)))
        if args.json_dir and os.path.exists(os.path.join(args.json_dir, 'reductions.json')):
            ap.error('--state: %s holds the data of a complete run' % args.json_dir)
    elif args.factorizations:
        return
    else:
        ap.error('give --state or --all')
    t0 = time.time()
    if args.jobs > 1:
        results = list(run_tasks(_worker, [(args.json, y, args.homology, args.echelon,
                                            cert.rational) for y in states], args.jobs))
    else:
        results = [run_state(cert, y, validate=args.validate, homology=args.homology,
                             echelon=args.echelon)[0] for y in states]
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
    print('total %.1fs' % (time.time() - t0))
    source = os.path.basename(args.json)
    if args.json_out:
        write_json(args.json_out, source, results, args.mod_dots)
    if args.summary:
        summ = [{k: v for k, v in r.items() if k not in DATA_KEYS} for r in results]
        json.dump(summ, open(args.summary, 'w'), indent=1)
    bad = ['%s: %s' % (r['state'], r['status']) for r in results if r['kind'] == 'error']
    if bad:
        # `--json-out` and `--summary` hold what was found, but no data folder is written
        raise SystemExit('no witness at %d of %d states:\n%s'
                         % (len(bad), len(results), '\n'.join(bad)))
    if args.json_dir:
        chunks = [results[j:j + args.chunk] for j in range(0, len(results), args.chunk)]
        write_data_folder(args.json_dir, source, chunks, facs, {} if args.all else None,
                          args.mod_dots)
        if args.lean_prefix:
            lean_modules_from_args(args, cert, len(results), len(results))


if __name__ == '__main__':
    main()
