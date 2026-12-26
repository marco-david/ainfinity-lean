#!/usr/bin/env python3
"""The general method of `scripts/klrw_complex.py`: the cup brane of a minuscule fundamental
weight as an iterated cone of stable envelopes, a port of `standard_ebranes(Phi, lambd)` of
`klrw/standard_ebranes.py` in Ivan Danilenko's project `klrw_project` (commit `e476d20`), to the
standard library, without Sage and without Gurobi.

Nothing here is trusted, and nothing here proves that the output is a resolution: Lean checks
the output (`KLRW/Certificate/Command.lean`).  Valid for every simply-laced type (`A`, `D`, `E`)
and every minuscule fundamental weight; fast it is not.

What is computed, step by step, and where each step follows Ivan's code:

1. The weights of the minuscule representation of `lambda = omega_k`
   (`weight_poset_in_minuscule_rep`): the orbit of `lambda` under the Weyl group, with the
   covers `mu > mu - alpha_i` for `<mu, alpha_i> = 1`.  `omega_k` is minuscule exactly when
   every positive root has the coefficient 0 or 1 at `alpha_k`.  The dual weight is
   `omega_{k*}` with `-omega_{k*}` the lowest weight.
2. For every weight `mu` a left sequence (the colours of the steps of a maximal chain from
   `lambda` down to `mu`) and a right sequence (from `mu` down to the lowest weight), as in
   `standard_ebranes`.  Ivan takes the first chain of a Sage iterator; here: for `lambda` the
   right sequence is the black strands of the given cup state, for a weight on the chain of
   the cup state its two halves, and otherwise the chain that always takes the smallest
   colour.  Maximal chains of a minuscule poset differ by commutations of non-adjacent
   colours, so the choice only changes states by free crossings.
3. The stable envelope of `mu` (`stable_envelope` of `klrw/stable_envelopes.py`): the cube
   `{0,1}^n` (`state_by_index`), the leading differential `delta_0` that moves one strand from
   the right of its red strand to the left with the minimal braid of `braid_from_marked_state`
   and the Koszul sign of `maps_to`, and the equivariant shifts fixed by homogeneity.
4. The corrections of `delta_0` so that `delta^2 = 0` in the deformed algebra
   (`corrected_diffirential_csc` of `klrw/perfect_complex_corrections.py`): the smallest
   parameter monomial `m` of `delta^2` in the lexicographic order of the exponents (variables
   `r_1, ..., r_n`, then `t_i_j` for the oriented edges in increasing order, then `u_i`; Ivan
   orders the `t` and `u` by the names of his framed quiver), the ansatz of all basis elements
   of the right multidegree with parameter part exactly `m` for every pair of summands in
   adjacent degrees, the linear system `{delta_geom, X} = -(delta^2)_m` solved over `Z`
   (`IntSolver` of `scripts/klrw_homotopy.py` instead of Gurobi), repeated until
   `delta^2 = 0`.
5. The iterated cones (`standard_ebranes`): start with the stable envelope of `lambda`; for
   the other weights along a linear extension of the dual poset (by height, then by the
   weight), shift the stable envelope of `mu` by `[-len(left) + 1, -degree]` (`degree` the
   multidegree of the crossings among the left strands and with the left red strand), find
   the class of `Ext^0(stab_mu[shift], e_brane)`, which must be unique up to a scalar (Ivan
   asserts this over `Q`), and replace the brane by the cone of a representative.  Ivan works
   over `Q` and converts back to `Z` at the end; here the representative is an integral cycle
   whose class generates the image of the integral cycles in the rational homology.

Conventions.  The algebra is the reference implementation `scripts/klrw_reference_check.py`.
Its relations are those of Ivan's algebra with the same parameters `r`, `t`, `u` (see
`experiments/cup_brane/CONVENTIONS.md` of `klrw_project`, sections 2, 3 and 6, and
`_right_action_of_s_iter_`, `RightDotAction` of `klrw/klrw_algebra.py`): products first-then,
dots at the source, `psi_k x_k = x_(k+1) psi_k + r` and `psi_k x_(k+1) = x_k psi_k - r` for two
strands of the same colour, the bigon `t_(ab) x_k + t_(ba) x_(k+1)` of adjacent colours `a, b`
(state before the bigon), `u x` for a black strand with a red strand of its colour, and
`psi_(k+1) psi_k psi_(k+1) = psi_k psi_(k+1) psi_k - r_i t_(ij)` (resp. `- r_i u_i`) for the
triples `(i, j, i)` (resp. `(i, W_i, i)`).  So the dictionary is the identity, with Ivan's
`x_<i>_<n>`, `r_<i>`, `t_<i>_<j>`, `u_<i>` the names of the export format.  Ivan's KLRW
elements are written as coefficient (dots and parameters) times braid, the braid word in
time order from the left state; a component `a -> b` of a differential is an element from the
state of `a` to the state of `b`; so is it here.

The multigrading (`klrw/gradings.py`, all three scalings on): `q`, `sigma_c` and `delta_c` for
each colour, `epsilon_e` for each edge of the framed diagram.  A dot of colour `c` has degree
`2q + delta_c`, a crossing of two strands of colour `c` `-2q + sigma_c`, of adjacent colours
(or of a black strand with a red strand of its colour) `q + epsilon`, any other crossing `0`;
`r_c` has `sigma_c + delta_c`, `t_(c c')` has `2 epsilon_(c c') - delta_c`, `u_c` has
`2 epsilon_(c W) - delta_c`.  These parameter degrees are linearly independent, so in an
element of a given multidegree the parameter monomial of a term is determined by its dots and
crossings.  This is used throughout: all products are computed at the parameters `1` (where
the reference normalizer works over `Z`) and the parameter monomial of every term is recovered
from the multidegree (`Multigrading.monomial`).  The products of the "geometric part"
(parameters `0`) are computed with the normalizer at parameters `0`.  `check_generic` checks
`delta^2 = 0` with Laurent polynomial coefficients; it is a debugging aid that no script calls.

Output: the complex at the parameters `1`, its summands the projectives `A e_X` of states
(trivial idempotents), in the export format, with the parameter monomials in the field
`laurent`; the cup state is the only summand of degree 0.  By default contractible pairs
(components that are `+-1` times an identity, or a word of invertible crossings, of
multidegree 0) are cancelled by Gaussian elimination (`cancel`), which keeps the complex up
to homotopy equivalence and keeps it homogeneous.

Not proved here: that the construction gives a resolution, that the Ext group is of rank 1,
that the integral generator is the right one, that the choices of chains and of the linear
extension do not matter.  All of this is for the Lean check.
"""
import itertools
import math
import os
import sys
import time
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_reference_check as ref  # noqa: E402
import klrw_homotopy as hm  # noqa: E402


class BraneError(Exception):
    """The input is not a cup state of a minuscule weight, or a step of the construction fails
    (a linear system without an integral solution, an Ext group that is not of rank 1)."""


# ---------------------------------------------------------------------------------------------
# The weights of a minuscule representation (`weight_poset_in_minuscule_rep`)
# ---------------------------------------------------------------------------------------------

class MinusculeWeight:
    """The weights of the representation of the fundamental weight `omega_k` of type `typ`,
    rank `rank` (Bourbaki labels, `ref.dynkin_edges`), in the coordinates of the fundamental
    weights.  `weights` maps each weight to its height (the sum of the coefficients of
    `lambda - mu` in the simple roots); `dual` is `k*`."""

    def __init__(self, typ, rank, k):
        self.rank, self.k = rank, k
        self.edges = ref.dynkin_edges(typ, rank)
        self.nbrs = {c: {d for e in self.edges if c in e for d in e if d != c}
                     for c in range(1, rank + 1)}
        if any(r[k - 1] > 1 for r in self.positive_roots()):
            raise BraneError('the weight omega_%d of %s%d is not minuscule' % (k, typ, rank))
        lam = tuple(int(c == k) for c in range(1, rank + 1))
        self.top = lam
        self.weights = {lam: 0}
        todo = [lam]
        while todo:
            mu = todo.pop()
            for c in range(1, rank + 1):
                if mu[c - 1] == 1:
                    nu = self.lower(mu, c)
                    if nu not in self.weights:
                        self.weights[nu] = self.weights[mu] + 1
                        todo.append(nu)
        low = [mu for mu in self.weights if all(v <= 0 for v in mu)]
        assert len(low) == 1 and sorted(low[0]).count(-1) == 1, low
        self.bottom = low[0]
        self.dual = low[0].index(-1) + 1

    def positive_roots(self):
        """The positive roots in the coordinates of the simple roots (simply laced: `beta +
        alpha_j` is a root exactly when `<beta, alpha_j> = -1`)."""
        n = self.rank
        roots = {tuple(int(i == j) for i in range(n)) for j in range(n)}
        todo = list(roots)
        while todo:
            beta = todo.pop()
            for j in range(1, n + 1):
                pair = 2 * beta[j - 1] - sum(beta[d - 1] for d in self.nbrs[j])
                if pair == -1:
                    new = tuple(b + (i == j - 1) for i, b in enumerate(beta))
                    if new not in roots:
                        roots.add(new)
                        todo.append(new)
        return roots

    def lower(self, mu, c):
        """`mu - alpha_c`."""
        return tuple(m - (2 if d == c else (-1 if d in self.nbrs[c] else 0))
                     for d, m in enumerate(mu, 1))

    def raise_(self, mu, c):
        """`mu + alpha_c`."""
        return tuple(m + (2 if d == c else (-1 if d in self.nbrs[c] else 0))
                     for d, m in enumerate(mu, 1))

    def path(self, mu, seq):
        """The weights along the colours `seq` going down from `mu`, or None if a step is not a
        cover of the weight poset."""
        out = [mu]
        for c in seq:
            if mu[c - 1] != 1:
                return None
            mu = self.lower(mu, c)
            out.append(mu)
        return out

    def chain_down(self, mu):
        """The colours of the maximal chain from `mu` down to the lowest weight that always
        takes the smallest colour."""
        seq = []
        while mu != self.bottom:
            c = min(c for c in range(1, self.rank + 1) if mu[c - 1] == 1)
            seq.append(c)
            mu = self.lower(mu, c)
        return seq

    def chain_up(self, mu):
        """The colours of a maximal chain from `lambda` down to `mu` (built from `mu` upwards,
        always with the smallest colour)."""
        seq = []
        while mu != self.top:
            c = min(c for c in range(1, self.rank + 1) if mu[c - 1] == -1)
            seq.append(c)
            mu = self.raise_(mu, c)
        return seq[::-1]

    def linear_extension(self):
        """The weights in an order in which a larger weight comes first (Ivan:
        `pos_dual.linear_extension()`): by height, then by the coordinates."""
        return sorted(self.weights, key=lambda mu: (self.weights[mu], [-v for v in mu]))


def cup_data(case_letter, rank, case_weight, tokens):
    """Check that the tokens are a cup state of a minuscule weight: `W_k`, black strands along
    a maximal chain of the weight poset of `omega_k` from `omega_k` to `-omega_(k*)`, `W_(k*)`.
    Returns the weight data and the colours of the black strands; raises `BraneError`."""
    reds = [i for i, tok in enumerate(tokens) if tok[0] == 'W']
    if reds != [0, len(tokens) - 1]:
        raise BraneError('not a cup state: the general method needs exactly two red strands, '
                         'the first and the last strand')
    k, kd = int(tokens[0][1:]), int(tokens[-1][1:])
    if case_weight is not None and case_weight != k:
        raise BraneError('the case names the weight omega_%d, but the first red strand is '
                         'labeled W%d' % (case_weight, k))
    wt = MinusculeWeight(case_letter, rank, k)
    if kd != wt.dual:
        raise BraneError('not a cup state: the last red strand must be labeled by the dual '
                         'weight, W%d, not W%d' % (wt.dual, kd))
    seq = [int(tok[1:]) for tok in tokens[1:-1]]
    walk = wt.path(wt.top, seq)
    if walk is None or walk[-1] != wt.bottom:
        raise BraneError('not a cup state: the black strands %s are not the colours of a '
                         'maximal chain of the weights of omega_%d from omega_%d down to '
                         '-omega_%d' % (' '.join(tokens[1:-1]), k, k, wt.dual))
    return wt, seq


# ---------------------------------------------------------------------------------------------
# Multigrading and parameter monomials (`klrw/gradings.py`)
# ---------------------------------------------------------------------------------------------

class Multigrading:
    """The multigrading with all three scalings, as integer tuples indexed by `keys`, and the
    parameters `r_c`, `t_c_c'` (oriented edges), `u_c` (colours that label a red strand)."""

    def __init__(self, wt, red_labels):
        n = wt.rank
        self.wt, self.red_labels = wt, red_labels
        self.edges = sorted(tuple(sorted(e)) for e in wt.edges)
        self.framed = sorted(set(red_labels))
        keys = ['q'] + [('s', c) for c in range(1, n + 1)] + [('d', c) for c in range(1, n + 1)]
        keys += [('e', e) for e in self.edges] + [('w', c) for c in self.framed]
        self.keys = keys
        self.index = {key: i for i, key in enumerate(keys)}
        self.size = len(keys)
        self.params = [('r', c) for c in range(1, n + 1)]
        self.params += [('t', a, b) for a, b in self.edges] + [('t', b, a) for a, b in self.edges]
        self.params = self.params[:n] + sorted(self.params[n:])
        self.params += [('u', c) for c in self.framed]
        self.pindex = {p: i for i, p in enumerate(self.params)}
        self.zero = (0,) * self.size
        self.pdeg = [self.param_degree(p) for p in self.params]
        self.cache, self.pairs = {}, {}

    def param_degree(self, p):
        v = [0] * self.size
        if p[0] == 'r':
            v[self.index[('s', p[1])]] += 1
            v[self.index[('d', p[1])]] += 1
        elif p[0] == 't':
            v[self.index[('e', tuple(sorted(p[1:])))]] += 2
            v[self.index[('d', p[1])]] -= 1
        else:
            v[self.index[('w', p[1])]] += 2
            v[self.index[('d', p[1])]] -= 1
        return tuple(v)

    def cross(self, a, b):
        """The degree of the crossing of the strands `a`, `b` (`('b', colour)`, `('r', m)`)."""
        v = [0] * self.size
        if a[0] == 'b' and b[0] == 'b':
            if a == b:
                v[0] = -2
                v[self.index[('s', a[1])]] = 1
            elif b[1] in self.wt.nbrs[a[1]]:
                v[0] = 1
                v[self.index[('e', tuple(sorted((a[1], b[1]))))]] = 1
        elif a[0] != b[0]:
            red, black = (a, b) if a[0] == 'r' else (b, a)
            if self.red_labels[red[1]] == black[1]:
                v[0] = 1
                v[self.index[('w', black[1])]] = 1
        return v

    def ops(self, src, ops):
        """The multidegree of a time-order word from `src`."""
        key = (src, ops)
        if key in self.cache:
            return self.cache[key]
        v = [0] * self.size
        st = src
        for op in ops:
            if op[0] == 'd':
                v[0] += 2
                v[self.index[('d', st[op[1]][1])]] += 1
            else:
                k = op[1]
                for i, x in enumerate(self.cross(st[k], st[k + 1])):
                    v[i] += x
                st = hm.cross_state(st, k)
        out = tuple(v)
        if len(self.cache) > 500000:
            self.cache.clear()
        self.cache[key] = out
        return out

    def pair_table(self, st):
        """For the state `st`, the pairs of positions `p < q` whose crossing has a nonzero
        degree, with the nonzero entries `(index, value)` of that degree."""
        if st not in self.pairs:
            table = []
            for p in range(len(st)):
                for q in range(p + 1, len(st)):
                    v = self.cross(st[p], st[q])
                    entries = [(i, x) for i, x in enumerate(v) if x]
                    if entries:
                        table.append((p, q, entries))
            if len(self.pairs) > 100000:
                self.pairs.clear()
            self.pairs[st] = table
        return self.pairs[st]

    def mono_degree(self, exps):
        v = [0] * self.size
        for i, e in enumerate(exps):
            if e:
                for j, x in enumerate(self.pdeg[i]):
                    v[j] += e * x
        return tuple(v)

    def monomial(self, res):
        """The exponents (a tuple over `params`, integers of any sign) of the parameter
        monomial of degree `res`, or None if there is none."""
        if res[0] != 0:
            return None
        ix = self.index
        n = self.wt.rank
        exps = [0] * len(self.params)
        out = {}
        for c in range(1, n + 1):
            a = res[ix[('s', c)]]
            exps[self.pindex[('r', c)]] = a
            v = 0
            if c in self.framed:
                w = res[ix[('w', c)]]
                if w % 2:
                    return None
                v = w // 2
                exps[self.pindex[('u', c)]] = v
            out[c] = a - v - res[ix[('d', c)]]
        total = {}
        for e in self.edges:
            s = res[ix[('e', e)]]
            if s % 2:
                return None
            total[e] = s // 2
        alive = set(range(1, n + 1))
        nb = {c: set(self.wt.nbrs[c]) for c in alive}
        while len(alive) > 1:
            c = min(c for c in alive if len(nb[c]) == 1)
            (p,) = nb[c]
            b = out[c]
            exps[self.pindex[('t', c, p)]] = b
            back = total[tuple(sorted((c, p)))] - b
            exps[self.pindex[('t', p, c)]] = back
            out[p] -= back
            alive.discard(c)
            nb[p].discard(c)
        (last,) = alive
        if out[last] != 0:
            return None
        return tuple(exps)

    def name(self, i):
        p = self.params[i]
        return '_'.join([p[0]] + [str(x) for x in p[1:]])


def vadd(u, v):
    return tuple(a + b for a, b in zip(u, v))


def vsub(u, v):
    return tuple(a - b for a, b in zip(u, v))


# ---------------------------------------------------------------------------------------------
# The algebra at the parameters 1 and 0, elements `{word: integer}` with a fixed source
# ---------------------------------------------------------------------------------------------

class Algebra:
    """The reference algebra at the parameters 1 (`one`) and 0 (`geom`, the geometric part),
    with cached normal forms of words.  An element is a dict `{time-order word: int}` from a
    fixed source state."""

    def __init__(self, wt, red_labels):
        n = wt.rank
        reds = [{c: 1} for c in red_labels]

        def make(val):
            t = {}
            for e in wt.edges:
                i, j = sorted(e)
                t[(i, j)] = t[(j, i)] = val
            return ref.Alg(wt.edges, reds, {i: val for i in range(1, n + 1)}, t,
                           {i: val for i in range(1, n + 1)})

        self.one, self.geom = make(Fraction(1)), make(Fraction(0))
        self.caches = {id(self.one): {}, id(self.geom): {}}

    def nf(self, alg, src, ops):
        cache = self.caches[id(alg)]
        key = (src, ops)
        if key not in cache:
            if len(cache) > 400000:
                cache.clear()
            out = {}
            for (_, o), c in alg.normalize({(src, ops): Fraction(1)}).items():
                assert c.denominator == 1, 'non-integer coefficient'
                out[o] = int(c)
            cache[key] = out
        return cache[key]

    def element(self, alg, src, elt):
        """The normal form of `{word: integer}` from `src`."""
        out = defaultdict(int)
        for ops, c in elt.items():
            for o, v in self.nf(alg, src, ops).items():
                out[o] += c * v
        return {o: v for o, v in out.items() if v}

    def mul(self, alg, src, x, y, out=None, coeff=1):
        """`x ; y` (first `x`, then `y`) in normal form, added to `out` times `coeff`."""
        acc = defaultdict(int) if out is None else out
        for o1, c1 in x.items():
            for o2, c2 in y.items():
                for o, v in self.nf(alg, src, o1 + o2).items():
                    acc[o] = acc.get(o, 0) + coeff * c1 * c2 * v
        if out is None:
            return {o: v for o, v in acc.items() if v}
        return acc


def reduced_word(src_marks, tgt_marks):
    """A reduced time-order crossing word taking the marked strands `src_marks` to
    `tgt_marks` (`braid_from_marked_state` of `klrw/stable_envelopes.py`, by the Lehmer cocode;
    0-based positions)."""
    perm = {i: tgt_marks.index(m) for i, m in enumerate(src_marks)}
    word = []
    for i in range(len(src_marks)):
        code = sum(1 for j in range(i) if perm[j] > perm[i])
        word += list(range(i - 1, i - code - 1, -1))
    st = list(src_marks)
    for k in word:
        st[k], st[k + 1] = st[k + 1], st[k]
    assert st == list(tgt_marks), 'reduced_word'
    return tuple(word)


def permutations_between(src, tgt):
    """All bijections from the strands of `src` to those of `tgt` that respect the labels
    (red strands are fixed by their order), as lists `marks` with `tgt[i] = src[marks[i]]`."""
    pos_s, pos_t = defaultdict(list), defaultdict(list)
    for i, d in enumerate(src):
        pos_s[d].append(i)
    for i, d in enumerate(tgt):
        pos_t[d].append(i)
    if {d: len(p) for d, p in pos_s.items()} != {d: len(p) for d, p in pos_t.items()}:
        return []
    labels = sorted(pos_s)
    out = []
    for choice in itertools.product(*[itertools.permutations(pos_s[d]) for d in labels]):
        marks = [None] * len(src)
        for d, perm in zip(labels, choice):
            for i, j in zip(pos_t[d], perm):
                marks[i] = j
        out.append(marks)
    return out


def dot_placements(src, counts):
    """All dot words at `src` with `counts[c]` dots on the strands of colour `c`."""
    per = []
    for c, k in sorted(counts.items()):
        pos = [p for p, d in enumerate(src) if d == ('b', c)]
        if k and not pos:
            return []
        per.append(list(itertools.combinations_with_replacement(pos, k)))
    out = []
    for combo in itertools.product(*per):
        out.append(tuple(('d', p) for p in sorted(itertools.chain(*combo))))
    return out


def hom_basis(grad, src, tgt, deg, mono=None):
    """The elements `x^e psi_w` (time order: dots at `src`, then a reduced word `w`, one for
    each permutation) from `src` to `tgt` that are of multidegree `deg` with a parameter
    monomial: exactly `mono` if it is given, any Laurent monomial otherwise.  A list of pairs
    of a word and the exponents of its monomial.  Their normal forms are unitriangular
    (leading term: the normal word of the permutation), so they are a basis of the graded
    piece of `e_src A e_tgt` (`graded_component.basis` of `klrw/klrw_algebra.py`).  The
    degree of `psi_w` is the sum of the degrees of the crossings of the pairs of strands that
    it inverts; the word is only built for the permutations of the right degree."""
    out = []
    colours = sorted({d[1] for d in src if d[0] == 'b'})
    ix = grad.index
    dots_ix = {ix[('d', c)] for c in colours}
    target = deg if mono is None else vsub(deg, grad.mono_degree(mono))
    table = grad.pair_table(src)
    n = len(src)
    for marks in permutations_between(src, tgt):
        pos = [0] * n
        for i, m in enumerate(marks):
            pos[m] = i
        res = list(target)
        for p, q, entries in table:
            if pos[p] > pos[q]:
                for i, x in entries:
                    res[i] -= x
        if mono is not None:
            counts = {c: res[ix[('d', c)]] for c in colours}
            if any(v < 0 for v in counts.values()) or res[0] != 2 * sum(counts.values()):
                continue
            if any(v for i, v in enumerate(res) if i and i not in dots_ix):
                continue
            cross = tuple(('c', k) for k in reduced_word(list(range(n)), marks))
            out += [(dots + cross, mono) for dots in dot_placements(src, counts)]
            continue
        if res[0] < 0 or res[0] % 2:
            continue
        cross = None
        for split in compositions(res[0] // 2, len(colours)):
            counts = dict(zip(colours, split))
            r2 = list(res)
            r2[0] = 0
            for c, v in counts.items():
                r2[ix[('d', c)]] -= v
            m = grad.monomial(tuple(r2))
            if m is not None:
                if cross is None:
                    cross = tuple(('c', k) for k in reduced_word(list(range(n)), marks))
                out += [(dots + cross, m) for dots in dot_placements(src, counts)]
    return out


def compositions(k, parts):
    """All tuples of `parts` non-negative integers with sum `k`."""
    if parts == 0:
        return [()] if k == 0 else []
    return [(i,) + rest for i in range(k + 1) for rest in compositions(k - i, parts - 1)]


# ---------------------------------------------------------------------------------------------
# Complexes of projectives `A e_X`
# ---------------------------------------------------------------------------------------------

class Complex:
    """Summands `(state, h, shift, tag)` (`shift` a multidegree; a component `a -> b` has the
    multidegree `shift_b - shift_a`) and components `{(a, b): {word: int}}` at the parameters
    1, `a` in degree `h_b + 1`."""

    def __init__(self):
        self.summands, self.comps = [], {}

    def add(self, state, h, shift, tag):
        self.summands.append((state, h, tuple(shift), tag))
        return len(self.summands) - 1

    def state(self, a):
        return self.summands[a][0]

    def h(self, a):
        return self.summands[a][1]

    def shift(self, a):
        return self.summands[a][2]

    def degree(self, a, b):
        return vsub(self.shift(b), self.shift(a))

    def by_degree(self):
        """The summands of each degree, in their order."""
        out = defaultdict(list)
        for a, s in enumerate(self.summands):
            out[s[1]].append(a)
        return out

    def outgoing(self):
        out = defaultdict(list)
        for (a, b), x in self.comps.items():
            out[a].append((b, x))
        return out

    def incoming(self):
        inc = defaultdict(list)
        for (a, b), x in self.comps.items():
            inc[b].append((a, x))
        return inc


def square(alg, cx):
    """`d ; d` at the parameters 1: `{(a, c): element}`."""
    out = cx.outgoing()
    sq = {}
    for a in range(len(cx.summands)):
        acc = defaultdict(lambda: defaultdict(int))
        for b, x in out[a]:
            for c, y in out[b]:
                alg.mul(alg.one, cx.state(a), x, y, acc[c])
        for c, z in acc.items():
            z = {o: v for o, v in z.items() if v}
            if z:
                sq[(a, c)] = z
    return sq


def split_by_monomial(grad, cx, a, b, elt):
    """The terms of an element `a -> b` grouped by their parameter monomials."""
    deg = cx.degree(a, b)
    out = defaultdict(dict)
    for ops, c in elt.items():
        m = grad.monomial(vsub(deg, grad.ops(cx.state(a), ops)))
        if m is None:
            raise BraneError('an element from %s is not homogeneous' % (cx.state(a),))
        out[m][ops] = c
    return out


def stable_envelope(alg, grad, left, right, tag):
    """The cube of `stable_envelope` (`klrw/stable_envelopes.py`) for the left and right
    sequences of colours, uncorrected: summands in the order of `itertools.product`."""
    nl, n = len(left), len(left) + len(right)
    strands = [('b', c) for c in left + right]

    def marked(ind):
        st = [i for i in range(nl - 1, -1, -1) if ind[i] == 0] + ['L']
        st += [i for i in range(nl) if ind[i] == 1]
        st += [nl + i for i in range(len(right)) if ind[nl + i] == 0] + ['R']
        st += [nl + i for i in range(len(right) - 1, -1, -1) if ind[nl + i] == 1]
        return st

    def unmark(st):
        return tuple(('r', 0) if m == 'L' else ('r', 1) if m == 'R' else strands[m]
                     for m in st)

    cx = Complex()
    index, shift = {}, {}
    for ind in itertools.product((0, 1), repeat=n):
        st = marked(ind)
        state = unmark(st)
        if not any(ind):
            shift[ind] = grad.zero
        for i in [i for i in range(n) if ind[i] == 1]:
            new = ind[:i] + (0,) + ind[i + 1:]
            w = reduced_word(st, marked(new))
            ops = tuple(('c', k) for k in w)
            assert hm.end_state_list(state, list(w)[::-1]) == unmark(marked(new))
            d = grad.ops(state, ops)
            s = vsub(shift[new], d)
            assert shift.setdefault(ind, s) == s, 'stable envelope: inhomogeneous cube'
        index[ind] = cx.add(state, sum(ind), shift[ind], tag)
        for i in [i for i in range(n) if ind[i] == 1]:
            sign = -1 if sum(ind[i + 1:]) % 2 else 1
            new = ind[:i] + (0,) + ind[i + 1:]
            ops = tuple(('c', k) for k in reduced_word(st, marked(new)))
            cx.comps[(index[ind], index[new])] = alg.element(alg.one, state, {ops: sign})
    return cx


def correct(alg, grad, cx, log, label):
    """Correct the differential order by order in the parameters until `d^2 = 0`
    (`corrected_diffirential_csc` of `klrw/perfect_complex_corrections.py`).  The geometric
    part of the differential (the terms without parameters) is that of `delta_0`; `d^2` is
    updated by `delta_old ; X + X ; delta_new` after each correction `X`."""
    geom = {}
    for (a, b), x in cx.comps.items():
        g = split_by_monomial(grad, cx, a, b, x).get(grad_zero(grad))
        if g:
            geom[(a, b)] = alg.element(alg.geom, cx.state(a), g)
    gout, ginc = defaultdict(list), defaultdict(list)
    for (a, b), x in geom.items():
        gout[a].append((b, x))
        ginc[b].append((a, x))
    sq = square(alg, cx)
    previous = None
    for it in range(10000):
        parts = {}
        for (a, c), z in sq.items():
            for m, part in split_by_monomial(grad, cx, a, c, z).items():
                parts[(a, c, m)] = part
        if not parts:
            if it:
                log('  %s: the differential closes after %d corrections' % (label, it))
            return cx
        mstar = min(m for _, _, m in parts)
        if not any(mstar):
            raise BraneError('%s: the leading differential does not square to zero modulo the '
                             'parameters' % label)
        if previous is not None and mstar <= previous:
            raise BraneError('%s: the corrections do not progress' % label)
        previous = mstar
        rhs = defaultdict(int)
        for (a, c, m), part in parts.items():
            if m == mstar:
                for ops, v in part.items():
                    rhs[(a, c, ops)] -= v
        cols, labels = [], []
        by_h = cx.by_degree()
        for a in range(len(cx.summands)):
            for b in by_h.get(cx.h(a) - 1, ()):
                deg = cx.degree(a, b)
                for ops, _ in hom_basis(grad, cx.state(a), cx.state(b), deg, mstar):
                    x = alg.nf(alg.geom, cx.state(a), ops)
                    col = defaultdict(int)
                    for c, y in gout[b]:
                        for o, v in alg.mul(alg.geom, cx.state(a), x, y).items():
                            col[(a, c, o)] += v
                    for a2, y in ginc[a]:
                        for o, v in alg.mul(alg.geom, cx.state(a2), y, x).items():
                            col[(a2, b, o)] += v
                    cols.append({k: v for k, v in col.items() if v})
                    labels.append((a, b, ops))
        names = monomial_name(grad, mstar)
        log('  %s: correcting the terms with %s: %d unknowns, %d equations' %
            (label, names, len(cols), len(rhs)))
        sol = hm.IntSolver(cols).solve(dict(rhs)) if cols else None
        if sol is None:
            raise BraneError('%s: no integral correction for the terms with %s' % (label, names))
        added = defaultdict(lambda: defaultdict(int))
        for j, v in sol.items():
            a, b, ops = labels[j]
            for o, c in alg.nf(alg.one, cx.state(a), ops).items():
                added[(a, b)][o] += v * c
        # `delta_old ; X` first: `incoming` returns the components themselves, not copies, and
        # the next loop changes them.
        old_inc = cx.incoming()
        for (a, b), x in added.items():
            for a2, y in old_inc[a]:
                alg.mul(alg.one, cx.state(a2), y, x, sq.setdefault((a2, b), {}))
        for (a, b), x in added.items():
            y = cx.comps.setdefault((a, b), {})
            for o, c in x.items():
                y[o] = y.get(o, 0) + c
                if not y[o]:
                    del y[o]
            if not y:
                del cx.comps[(a, b)]
        new_out = cx.outgoing()
        for (a, b), x in added.items():
            for c, y in new_out[b]:
                alg.mul(alg.one, cx.state(a), x, y, sq.setdefault((a, c), {}))
        for k in list(sq):
            z = {o: v for o, v in sq[k].items() if v}
            if z:
                sq[k] = z
            else:
                del sq[k]
    raise BraneError('%s: too many corrections' % label)


def grad_zero(grad):
    return (0,) * len(grad.params)


def monomial_name(grad, m):
    return '*'.join('%s^%d' % (grad.name(i), e) if e != 1 else grad.name(i)
                    for i, e in enumerate(m) if e) or '1'


# ---------------------------------------------------------------------------------------------
# Ext^0 and cones (`hom_set(...).homology()`, `ext.cone()`, `klrw/perfect_complex.py`,
# `klrw/cones.py`)
# ---------------------------------------------------------------------------------------------

def residual(solver, vec):
    """`vec` reduced modulo the columns of an echelon form (`RatSolver`)."""
    res = {r: v for r, v in vec.items() if v}
    for r, p in solver.pivots:
        val = res.get(r, 0)
        if not val:
            continue
        t = Fraction(val) / solver.L[p][r]
        for r2, v2 in solver.L[p].items():
            nv = res.get(r2, 0) - t * v2
            if nv:
                res[r2] = nv
            else:
                res.pop(r2, None)
    return res


def ext_generator(alg, grad, src, tgt, log):
    """A chain map `src -> tgt` of degree 0 whose class generates the image of the integral
    cycles in `Ext^0 = H_0(Hom(src, tgt))` over `Q`, which must be of rank 1.  `Hom^p` has the
    maps `src_n -> tgt_(n+p)` with components of the multidegree `shift_b - shift_a` (any
    Laurent monomial in the parameters), and `(D f) = f ; d_tgt - (-1)^p d_src ; f`.
    Returns `{(a, b): element}` with `a` in `src`, `b` in `tgt`."""
    sinc = src.incoming()
    tout = tgt.outgoing()

    tgt_h = tgt.by_degree()

    def basis(p):
        out = []
        for a in range(len(src.summands)):
            for b in tgt_h.get(src.h(a) + p, ()):
                deg = vsub(tgt.shift(b), src.shift(a))
                for ops, _ in hom_basis(grad, src.state(a), tgt.state(b), deg):
                    out.append((a, b, alg.nf(alg.one, src.state(a), ops)))
        return out

    def column(a, b, f, sign):
        col = defaultdict(int)
        for b2, y in tout[b]:
            for o, v in alg.mul(alg.one, src.state(a), f, y).items():
                col[(a, b2, o)] += v
        for a2, y in sinc[a]:
            for o, v in alg.mul(alg.one, src.state(a2), y, f).items():
                col[(a2, b, o)] -= sign * v
        return {k: v for k, v in col.items() if v}

    t0 = time.time()

    def columns(elts, sign, name):
        out = []
        for j, (a, b, f) in enumerate(elts):
            if j and j % 100000 == 0:
                log('  %s: %d of %d columns [%.0fs]' % (name, j, len(elts), time.time() - t0))
            out.append(column(a, b, f, sign))
        return out

    b0, b1 = basis(0), basis(1)
    log('  Hom^0: %d, Hom^1: %d basis elements [%.0fs]' % (len(b0), len(b1), time.time() - t0))
    kernel = hm.IntSolver(columns(b0, 1, 'D on Hom^0')).kernel()
    log('  cycles: %d [%.0fs]' % (len(kernel), time.time() - t0))
    bounds = hm.RatSolver(columns(b1, -1, 'D on Hom^1'))

    def coords(vec):
        out = defaultdict(int)
        for j, c in vec.items():
            a, b, f = b0[j]
            for o, v in f.items():
                out[(a, b, o)] += c * v
        return {k: v for k, v in out.items() if v}

    cycles = [coords(z) for z in kernel]
    res = [residual(bounds, z) for z in cycles]
    ref_i = next((i for i, r in enumerate(res) if r), None)
    if ref_i is None:
        raise BraneError('Ext^0 is zero (%d cycles, boundaries of rank %d)' %
                         (len(cycles), bounds.rank))
    row = min(res[ref_i])
    lam = [Fraction(r.get(row, 0)) / res[ref_i][row] for r in res]
    for r, la in zip(res, lam):
        if any(r.get(k, 0) != la * res[ref_i][k] for k in set(r) | set(res[ref_i])):
            raise BraneError('Ext^0 has rank more than 1 over Q')
    log('  Ext^0: rank 1 (%d integral cycles, boundaries of rank %d)' %
        (len(cycles), bounds.rank))
    den = 1
    for la in lam:
        den = den * la.denominator // math.gcd(den, la.denominator)
    nums = [int(la * den) for la in lam]
    coef, g = [0] * len(nums), 0
    for i, v in enumerate(nums):
        if not v:
            continue
        if not g:
            g, coef[i] = abs(v), (1 if v > 0 else -1)
            continue
        d, x, y = ext_gcd(g, v)
        coef = [c * x for c in coef]
        coef[i] = y
        g = d
    f = defaultdict(int)
    for c, z in zip(coef, cycles):
        if c:
            for k, v in z.items():
                f[k] += c * v
    out = defaultdict(dict)
    for (a, b, o), v in f.items():
        if v:
            out[(a, b)][o] = v
    return dict(out)


def ext_gcd(a, b):
    """`(g, x, y)` with `g = gcd(a, b) = a x + b y`, `g >= 0`."""
    x0, y0, x1, y1 = 1, 0, 0, 1
    while b:
        q, a, b = a // b, b, a % b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    if a < 0:
        a, x0, y0 = -a, -x0, -y0
    return a, x0, y0


def cone(src, tgt, f):
    """The cone of the chain map `f : src -> tgt`: per degree the summands of `src[-1]`, then
    those of `tgt` (`KLRWCone._projectives` of `klrw/cones.py`); the differential is `-d_src`
    on `src`, `f` from `src` to `tgt`, `d_tgt` on `tgt`."""
    cx = Complex()
    new_s, new_t = {}, {}
    hs = sorted({src.h(a) + 1 for a in range(len(src.summands))} |
                {tgt.h(b) for b in range(len(tgt.summands))})
    for h in hs:
        for a, (st, h0, sh, tag) in enumerate(src.summands):
            if h0 + 1 == h:
                new_s[a] = cx.add(st, h, sh, tag)
        for b, (st, h0, sh, tag) in enumerate(tgt.summands):
            if h0 == h:
                new_t[b] = cx.add(st, h, sh, tag)
    for (a, b), x in src.comps.items():
        cx.comps[(new_s[a], new_s[b])] = {o: -v for o, v in x.items()}
    for (a, b), x in f.items():
        cx.comps[(new_s[a], new_t[b])] = dict(x)
    for (a, b), x in tgt.comps.items():
        cx.comps[(new_t[a], new_t[b])] = dict(x)
    return cx


def shifted(cx, dh, dshift):
    """`cx` with the degrees raised by `dh` and the shifts moved by `dshift`."""
    out = Complex()
    out.summands = [(st, h + dh, vadd(sh, dshift), tag) for st, h, sh, tag in cx.summands]
    out.comps = dict(cx.comps)
    return out


def crossing_grading(grad, a, b):
    """`crossing_grading` of `klrw/gradings.py` for two colours, or a colour and the left red
    strand (`'L'`)."""
    if b == 'L':
        return tuple(grad.cross(('b', a), ('r', 0)))
    return tuple(grad.cross(('b', a), ('b', b)))


# ---------------------------------------------------------------------------------------------
# Cancellation of contractible pairs
# ---------------------------------------------------------------------------------------------

def inverse(alg, cx, a, b, x):
    """The inverse of the component `x : a -> b` if it is `+-1` times a word of invertible
    crossings (or the identity) of multidegree 0, else None."""
    if any(cx.degree(a, b)) or len(x) != 1:
        return None
    (ops, c), = x.items()
    if abs(c) != 1 or any(op[0] == 'd' for op in ops):
        return None
    inv = {tuple(reversed(ops)): c}
    one_a = alg.mul(alg.one, cx.state(a), x, inv)
    one_b = alg.mul(alg.one, cx.state(b), inv, x)
    if one_a == {(): 1} and one_b == {(): 1}:
        return inv
    return None


def cancel(alg, cx, log):
    """Gaussian elimination of the invertible components (`inverse`): for `phi : a -> b`,
    remove `a` and `b` and add `- d_xb ; phi^-1 ; d_ay` to `d_xy`.  The result is homotopy
    equivalent and homogeneous."""
    comps = {k: dict(v) for k, v in cx.comps.items()}
    out, inc = defaultdict(set), defaultdict(set)
    for a, b in comps:
        out[a].add(b)
        inc[b].add(a)
    alive = set(range(len(cx.summands)))
    removed = 0
    while True:
        found = None
        for (a, b) in sorted(comps, key=lambda k: (cx.h(k[0]), k)):
            inv = inverse(alg, cx, a, b, comps[(a, b)])
            if inv is not None:
                found = (a, b, inv)
                break
        if found is None:
            break
        a, b, inv = found
        for x in sorted(inc[b] - {a}):
            for y in sorted(out[a] - {b}):
                left = alg.mul(alg.one, cx.state(x), comps[(x, b)], inv)
                prod = alg.mul(alg.one, cx.state(x), left, comps[(a, y)])
                z = defaultdict(int, comps.get((x, y), {}))
                for o, v in prod.items():
                    z[o] -= v
                z = {o: v for o, v in z.items() if v}
                if z:
                    comps[(x, y)] = z
                    out[x].add(y)
                    inc[y].add(x)
                elif (x, y) in comps:
                    del comps[(x, y)]
                    out[x].discard(y)
                    inc[y].discard(x)
        for s in (a, b):
            for y in out.pop(s, set()):
                comps.pop((s, y), None)
                inc[y].discard(s)
            for x in inc.pop(s, set()):
                comps.pop((x, s), None)
                out[x].discard(s)
            alive.discard(s)
        removed += 1
    new = Complex()
    index = {}
    for a in sorted(alive, key=lambda a: (cx.h(a), a)):
        index[a] = new.add(*cx.summands[a])
    for (a, b), x in comps.items():
        new.comps[(index[a], index[b])] = x
    log('cancelled %d contractible pairs: %d summands left' % (removed, len(new.summands)))
    return new


# ---------------------------------------------------------------------------------------------
# Checks with generic parameters
# ---------------------------------------------------------------------------------------------

class Laurent:
    """A Laurent polynomial with integer coefficients: `{((var, exp), ...): int}`."""
    __slots__ = ('terms',)

    def __init__(self, terms=None):
        self.terms = terms or {}

    @staticmethod
    def lift(x):
        if isinstance(x, Laurent):
            return x
        if x == 0:
            return Laurent()
        assert Fraction(x).denominator == 1
        return Laurent({(): int(x)})

    def __add__(self, other):
        other = Laurent.lift(other)
        out = dict(self.terms)
        for k, v in other.terms.items():
            nv = out.get(k, 0) + v
            if nv:
                out[k] = nv
            else:
                out.pop(k, None)
        return Laurent(out)

    __radd__ = __add__

    def __neg__(self):
        return Laurent({k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        return self + (-Laurent.lift(other))

    def __mul__(self, other):
        other = Laurent.lift(other)
        out = defaultdict(int)
        for k1, v1 in self.terms.items():
            for k2, v2 in other.terms.items():
                e = dict(k1)
                for var, x in k2:
                    e[var] = e.get(var, 0) + x
                out[tuple(sorted((var, x) for var, x in e.items() if x))] += v1 * v2
        return Laurent({k: v for k, v in out.items() if v})

    __rmul__ = __mul__

    def __pow__(self, n):
        out = Laurent({(): 1})
        for _ in range(n):
            out = out * self
        return out

    def __eq__(self, other):
        return self.terms == Laurent.lift(other).terms

    def __bool__(self):
        return bool(self.terms)

    def __repr__(self):
        return repr(self.terms)


class GenericAlg(ref.Alg):
    """The reference algebra with Laurent polynomial coefficients (a wrapper: only the
    conversion of coefficients in `normalize` differs from `ref.Alg`)."""

    def normalize(self, elt):
        res = defaultdict(Laurent)
        for (src, ops), c in elt.items():
            out = defaultdict(Laurent)
            self.normalize_word(src, ops, out, Laurent.lift(c))
            for o, cc in out.items():
                res[(src, o)] = res[(src, o)] + cc
        return {k: v for k, v in res.items() if v}


def generic_algebra(grad, wt, red_labels):
    var = {p: Laurent({((i, 1),): 1}) for i, p in enumerate(grad.params)}
    one = Laurent({(): 1})
    r = {c: var[('r', c)] for c in range(1, wt.rank + 1)}
    u = {c: var.get(('u', c), one) for c in range(1, wt.rank + 1)}
    t = {}
    for a, b in grad.edges:
        t[(a, b)], t[(b, a)] = var[('t', a, b)], var[('t', b, a)]
    return GenericAlg(wt.edges, [{c: 1} for c in red_labels], r, t, u)


def generic_element(grad, cx, a, b, x):
    """The component `x : a -> b` with the parameter monomials of its terms."""
    out = {}
    for m, part in split_by_monomial(grad, cx, a, b, x).items():
        mono = Laurent({tuple((i, e) for i, e in enumerate(m) if e): 1})
        for ops, c in part.items():
            out[(cx.state(a), ops)] = mono * c
    return out


def check_generic(grad, wt, red_labels, cx):
    """The number of pairs `(a, c)` at which `d ; d` is not zero with generic (Laurent)
    parameters; raises `BraneError` if a component is not homogeneous."""
    A = generic_algebra(grad, wt, red_labels)
    gen = {k: generic_element(grad, cx, k[0], k[1], x) for k, x in cx.comps.items()}
    out = defaultdict(list)
    for (a, b) in gen:
        out[a].append(b)
    bad = 0
    for a in range(len(cx.summands)):
        acc = defaultdict(dict)
        for b in out[a]:
            for c in out[b]:
                for k, v in A.mul(gen[(a, b)], gen[(b, c)]).items():
                    acc[c][k] = acc[c].get(k, 0) + v
        for c, z in acc.items():
            if A.normalize(z):
                bad += 1
    return bad


# ---------------------------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------------------------

def sequences(wt, seq):
    """The left and right sequences of every weight (`standard_ebranes`)."""
    on_chain = {mu: j for j, mu in enumerate(wt.path(wt.top, seq))}
    out = {}
    for mu in wt.weights:
        if mu in on_chain:
            j = on_chain[mu]
            out[mu] = (list(seq[:j]), list(seq[j:]))
        else:
            out[mu] = (wt.chain_up(mu), wt.chain_down(mu))
    return out


def standard_ebrane(case_letter, rank, case_weight, tokens, log=print, check=False):
    """The brane of the cup state `tokens` (`standard_ebranes`): a `Complex` at the parameters
    1, and the data to interpret it (`Multigrading`, `Algebra`)."""
    t0 = time.time()
    wt, seq = cup_data(case_letter, rank, case_weight, tokens)
    red_labels = [wt.k, wt.dual]
    grad = Multigrading(wt, red_labels)
    alg = Algebra(wt, red_labels)
    seqs = sequences(wt, seq)
    order = wt.linear_extension()
    log('general method: %d weights, %d black strands, %d summands before cancellation' %
        (len(order), len(seq), len(order) * 2 ** len(seq)))
    brane = None
    for step, mu in enumerate(order):
        left, right = seqs[mu]
        label = 'weight %d/%d %s (left %s, right %s)' % (
            step + 1, len(order), mu, ''.join(map(str, left)) or '-',
            ''.join(map(str, right)) or '-')
        log('%s [%.0fs]' % (label, time.time() - t0))
        stab = stable_envelope(alg, grad, left, right, step)
        stab = correct(alg, grad, stab, log, 'stable envelope')
        if check:
            assert not square(alg, stab), 'stable envelope: d^2 != 0'
        if brane is None:
            brane = stab
            continue
        deg = [0] * grad.size
        for j in range(len(left)):
            for i in range(j):
                deg = vadd(deg, crossing_grading(grad, left[i], left[j]))
        for i in range(len(left)):
            deg = vadd(deg, crossing_grading(grad, left[i], 'L'))
        src = shifted(stab, len(left) - 1, tuple(-v for v in deg))
        f = ext_generator(alg, grad, src, brane, log)
        brane = cone(src, brane, f)
        log('  cone: %d summands, %d components' % (len(brane.summands), len(brane.comps)))
        if check:
            assert not square(alg, brane), 'cone: d^2 != 0'
    log('brane: %d summands [%.0fs]' % (len(brane.summands), time.time() - t0))
    return brane, grad, alg, wt


def export_data(case, reds, cx, grad, conventions, term_json, state_str):
    """The complex in the format of the exports of `klrw_project` (`term_json` and `state_str`
    of `scripts/klrw_complex.py`): trivial idempotents, the parameter monomial of every term
    in its field `laurent`, as the type of a summand the number of the weight of its stable
    envelope in the linear extension, and the field `offset`, the grading shift for which a
    component `a -> b` has the `q`-degree `1 + offset_a - offset_b`: `-(q-shift + h)`.  The
    Lean reader and the solver use it in place of the shift that the state would give."""

    def element(a, b, x):
        terms = []
        for m, part in split_by_monomial(grad, cx, a, b, x).items():
            laurent = {grad.name(i): e for i, e in enumerate(m) if e}
            terms += [(ops, c, laurent) for ops, c in part.items()]
        return [term_json(reds, cx.state(a), ops, c, laurent)
                for ops, c, laurent in sorted(terms, key=lambda t: t[0])]

    return {
        'source': 'scripts/klrw_complex.py (general method: iterated cones of stable '
                  'envelopes, standard_ebranes of klrw_project)',
        'case': case,
        'conventions': conventions,
        'summands': [{'id': i, 'type': tag, 'h': h, 'state': state_str(reds, st),
                      'offset': -sh[0] - h, 'idempotent': [term_json(reds, st, (), 1)]}
                     for i, (st, h, sh, tag) in enumerate(cx.summands)],
        'differential': [{'src': a, 'tgt': b, 'element': element(a, b, x)}
                         for (a, b), x in sorted(cx.comps.items())],
    }
