"""The KLRW algebra at the parameters 1 and 0 with cached normal forms, bases of its graded
pieces, and complexes of the projectives `A e_X`: squares, cones, shifts and the cancellation of
contractible pairs (`scripts/klrw_brane.py` imports all names again).  The conventions are
those of the docstring of `scripts/klrw_brane.py`.  Standard library only; nothing here is
trusted."""
import heapq
import itertools
import os
import sys
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_reference_check as ref  # noqa: E402
from klrw_weights import BraneError, vadd, vsub  # noqa: E402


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
        """The normal form of the word `ops` from `src`, as a shared cached dict: do not change
        it."""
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
    equivalent and homogeneous.  The next component is always the first invertible one, by the
    degree of `a` and then by `(a, b)`: `todo` is a heap of the components that have changed since
    `inverse` last rejected them."""
    comps = {k: dict(v) for k, v in cx.comps.items()}
    out, inc = defaultdict(set), defaultdict(set)
    for a, b in comps:
        out[a].add(b)
        inc[b].add(a)
    alive = set(range(len(cx.summands)))
    todo = [(cx.h(a), (a, b)) for a, b in comps]
    heapq.heapify(todo)
    removed = 0
    while todo:
        _, (a, b) = heapq.heappop(todo)
        inv = inverse(alg, cx, a, b, comps[(a, b)]) if (a, b) in comps else None
        if inv is None:
            continue
        for x in sorted(inc[b] - {a}):
            left = alg.mul(alg.one, cx.state(x), comps[(x, b)], inv)
            for y in sorted(out[a] - {b}):
                prod = alg.mul(alg.one, cx.state(x), left, comps[(a, y)])
                z = defaultdict(int, comps.get((x, y), {}))
                for o, v in prod.items():
                    z[o] -= v
                z = {o: v for o, v in z.items() if v}
                if z:
                    comps[(x, y)] = z
                    heapq.heappush(todo, (cx.h(x), (x, y)))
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
