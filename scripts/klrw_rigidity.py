#!/usr/bin/env python3
"""Rigidity witnesses for the stable envelopes of a cup state.

The corrections in the parameters of `standard_ebranes` (`klrw_project`; `scripts/klrw_brane.py`)
are made on the stable envelopes: cubes of projectives with a differential `d_0` whose square
is zero when all parameters `r`, `t`, `u` are zero.  A corrected differential is unique up to
a gauge transformation, to every order in the parameters, if the summands are *rigid* for
`d_0` (`KLRW.IsRigid`, `KLRW/Deformation/GradedEnd.lean`): in the complex

    C^0 --delta^0--> C^1 --delta^1--> C^2,   delta^0 h = d_0 h - h d_0,  delta^1 x = d_0 x + x d_0

of the endomorphisms of the summands of homological degrees 0, -1, -2 and degree 0 for the
grading, at the parameters 0, every cocycle of `C^1` is a coboundary.

For one stable envelope this script writes

* the complex `(summands, d_0)` in the format of the exports (`scripts/klrw_complex.py`), and
* a witness of rigidity over the integers: an integer `c > 0` and maps `sigma : C^1 -> C^0`,
  `tau : C^2 -> C^1`, given on the basis elements, with

      c (x - delta^0 (sigma x)) = tau (delta^1 x)        for all x in C^1,

  so that a cocycle `x` is `delta^0 (sigma x)`.  Lean checks this identity on every basis
  element (`KLRW.Certificate.checkRigidity`); nothing computed here is trusted.

The witness is found by integer column operations (`IntSolver` of `scripts/klrw_homotopy.py`):
`delta^1 U = L` in echelon form gives a complement of the cocycles, on which `tau` inverts
`delta^1` up to the factor `c`, and `sigma` is a solution of `delta^0 (sigma x) = x` on the
cocycles; it exists if and only if the first cohomology group vanishes over the integers.

A basis element of the morphisms from a state `X` to a state `Y` is a word in the normal form
of the Lean normalizer (`KLRW.Straightening.normalFormGens`): the crossings of a normal word
from `X` to `Y`, after the dots at `X` in decreasing position.  At the parameters 0 the braid
relations have no correction terms, so these are the normal forms of the reference
implementation up to the choice of the reduced word; the script checks this for every word.

Usage:
    python3 -I scripts/klrw_rigidity.py A 3 2 "W2 V2 V1 V3 V2 W2" [--envelope N] [--out DIR]

Without `--out` it only prints the ranks.  Standard library only.
"""
import argparse
import functools
import itertools
import math
import os
import sys
import time
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_brane as kb  # noqa: E402
import klrw_homotopy as hm  # noqa: E402
from klrw_export import write_json  # noqa: E402


def permutation(n, time_word):
    """The tuple of the `n` strands after the crossings `time_word`."""
    st = list(range(n))
    for k in time_word:
        st[k], st[k + 1] = st[k + 1], st[k]
    return tuple(st)


@functools.lru_cache(maxsize=1)
def words_by_permutation(n):
    """The `n!` normal words of `n` strands by their permutations, in the order of
    `normal_words`.  All envelopes of a case have the same `n`, so they share this table, which
    must not be changed."""
    words = hm.normal_words(n)
    by_perm = {permutation(n, reversed(w)): tuple(w) for w in words}
    assert len(by_perm) == len(words)
    return by_perm


class Envelope:
    """One stable envelope with its differential at the parameters 0, and the bases of its
    graded endomorphisms in the normal form of Lean."""

    def __init__(self, alg, grad, cx):
        self.alg, self.grad, self.cx = alg, grad, cx
        self.n = len(cx.state(0))
        self.d0 = {}
        for (a, b), x in cx.comps.items():
            parts = kb.split_by_monomial(grad, cx, a, b, x)
            part = [p for m, p in parts.items() if not any(m)]
            if part:
                self.d0[(a, b)] = alg.element(alg.geom, cx.state(a), part[0])
        self.out, self.inc = defaultdict(list), defaultdict(list)
        for (a, b), x in self.d0.items():
            self.out[a].append((b, x))
            self.inc[b].append((a, x))
        self.by_perm = words_by_permutation(self.n)
        self.key_cache = {}

    def square_is_zero(self):
        for a in range(len(self.cx.summands)):
            acc = defaultdict(lambda: defaultdict(int))
            for b, x in self.out[a]:
                for c, y in self.out[b]:
                    self.alg.mul(self.alg.geom, self.cx.state(a), x, y, acc[c])
            if any(v for z in acc.values() for v in z.values()):
                return False
        return True

    # A key is `(word, dots)`: a normal word of Lean (applied right to left) and the positions
    # of the dots at the source in decreasing order.

    @staticmethod
    def ops_of_key(key):
        word, dots = key
        return tuple(('d', p) for p in reversed(dots)) + tuple(('c', k) for k in reversed(word))

    def key_of_ops(self, src, ops):
        """The key of a normal form `ops` of the reference implementation from `src`."""
        got = self.key_cache.get((src, ops))
        if got is None:
            dots = tuple(sorted((o[1] for o in ops if o[0] == 'd'), reverse=True))
            word = self.by_perm[permutation(self.n, [o[1] for o in ops if o[0] == 'c'])]
            got = (word, dots)
            if self.alg.nf(self.alg.geom, src, self.ops_of_key(got)) != {ops: 1}:
                raise SystemExit('the normal forms differ at %r %r' % (src, ops))
            self.key_cache[(src, ops)] = got
        return got

    def basis(self, a, b):
        """The keys of the basis elements from the summand `a` to the summand `b` of the
        degree of a component `a -> b`."""
        src, tgt = self.cx.state(a), self.cx.state(b)
        q = self.cx.degree(a, b)[0]
        black = [p for p, d in enumerate(src) if d[0] == 'b']
        out = []
        for w in self.by_perm.values():
            if not hm.is_crossable(src, w) or hm.end_state_list(src, w) != tgt:
                continue
            rest = q - self.grad.ops(src, tuple(('c', k) for k in reversed(w)))[0]
            if rest < 0 or rest % 2:
                continue
            for dots in itertools.combinations_with_replacement(black, rest // 2):
                out.append((w, tuple(sorted(dots, reverse=True))))
        return out

    def coords(self, a, elt):
        return {self.key_of_ops(self.cx.state(a), o): v for o, v in elt.items() if v}

    def image(self, a, b, key, sign):
        """`d_0 x + sign * x d_0` for the basis element `x` from `a` to `b`, in coordinates
        `(a', b', key')`."""
        alg, cx = self.alg, self.cx
        x = alg.nf(alg.geom, cx.state(a), self.ops_of_key(key))
        col = defaultdict(int)
        for c, y in self.out[b]:
            for k2, v in self.coords(a, alg.mul(alg.geom, cx.state(a), x, y)).items():
                col[(a, c, k2)] += v
        for a2, y in self.inc[a]:
            for k2, v in self.coords(a2, alg.mul(alg.geom, cx.state(a2), y, x)).items():
                col[(a2, b, k2)] += sign * v
        return {k2: v for k2, v in col.items() if v}

    def cochains(self, drop):
        """The basis `(a, b, key)` of the endomorphisms that lower the homological degree
        by `drop`."""
        by_h = self.cx.by_degree()
        return [(a, b, key) for a in range(len(self.cx.summands))
                for b in by_h.get(self.cx.h(a) - drop, ()) for key in self.basis(a, b)]


def witness(env):
    """`(c, sigma, tau, ranks)` with `sigma = {x: {h: int}}` on the basis of `C^1` and
    `tau = {y: {x: int}}` on basis elements of `C^2`, or None if the summands are not rigid
    over the integers."""
    c0, c1 = env.cochains(0), env.cochains(1)
    d0cols = [env.image(a, b, key, -1) for a, b, key in c0]
    d1cols = [env.image(a, b, key, +1) for a, b, key in c1]
    s0, s1 = hm.IntSolver(d0cols), hm.IntSolver(d1cols)
    ranks = (len(c0), s0.rank, len(c1), s1.rank)
    if len(c1) != s0.rank + s1.rank:
        return None, ranks
    index1 = {x: i for i, x in enumerate(c1)}
    # tau on the pivot rows of the echelon form, from the last pivot to the first
    tau = {}
    for r, p in reversed(s1.pivots):
        val = defaultdict(Fraction)
        for i, u in s1.U[p].items():
            val[c1[i]] += u
        for r2, v in s1.L[p].items():
            if r2 != r:
                for x, t in tau.get(r2, {}).items():
                    val[x] -= v * t
        tau[r] = {x: t / s1.L[p][r] for x, t in val.items() if t}
    c = 1
    for val in tau.values():
        for t in val.values():
            c = c * t.denominator // math.gcd(c, t.denominator)
    tau = {r: {x: int(t * c) for x, t in val.items()} for r, val in tau.items() if val}
    sigma = {}
    for i, x in enumerate(c1):
        y = s1.coords(d1cols[i])
        assert y is not None
        cocycle = defaultdict(int, {x: 1})
        for p, t in y.items():
            for j, u in s1.U[p].items():
                cocycle[c1[j]] -= t * u
        cocycle = {k: v for k, v in cocycle.items() if v}
        sol = s0.solve(cocycle)
        if sol is None:
            return None, ranks
        if sol:
            sigma[x] = {c0[j]: v for j, v in sol.items()}
    # the identity that Lean checks
    index0 = {h: j for j, h in enumerate(c0)}
    for i, x in enumerate(c1):
        lhs = defaultdict(int, {x: c})
        for h, v in sigma.get(x, {}).items():
            for k, w in d0cols[index0[h]].items():
                lhs[k] -= c * v * w
        for r, v in d1cols[i].items():
            for k, w in tau.get(r, {}).items():
                lhs[k] -= v * w
        assert not any(lhs.values()), 'the witness is wrong'
    assert all(k in index1 for val in tau.values() for k in val)
    return (c, sigma, tau), ranks


def envelopes(case_letter, rank, weight, tokens, only=None):
    """The stable envelopes of the cup state, in the order of `standard_ebranes`, or just the one
    with the number `only`: its number, a label, the tokens of the red strands and an
    `Envelope`."""
    wt, seq = kb.cup_data(case_letter, rank, weight, tokens)
    red_labels = [wt.k, wt.dual]
    grad = kb.Multigrading(wt, red_labels)
    alg = kb.Algebra(wt, red_labels)
    seqs = kb.sequences(wt, seq)
    reds = [t for t in tokens if t.startswith('W')]
    for step, mu in enumerate(wt.linear_extension()):
        if only is not None and step != only:
            continue
        left, right = seqs[mu]
        cx = kb.stable_envelope(alg, grad, left, right, step)
        label = 'left %s, right %s' % (''.join(map(str, left)) or '-',
                                       ''.join(map(str, right)) or '-')
        yield step, label, reds, Envelope(alg, grad, cx)


def combination_json(env, val):
    """A combination `{(a, b, key): int}` of basis elements as a list of components
    `{src, tgt, elt}`, the element in the format of `rawEltOfJson?`
    (`KLRW/Certificate/Json.lean`): terms `[coefficient, strands, generators]`."""
    comps = defaultdict(list)
    for (a, b, key), v in sorted(val.items()):
        comps[(a, b)].append([v, hm.strands_json(env.cx.state(a)),
                              hm.lean_gens(env.ops_of_key(key))])
    return [{'src': a, 'tgt': b, 'elt': elt} for (a, b), elt in sorted(comps.items())]


def witness_json(env, wit):
    """The witness for the Lean reader: the scalar and the two tables.  An entry is the basis
    element `gens` (in the order of Lean: the head is applied last) from the summand `src` to
    the summand `tgt`, and its value."""
    c, sigma, tau = wit

    def table(tab):
        return [{'src': a, 'tgt': b, 'gens': hm.lean_gens(env.ops_of_key(key)),
                 'value': combination_json(env, val)}
                for (a, b, key), val in sorted(tab.items())]

    return {'scalar': c, 'sigma': table(sigma), 'tau': table(tau)}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('type')
    ap.add_argument('rank', type=int)
    ap.add_argument('weight', type=int)
    ap.add_argument('state', help='the cup state, e.g. "W2 V2 V1 V3 V2 W2"')
    ap.add_argument('--envelope', type=int, help='only this stable envelope (from 0)')
    ap.add_argument('--out', help='directory for envelope_N.json and rigidity_N.json')
    args = ap.parse_args()
    tokens = args.state.split()
    case = '%s%d_w%d' % (args.type, args.rank, args.weight)
    ok = True
    done = 0
    for step, label, reds, env in envelopes(args.type, args.rank, args.weight, tokens,
                                            args.envelope):
        done += 1
        t0 = time.time()
        if not env.square_is_zero():
            raise SystemExit('envelope %d: the square of d_0 is not zero' % step)
        wit, ranks = witness(env)
        print('envelope %d (%s): %d summands, C^0 %d (rank %d), C^1 %d (rank of delta^1 %d): %s'
              ' [%.1fs]' % ((step, label, len(env.cx.summands)) + ranks + (
                  'not rigid over the integers' if wit is None else
                  'rigid, c = %d, %d + %d entries' % (wit[0], len(wit[1]), len(wit[2])),
                  time.time() - t0)), flush=True)
        if wit is None:
            ok = False
            continue
        if args.out:
            os.makedirs(args.out, exist_ok=True)
            cx = kb.Complex()
            cx.summands, cx.comps = env.cx.summands, env.d0
            data = kb.export_data(case, reds, cx, env.grad)
            data['source'] = ('scripts/klrw_rigidity.py (stable envelope %d of %s, %s, at the '
                              'parameters 0)' % (step, args.state, label))
            for name, obj in (('envelope_%d.json' % step, data),
                              ('rigidity_%d.json' % step, witness_json(env, wit))):
                write_json(os.path.join(args.out, name), obj)
    if args.envelope is not None and not done:
        sys.exit('klrw_rigidity: there is no envelope %d' % args.envelope)
    return 0 if ok else 1


if __name__ == '__main__':
    try:
        sys.exit(main())
    except kb.BraneError as err:
        sys.exit('klrw_rigidity: %s' % err)
