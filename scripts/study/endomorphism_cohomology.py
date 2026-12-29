#!/usr/bin/env python3
"""Study: the cohomology of the graded endomorphisms at the parameters zero.

For a complex of summands with the differential `d0` (the part of the corrected differential
that survives when all parameters are set to zero), let `C^k` be the graded endomorphisms that
lower the homological degree by `k`, with `delta x = d0 x - (-1)^k x d0`.  The first cohomology
group contains the obstructions to the uniqueness of a corrected differential
(`KLRW.IsRigid`), the second one the obstructions to its existence (`KLRW.IsUnobstructed`).
This script prints the ranks of the groups `C^k` and of the cohomology groups, modulo primes.

    python3 scripts/study/endomorphism_cohomology.py envelopes A 2 1 "W1 V1 V2 W2" 0 2,1000003
    python3 scripts/study/endomorphism_cohomology.py cone A 2 1 "W1 V1 V2 W2"

* `envelopes TYPE RANK WEIGHT STATE QS PRIMES [ONLY]`: every stable envelope of the cup state
  (or the one with the number `ONLY`), for the internal degrees `QS` (0 = maps of degree 0).
  For the envelopes of `sl₂ ω₁`, `sl₃ ω₁`, `sl₄ ω₂` and `sl₅ ω₁` the cohomology vanishes in
  the degrees 1 and 2 (a theorem for the cubes: `KLRW/ZeroParams/CubeDeformation.lean`).
* `cone TYPE RANK WEIGHT STATE`: the whole complex of the cup state, the iterated cone of the
  corrected stable envelopes.  Every connecting map is made primitive in the parameters: the
  monomials of its terms are divided by their componentwise minimum, so that its coefficients
  are polynomials.  Here the cohomology does not vanish in the degrees 1 and 2 (ranks
  1, 1, 1 in the degrees 0, 1, 2 for `sl₂ ω₁`; 3, 6, 7 for `sl₃ ω₁`; 4, 12, 21 for
  `sl₄ ω₁`; 5, 29, 95 for `sl₄ ω₂`).

The ranks are computed modulo primes, so they are upper bounds for the ranks of the images
over the rationals; equal results for several primes are evidence, not a proof.
"""
import os
import sys
import time
from collections import defaultdict

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), os.pardir))

import klrw_brane as kb  # noqa: E402
import klrw_rigidity as kr  # noqa: E402


def rank_mod(cols, p):
    """The rank modulo `p` of the sparse columns `cols` (dictionaries row -> integer)."""
    piv = {}
    r = 0
    for col in cols:
        c = {k: v % p for k, v in col.items() if v % p}
        while c:
            m = min(c)
            if m not in piv:
                inv = pow(c[m], -1, p)
                piv[m] = {k: v * inv % p for k, v in c.items()}
                r += 1
                break
            t = c[m]
            for k, v in piv[m].items():
                w = (c.get(k, 0) - t * v) % p
                if w:
                    c[k] = w
                else:
                    c.pop(k, None)
    return r


def columns(env, ks):
    """The basis of `C^k` and the images of its elements under `delta`, for `k` in `ks`."""
    C = {k: env.cochains(k) for k in ks}
    cols = {k: [env.image(a, b, key, -1 if k % 2 == 0 else 1) for a, b, key in C[k]]
            for k in ks}
    return C, cols


def check_square(C, cols, ks):
    """`delta delta = 0` on every basis element."""
    for k in ks[:-1]:
        idx = {x: i for i, x in enumerate(C[k + 1])}
        for col in cols[k]:
            acc = defaultdict(int)
            for x, v in col.items():
                for y, w in cols[k + 1][idx[x]].items():
                    acc[y] += v * w
            assert not any(acc.values())


def run_envelopes(typ, rk, wt, state, qs, primes, only=None):
    for step, _label, _reds, env in kr.envelopes(typ, rk, wt, state.split(), only):
        assert env.square_is_zero()
        cx = env.cx
        hs = [cx.h(a) for a in range(len(cx.summands))]
        top = max(hs) - min(hs)
        orig = cx.degree
        for q in qs:
            cx.degree = lambda a, b, o=orig, q=q: (o(a, b)[0] + q,)
            t0 = time.time()
            ks = list(range(-top - 1, top + 2))
            C, cols = columns(env, ks)
            check_square(C, cols, ks)
            for p in primes:
                R = {k: rank_mod(cols[k], p) for k in ks}
                H = {k: len(C[k]) - R[k] - R.get(k - 1, 0) for k in ks}
                print('%s%d w%d env %d [%d summands, h 0..%d] q=%+d p=%d: dim C %s | rank %s '
                      '| H %s [%.0fs]' % (
                          typ, rk, wt, step, len(hs), top, q, p,
                          {k: len(C[k]) for k in ks if C[k]}, {k: R[k] for k in ks if R[k]},
                          {k: H[k] for k in ks if H[k]}, time.time() - t0), flush=True)
        cx.degree = orig


def cone_complex(typ, rk, w, toks):
    """The complex of the cup state as an iterated cone with primitive connecting maps."""
    def log(*_args):
        return None
    wt, seq = kb.cup_data(typ, rk, w, toks)
    red = [wt.k, wt.dual]
    grad, alg = kb.Multigrading(wt, red), kb.Algebra(wt, red)
    seqs = kb.sequences(wt, seq)
    brane = None
    print(typ, rk, w, ' '.join(toks))
    for step, mu in enumerate(wt.linear_extension()):
        left, right = seqs[mu]
        stab = kb.correct(alg, grad, kb.stable_envelope(alg, grad, left, right, step), log, '')
        if brane is None:
            brane = stab
            continue
        src = kb.cone_source(grad, stab, left)
        f = kb.ext_generator(alg, grad, src, brane, log)
        exps = []
        for (a, b), x in f.items():
            deg = kb.vsub(brane.shift(b), src.shift(a))
            for ops in x:
                exps.append(grad.monomial(kb.vsub(deg, grad.ops(src.state(a), ops))))
        mn = [min(e[i] for e in exps) for i in range(len(exps[0]))]
        d = grad.zero
        for i, m in enumerate(mn):
            d = kb.vadd(d, tuple(m * c for c in grad.pdeg[i]))
        src = kb.shifted(src, 0, d)
        z = sum(all(e[i] == mn[i] for i in range(len(mn))) for e in exps)
        print('  step %d: connecting map %d terms, min exps %s, terms at the origin %d' % (
            step, len(exps), dict((p, m) for p, m in zip(grad.params, mn) if m), z))
        brane = kb.cone(src, brane, f)
    assert not kb.square(alg, brane)
    env = kr.Envelope(alg, grad, brane)
    print('  summands %d; components %d, at the origin %d; d0^2=0: %s' % (
        len(brane.summands), len(brane.comps), len(env.d0), env.square_is_zero()))
    neg = min(min(m) for (a, b), x in brane.comps.items()
              for m in kb.split_by_monomial(grad, brane, a, b, x))
    print('  smallest exponent', neg)
    return env


def run_cone(typ, rk, w, toks, primes=(1000003,), kmin=0, kmax=2):
    env = cone_complex(typ, rk, w, toks)
    ks = list(range(kmin - 1, kmax + 2))
    C, cols = columns(env, ks[:-1])
    C[ks[-1]] = env.cochains(ks[-1])
    for p in primes:
        R = {k: rank_mod(cols[k], p) for k in ks[:-1]}
        H = {k: len(C[k]) - R[k] - R[k - 1] for k in range(kmin, kmax + 1)}
        print('  cone q=+0 p=%d: dim C %s  H %s' % (p, {k: len(C[k]) for k in ks}, H),
              flush=True)


def main(argv):
    mode, typ, rk, wt, state = argv[1], argv[2], int(argv[3]), int(argv[4]), argv[5]
    if mode == 'envelopes':
        qs = [int(x) for x in argv[6].split(',')]
        primes = [int(x) for x in argv[7].split(',')]
        run_envelopes(typ, rk, wt, state, qs, primes, int(argv[8]) if len(argv) > 8 else None)
    elif mode == 'cone':
        run_cone(typ, rk, wt, state.split())
    else:
        sys.exit('mode: envelopes or cone')


if __name__ == '__main__':
    main(sys.argv)
