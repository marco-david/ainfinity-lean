#!/usr/bin/env python3
"""Experiment: the maps between the stable envelopes of the cup brane, one summand at a time.

`scripts/klrw_brane.py` builds the cup brane as an iterated cone: for each weight, a chain map
`f` from the (shifted) stable envelope to the brane so far, found as a generator of an Ext
group by one linear system over all pairs of summands (`ext_generator`).  That system is what
limits the method.  Here `f` is built locally instead.  The cone of `f` is a complex when

    f(a) ; d = sum over the components a -> a' of the envelope of d(a, a') ; f(a')

for every summand `a` of the envelope.  With `f` known on the summands below `a`, this is one
linear system for `f(a)`: the right side is a cycle of the brane so far, which is exact in the
positive degrees.  The unknowns are the basis elements from `a` to the summands that have a
component into the support of the right side (and, if that fails, up to five steps further).

The choice of the solution matters: the solutions of the later summands depend on it.  With
`reduce` (the default) the solution is made small with the kernel of the system; with `plain`
it is the one that the solver returns.

The seed, `f` on the one summand of the lowest degree of each envelope, is taken from the
global solution; a generator at scale would take the explicit leading maps instead.

Output: for each case the numbers of components of the local and of the global maps, the
times, and the coefficients that occur.  Every cone is checked to square to zero.  Nothing
here is trusted; the solver that the production scripts share is in `scripts/klrw_lift.py`.

    python3 scripts/study/local_cone.py A 3 2 "W2 V2 V1 V3 V2 W2"
    python3 scripts/study/local_cone.py D 4 1 "W1 V1 V2 V4 V3 V2 V1 W1" plain
"""
import argparse
import os
import sys
import time
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import klrw_brane as kb  # noqa: E402
from klrw_lift import columns_at, size, solve, solve_locally  # noqa: E402,F401


def local_map(alg, grad, src, tgt, seed, reduce, stat):
    """The chain map `src -> tgt` that extends `seed`, summand by summand."""
    sout, tout, tinc = src.outgoing(), tgt.outgoing(), tgt.incoming()
    low = min(src.h(a) for a in range(len(src.summands)))
    f = {}
    for a in sorted(range(len(src.summands)), key=src.h):
        st = src.state(a)
        if src.h(a) == low:
            f[a] = {b: dict(x) for b, x in seed.get(a, {}).items()}
            continue
        rhs = defaultdict(lambda: defaultdict(int))
        for a2, x in sout[a]:
            for b, y in f[a2].items():
                alg.mul(alg.one, st, x, y, rhs[b])
        flat = {(c, o): v for c, z in rhs.items() for o, v in z.items() if v}
        f[a] = solve_locally(alg, grad, st, src.shift(a), tgt, tout, tinc, flat, reduce,
                             stat) if flat else {}
        if f[a] is None:
            sys.exit('no solution at the summand %d of degree %d' % (a, src.h(a)))
    return {(a, b): x for a, z in f.items() for b, x in z.items() if x}


def run(letter, rank, k, state, reduce):
    t0 = time.time()
    wt, seq = kb.cup_data(letter, rank, k, state.split())
    grad = kb.Multigrading(wt, [wt.k, wt.dual])
    alg = kb.Algebra(wt, [wt.k, wt.dual])
    seqs = kb.sequences(wt, seq)

    def quiet(*_):
        pass

    brane, stat = None, Counter()
    t_global = t_local = n_global = n_local = 0
    for step, mu in enumerate(wt.linear_extension()):
        left, right = seqs[mu]
        stab = kb.correct(alg, grad, kb.stable_envelope(alg, grad, left, right, step), quiet,
                          'stable envelope')
        if brane is None:
            brane = stab
            continue
        src = kb.cone_source(grad, stab, left)
        t1 = time.time()
        g = kb.ext_generator(alg, grad, src, brane, quiet)
        t2 = time.time()
        low = min(src.h(a) for a in range(len(src.summands)))
        seed = defaultdict(dict)
        for (a, b), x in g.items():
            if src.h(a) == low:
                seed[a][b] = x
        f = local_map(alg, grad, src, brane, seed, reduce, stat)
        t_global, t_local = t_global + t2 - t1, t_local + time.time() - t2
        n_global, n_local = n_global + len(g), n_local + len(f)
        brane = kb.cone(src, brane, f)
        if kb.square(alg, brane):
            sys.exit('the cone at step %d does not square to zero' % step)
    print('%s%d w%d: %d summands, every cone squares to zero; maps between the envelopes: '
          '%d components locally (%.1f s), %d globally (%.1f s); all %.0f s' %
          (letter, rank, k, len(brane.summands), n_local, t_local, n_global, t_global,
           time.time() - t0))
    print('  ' + ', '.join('%s: %d' % kv for kv in sorted(stat.items())))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('type')
    ap.add_argument('rank', type=int)
    ap.add_argument('weight', type=int)
    ap.add_argument('state', help='the cup state, e.g. "W2 V2 V1 V3 V2 W2"')
    ap.add_argument('mode', nargs='?', choices=('reduce', 'plain'), default='reduce',
                    help='make the solutions small (the default), or leave them')
    args = ap.parse_args()
    run(args.type, args.rank, args.weight, args.state, args.mode == 'reduce')
