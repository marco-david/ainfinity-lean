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
here is trusted or used by Lean.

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


def size(x):
    return (sum(abs(v) for v in x.values()), len(x))


def solve(columns, rhs, reduce):
    """An integer solution of `A x = rhs`; with `reduce`, made smaller with the kernel: for
    each kernel vector the multiple that lowers the sum of the absolute values, repeated.  The
    multiples are tried in a fixed order (by absolute value, the negative one first), so that
    the result does not depend on the order of a set."""
    solver = kb.hm.IntSolver(columns)
    x = solver.solve(rhs)
    if x is None or not reduce:
        return x
    x = {j: v for j, v in x.items() if v}
    kernel = solver.kernel()
    for _ in range(20):
        better = False
        for k in kernel:
            best, arg = size(x), None
            quotients = {q for j in k if j in x for q in (x[j] // k[j], -(-x[j] // k[j]))}
            for t in sorted(quotients | {1, -1}, key=lambda t: (abs(t), t)):
                y = dict(x)
                for j, v in k.items():
                    y[j] = y.get(j, 0) - t * v
                y = {j: v for j, v in y.items() if v}
                if t and size(y) < best:
                    best, arg = size(y), y
            if arg is not None:
                x, better = arg, True
        if not better:
            break
    return x


def columns_at(alg, grad, st, deg, tgt, tout, b):
    """The basis elements `x` of degree `deg` from the state `st` to the summand `b` of `tgt`,
    each with the column `x ; d`."""
    for ops, _ in kb.hom_basis(grad, st, tgt.state(b), deg):
        x = alg.nf(alg.one, st, ops)
        col = defaultdict(int)
        for c, y in tout[b]:
            for o, v in alg.mul(alg.one, st, x, y).items():
                col[(c, o)] += v
        yield x, {key: v for key, v in col.items() if v}


def solve_locally(alg, grad, st, shift, tgt, tout, tinc, flat, reduce, stat):
    """A solution `{b: element}` of `f ; d = flat` for a summand with the state `st` and the
    shift `shift`, or `None`: first with the summands `b` that have a component into the
    support of `flat`, then up to five steps further.  The solution depends on the order of the
    unknowns."""
    cands, columns, seen = [], [], set()
    frontier = {c for c, _ in flat}
    for attempt in range(6):
        new = {b for c in frontier for b, _ in tinc[c]} - seen
        for b in sorted(new):
            for x, col in columns_at(alg, grad, st, kb.vsub(tgt.shift(b), shift), tgt, tout, b):
                cands.append((b, x))
                columns.append(col)
        seen |= new
        sol = solve(columns, dict(flat), reduce) if columns else None
        if sol is not None or not new:
            break
        frontier = {c for col in columns for c, _ in col}
    if sol is None:
        return None
    stat['second step' if attempt else 'first step'] += 1
    stat['largest system'] = max(stat['largest system'], len(columns))
    out = {}
    for k, v in sol.items():
        stat['coefficient %d' % abs(v)] += 1
        b, x = cands[k]
        acc = out.setdefault(b, defaultdict(int))
        for o, c in x.items():
            acc[o] += v * c
    return {b: {o: v for o, v in x.items() if v} for b, x in out.items()}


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
