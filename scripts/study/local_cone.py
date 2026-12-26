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
        f[a] = {}
        if not flat:
            continue
        cands, columns, seen = [], [], set()
        frontier = {c for c, _ in flat}
        for attempt in range(6):
            new = {b for c in frontier for b, _ in tinc[c]} - seen
            for b in sorted(new):
                deg = kb.vsub(tgt.shift(b), src.shift(a))
                for ops, _ in kb.hom_basis(grad, st, tgt.state(b), deg):
                    x = alg.nf(alg.one, st, ops)
                    col = defaultdict(int)
                    for c2, y in tout[b]:
                        for o, v in alg.mul(alg.one, st, x, y).items():
                            col[(c2, o)] += v
                    cands.append((b, x))
                    columns.append({key: v for key, v in col.items() if v})
            seen |= new
            sol = solve(columns, dict(flat), reduce) if columns else None
            if sol is not None or not new:
                break
            frontier = {c for col in columns for c, _ in col}
        if sol is None:
            sys.exit('no solution at the summand %d of degree %d' % (a, src.h(a)))
        stat['second step' if attempt else 'first step'] += 1
        stat['largest system'] = max(stat['largest system'], len(columns))
        for k, v in sol.items():
            stat['coefficient %d' % abs(v)] += 1
            acc = f[a].setdefault(cands[k][0], defaultdict(int))
            for o, c in cands[k][1].items():
                acc[o] += v * c
        f[a] = {b: {o: v for o, v in x.items() if v} for b, x in f[a].items()}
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
        deg = [0] * grad.size
        for j in range(len(left)):
            for i in range(j):
                deg = kb.vadd(deg, kb.crossing_grading(grad, left[i], left[j]))
        for i in range(len(left)):
            deg = kb.vadd(deg, kb.crossing_grading(grad, left[i], 'L'))
        src = kb.shifted(stab, len(left) - 1, tuple(-v for v in deg))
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
        assert not kb.square(alg, brane), 'the cone does not square to zero'
    print('%s%d w%d: %d summands, every cone squares to zero; maps between the envelopes: '
          '%d components locally (%.1f s), %d globally (%.1f s); all %.0f s' %
          (letter, rank, k, len(brane.summands), n_local, t_local, n_global, t_global,
           time.time() - t0))
    print('  ' + ', '.join('%s: %d' % kv for kv in sorted(stat.items())))


if __name__ == '__main__':
    if len(sys.argv) < 5:
        sys.exit(__doc__)
    run(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4],
        len(sys.argv) < 6 or sys.argv[5] != 'plain')
