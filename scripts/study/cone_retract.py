#!/usr/bin/env python3
"""The minimal complex as a retract of the cone of cubes (docs/plan-type-e.md, §11.12).

The cone of cubes `T` of a cup state (`scripts/klrw_cone.py`) is a projective resolution of the
cup module, but not the minimal one.  The minimal complex `M` (the linear strand of
`scripts/klrw_complex.py` at the first state of the cone) is a retract of it: there are chain
maps `f : M -> T` and `g : T -> M` over the identity of the cup module with `f ; g = 1`.  This
script computes them one summand at a time, each from a linear system over the integers, and
checks

* that `f` and `g` are chain maps,
* that `f ; g` is the identity of `M` (not imposed: it holds for every choice of the lifts),
* that `g ; f` is the identity at the first summand of `T`.

A complex with these maps into a resolution is a resolution of the same module, so the maps
are a witness that `M` is exact which names no state other than those of the two complexes.

    python3 scripts/study/cone_retract.py A 3 2 "W2 V2 V1 V3 V2 W2"

With `--out DIR` the script writes `DIR/cone.json` (the cone, as `scripts/klrw_cone.py` writes
it), `DIR/minimal.json` (the minimal complex, in the format of `scripts/klrw_complex.py`) and
`DIR/maps.json`: the components of `f` (from a summand of the minimal complex to a summand of
the cone) and of `g` (the other way), each `{"src", "tgt", "element"}` with the element in
the format of the components of a differential.
"""
import argparse
import os
import sys
import time
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_brane as kb  # noqa: E402
import klrw_complex as kc  # noqa: E402
import klrw_cone as kn  # noqa: E402
import local_cone as lc  # noqa: E402

hm = kb.hm


class Summed:
    """A complex of summands `A g_a` at states, with the degree shifts of its summands: a
    component `a -> b` is an element of degree `shift[a] - shift[b]`."""

    def __init__(self, halg, states, hs, comps, idems):
        self.states, self.hs, self.comps, self.idems = states, hs, comps, idems
        self.out = defaultdict(list)
        for (a, b), x in comps.items():
            self.out[a].append((b, x))
        self.level = defaultdict(list)
        for a, h in enumerate(hs):
            self.level[h].append(a)
        self.shift = {0: 0}
        todo = True
        while todo:
            todo = False
            for (a, b), x in comps.items():
                degs = {word_degree(halg, states[a], ops) for ops in x}
                if len(degs) != 1:
                    sys.exit('a component is not homogeneous')
                d = degs.pop()
                if a in self.shift and b in self.shift:
                    if self.shift[a] != self.shift[b] + d:
                        sys.exit('the degrees of the components do not fit')
                elif b in self.shift:
                    self.shift[a], todo = self.shift[b] + d, True
                elif a in self.shift:
                    self.shift[b], todo = self.shift[a] - d, True


def word_degree(halg, st, ops):
    deg = 0
    for kind, k in ops:
        if kind == 'd':
            deg += 2
        else:
            deg += halg.cross_degree(st, k)
            st = hm.cross_state(st, k)
    return deg


def lift(alg, halg, src, tgt, seed, stat):
    """The chain map `src -> tgt` that extends `seed` in degree 0, one summand at a time:
    `{(a, b): element}` with `sum_b f_ab ; d_bc = sum_a' d_aa' ; f_a'c`."""
    f = {}
    for a in sorted(range(len(src.states)), key=lambda a: src.hs[a]):
        st = src.states[a]
        if src.hs[a] == 0:
            f[a] = {b: dict(x) for b, x in seed.get(a, {}).items()}
            continue
        rhs = defaultdict(lambda: defaultdict(int))
        for a2, x in src.out[a]:
            for b, y in f[a2].items():
                alg.mul(alg.one, st, x, y, rhs[b])
        flat = {(c, o): v for c, z in rhs.items() for o, v in z.items() if v}
        f[a] = {}
        if not flat:
            continue
        cands, columns = [], []
        for b in tgt.level[src.hs[a]]:
            deg = src.shift[a] - tgt.shift[b]
            for ops in kc.basis_of_degree(halg, st, tgt.states[b], deg):
                x = alg.nf(alg.one, st, ops)
                if tgt.idems[b] is not None:
                    x = alg.mul(alg.one, st, x, tgt.idems[b])
                col = defaultdict(int)
                for c, y in tgt.out[b]:
                    for o, v in alg.mul(alg.one, st, x, y).items():
                        col[(c, o)] += v
                col = {key: v for key, v in col.items() if v}
                if x and col:
                    cands.append((b, x))
                    columns.append(col)
        sol = lc.solve(columns, dict(flat), True) if columns else None
        if sol is None:
            sys.exit('no lift at the summand %d of degree %d' % (a, src.hs[a]))
        stat['largest system'] = max(stat['largest system'], len(columns))
        acc = defaultdict(lambda: defaultdict(int))
        for k, v in sol.items():
            stat['coefficient %d' % abs(v)] += 1
            for o, c in cands[k][1].items():
                acc[cands[k][0]][o] += v * c
        for b, x in acc.items():
            x = {o: v for o, v in x.items() if v}
            if src.idems[a] is not None:
                x = alg.mul(alg.one, st, src.idems[a], x)
            if x:
                f[a][b] = x
    return {(a, b): x for a, z in f.items() for b, x in z.items() if x}


def compose(alg, src, f, g):
    """`f ; g` for two families of components, the first from the summands of `src`."""
    gout = defaultdict(list)
    for (b, c), y in g.items():
        gout[b].append((c, y))
    acc = defaultdict(lambda: defaultdict(int))
    for (a, b), x in f.items():
        for c, y in gout[b]:
            alg.mul(alg.one, src.states[a], x, y, acc[(a, c)])
    return {k: {o: v for o, v in x.items() if v} for k, x in acc.items()
            if any(x.values())}


def difference(x, y):
    keys = set(x) | set(y)
    out = {}
    for k in keys:
        z = defaultdict(int, x.get(k, {}))
        for o, v in y.get(k, {}).items():
            z[o] -= v
        z = {o: v for o, v in z.items() if v}
        if z:
            out[k] = z
    return out


def retract(letter, rank, k, tokens, log=print):
    """The cone `T`, the minimal complex `M` and the maps `f : M -> T`, `g : T -> M`."""
    wt, seq = kb.cup_data(letter, rank, k, tokens)
    cone = kn.Cone(wt, seq, lambda msg: None)
    cone.check()
    alg, cx = cone.alg, cone.cx
    reds = ['W%d' % wt.dual, 'W%d' % wt.k]
    x0 = cx.state(0)
    halg = hm.Algebra(None, case='%s%d_w%d' % (letter, rank, k), state=kc.state_str(reds, x0))
    summands, comps, sm = kc.linear_strand(halg, x0, lambda msg: None)
    one = {(): 1}
    idems = [None if (a == 0 or kc.normal_form(halg, sm.g[st]) == one)
             else kc.normal_form(halg, sm.g[st]) for a, (st, _) in enumerate(summands)]
    small = Summed(halg, [st for st, _ in summands], [h for _, h in summands], comps, idems)
    n = len(cx.summands)
    big = Summed(halg, [cx.state(a) for a in range(n)], [cx.h(a) for a in range(n)],
                 cx.comps, [None] * n)
    stat = defaultdict(int)
    f = lift(alg, halg, small, big, {0: {0: one}}, stat)
    g = lift(alg, halg, big, small, {0: {0: one}}, stat)
    log('%s%d w%d: cone of %d summands, minimal complex of %d summands (%d with an idempotent)'
        % (letter, rank, k, n, len(summands), sum(1 for e in idems if e is not None)))
    log('  f: %d components, g: %d components; %s' % (
        len(f), len(g), ', '.join('%s: %d' % kv for kv in sorted(stat.items()))))
    return Retraction(alg, small, big, f, g, cone, (summands, comps, sm), reds)


class Retraction:
    """The two complexes and the maps between them."""

    def __init__(self, alg, small, big, f, g, cone, strand, reds):
        self.alg, self.small, self.big, self.f, self.g = alg, small, big, f, g
        self.cone, self.strand, self.reds = cone, strand, reds

    def maps_json(self, case):
        def entries(m, src):
            return [{'src': a, 'tgt': b,
                     'element': [kc.term_json(self.reds, src.states[a], ops, c)
                                 for ops, c in sorted(x.items())]}
                    for (a, b), x in sorted(m.items())]
        return {'source': 'scripts/study/cone_retract.py', 'case': case,
                'conventions': kc.CONVENTIONS,
                'f': entries(self.f, self.small), 'g': entries(self.g, self.big)}

    def write(self, folder, case):
        os.makedirs(folder, exist_ok=True)
        summands, comps, sm = self.strand
        kc.write_json(os.path.join(folder, 'cone.json'),
                      kn.export(case + ', cone of cubes', self.reds, self.cone))
        kc.write_json(os.path.join(folder, 'minimal.json'),
                      kc.export_json(case, self.reds, summands, comps, sm))
        kc.write_json(os.path.join(folder, 'maps.json'), self.maps_json(case))


def check(alg, small, big, f, g, log=print):
    ok = True
    for name, src, tgt, m in (('f', small, big, f), ('g', big, small, g)):
        bad = difference(compose(alg, src, m, tgt.comps), compose(alg, src, src.comps, m))
        log('  %s is a chain map: %s' % (name, not bad))
        ok = ok and not bad
    ident = {(a, a): (e if e is not None else {(): 1}) for a, e in enumerate(small.idems)}
    bad = difference(compose(alg, small, f, g), ident)
    log('  f ; g is the identity of the minimal complex: %s' % (not bad))
    ok = ok and not bad
    back = compose(alg, big, g, f)
    first = back.get((0, 0)) == {(): 1}
    log('  g ; f is the identity at the first summand of the cone: %s' % first)
    log('  g ; f differs from the identity of the cone at %d pairs of summands' %
        len(difference(back, {(a, a): {(): 1} for a in range(len(big.states))})))
    return ok and first


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('type')
    ap.add_argument('rank', type=int)
    ap.add_argument('minuscule', type=int, help='the number k of the minuscule weight')
    ap.add_argument('state', help='the cup state of the reference case, "W2 V2 V1 V3 V2 W2"')
    ap.add_argument('--out', help='a folder for cone.json, minimal.json and maps.json')
    args = ap.parse_args()
    t0 = time.time()
    r = retract(args.type, args.rank, args.minuscule, args.state.split())
    ok = check(r.alg, r.small, r.big, r.f, r.g)
    print('  %s (%.1f s)' % ('all checks passed' if ok else 'A CHECK FAILED', time.time() - t0))
    if ok and args.out:
        r.write(args.out, '%s%d_w%d' % (args.type, args.rank, args.minuscule))
        print('  wrote %s' % args.out)
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
