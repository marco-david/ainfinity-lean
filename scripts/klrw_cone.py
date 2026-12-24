#!/usr/bin/env python3
"""The cone of cubes of a cup state as a certificate for Lean (`KLRW/FreeStrand/NamedCone.lean`).

The resolution of the cup module is glued from the cubes of the standard modules, one for each
weight of the minuscule representation (docs/plan-type-e.md, §11.8 and §11.11).  This script
writes the glued complex with all its components, in the conventions of Lean:

* the summands are the cubes one after the other, by the degree of their standard module (the
  number of black strands after the second red strand of the first state of the cube), each
  cube in the order of `KLRWObject.cubeStates`, as `scripts/klrw_cube.py` writes it;
* the components inside a cube are those of the cube;
* the component from the first summand of a cube to the first summand of a cube of the degree
  below is the element `KLRW.moveElt` of the differential of the complex of standard modules:
  the diagram in which a strand of the last block moves to the left of the red strand, followed
  by far crossings, with the sign `KLRWObject.moveSign`;
* a cube has no components to the cubes of its own degree;
* all other components between the cubes are found one summand at a time, in the order of the
  degree, from `d ; d = 0`: a linear system for each summand, solved over the integers and made
  small with the kernel (`scripts/study/local_cone.py`, docs/plan-type-e.md §11.10).

The cubes are the mirror images of the corrected stable envelopes (`scripts/klrw_cube.py`), so
the Lean structure has the red strands `W_k*`, `W_k`.  Before it writes, the script checks with
the reference normalizer that the complex squares to zero and lowers the position.  Nothing here
is trusted: Lean checks the file.

    python3 scripts/klrw_cone.py A 2 1 "W1 V1 V2 W2" --out cone.json
    python3 scripts/klrw_cone.py A 3 2 "W2 V2 V1 V3 V2 W2" --out cone.json
"""
import argparse
import os
import sys
import time
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'study'))
import klrw_brane as kb  # noqa: E402
import klrw_complex as kc  # noqa: E402
import klrw_cube as kq  # noqa: E402
import local_cone as lc  # noqa: E402


def last_red(st):
    return max(p for p, s in enumerate(st) if s[0] == 'r')


def is_far(wt, x, y):
    """Two black strands of different colours that are not joined in the diagram."""
    return x[0] == 'b' and y[0] == 'b' and x != y and y[1] not in wt.nbrs[x[1]]


def far_word(wt, src, tgt):
    """A word of far crossings from `src` to `tgt`, or `None`: from the right to the left, the
    last strand of the right kind moves to its place
    (`KLRWObject.IsBlockMinuscule.exists_isFarReachable_forall_le`)."""
    cur, word = list(src), []
    for p in range(len(cur) - 1, -1, -1):
        if cur[p] == tgt[p]:
            continue
        qs = [q for q in range(p) if cur[q] == tgt[p]]
        if not qs or cur[p][0] == 'r' or tgt[p][0] == 'r':
            return None
        for k in range(qs[-1], p):
            if not is_far(wt, cur[k], cur[k + 1]):
                return None
            cur[k], cur[k + 1] = cur[k + 1], cur[k]
            word.append(('c', k))
    return tuple(word)


def move_terms(wt, st):
    """The terms of `KLRW.moveElt` from the state `st`: for each colour with a strand of the
    last block that is far from all strands to its right, the sign, the state after the strand
    has moved to the left of the red strand, and the word of this move."""
    a, out = last_red(st), []
    for q in range(a + 1, len(st)):
        if all(is_far(wt, st[q], st[r]) for r in range(q + 1, len(st))):
            smaller = sum(1 for p in range(a + 1, len(st)) if st[p][1] < st[q][1])
            moved = st[:a] + (st[q],) + st[a:q] + st[q + 1:]
            out.append(((-1) ** smaller, moved, tuple(('c', k) for k in range(q - 1, a - 1, -1))))
    return out


def move_elt(wt, alg, src, tgt):
    """`KLRW.moveElt` from `src` to `tgt` as a component of a certificate: `{word: sign}` in
    normal form, empty if no strand of `src` moves into the far class of `tgt`."""
    elt = {}
    for sign, moved, word in move_terms(wt, src):
        far = far_word(wt, moved, tgt)
        if far is not None:
            elt[word + far] = sign
    return alg.element(alg.one, src, elt)


class Cone:
    """The glued complex, block by block."""

    def __init__(self, wt, seq, log):
        self.wt, self.log = wt, log
        reds = [wt.dual, wt.k]
        self.alg, self.grad = kb.Algebra(wt, reds), kb.Multigrading(wt, reds)
        self.cx = kb.Complex()
        self.blocks = []  # (first summand, number of summands, degree, first state)
        self.stat = defaultdict(int)
        seqs = kb.sequences(wt, seq)
        cubes = []
        for tag, mu in enumerate(wt.linear_extension()):
            left, right = seqs[mu]
            cubes.append((len(left), tag, kq.cube(wt, left, right, tag)))
        for level in sorted({c[0] for c in cubes}):
            new = [self.attach(cube, level, tag) for lv, tag, cube in cubes if lv == level]
            for cube, shift, comps, tag in new:
                self.add(cube, level, shift, comps, tag)

    def lower_out(self):
        out = defaultdict(list)
        for (a, b), x in self.cx.comps.items():
            out[a].append((b, x))
        return out

    def attach(self, cube, level, tag):
        """The components from the summands of `cube` to the complex so far, by the position in
        the cube and the target; and the shift of the first summand of the cube."""
        alg, grad, cx = self.alg, self.grad, self.cx
        first = cube.state(0)
        if not self.blocks:
            return cube, cube.shift(0), {}, tag
        tout, tinc = self.lower_out(), cx.incoming()
        base, f = None, {0: {}}
        for lo, _, lv, st in self.blocks:
            x = move_elt(self.wt, alg, first, st) if lv == level - 1 else {}
            if x:
                f[0][lo] = x
                deg = grad.ops(first, next(iter(x)))
                shift = kb.vsub(cx.shift(lo), deg)
                assert base in (None, shift), 'the leading components are not homogeneous'
                base = shift
        if base is None:
            raise kb.BraneError('the cube of %s has no component to the degree below' % (first,))
        cout = cube.outgoing()
        h0 = cube.h(0)
        for a in sorted(range(len(cube.summands)), key=cube.h):
            st = cube.state(a)
            sh = kb.vadd(base, kb.vsub(cube.shift(a), cube.shift(0)))
            rhs = defaultdict(lambda: defaultdict(int))
            for a2, x in cout[a]:
                for b, y in f[a2].items():
                    alg.mul(alg.one, st, x, y, rhs[b], -1)
            f.setdefault(a, {})
            for b, x in f[a].items():
                for c, y in tout[b]:
                    alg.mul(alg.one, st, x, y, rhs[c], -1)
            flat = {(c, o): v for c, z in rhs.items() for o, v in z.items() if v}
            if not flat:
                continue
            h = level + cube.h(a) - h0
            fixed = set(f[a])
            cands, columns, seen, sol = [], [], set(), None
            frontier = {c for c, _ in flat}
            for attempt in range(6):
                new = {b for c in frontier for b, _ in tinc[c]} - seen
                for b in sorted(new):
                    if cx.h(b) != h - 1 or b in fixed:
                        continue
                    deg = kb.vsub(cx.shift(b), sh)
                    for ops, _ in kb.hom_basis(grad, st, cx.state(b), deg):
                        x = alg.nf(alg.one, st, ops)
                        col = defaultdict(int)
                        for c2, y in tout[b]:
                            for o, v in alg.mul(alg.one, st, x, y).items():
                                col[(c2, o)] += v
                        cands.append((b, x))
                        columns.append({key: v for key, v in col.items() if v})
                seen |= new
                sol = lc.solve(columns, dict(flat), True) if columns else None
                if sol is not None or not new:
                    break
                frontier = {c for col in columns for c, _ in col}
            if sol is None:
                raise kb.BraneError('no components found for the summand %d of the cube of %s'
                                    % (a, first))
            self.stat['second step' if attempt else 'first step'] += 1
            self.stat['largest system'] = max(self.stat['largest system'], len(columns))
            for k, v in sol.items():
                self.stat['coefficient %d' % abs(v)] += 1
                acc = f[a].setdefault(cands[k][0], {})
                for o, c in cands[k][1].items():
                    acc[o] = acc.get(o, 0) + v * c
        comps = {(a, b): {o: v for o, v in x.items() if v} for a, z in f.items()
                 for b, x in z.items()}
        return cube, base, {key: x for key, x in comps.items() if x}, tag

    def add(self, cube, level, shift, comps, tag):
        cx, lo, h0 = self.cx, len(self.cx.summands), cube.h(0)
        for a, (st, h, sh, _) in enumerate(cube.summands):
            cx.add(st, level + h - h0, kb.vadd(shift, kb.vsub(sh, cube.shift(0))), tag)
        for (a, b), x in cube.comps.items():
            cx.comps[(lo + a, lo + b)] = dict(x)
        for (a, b), x in comps.items():
            cx.comps[(lo + a, b)] = x
        self.blocks.append((lo, len(cube.summands), level, cube.state(0)))
        self.log('  cube %d of degree %d at %d: %d summands, %d components to the cubes before'
                 % (tag, level, lo, len(cube.summands), len(comps)))

    def check(self):
        cx = self.cx
        if any(b >= a for a, b in cx.comps):
            raise kb.BraneError('the differential does not lower the position')
        if any(cx.h(a) != cx.h(b) + 1 for a, b in cx.comps):
            raise kb.BraneError('a component does not lower the degree by one')
        if kb.square(self.alg, cx):
            raise kb.BraneError('the glued differential does not square to zero')


def export(case, reds, cone):
    """The glued complex in the format of the exports, with the list of its cubes."""
    data = kq.export(case, reds, cone.cx)
    data['source'] = ('scripts/klrw_cone.py (cubes of the standard modules, glued along the '
                      'complex of standard modules)')
    data['blocks'] = [{'first': lo, 'size': size, 'degree': level,
                       'state': kc.state_str(reds, st)}
                      for lo, size, level, st in cone.blocks]
    return data


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('type')
    ap.add_argument('rank', type=int)
    ap.add_argument('minuscule', type=int, help='the number k of the minuscule weight')
    ap.add_argument('state', help='the cup state of the reference case, "W2 V2 V1 V3 V2 W2"')
    ap.add_argument('--out', help='the JSON file to write')
    args = ap.parse_args()
    t0 = time.time()
    try:
        wt, seq = kb.cup_data(args.type, args.rank, args.minuscule, args.state.split())
        cone = Cone(wt, seq, print)
        cone.check()
    except kb.BraneError as err:
        sys.exit('klrw_cone: %s' % err)
    reds = ['W%d' % wt.dual, 'W%d' % wt.k]
    cx = cone.cx
    between = sum(1 for (a, b) in cx.comps
                  if not any(lo <= a < lo + n and lo <= b < lo + n for lo, n, _, _ in cone.blocks))
    print('%s%d w%d: %d cubes, %d summands, %d components, %d of them between the cubes; '
          'squares to zero, lowers the position (%.1f s)' %
          (args.type, args.rank, args.minuscule, len(cone.blocks), len(cx.summands),
           len(cx.comps), between, time.time() - t0))
    print('  ' + ', '.join('%s: %d' % kv for kv in sorted(cone.stat.items())))
    if args.out:
        case = '%s%d, w%d, cone of cubes' % (args.type, args.rank, args.minuscule)
        kc.write_json(args.out, export(case, reds, cone))
        print('wrote %s' % args.out)


if __name__ == '__main__':
    main()
