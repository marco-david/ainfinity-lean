#!/usr/bin/env python3
"""Study: is the brane of `scripts/klrw_brane.py` (the iterated cone of stable envelopes of the
reference construction) an iterated cone in the sense of `KLRW/Exactness/ConeResolution.lean`
and `KLRW/FreeStrand/Cube.lean`?

The cube of a standard module (`KLRWObject.cubeStates`) is built by the short exact sequences
that bind one strand: the last strand of the last block first.  Its mirror image (strands in the
opposite order, the two red strands exchanged) has the states of the stable envelope
`stable_envelope(left, right)`: the strand `i` of the index `ind` is pulled across its red strand
if and only if `ind[i] = 1`.  In the coordinates of the stable envelope the strands are bound in
the order `left[-1], ..., left[0], right[0], ..., right[-1]`, so the rank of a vertex in the
iterated cone is the binary number with these digits, the first the most significant.

For every stable envelope of a case this script reports

* whether the corrected differential is triangular for this rank (every component lowers it);
* whether the leading components of the cones (from a vertex to the vertex with its least
  significant digit cleared) are those of the uncorrected differential, a single braid with a
  sign;
* how many components are edges of the cube, how many are not, and how many edges were
  corrected;

and for the cones over the weights: the components of each connecting map from the lowest vertex
of the new stable envelope into the stable envelopes one step lower (they must go to lowest
vertices and be single braids with a sign), and whether a connecting map has components into a
stable envelope of the same height.

Nothing here is trusted.  Usage:

    python3 scripts/study/cube_envelope.py A 3 2 "W2 V2 V1 V3 V2 W2"
"""
import argparse
import itertools
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import klrw_brane as kb  # noqa: E402


def cone_rank(ind, nl):
    """The rank of the vertex `ind` in the iterated cone (see the module docstring)."""
    digits = list(ind[:nl][::-1]) + list(ind[nl:])
    return int(''.join(map(str, digits)), 2)


def leading_target(ind, nl):
    """The vertex with the least significant digit of `ind` cleared, or `None` for zero."""
    order = list(range(nl - 1, -1, -1)) + list(range(nl, len(ind)))
    for i in reversed(order):
        if ind[i]:
            return ind[:i] + (0,) + ind[i + 1:]
    return None


def analyse_envelope(alg, grad, left, right, log):
    """The report for one stable envelope; returns the corrected complex."""
    n, nl = len(left) + len(right), len(left)
    inds = list(itertools.product((0, 1), repeat=n))
    index = {ind: a for a, ind in enumerate(inds)}
    cx0 = kb.stable_envelope(alg, grad, left, right, 0)
    d0 = {k: dict(v) for k, v in cx0.comps.items()}
    rounds = []
    cx = kb.correct(alg, grad, cx0, rounds.append, 'stable envelope')
    rank = [cone_rank(ind, nl) for ind in inds]
    comps = {k: v for k, v in cx.comps.items() if v}
    not_triangular = [(a, b) for (a, b) in comps if rank[b] >= rank[a]]
    edges = [(a, b) for (a, b) in comps
             if all(y <= x for x, y in zip(inds[a], inds[b]))]
    corrected = [k for k in edges if comps[k] != d0.get(k)]
    leading_changed = []
    for ind in inds:
        tgt = leading_target(ind, nl)
        if tgt is not None:
            k = (index[ind], index[tgt])
            if comps.get(k) != d0.get(k) or len(d0[k]) != 1:
                leading_changed.append(k)
    log('  %d vertices, %d components: %d edges (%d corrected), %d not edges; '
        '%d correction rounds' % (len(inds), len(comps), len(edges), len(corrected),
                                  len(comps) - len(edges), sum('correcting' in r for r in rounds)))
    log('  triangular for the cone rank: %s; leading components unchanged: %s' %
        ('yes' if not not_triangular else 'NO (%d components)' % len(not_triangular),
         'yes' if not leading_changed else 'NO (%d)' % len(leading_changed)))
    return cx, len(not_triangular), len(leading_changed)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('type')
    ap.add_argument('rank', type=int)
    ap.add_argument('weight', type=int)
    ap.add_argument('state', help='the cup state, e.g. "W2 V2 V1 V3 V2 W2"')
    ap.add_argument('--no-cones', action='store_true', help='only the stable envelopes')
    args = ap.parse_args()
    tokens = args.state.split()
    wt, seq = kb.cup_data(args.type, args.rank, args.weight, tokens)
    red_labels = [wt.k, wt.dual]
    grad = kb.Multigrading(wt, red_labels)
    alg = kb.Algebra(wt, red_labels)
    seqs = kb.sequences(wt, seq)
    brane, owner, bad = None, [], [0, 0, 0, 0]
    for step, mu in enumerate(wt.linear_extension()):
        left, right = seqs[mu]
        print('weight %d: left %s, right %s' % (step, ''.join(map(str, left)) or '-',
                                                 ''.join(map(str, right)) or '-'))
        stab, nt, lc = analyse_envelope(alg, grad, left, right, print)
        bad[0] += nt
        bad[1] += lc
        if args.no_cones:
            continue
        if brane is None:
            brane, owner = stab, [(step, len(left), a) for a in range(len(stab.summands))]
            continue
        deg = [0] * grad.size
        for j in range(len(left)):
            for i in range(j):
                deg = kb.vadd(deg, kb.crossing_grading(grad, left[i], left[j]))
        for i in range(len(left)):
            deg = kb.vadd(deg, kb.crossing_grading(grad, left[i], 'L'))
        src = kb.shifted(stab, len(left) - 1, tuple(-v for v in deg))
        f = kb.ext_generator(alg, grad, src, brane, lambda *a: None)
        same_height = sorted({owner[b][0] for (a, b), x in f.items()
                              if x and owner[b][1] == len(left)})
        lowest = {b: x for (a, b), x in f.items() if a == 0 and x}
        below = {b: x for b, x in lowest.items() if owner[b][1] == len(left) - 1}
        desc = ', '.join('weight %d vertex %d: %d term%s' % (
            owner[b][0], owner[b][2], len(x), '' if len(x) == 1 else 's')
            for b, x in sorted(below.items()))
        print('  cone: %d components; from the lowest vertex into the height below: %s; into '
              'lower heights: %d' % (sum(1 for x in f.values() if x), desc or 'nothing',
                                     len(lowest) - len(below)))
        if same_height:
            bad[2] += 1
            print('  components into stable envelopes of the same height: weights %s' %
                  same_height)
        if any(owner[b][2] != 0 or len(x) != 1 or abs(next(iter(x.values()))) != 1
               for b, x in below.items()):
            bad[3] += 1
        # `cone` lists, in each degree, the summands of the source before those of the target
        new_owner = {}
        cx = kb.cone(src, brane, f)
        hs = sorted({src.h(a) + 1 for a in range(len(src.summands))} |
                    {brane.h(b) for b in range(len(brane.summands))})
        pos = 0
        for h in hs:
            for a in range(len(src.summands)):
                if src.h(a) + 1 == h:
                    new_owner[pos] = (step, len(left), a)
                    pos += 1
            for b in range(len(brane.summands)):
                if brane.h(b) == h:
                    new_owner[pos] = owner[b]
                    pos += 1
        brane, owner = cx, [new_owner[i] for i in range(pos)]
    print('summary: %d components not triangular, %d leading components changed, %d cones with '
          'components into the same height, %d cones whose lowest components into the height '
          'below are not single braids' % tuple(bad))


if __name__ == '__main__':
    main()
