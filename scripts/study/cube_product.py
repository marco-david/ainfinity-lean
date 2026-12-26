#!/usr/bin/env python3
"""Study (docs/plan-type-e.md, §11.8): the cube of a state with two blocks is the product of the
cubes of its blocks.

The stable envelope of the sequences `left`, `right` (`scripts/klrw_brane.py`) has the vertices
`rev(left|0) L (left|1) (right|0) R rev(right|1)`.  The strands of `left` never meet those of
`right`.  So the corrections can be computed for `left` alone and for `right` alone, on `2^|left|`
and `2^|right|` vertices, and the differential

    d(S_L, S_R) = (-1)^|S_R| d_L(S_L) (x) 1 + 1 (x) d_R(S_R)

on the `2^(|left| + |right|)` vertices squares to zero, because diagrams on disjoint strands
commute.  This script builds the product for every weight of a case, checks that it squares to
zero with the reference normalizer (all rows, or `--sample N` rows of each product), and compares
its number of components with the envelope that is corrected as a whole.  The exit status is 1
if an entry of the square is not zero.

    python3 scripts/study/cube_product.py A 3 2 "W2 V2 V1 V3 V2 W2"
    python3 scripts/study/cube_product.py E 6 1 --weights 13 --sample 200 --no-direct

Nothing here is trusted and nothing is written.
"""
import argparse
import itertools
import os
import random
import sys
import time
from collections import defaultdict

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import klrw_brane as kb  # noqa: E402


def quiet(*_):
    """A log that prints nothing."""


def block_cube(alg, grad, left, right):
    """The corrected stable envelope of one block: the components as `{ind: [(ind', element)]}`,
    the states by `ind`, and the number of components."""
    env = kb.correct(alg, grad, kb.stable_envelope(alg, grad, left, right, 0), quiet, 'block')
    inds = list(itertools.product((0, 1), repeat=len(left) + len(right)))
    out = {ind: [] for ind in inds}
    for (a, b), x in env.comps.items():
        out[inds[a]].append((inds[b], x))
    states = {ind: env.state(a) for a, ind in enumerate(inds)}
    return out, states, len(env.comps)


def shifted_word(ops, by):
    """The word `ops` on strands that are `by` positions further right."""
    return tuple((op[0], op[1] + by) for op in ops)


class Product:
    """The product of the cubes of `left` (with the red strand `L`) and of `right` (with `R`)."""

    def __init__(self, alg, grad, left, right):
        self.alg, self.nl = alg, len(left)
        self.out_l, self.st_l, self.count_l = block_cube(alg, grad, left, [])
        self.out_r, self.st_r, self.count_r = block_cube(alg, grad, [], right)
        for comps, bad in ((self.out_l, ('c', self.nl)), (self.out_r, ('c', 0))):
            for lst in comps.values():
                if any(bad in ops for _, x in lst for ops in x):
                    sys.exit('a block word crosses the other red strand')

    def state(self, ind):
        """The state of the vertex `ind`: the left block without `R`, the right without `L`."""
        return self.st_l[ind[:self.nl]][:-1] + self.st_r[ind[self.nl:]][1:]

    def outgoing(self, ind):
        """The components of the product differential from the vertex `ind`."""
        il, ir = ind[:self.nl], ind[self.nl:]
        sign = -1 if sum(ir) % 2 else 1
        out = [(jl + ir, {ops: sign * v for ops, v in x.items()}) for jl, x in self.out_l[il]]
        out += [(il + jr, {shifted_word(ops, self.nl): v for ops, v in x.items()})
                for jr, x in self.out_r[ir]]
        return out

    def square_row(self, ind):
        """The nonzero entries of `d ; d` from the vertex `ind`, and the number of products."""
        acc, prods = defaultdict(lambda: defaultdict(int)), 0
        for mid, x in self.outgoing(ind):
            for tgt, y in self.outgoing(mid):
                self.alg.mul(self.alg.one, self.state(ind), x, y, acc[tgt])
                prods += 1
        return {c: z for c, z in acc.items() if any(z.values())}, prods

    def count(self):
        """The number of components of the product differential."""
        return self.count_l * 2 ** (len(next(iter(self.out_r)))) + \
            self.count_r * 2 ** self.nl


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('type')
    ap.add_argument('rank', type=int)
    ap.add_argument('minuscule', type=int)
    ap.add_argument('state', nargs='?', help='the cup state; default: a chain from the top')
    ap.add_argument('--weights', help='numbers of the weights, "3,13"; default: all')
    ap.add_argument('--sample', type=int, help='check this many random rows of each product')
    ap.add_argument('--no-direct', action='store_true',
                    help='do not correct the whole envelope for the comparison')
    args = ap.parse_args()
    random.seed(0)
    wt0 = kb.MinusculeWeight(args.type, args.rank, args.minuscule)
    tokens = args.state.split() if args.state else (
        ['W%d' % args.minuscule] + ['V%d' % c for c in wt0.chain_down(wt0.top)] +
        ['W%d' % wt0.dual])
    wt, seq = kb.cup_data(args.type, args.rank, args.minuscule, tokens)
    red_labels = [wt.k, wt.dual]
    grad, alg = kb.Multigrading(wt, red_labels), kb.Algebra(wt, red_labels)
    seqs = kb.sequences(wt, seq)
    order = list(wt.linear_extension())
    chosen = [int(s) for s in args.weights.split(',')] if args.weights else range(len(order))
    n, failed = len(seq), False
    for step in chosen:
        left, right = seqs[order[step]]
        t0 = time.time()
        prod = Product(alg, grad, left, right)
        t1 = time.time()
        inds = list(itertools.product((0, 1), repeat=n))
        plain = kb.stable_envelope(alg, grad, left, right, 0)
        if any(prod.state(ind) != plain.state(a) for a, ind in enumerate(inds)):
            sys.exit('weight %d: the states of the product are not those of the envelope' % step)
        rows = inds if args.sample is None else random.sample(inds, min(args.sample, len(inds)))
        bad = prods = 0
        for ind in rows:
            nonzero, k = prod.square_row(ind)
            bad += len(nonzero)
            prods += k
        failed |= bad > 0
        t2 = time.time()
        line = ('weight %d, left %s, right %s: blocks of %d and %d vertices with %d and %d '
                'components (%.1f s); product: %d vertices, %d components, %d edges; d^2: '
                '%d of %d rows, %d products, %d nonzero entries (%.1f s)' %
                (step, ''.join(map(str, left)) or '-', ''.join(map(str, right)) or '-',
                 2 ** len(left), 2 ** len(right), prod.count_l, prod.count_r, t1 - t0,
                 2 ** n, prod.count(), n * 2 ** (n - 1), len(rows), len(inds), prods, bad,
                 t2 - t1))
        if not args.no_direct:
            direct = kb.correct(alg, grad, plain, quiet, 'envelope')
            line += '; corrected as a whole: %d components' % len(direct.comps)
        print(line)
        sys.stdout.flush()
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
