#!/usr/bin/env python3
"""The cube of a standard module as a certificate for Lean (`KLRW/FreeStrand/Cube.lean`,
`KLRW/FreeStrand/CubeResolution.lean`).

A state whose blocks are minuscule words has a projective resolution with one summand for each
set of its black strands (`KLRWObject.cubeStates`).  A complex with these summands is a
resolution as soon as its differential squares to zero, lowers the position in the list, and has
prescribed leading components (`KLRW.standardModuleResolution`).  No witness of exactness is
needed.

This script takes the differential from the reference construction: the stable envelope of a
weight, with its corrections (`scripts/klrw_brane.py`, after `standard_ebranes` of
`klrw_project`).  The cube is its mirror image:

* the strands are read from the right, and the two red strands change places.  The stable
  envelope of the sequences `left`, `right` becomes the cube of the state
  `R rev(right) L left`;
* a diagram gets the sign `(-1)^n` for its `n` crossings of two black strands of equal colour
  (the reflection is an isomorphism onto the algebra with the red labels exchanged and the
  parameter `r` replaced by `-r`);
* the summands are listed in the order of the iterated cone (the strands are bound in the order
  `left[-1], ..., left[0], right[0], ..., right[-1]`), and their signs are chosen so that the
  leading components have the coefficient `1`.

So the stable envelopes of the case of the cup state `W_k ... W_k*` give cubes for the Lean
structure with the red strands `W_k*`, `W_k`.  Before it writes, the script checks with the
reference normalizer that the result squares to zero, lowers the rank and has single diagrams as
leading components.  Nothing here is trusted: Lean checks the file.

    python3 scripts/klrw_cube.py A 3 2 "W2 V2 V1 V3 V2 W2" --weight 5 --out cube.json
    python3 scripts/klrw_cube.py A 3 2 "W2 V2 V1 V3 V2 W2" --list

With `--blocks`, the script writes two smaller certificates instead: the cubes of the two blocks
of the state, each with the strands of the other block bound (`OUT_last.json` for the block of
the second red strand, `OUT_first.json` for the block of the first).  The cube of the state is
their product (`KLRW.Certificate.RawCertificate.cubeProduct`), which Lean forms and checks.  The
cubes of the blocks are generated one vertex at a time (`scripts/klrw_block_cube.py`), not by
the correction of the whole envelope.

    python3 scripts/klrw_cube.py A 3 2 "W2 V2 V1 V3 V2 W2" --weight 2 --blocks --out cube
"""
import argparse
import itertools
import sys

import klrw_block_cube as kbc
import klrw_brane as kb
import klrw_complex as kc


def mirror_state(st):
    """The state read from the right, with the two red strands exchanged."""
    return tuple(('r', 1 - s[1]) if s[0] == 'r' else s for s in reversed(st))


def mirror_word(st, ops):
    """The reflection of the time-order word `ops` from `st`, and its sign."""
    n, sign, cur, out = len(st), 1, list(st), []
    for op in ops:
        if op[0] == 'd':
            out.append(('d', n - 1 - op[1]))
            continue
        k = op[1]
        if cur[k][0] == 'b' and cur[k] == cur[k + 1]:
            sign = -sign
        cur[k], cur[k + 1] = cur[k + 1], cur[k]
        out.append(('c', n - 2 - k))
    return tuple(out), sign


def cone_rank(ind, nl):
    """The position of the vertex `ind` of a stable envelope in the iterated cone."""
    digits = list(ind[:nl][::-1]) + list(ind[nl:])
    return int(''.join(map(str, digits)) or '0', 2)


def leading_target(rank):
    """The rank of the vertex with the least significant digit of `rank` cleared."""
    return rank & (rank - 1)


def cube(wt, left, right, tag):
    """The mirror image of the corrected stable envelope of `left`, `right`, in the order of the
    iterated cone, with leading coefficients `1`."""
    red_labels = [wt.k, wt.dual]
    grad, alg = kb.Multigrading(wt, red_labels), kb.Algebra(wt, red_labels)
    env = kb.correct(alg, grad, kb.stable_envelope(alg, grad, left, right, tag),
                     lambda *a: None, 'stable envelope')
    return reflect(wt, env, len(left) + len(right), len(left))


def block_cube(wt, left, right, side, tag):
    """The cube of one block of the state of `left`, `right` (`side`: `'L'` or `'R'`), with the
    strands of the other block not moved, before the reflection: a complex with its summands in
    the order of `itertools.product`."""
    red_labels = [wt.k, wt.dual]
    grad, alg = kb.Multigrading(wt, red_labels), kb.Algebra(wt, red_labels)
    nl = len(left)
    if side == 'L':
        blk = kbc.BlockCube(alg, grad, wt, list(left), [])
    else:
        blk = kbc.BlockCube(alg, grad, wt, [], list(right))
    inds = list(itertools.product((0, 1), repeat=blk.m))
    index = {ind: a for a, ind in enumerate(inds)}
    env = kb.Complex()
    for ind in inds:
        st = blk.state(ind)
        if side == 'L':
            st = st[:-1] + tuple(('b', c) for c in right) + st[-1:]
        else:
            st = tuple(('b', c) for c in reversed(left)) + st
        env.add(st, sum(ind), blk.shift(ind), tag)
    for ind in inds:
        for tgt, x in blk.outgoing(ind):
            env.comps[(index[ind], index[tgt])] = x if side == 'L' else kbc.moved(x, nl)
    return env


def reflect(wt, env, n, nl):
    """The mirror image of the complex `env` on the vertices of a cube of `n` strands, the first
    `nl` of them in a left block: in the order of the iterated cone, with leading coefficients
    `1`, for the algebra with the red labels exchanged."""
    inds = list(itertools.product((0, 1), repeat=n))
    rank = [cone_rank(ind, nl) for ind in inds]
    assert sorted(rank) == list(range(len(inds)))
    at = {r: a for a, r in enumerate(rank)}
    alg2 = kb.Algebra(wt, [wt.dual, wt.k])
    cx = kb.Complex()
    for r in range(len(inds)):
        st, h, sh, tg = env.summands[at[r]]
        cx.add(mirror_state(st), h, sh, tg)
    for (a, b), x in env.comps.items():
        y = {}
        for ops, v in x.items():
            word, sign = mirror_word(env.state(a), ops)
            y[word] = y.get(word, 0) + sign * v
        y = alg2.element(alg2.one, cx.state(rank[a]), y)
        if y:
            cx.comps[(rank[a], rank[b])] = y
    eps = [1] * len(inds)
    for r in range(1, len(inds)):
        lead = cx.comps.get((r, leading_target(r)), {})
        if len(lead) != 1 or abs(next(iter(lead.values()))) != 1:
            raise kb.BraneError('the leading component of the vertex %d is not a diagram' % r)
        eps[r] = eps[leading_target(r)] * next(iter(lead.values()))
    cx.comps = {(a, b): {ops: eps[a] * eps[b] * v for ops, v in x.items()}
                for (a, b), x in cx.comps.items()}
    if any(b >= a for a, b in cx.comps):
        raise kb.BraneError('the differential does not lower the rank')
    if kb.square(alg2, cx):
        raise kb.BraneError('the reflected differential does not square to zero')
    return cx


def export(case, reds, cx):
    """The cube in the format of the exports (`scripts/klrw_complex.py`), at the parameters 1."""
    return {
        'source': 'scripts/klrw_cube.py (mirror image of a corrected stable envelope, in the '
                  'order of the iterated cone)',
        'case': case,
        'conventions': kc.CONVENTIONS,
        'summands': [{'id': i, 'type': tag, 'h': h, 'state': kc.state_str(reds, st),
                      'offset': -sh[0] - h, 'idempotent': [kc.term_json(reds, st, (), 1)]}
                     for i, (st, h, sh, tag) in enumerate(cx.summands)],
        'differential': [{'src': a, 'tgt': b,
                          'element': [kc.term_json(reds, cx.state(a), ops, c)
                                      for ops, c in sorted(x.items())]}
                         for (a, b), x in sorted(cx.comps.items())],
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('type')
    ap.add_argument('rank', type=int)
    ap.add_argument('minuscule', type=int, help='the number k of the minuscule weight')
    ap.add_argument('state', help='the cup state of the reference case, "W2 V2 V1 V3 V2 W2"')
    ap.add_argument('--list', action='store_true', help='list the weights and their states')
    ap.add_argument('--weight', type=int, help='the number of the weight in this list')
    ap.add_argument('--out', help='the JSON file to write')
    ap.add_argument('--blocks', action='store_true',
                    help='write the cubes of the two blocks, OUT_last.json and OUT_first.json')
    args = ap.parse_args()
    try:
        wt, seq = kb.cup_data(args.type, args.rank, args.minuscule, args.state.split())
        seqs = kb.sequences(wt, seq)
        order = list(wt.linear_extension())
        reds = ['W%d' % wt.dual, 'W%d' % wt.k]
        if args.list or args.weight is None:
            for step, mu in enumerate(order):
                left, right = seqs[mu]
                base = ([('r', 0)] + [('b', c) for c in reversed(right)] + [('r', 1)] +
                        [('b', c) for c in left])
                print('weight %d: %s' % (step, kc.state_str(reds, base)))
            return
        if args.out is None:
            sys.exit('--out is required with --weight')
        left, right = seqs[order[args.weight]]
        if args.blocks:
            parts = [('last', reflect(wt, block_cube(wt, left, right, 'L', args.weight),
                                      len(left), len(left))),
                     ('first', reflect(wt, block_cube(wt, left, right, 'R', args.weight),
                                       len(right), 0))]
        else:
            parts = [(None, cube(wt, left, right, args.weight))]
    except (kb.BraneError, kbc.NoSolution) as err:
        sys.exit('klrw_cube: %s' % err)
    case = '%s%d_w%d weight %d, reflected' % (args.type, args.rank, args.minuscule, args.weight)
    for name, cx in parts:
        out = args.out if name is None else '%s_%s.json' % (args.out, name)
        what = 'cube' if name is None else 'cube of the %s block' % name
        kc.write_json(out, export(case if name is None else '%s, %s block' % (case, name),
                                  reds, cx))
        print('%s: the %s of %s, %d summands, %d components' %
              (out, what, kc.state_str(reds, cx.state(0)), len(cx.summands), len(cx.comps)))


if __name__ == '__main__':
    main()
