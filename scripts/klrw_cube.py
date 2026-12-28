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

With `--case NAME` (and `--structure`, `--params`, `--imports`), the script writes a case for
Lean in place of `--out`: the module `KLRW/Certificate/NAME.lean` with the two certificates, the
state and the product, the modules `NAME/Rows00.lean`, ... that check `d ∘ d = 0` on ranges of
rows, and `NAME/Resolution.lean` with the projective resolution of the standard module.  The row
modules are chained so that at most `--jobs` of them are built at a time.  A large case is built
with the compiled Lake file:

    python3 scripts/klrw_cube.py E 6 6 "W6 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4 V2 V6 V5 V4 V3 V1 W1" \
        --weight 13 --case E6Omega1Cube13 --structure structureE6 \
        --params "KLRWParams.one ℤ (dynkinE 6)" \
        --imports KLRW.Certificate.E6Omega1Presentation,KLRW.Certificate.TypeE
    lake -f lakefile.compiled.toml build KLRW.Certificate.E6Omega1Cube13.Resolution

With `--package MODULE` (default `KLRW.Certificate`) the case belongs to another Lean package:
with `KLRW.Certificate.Cases`, the package of the cases that are part of the build, the files are
written into `KLRW/Certificate/Cases/`.  The namespace stays `KLRW.Certificate.NAME`.

With `--parts PREFIX` the case is written for the cubes of the two blocks in the files
`PREFIX_last.json` and `PREFIX_first.json`, which `klrw_gen cube` (`scripts/klrw_gen`) writes in
the format of `--blocks`.  The blocks of 14 and more strands of `E6` are out of reach of this
script.  Only the numbers of summands and the first and last states of the files are checked here.

By default the case module also checks the cube of each block on its own (`klrw_certificate`).
The theorems of the case do not use these two checks, and for a block of 15 strands of `E6` they
cost more than all the checks of the product.  With `--no-block-checks` the two cubes are
declared as data only.
"""
import argparse
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_block_cube as kbc  # noqa: E402
import klrw_brane as kb  # noqa: E402
import klrw_complex as kc  # noqa: E402
import klrw_cube_case as kcc  # noqa: E402
import klrw_lean_module as lm  # noqa: E402


def cube_state(left, right):
    """The state `R rev(right) L left` of the cube of `left`, `right`: no strand is bound."""
    return ([('r', 0)] + [('b', c) for c in reversed(right)] + [('r', 1)] +
            [('b', c) for c in left])


def bound_states(left, right):
    """The last states of the cubes of the last and of the first block, in which exactly the
    strands of this block are bound: `R rev(right) rev(left) L` and `right R L left`."""
    le, ri = [('b', c) for c in left], [('b', c) for c in right]
    return ([('r', 0)] + ri[::-1] + le[::-1] + [('r', 1)],
            ri + [('r', 0), ('r', 1)] + le)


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


def block_cubes(wt, left, right, tag):
    """The cubes of the last and of the first block of the state of `left`, `right`, each with the
    strands of the other block not moved, in the order of the iterated cone."""
    return (reflect(wt, block_cube(wt, left, right, 'L', tag), len(left), len(left)),
            reflect(wt, block_cube(wt, left, right, 'R', tag), len(right), 0))


def product_cube(wt, left, right, tag):
    """The cube of the state of `left`, `right` as the product of the cubes of its two blocks,
    each generated vertex by vertex (`scripts/klrw_block_cube.py`): the complex of
    `RawCertificate.cubeProduct` in Lean.  The summand `i * n + j` belongs to the summands `i`
    of the cube of the last block and `j` of the cube of the first block, which has `n`
    summands; the components of the last block have the sign of the degree of `j`.  This needs
    no linear system over all vertices, so it is the form for large cubes."""
    hi, lo = block_cubes(wt, left, right, tag)
    n, cut = len(lo.summands), 1 + len(right)
    cx = kb.Complex()
    for st_hi, h_hi, sh_hi, _ in hi.summands:
        for st_lo, h_lo, sh_lo, _ in lo.summands:
            cx.add(st_lo[:cut] + st_hi[cut:], h_hi + h_lo, kb.vadd(sh_hi, sh_lo), tag)
    for (a, b), x in hi.comps.items():
        for j in range(n):
            sign = -1 if lo.h(j) % 2 else 1
            cx.comps[(a * n + j, b * n + j)] = {ops: sign * v for ops, v in x.items()}
    for (a, b), x in lo.comps.items():
        for i in range(len(hi.summands)):
            cx.comps[(i * n + a, i * n + b)] = dict(x)
    return cx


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
    """The cube in the format of the exports (`scripts/klrw_complex.py`), at the parameters 1.
    The field `source` is the same text for the cubes of blocks, although nothing is corrected
    there: another text would change the files, whose hashes the Lean modules record."""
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


def parse_args():
    """The arguments of the command line, after the checks that need no computation."""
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
    ap.add_argument('--case', help='write the Lean modules of a case with this name')
    ap.add_argument('--parts', metavar='PREFIX',
                    help='with --case: read the cubes of the two blocks from PREFIX_last.json '
                         'and PREFIX_first.json (another generator wrote them; only the '
                         'numbers of summands and the first and last states are checked '
                         'here) in place of computing them')
    ap.add_argument('--no-block-checks', action='store_true',
                    help='with --case: declare the cubes of the two blocks as data, without '
                         'their own checks, which the theorems of the case do not use')
    ap.add_argument('--structure', help='with --case: the Lean name of the structure')
    ap.add_argument('--params', help='with --case: the Lean term of the parameters, which must '
                                     'all be 1: "KLRWParams.one ℤ GRAPH"')
    ap.add_argument('--imports', default='',
                    help='with --case: modules to import, the first one is also opened')
    ap.add_argument('--row-modules', type=int, default=16,
                    help='with --case: the number of modules for the rows (default 16)')
    ap.add_argument('--jobs', type=int, default=3,
                    help='with --case: row modules that may be built at a time (default 3)')
    lm.add_package_option(ap)
    ap.add_argument('--root', default=os.path.dirname(os.path.dirname(
        os.path.abspath(__file__))), help='with --case: the root of the repository')
    args = ap.parse_args()
    if args.case and not (args.structure and args.params and args.weight is not None):
        sys.exit('--case needs --weight, --structure and --params')
    if args.parts and not args.case:
        sys.exit('klrw_cube: --parts needs --case')
    if args.out and args.weight is None and not args.list:
        sys.exit('klrw_cube: --out needs --weight')
    if args.weight is not None and not (args.list or args.out or args.case):
        sys.exit('--out or --case is required with --weight')
    if args.row_modules < 1 or args.jobs < 1:
        sys.exit('klrw_cube: --row-modules and --jobs must be at least 1')
    if args.case:
        lm.check_case(args.root, args.case, args.package)
    return args


def main():
    args = parse_args()
    try:
        wt, seq = kb.cup_data(args.type, args.rank, args.minuscule, args.state.split())
        seqs = kb.sequences(wt, seq)
        order = list(wt.linear_extension())
        reds = ['W%d' % wt.dual, 'W%d' % wt.k]
        if args.list or args.weight is None:
            for step, mu in enumerate(order):
                print('weight %d: %s' % (step, kc.state_str(reds, cube_state(*seqs[mu]))))
            return
        if not 0 <= args.weight < len(order):
            sys.exit('klrw_cube: there is no weight %d, the weights are 0 to %d'
                     % (args.weight, len(order) - 1))
        left, right = seqs[order[args.weight]]
        if args.parts:
            cubes = []
        elif args.blocks or args.case:
            cubes = list(zip(('last', 'first'), block_cubes(wt, left, right, args.weight)))
        else:
            cubes = [(None, cube(wt, left, right, args.weight))]
    except (kb.BraneError, kbc.NoSolution) as err:
        sys.exit('klrw_cube: %s' % err)
    case = '%s%d_w%d weight %d, reflected' % (args.type, args.rank, args.minuscule, args.weight)

    def exported(part, cx):
        return export(case if part is None else '%s, %s block' % (case, part), reds, cx)

    if args.case:
        base = cube_state(left, right)
        if args.parts:
            parts = [(part, kcc.read_part('%s_%s.json' % (args.parts, part), reds, len(block),
                                          base, top))
                     for part, block, top in zip(('last', 'first'), (left, right),
                                                 bound_states(left, right))]
        else:
            parts = [(part, exported(part, cx)) for part, cx in cubes]
        kcc.write_case(args, wt, base, reds, parts)
        return
    for part, cx in cubes:
        out = args.out if part is None else '%s_%s.json' % (args.out, part)
        what = 'cube' if part is None else 'cube of the %s block' % part
        kc.write_json(out, exported(part, cx))
        print('%s: the %s of %s, %d summands, %d components' %
              (out, what, kc.state_str(reds, cx.state(0)), len(cx.summands), len(cx.comps)))


if __name__ == '__main__':
    main()
