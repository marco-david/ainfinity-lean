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

With `--parts PREFIX` the case is written for the cubes of the two blocks in the files
`PREFIX_last.json` and `PREFIX_first.json`, which `klrw_gen cube` (`scripts/klrw_gen`) writes in
the format of `--blocks`.  The blocks of 14 and more strands of `E6` are out of reach of this
script.  The files are not checked here.
"""
import argparse
import hashlib
import itertools
import json
import os
import re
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


def product_cube(wt, left, right, tag):
    """The cube of the state of `left`, `right` as the product of the cubes of its two blocks,
    each generated vertex by vertex (`scripts/klrw_block_cube.py`): the complex of
    `RawCertificate.cubeProduct` in Lean.  The summand `i * n + j` belongs to the summands `i`
    of the cube of the last block and `j` of the cube of the first block, which has `n`
    summands; the components of the last block have the sign of the degree of `j`.  This needs
    no linear system over all vertices, so it is the form for large cubes."""
    hi = reflect(wt, block_cube(wt, left, right, 'L', tag), len(left), len(left))
    lo = reflect(wt, block_cube(wt, left, right, 'R', tag), len(right), 0)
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


def read_part(path, base, reds):
    """The cube of a block that another generator wrote (the format of `export`), with the
    tests that make a wrong file fail here and not in Lean: its first summand is the state `base`
    of the case, and the number of its summands is a power of 2."""
    with open(path, encoding='utf8') as f:
        data = json.load(f)
    count = len(data['summands'])
    if count & (count - 1) or data['summands'][0]['state'] != kc.state_str(reds, base):
        sys.exit('klrw_cube: %s is not the cube of a block of %s'
                 % (path, kc.state_str(reds, base)))
    return data


HEADER = """/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

"""

CASE = """/-! # The cube of the state of `{name}`, as the product of the cubes of its blocks

GENERATED FILE, do not edit: produced by `scripts/klrw_cube.py` with the option `--case`.

The state `base` is

`{state}`.

Its blocks are minuscule words. The certificates `Last.cert` and `First.cert` are the cubes of
the block of the second red strand and of the first, with {last} and {first} summands, each
with the strands of the other block bound. The certificate `cert` is their product
(`KLRW.Certificate.RawCertificate.cubeProduct`), with {total} summands and {comps} components.

The modules `Rows00`, ... of the folder of this case check `d ∘ d = 0` for `cert` on ranges of
rows, and the module `Resolution` concludes: the complex of `cert` is a projective resolution of
the standard module of `base`.

The certificates of the blocks are checked here by the command `klrw_certificate`, in compiled
code (`native_decide`). So `cert_summands_length`, `check_cert` and `complex` in the namespaces
`Last` and `First` depend on the axioms that `native_decide` adds. The definition `cert`, and so
the modules `Rows00`, ... and `Resolution`, use only the data of the blocks, not these checks.

Lake does not track the data files. The SHA-256 hashes of the files `last.json` and `first.json`
of the folder of this case at the time of generation are recorded here, so that this module is
rebuilt when the data is regenerated:
`{hash_last}`
`{hash_first}`
-/

@[expose] public section

namespace KLRW.Certificate.{name}

open CategoryTheory {opens}

namespace Last

klrw_certificate "{name}/last.json" for {structure}
  with {params}

end Last

namespace First

klrw_certificate "{name}/first.json" for {structure}
  with {params}

end First

/-- The state `{state}`. -/
def base : KLRWObject {structure} :=
  .ofList
    [{strands}]
    (by decide +kernel)

/-- The blocks of the state are minuscule words. -/
theorem isBlockMinuscule_base : base.IsBlockMinuscule :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The cube of the state `base`: the product of the cubes of its two blocks. -/
def cert : RawCertificate ℤ (Fin {rank}) 2 :=
  Last.cert.cubeProduct First.cert ((base.cubeStates base.blackCrossings).map (·.1.toList))

end KLRW.Certificate.{name}
"""

ROWS = """/-! # The cube of `{name}`: rows {lo} to {hi} of `d ∘ d = 0`

GENERATED FILE, do not edit: produced by `scripts/klrw_cube.py` with the option `--case`.

The check is evaluated by compiled code (`native_decide`), so the theorem of this module
depends on an axiom that `native_decide` adds for this evaluation.
-/

public section

namespace KLRW.Certificate.{name}

open {opens}

/-- The parameters of the case. -/
local notation "θ₁" => {params}

/-- The rows `{lo}`, ..., `{hi}` of `d ∘ d = 0` for the product. This is a compiled evaluation:
it depends on an axiom that `native_decide` adds for it. -/
theorem check_rows_{part} : checkRows θ₁ {structure} cert {lo} {count} = true := by
  native_decide

end KLRW.Certificate.{name}
"""

RESOLUTION = """/-! # The projective resolution of the standard module of `{name}`

GENERATED FILE, do not edit: produced by `scripts/klrw_cube.py` with the option `--case`.

The certificate `cert` of the case file is the product of the cubes of the two blocks of the
state `base`, with {total} summands. Here it passes `RawCertificate.check`
(`check_cert`; the rows of `d ∘ d = 0` are checked in the modules `Rows00`, ...) and `checkCube`
(`check_cube`). So its complex of projective left modules is a projective resolution of the
standard module of `base` (`KLRW.Certificate.cubeCertificateResolution`): `resolution`. No
witness of exactness is needed.

All checks are evaluated by compiled code (`native_decide`). **So all theorems of this module,
and `resolution`, depend on the axioms that `native_decide` adds for these evaluations**, that
is, on the correctness of the Lean compiler.
-/

@[expose] public section

namespace KLRW.Certificate.{name}

open CategoryTheory {opens}

/-- The parameters of the case. -/
local notation "θ₁" => {params}

/-- The number of summands of the product. This is a compiled evaluation: it depends on an axiom
that `native_decide` adds for it. -/
theorem length_summands : cert.summands.length = {total} := by native_decide

/-- The check of the summands of the product. This is a compiled evaluation: it depends on an
axiom that `native_decide` adds for it. -/
theorem check_summands : checkSummands θ₁ {structure} cert = true := by
  native_decide

/-- The check of the components of the product. This is a compiled evaluation: it depends on an
axiom that `native_decide` adds for it. -/
theorem check_components : checkComponents θ₁ {structure} cert = true := by
  native_decide

/-- All rows of `d ∘ d = 0`, from the modules `Rows00`, .... It depends on their `native_decide`
axioms. -/
theorem check_rows : checkRows θ₁ {structure} cert 0 {total} = true := by
  have h := check_rows_00
{chain}  exact h

/-- The product is a complex. It depends on the `native_decide` axioms of `length_summands`,
`check_summands`, `check_components` and of the modules `Rows00`, .... -/
theorem check_cert : cert.check θ₁ {structure} = true := by
  rw [RawCertificate.check, check_summands, check_components, length_summands, check_rows]
  rfl

/-- The product is the cube of the state and of all crossings with a black right strand. This is a
compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem check_cube :
    checkCube θ₁ {structure} cert base base.blackCrossings = true := by
  native_decide

/-- **The projective resolution of the standard module of the state `base`** that the product of
the two certificates describes. It depends on the `native_decide` axioms of `check_cert` and
`check_cube`. -/
noncomputable def resolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ {structure}) (standardModule θ₁ base)) :=
  cubeCertificateResolution (fun _ => isUnit_one) (fun _ => isUnit_one) (fun _ => isUnit_one)
    check_cert isBlockMinuscule_base check_cube

/-- The complex of `resolution` is the complex of projective left modules of the product. It
depends on the `native_decide` axioms of `check_cert` and `check_cube`. -/
theorem resolution_complex : resolution.complex =
    leftChainComplex (cert.toIdempotentSumComplexOfCheck θ₁ {structure} check_cert) := rfl

end KLRW.Certificate.{name}
"""


def imports(public, meta):
    """The import lines of a generated module."""
    return ''.join('public import %s\n' % m for m in sorted(public)) + \
        ''.join('meta import %s\n' % m for m in sorted(meta)) + '\n'


def wrapped(items, width, indent):
    """The items joined by `, `, broken into lines of at most `width` characters."""
    lines, line = [], ''
    for item in items:
        if line and len(line) + len(item) + 2 > width:
            lines.append(line + ',')
            line = item
        else:
            line = item if not line else '%s, %s' % (line, item)
    return ('\n' + indent).join(lines + [line])


def write_case(args, wt, base, reds, parts):
    """Write the Lean modules and the data of a case (see the docstring of this script);
    `parts` are the cubes of the last and of the first block as `export` returns them."""
    name, root = args.case, args.root
    folder = os.path.join(root, 'KLRW', 'Certificate', name)
    os.makedirs(folder, exist_ok=True)
    hashes = {}
    for part, data in parts:
        path = os.path.join(folder, '%s.json' % part)
        kc.write_json(path, data)
        hashes[part] = hashlib.sha256(open(path, 'rb').read()).hexdigest()
    last, first = (len(data['summands']) for _, data in parts)
    total = last * first
    comps = sum(len(data['differential']) * other
                for (_, data), other in zip(parts, (first, last)))
    extra = [m for m in args.imports.split(',') if m]
    opens = ' '.join(['KLRW'] + [m.split('.')[-1] for m in extra[:1]])
    case = 'KLRW.Certificate.%s' % name
    common = ['KLRW.Certificate.Command', 'KLRW.Certificate.CubeProduct'] + extra
    meta = common + ['KLRW.Certificate.TypeA']
    strands = wrapped(['.red %d' % x if kind == 'r' else '.black %d' % (x - 1)
                       for kind, x in base], 92, '      ')
    fields = dict(name=name, state=kc.state_str(reds, base), last=last, first=first,
                  total=total, comps=comps, hash_last=hashes['last'],
                  hash_first=hashes['first'], opens=opens, structure=args.structure,
                  params=args.params, strands=strands.replace('[ ', '['), rank=wt.rank)
    with open(os.path.join(root, 'KLRW', 'Certificate', name + '.lean'), 'w') as f:
        f.write(HEADER + imports(common + ['KLRW.Certificate.CubeSoundness'], meta) +
                CASE.format(**fields))
    count = -(-total // args.row_modules)
    ranges = [(lo, min(count, total - lo)) for lo in range(0, total, count)]
    modules = ['%s.Rows%02d' % (case, i) for i in range(len(ranges))]
    for old in sorted(os.listdir(folder)):      # of an earlier run with more row modules
        m = re.fullmatch(r'Rows(\d{2,})\.lean', old)
        if m and int(m.group(1)) >= len(ranges):
            os.remove(os.path.join(folder, old))
            print('removed stale %s' % old)
    for i, (lo, n) in enumerate(ranges):
        before = [modules[i - args.jobs]] if i >= args.jobs else []
        with open(os.path.join(folder, 'Rows%02d.lean' % i), 'w') as f:
            f.write(HEADER + imports([case] + before, meta + [case]) +
                    ROWS.format(part='%02d' % i, lo=lo, hi=lo + n - 1, count=n, **fields))
    chain = ''.join('  replace h := checkRows_append h check_rows_%02d\n' % i
                    for i in range(1, len(ranges)))
    with open(os.path.join(folder, 'Resolution.lean'), 'w') as f:
        f.write(HEADER + imports([case, 'KLRW.Certificate.CubeSoundness'] + modules,
                                 meta + [case]) +
                RESOLUTION.format(chain=chain, **fields))
    print('%s: the cube of %s as a product, %d x %d summands, %d components, %d row modules'
          % (name, fields['state'], last, first, comps, len(ranges)))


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
    ap.add_argument('--case', help='write the Lean modules of a case with this name')
    ap.add_argument('--parts', metavar='PREFIX',
                    help='with --case: read the cubes of the two blocks from PREFIX_last.json '
                         'and PREFIX_first.json (another generator wrote them; not checked '
                         'here) in place of computing them')
    ap.add_argument('--structure', help='with --case: the Lean name of the structure')
    ap.add_argument('--params', help='with --case: the Lean term of the parameters, which must '
                                     'all be 1: "KLRWParams.one ℤ GRAPH"')
    ap.add_argument('--imports', default='',
                    help='with --case: modules to import, the first one is also opened')
    ap.add_argument('--row-modules', type=int, default=16,
                    help='with --case: the number of modules for the rows (default 16)')
    ap.add_argument('--jobs', type=int, default=3,
                    help='with --case: row modules that may be built at a time (default 3)')
    ap.add_argument('--root', default=os.path.dirname(os.path.dirname(
        os.path.abspath(__file__))), help='with --case: the root of the repository')
    args = ap.parse_args()
    if args.case and not (args.structure and args.params and args.weight is not None):
        sys.exit('--case needs --weight, --structure and --params')
    if args.parts and not args.case:
        sys.exit('klrw_cube: --parts needs --case')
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
        if args.out is None and args.case is None:
            sys.exit('--out or --case is required with --weight')
        left, right = seqs[order[args.weight]]
        if args.parts:
            parts = []
        elif args.blocks or args.case:
            parts = [('last', reflect(wt, block_cube(wt, left, right, 'L', args.weight),
                                      len(left), len(left))),
                     ('first', reflect(wt, block_cube(wt, left, right, 'R', args.weight),
                                       len(right), 0))]
        else:
            parts = [(None, cube(wt, left, right, args.weight))]
    except (kb.BraneError, kbc.NoSolution) as err:
        sys.exit('klrw_cube: %s' % err)
    case = '%s%d_w%d weight %d, reflected' % (args.type, args.rank, args.minuscule, args.weight)
    if args.case:
        base = ([('r', 0)] + [('b', c) for c in reversed(right)] + [('r', 1)] +
                [('b', c) for c in left])
        if args.parts:
            data = [(part, read_part('%s_%s.json' % (args.parts, part), base, reds))
                    for part in ('last', 'first')]
        else:
            data = [(part, export('%s, %s block' % (case, part), reds, cx))
                    for part, cx in parts]
        write_case(args, wt, base, reds, data)
        return
    for name, cx in parts:
        out = args.out if name is None else '%s_%s.json' % (args.out, name)
        what = 'cube' if name is None else 'cube of the %s block' % name
        kc.write_json(out, export(case if name is None else '%s, %s block' % (case, name),
                                  reds, cx))
        print('%s: the %s of %s, %d summands, %d components' %
              (out, what, kc.state_str(reds, cx.state(0)), len(cx.summands), len(cx.comps)))


if __name__ == '__main__':
    main()
