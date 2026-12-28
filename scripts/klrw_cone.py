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
  small with the kernel (`scripts/klrw_lift.py`, docs/plan-type-e.md §11.10).

The cubes are the mirror images of the corrected stable envelopes (`scripts/klrw_cube.py`), so
the Lean structure has the red strands `W_k*`, `W_k`.  With `--product` each cube is the product
of the cubes of its two blocks, generated vertex by vertex (`product_cube` of that script): the
only form that is feasible for large cubes.  Before it writes, the script checks with
the reference normalizer that the complex squares to zero and lowers the position.  Nothing here
is trusted: Lean checks the file.  Without `--out` and `--case` the script only computes and
checks the cone.

    python3 scripts/klrw_cone.py A 2 1 "W1 V1 V2 W2" --out cone.json
    python3 scripts/klrw_cone.py A 3 2 "W2 V2 V1 V3 V2 W2" --out cone.json

With `--case NAME` (and `--structure`, `--params`, `--imports`), the script writes a case for
Lean in place of `--out`: the data `KLRW/Certificate/NAME/cone.json` and the module
`KLRW/Certificate/NAME.lean` with the certificate, the named states, the check `checkCone` and
the projective resolution of the cup module (`KLRW.Certificate.coneCertificateResolution`):

    python3 scripts/klrw_cone.py D 4 1 "W1 V1 V2 V4 V3 V2 V1 W1" --case D4Omega1Cone \
        --package KLRW.Certificate.Cases --structure structureD4 \
        --params "KLRWParams.one ℤ (dynkinD 4)" \
        --imports KLRW.Certificate.Cases.D4Omega1,KLRW.Certificate.TypeD

With `--package MODULE` (default `KLRW.Certificate`) the case belongs to another Lean package:
with `KLRW.Certificate.Cases`, the package of the cases that are part of the build, the files are
written into `KLRW/Certificate/Cases/`.  The namespace stays `KLRW.Certificate.NAME`.

The script stops if `NAME.lean` is there and was written by hand (no `GENERATED FILE` in it).

With `--data FILE` and `--case` the cone is not computed: the case is written for the data of
the file, which another generator wrote in the format of `--out`.  This script only compares the
cubes in the file with those of the command line (`read_cone`); Lean checks the data.
"""
import argparse
import json
import os
import sys
import time
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_brane as kb  # noqa: E402
import klrw_complex as kc  # noqa: E402
import klrw_cube as kq  # noqa: E402
import klrw_lean_module as lm  # noqa: E402
import klrw_lift as kl  # noqa: E402


def last_red(st):
    """The position of the last red strand."""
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

    def __init__(self, wt, seq, log, product=False):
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
            make = kq.product_cube if product else kq.cube
            cubes.append((len(left), tag, make(wt, left, right, tag)))
        for level in sorted({c[0] for c in cubes}):
            new = [(cube, *self.attach(cube, level), tag) for lv, tag, cube in cubes
                   if lv == level]
            for cube, shift, comps, tag in new:
                self.add(cube, level, shift, comps, tag)

    def leading(self, first, level):
        """The components from the first summand of a cube of the degree `level`, whose state is
        `first`, to the first summands of the cubes of the degree below (`move_elt`), and the
        shift that they give to this summand."""
        base, out = None, {}
        for lo, _, lv, st in self.blocks:
            x = move_elt(self.wt, self.alg, first, st) if lv == level - 1 else {}
            if x:
                out[lo] = x
                deg = self.grad.ops(first, next(iter(x)))
                shift = kb.vsub(self.cx.shift(lo), deg)
                if base not in (None, shift):
                    raise kb.BraneError('the leading components are not homogeneous')
                base = shift
        if base is None:
            raise kb.BraneError('the cube of %s has no component to the degree below' % (first,))
        return base, out

    def right_side(self, st, inside, f, row, tout):
        """The right side `{(target, word): integer}` of the system for a summand with the state
        `st`: minus the composites of its components `inside` in the cube with the components `f`
        found so far, and of its known components `row` to the complex with the differential."""
        alg, rhs = self.alg, defaultdict(lambda: defaultdict(int))
        for a, x in inside:
            for b, y in f[a].items():
                alg.mul(alg.one, st, x, y, rhs[b], -1)
        for b, x in row.items():
            for c, y in tout[b]:
                alg.mul(alg.one, st, x, y, rhs[c], -1)
        return {(c, o): v for c, z in rhs.items() for o, v in z.items() if v}

    def attach(self, cube, level):
        """The shift of the first summand of `cube`, and the components from the summands of the
        cube to the complex so far, by the position in the cube and the target."""
        cx, first = self.cx, cube.state(0)
        if not self.blocks:
            return cube.shift(0), {}
        base, row = self.leading(first, level)
        # Lean requires the component of a pair of first summands to be `move_elt`, also if zero
        fixed = {lo for lo, _, _, _ in self.blocks}
        cout, tout, tinc, f = cube.outgoing(), cx.outgoing(), cx.incoming(), {0: row}
        for a in sorted(range(len(cube.summands)), key=cube.h):
            st, h = cube.state(a), level + cube.h(a) - cube.h(0)
            flat = self.right_side(st, cout[a], f, f.setdefault(a, {}), tout)
            if not flat:
                continue
            shift = kb.vadd(base, kb.vsub(cube.shift(a), cube.shift(0)))
            new = kl.solve_locally(
                self.alg, self.grad, st, shift, cx, tout, tinc, flat, True, self.stat,
                lambda b: cx.h(b) == h - 1 and not (a == 0 and b in fixed))
            if new is None:
                raise kb.BraneError('no components found for the summand %d of the cube of %s'
                                    % (a, first))
            f[a].update(new)
        return base, {(a, b): x for a, z in f.items() for b, x in z.items() if x}

    def add(self, cube, level, shift, comps, tag):
        """Add the summands of `cube` to the complex, the first one with the shift `shift`, and
        the components `comps` that `attach` found."""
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
        """Raise `BraneError` unless the complex squares to zero and every component lowers the
        position, and the degree by one."""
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


CASE = """/-! # The cup module of the case `{label}`: a projective resolution

GENERATED FILE, do not edit: produced by `scripts/klrw_cone.py` with the option `--case`.

The certificate `cert` is a complex of {summands} summands with {comps} components: the cubes of
the {count} named states `states`, one after the other, and the components between them. The
first named state is

`{state}`.
{mirror}
* `cert`, `check_cert`: the complex, read from `{name}/cone.json` and checked: the
  differential squares to zero.
* `check_cone`: the complex is an iterated cone over the named states (`checkCone`); a part of
  it is the test that every state whose blocks are minuscule words is one of the named states,
  up to exchanging distant strands (`KLRW.checkNamedStates`).
* `resolution`: **the complex is a projective resolution of the cup module of the first named
  state**, the submodule of `A / A f A` generated by the class of its idempotent, where `f` is
  the violated idempotent. There is no witness of exactness: a complex that is an iterated cone
  over the named states is a resolution (`KLRW/FreeStrand/NamedCone.lean`).

The files are written by

{command}

The script is not trusted: the theorems are about the data that Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): the declarations
`cert_summands_length`, `check_cert`, `complex`, `check_cone`, `resolution` and
`resolution_complex` depend on the axioms that `native_decide` adds for these evaluations, that
is, on the correctness of the Lean compiler.

Lake does not track the data file. Its SHA-256 hash is recorded here, so that this module is
rebuilt when the data is regenerated:
`{hash}`
-/

@[expose] public section

namespace KLRW.Certificate.{name}

open CategoryTheory {opens}

/-- The parameters of the case. -/
local notation "θ₁" => {params}

klrw_certificate "{name}/cone.json" for {structure}
  with {params}

/-- The {count} named states, in the order of the blocks of the certificate. -/
def states : List (KLRWObject {structure}) :=
  [{states}]

/-- The structure of the case has weight zero. -/
theorem weight_eq_zero : {structure}.weight = 0 := by decide +kernel

/-- The certificate is an iterated cone over the named states. This is a compiled evaluation: it
depends on an axiom that `native_decide` adds for it. -/
theorem check_cone : checkCone θ₁ {structure} cert states = true := by
  native_decide

""" + lm.CONE_RESOLUTION


def parse_state(reds, text):
    """The first state of a cube from its text in an export, `W2 V1 ...`: the red strands are
    numbered from the left."""
    st = []
    for tok in text.split():
        if tok[0] == 'W':
            m = sum(1 for d in st if d[0] == 'r')
            if m >= len(reds) or reds[m] != tok:
                sys.exit('klrw_cone: the state "%s" does not have the red strands %s'
                         % (text, ' '.join(reds)))
            st.append(('r', m))
        else:
            st.append(('b', int(tok[1:])))
    return tuple(st)


def read_cone(path, wt, seq, reds):
    """The cone that another generator wrote (the format of `export`), with the tests that make
    a wrong file fail here and not in Lean: it has the cubes of the cup state with the colours
    `seq`, one for each weight in the order of `Cone`, and they contain all its summands."""
    try:
        with open(path, encoding='utf8') as f:
            data = json.load(f)
    except (OSError, ValueError) as err:
        sys.exit('klrw_cone: cannot read %s: %s' % (path, err))
    seqs = kb.sequences(wt, seq)
    cubes = sorted((seqs[mu] for mu in wt.linear_extension()), key=lambda s: len(s[0]))
    states = [kc.state_str(reds, [('r', 0)] + [('b', c) for c in reversed(right)] + [('r', 1)] +
                           [('b', c) for c in left]) for left, right in cubes]
    try:
        same = [blk['state'] for blk in data['blocks']] == states and \
            sum(blk['size'] for blk in data['blocks']) == len(data['summands']) and \
            isinstance(data['differential'], list)
    except (KeyError, TypeError):
        same = False
    if not same:
        sys.exit('klrw_cone: %s is not the cone of this case' % path)
    return data


def write_case(args, reds, data):
    """Write the data `data` (as `export` returns it) and the Lean module of a case (see the
    docstring of this script)."""
    name, root = args.case, lm.check_case(args.root, args.case, args.package)
    folder = os.path.join(root, name)
    path = os.path.join(folder, 'cone.json')
    extra = [m for m in args.imports.split(',') if m]
    common = ['KLRW.Certificate.Command', 'KLRW.Certificate.ConeSoundness'] + extra
    meta = ['KLRW.Certificate.Command', 'KLRW.Certificate.Cone'] + extra
    states = [parse_state(reds, blk['state']) for blk in data['blocks']]
    command = lm.command_text(
        'klrw_cone.py', [args.type, args.rank, args.minuscule, args.state],
        [('--product', args.product), ('--data', args.data and os.path.basename(args.data)),
         ('--case', name), lm.package_option(args.package),
         ('--structure', args.structure), ('--params', args.params), ('--imports', args.imports)])
    fields = dict(name=name, label=args.label, summands=len(data['summands']),
                  comps=len(data['differential']), count=len(states),
                  state=kc.state_str(reds, states[0]), command=command,
                  mirror=lm.mirror_note(reds, 'This state'),
                  opens=' '.join(m.split('.')[-1] for m in extra[:1]), params=args.params,
                  structure=args.structure, states=lm.named_states(states))

    def modules(digest):
        return {name + '.lean': lm.HEADER + lm.imports(common, meta) +
                CASE.format(hash=digest(path), **fields)}

    lm.check_modules(root, modules(lm.no_digest))
    os.makedirs(folder, exist_ok=True)
    kc.write_json(path, data)
    lm.write_modules(root, modules(lm.file_digest))
    print('wrote the case %s: %s and %s.lean' % (name, path, folder))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('type')
    ap.add_argument('rank', type=int)
    ap.add_argument('minuscule', type=int, help='the number k of the minuscule weight')
    ap.add_argument('state', help='the cup state of the reference case, "W2 V2 V1 V3 V2 W2"')
    ap.add_argument('--out', help='the JSON file to write')
    ap.add_argument('--product', action='store_true',
                    help='the cubes as products of the cubes of their two blocks, generated '
                         'vertex by vertex: no linear system over all vertices of a cube')
    ap.add_argument('--data', help='with --case: do not compute the cone, take it from this '
                                   'JSON file (the output of another generator); this script '
                                   'compares only its cubes with the case')
    ap.add_argument('--case', help='write the data and the Lean module of a case with this name')
    ap.add_argument('--structure', help='with --case: the Lean name of the structure')
    ap.add_argument('--params', help='with --case: the Lean term of the parameters, which must '
                                     'all be 1: "KLRWParams.one ℤ GRAPH"')
    ap.add_argument('--imports', default='',
                    help='with --case: modules to import, the first one is also opened')
    lm.add_package_option(ap)
    ap.add_argument('--root', default=os.path.dirname(os.path.dirname(
        os.path.abspath(__file__))), help='with --case: the root of the repository')
    args = ap.parse_args()
    if args.case and not (args.structure and args.params):
        sys.exit('--case needs --structure and --params')
    if args.data and not args.case:
        sys.exit('--data needs --case')
    if args.out and args.case:
        ap.error('--out and --case exclude each other')
    if args.product and args.data:
        ap.error('--product has no effect with --data')
    if args.case:
        lm.check_case(args.root, args.case, args.package)
    t0 = time.time()
    args.label = '%s%d, w%d, cone of cubes' % (args.type, args.rank, args.minuscule)
    try:
        wt, seq = kb.cup_data(args.type, args.rank, args.minuscule, args.state.split())
        reds = ['W%d' % wt.dual, 'W%d' % wt.k]
        if args.data:
            data = read_cone(args.data, wt, seq, reds)
            print('%s: %d cubes, %d summands, %d components, read from %s and not checked by '
                  'this script' % (args.label, len(data['blocks']), len(data['summands']),
                                   len(data['differential']), args.data))
            write_case(args, reds, dict(data, case=args.label))
            return
        cone = Cone(wt, seq, print, args.product)
        cone.check()
    except (kb.BraneError, kq.kbc.NoSolution) as err:
        sys.exit('klrw_cone: %s' % err)
    cx = cone.cx
    between = sum(1 for (a, b) in cx.comps
                  if not any(lo <= a < lo + n and lo <= b < lo + n for lo, n, _, _ in cone.blocks))
    print('%s%d w%d: %d cubes, %d summands, %d components, %d of them between the cubes; '
          'squares to zero, lowers the position (%.1f s)' %
          (args.type, args.rank, args.minuscule, len(cone.blocks), len(cx.summands),
           len(cx.comps), between, time.time() - t0))
    print('  ' + ', '.join('%s: %d' % kv for kv in sorted(cone.stat.items())))
    if args.case:
        write_case(args, reds, export(args.label, reds, cone))
    elif args.out:
        kc.write_json(args.out, export(args.label, reds, cone))
        print('wrote %s' % args.out)


if __name__ == '__main__':
    main()
