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

    python3 scripts/klrw_retract.py A 3 2 "W2 V2 V1 V3 V2 W2"

With `--out DIR` the script writes `DIR/cone.json` (the cone, as `scripts/klrw_cone.py` writes
it), `DIR/minimal.json` (the minimal complex, in the format of `scripts/klrw_complex.py`) and
`DIR/maps.json`: the components of `f` (from a summand of the minimal complex to a summand of
the cone) and of `g` (the other way), each `{"src", "tgt", "element"}` with the element in
the format of the components of a differential.

With `--case NAME --cone CONE --structure S --params P --graph G --imports M1,M2` the script
writes a case of the Lean build: the data `KLRW/Certificate/NAME/minimal.json` and
`maps.json`, and the module `KLRW/Certificate/NAME.lean`, in which Lean checks the two files
against the cone of the existing case `CONE` (written by `scripts/klrw_cone.py --case CONE`)
and states that the minimal complex is a projective resolution of the cup module, and that it
is minimal.  The script stops if its cone is not the one stored in
`KLRW/Certificate/CONE/cone.json`.  Then run `lake exe mk_all`.

With `--package MODULE` (default `KLRW.Certificate`) the case belongs to another Lean package:
with `KLRW.Certificate.Cases`, the package of the cases that are part of the build, the files are
written into `KLRW/Certificate/Cases/`.  The namespace stays `KLRW.Certificate.NAME`.
The case `CONE` must be in the same package.

    python3 scripts/klrw_retract.py D 4 1 "W1 V1 V2 V4 V3 V2 V1 W1" --case D4Omega1Retract \
        --package KLRW.Certificate.Cases --cone D4Omega1Cone --structure structureD4 \
        --params "KLRWParams.one ℤ (dynkinD 4)" --graph "dynkinD 4" \
        --imports KLRW.Certificate.Cases.D4Omega1,KLRW.Certificate.TypeD
"""
import argparse
import json
import os
import sys
import textwrap
import time
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_brane as kb  # noqa: E402
import klrw_complex as kc  # noqa: E402
import klrw_cone as kn  # noqa: E402
import klrw_lean_module as lm  # noqa: E402
import klrw_lift as kl  # noqa: E402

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
        self.shift = self.shifts(halg)

    def shifts(self, halg):
        """The degree shift of every summand, spread from the summand 0 along the components."""
        degree = {}
        for (a, b), x in self.comps.items():
            degs = {halg.ops_degree(self.states[a], ops) for ops in x}
            if len(degs) != 1:
                raise kb.BraneError('a component is not homogeneous')
            degree[(a, b)] = degs.pop()
        shift, todo = {0: 0}, True
        while todo:
            todo = False
            for (a, b), d in degree.items():
                if a not in shift and b in shift:
                    shift[a], todo = shift[b] + d, True
                elif a in shift and b not in shift:
                    shift[b], todo = shift[a] - d, True
        if len(shift) != len(self.states):
            raise kb.BraneError('the complex is not connected')
        if any(shift[a] != shift[b] + d for (a, b), d in degree.items()):
            raise kb.BraneError('the degrees of the components do not fit')
        return shift


def candidates(alg, halg, src, tgt, a):
    """The unknowns of the lift at the summand `a` of `src`: the elements `(b, x)` for the basis
    elements from `a` to the summands `b` of `tgt` of the same degree, and for each the column
    `x ; d`."""
    st, cands, columns = src.states[a], [], []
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
    return cands, columns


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
        cands, columns = candidates(alg, halg, src, tgt, a)
        sol = kl.solve(columns, flat, True) if columns else None
        if sol is None:
            raise kb.BraneError('no lift at the summand %d of degree %d' % (a, src.hs[a]))
        stat['largest system'] = max(stat['largest system'], len(columns))
        for b, x in kl.combination(cands, sol, stat).items():
            f[a][b] = x if src.idems[a] is None else alg.mul(alg.one, st, src.idems[a], x)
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
        return {'source': 'scripts/klrw_retract.py', 'case': case,
                'conventions': kc.CONVENTIONS,
                'f': entries(self.f, self.small), 'g': entries(self.g, self.big)}

    def write(self, folder, case, with_cone=True):
        os.makedirs(folder, exist_ok=True)
        summands, comps, sm = self.strand
        if with_cone:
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


CASE = """/-! # The cup module of the case `{title}`: the minimal resolution

GENERATED FILE, do not edit: produced by `scripts/klrw_retract.py` with the option `--case`.

The certificate `cert` is the minimal complex of the cup module of the state

`{state}`,

the first named state of the cone of cubes of `{cone_file}`. It has
{summands} summands, {idems} of them with an idempotent that is not an identity, and
{comps} components.
It is a retract of the cone of cubes, a complex of {big} summands that is a projective resolution
of the cup module.
{mirror}
* `cert`, `check_cert`: the minimal complex, read from
  `{name}/minimal.json` and checked: the differential squares to zero.
* `f`, `g`: the maps from the minimal complex to the cone of cubes and back, read from
  `{name}/maps.json`.
* `check_retraction`: `f` and `g` are chain maps, `f` followed by `g` is the identity, and `g`
  followed by `f` is the identity in degree `0` (`checkRetraction`).
* `resolution`: **the minimal complex is a projective resolution of the cup module**. There is
  no witness of exactness: a retract of a resolution, compatible with the augmentation, is a
  resolution (`KLRW/Exactness/LeftChainMap.lean`).
* `isMinuscule_cupState`: the state is minuscule.
* `check_minimal`: the components between two summands at states of the far class of the state
  lie in `A f A` (`checkMinimal`).
* `resolution_d_comp_eq_zero`: **the resolution is minimal**, in the sense of
  `KLRW/Exactness/Minimal.lean`. With the cup module `L` and the terms `P_n` of the resolution,
  the complex `Hom_A(P_•, L)` has zero differential.
* `resolution_extMk_bijective`: `Ext^n_A(L, L)` is `Hom_A(P_n, L)`, by the class map.

Minimality uses no witness of exactness either: a morphism to a minuscule state from a state
outside its far class lies in `A f A` (`KLRW/Minuscule/Minimal.lean`).
{far}

The data files are written by

{command}

The script is not trusted: the theorems are about the data that Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): the declarations
`cert_summands_length`, `check_cert`, `complex`, `check_retraction`, `check_minimal`,
`resolution`, `resolution_complex`, `resolution_d_comp_eq_zero` and `resolution_extMk_bijective`
depend on the axioms that `native_decide` adds for these evaluations, that is, on the
correctness of the Lean compiler. The last four also depend on those of
`{cone}.check_cert` and `{cone}.check_cone`.
The proof of `isMinuscule_cupState` is evaluated by the kernel and needs no such axiom.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module
is rebuilt when the data is regenerated:

* `minimal.json`: `{minimal}`
* `maps.json`: `{maps}`
-/

@[expose] public section

namespace KLRW.Certificate.{name}

open CategoryTheory KLRW.Straightening {opens}

/-- The parameters of the case. -/
local notation "θ₁" => {params}

klrw_certificate "{name}/minimal.json" for {structure}
  with {params}

klrw_retraction "{name}/maps.json" from cert to {cone}.cert

/-- The minimal complex is a retract of the cone of cubes by the maps `f` and `g`. This is a
compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem check_retraction :
    checkRetraction θ₁ {structure} cert {cone}.cert f g = true := by
  native_decide

/-- The cup module `L` of the first named state of the cone of cubes. -/
local notation "L₀" => ModuleCat.of (KLRWAlg θ₁ {structure})
  (Submodule.span (KLRWAlg θ₁ {structure})
    {{(Submodule.Quotient.mk (idemMorph θ₁ ({cone}.states[0]'(by decide))) :
      KLRWAlg θ₁ {structure} ⧸
        TwoSidedIdeal.asIdeal (TwoSidedIdeal.span {{violatedIdem θ₁ {structure}}}))}})

/-- **The projective resolution of the cup module by the minimal complex.** It depends on the
`native_decide` axioms of `check_cert` and `check_retraction`, and on those of
`{cone}.check_cert` and `{cone}.check_cone`. -/
noncomputable def resolution : ProjectiveResolution L₀ :=
  retractCertificateResolution {cone}.resolution{gap}{cone}.check_cert
    {cone}.resolution_complex check_cert check_retraction

/-- The complex of `resolution` is the complex of projective left modules of the minimal
complex. It depends on the `native_decide` axioms of `resolution`. -/
theorem resolution_complex : resolution.complex =
    leftChainComplex (cert.toIdempotentSumComplexOfCheck θ₁ {structure} check_cert) := rfl

/-! ## Minimality -/

/-- The first named state of the cone of cubes is minuscule. -/
theorem isMinuscule_cupState : ({cone}.states[0]'(by decide)).IsMinuscule :=
  (KLRWObject.isMinuscule_iff_rawState _).2 (by decide +kernel)

/-- The components of the minimal complex between two summands at states of the far class of
the cup state pass the test `checkMinimal`. This is a compiled evaluation: it depends on an
axiom that `native_decide` adds for it. -/
theorem check_minimal : checkMinimal θ₁ {structure} cert
    (RawState.farClass ({graph})
      ({cone}.states[0]'(by decide)).toList) = true := by
  native_decide

/-- **The resolution of the cup module is minimal.** The differential of `resolution`, followed
by any morphism to the cup module `L`, is zero: the cochain complex `Hom_A(P_•, L)` has zero
differential. It depends on the `native_decide` axioms of `resolution` and `check_minimal`. -/
theorem resolution_d_comp_eq_zero (i j : ℕ) (φ : resolution.complex.X j ⟶ L₀) :
    resolution.complex.d i j ≫ φ = 0 :=
  cert.d_comp_eq_zero_of_isMinuscule check_cert isMinuscule_cupState (fun _ => isUnit_one)
    (fun _ => isUnit_one) (fun _ => isUnit_one) check_minimal resolution resolution_complex i j φ

/-- **`Ext^n_A(L, L)` is `Hom_A(P_n, L)`** for the cup module `L` and the terms `P_n` of
`resolution`: every morphism `P_n ⟶ L` is a cocycle, and its class
(`ProjectiveResolution.extMk`) is a bijection onto `Ext^n_A(L, L)`. It depends on the
`native_decide` axioms of `resolution` and `check_minimal`. -/
theorem resolution_extMk_bijective (n : ℕ) :
    Function.Bijective fun φ : resolution.complex.X n ⟶ L₀ =>
      resolution.extMk φ (n + 1) rfl (resolution_d_comp_eq_zero _ _ φ) :=
  resolution.extMk_bijective_of_d_comp_eq_zero resolution_d_comp_eq_zero n

end KLRW.Certificate.{name}
"""


def far_class(wt, st):
    """The states reached from `st` by exchanging neighbours that are far."""
    seen, todo = {tuple(st)}, [tuple(st)]
    while todo:
        cur = todo.pop()
        for k in range(len(cur) - 1):
            if kn.is_far(wt, cur[k], cur[k + 1]):
                new = cur[:k] + (cur[k + 1], cur[k]) + cur[k + 2:]
                if new not in seen:
                    seen.add(new)
                    todo.append(new)
    return seen


def far_text(r):
    """A sentence on the summands of the minimal complex at the states of the far class."""
    summands, comps, _ = r.strand
    cls = far_class(r.cone.wt, r.big.states[0])
    at = [a for a, (st, _) in enumerate(summands) if tuple(st) in cls]
    between = sum(1 for (a, b) in comps if a in at and b in at)
    text = ('The far class of the state has %d states. The %d summands at these states have the '
            'homological degrees %s, and %d components go between two of them%s.' % (
                len(cls), len(at), ', '.join('`%d`' % summands[a][1] for a in at), between,
                ', so `check_minimal` holds trivially' if not between else ''))
    return textwrap.fill(text, 97)


def same_cone(r, path):
    """Whether the cone of the retraction is the one stored in the file `path`."""
    new = json.loads(json.dumps(kn.export('', r.reds, r.cone)))
    with open(path) as f:
        old = json.load(f)
    return all(new[k] == old.get(k) for k in new if k != 'case') and set(new) == set(old)


def cone_path(args):
    """The file of the cone of the case `--cone`."""
    return os.path.join(lm.package_folder(args.root, args.package), args.cone, 'cone.json')


def write_case(args, r):
    """Write the data and the Lean module of a case (see the docstring of this script)."""
    name, base = args.case, lm.check_case(args.root, args.case, args.package)
    if not same_cone(r, cone_path(args)):
        sys.exit('klrw_retract: the cone of the case %s is not the cone of this script'
                 % args.cone)
    folder = os.path.join(base, name)
    extra = [m for m in args.imports.split(',') if m]
    cone = '%s.%s' % (args.package, args.cone)
    common = ['KLRW.Certificate.MinimalFarClass', 'KLRW.Certificate.RetractCommand',
              'KLRW.Certificate.RetractSoundness', cone, 'KLRW.Minuscule.Check']
    meta = ['KLRW.Certificate.MinimalFarClass', 'KLRW.Certificate.RetractCommand', cone] + extra
    summands, comps, _ = r.strand
    command = lm.command_text(
        'klrw_retract.py', [args.type, args.rank, args.minuscule, args.state],
        [('--case', name), lm.package_option(args.package), ('--cone', args.cone),
         ('--structure', args.structure), ('--params', args.params), ('--graph', args.graph),
         ('--imports', args.imports)])
    length = len('  retractCertificateResolution .resolution .check_cert') + 2 * len(args.cone)
    fields = dict(name=name, cone=args.cone, cone_file=cone.replace('.', '/') + '.lean',
                  title=args.title, summands=len(summands),
                  gap=' ' if length <= lm.WIDTH else '\n    ',
                  comps=len(comps), idems=sum(1 for e in r.small.idems if e is not None),
                  big=len(r.big.states), state=kc.state_str(r.reds, r.big.states[0]),
                  mirror=lm.mirror_note(r.reds, 'The state'), far=far_text(r),
                  opens=' '.join(m.split('.')[-1] for m in extra[:1]), params=args.params,
                  structure=args.structure, graph=args.graph, command=command)

    def modules(digest):
        minimal, maps = (digest(os.path.join(folder, part + '.json'))
                         for part in ('minimal', 'maps'))
        return {name + '.lean': lm.HEADER + lm.imports(common, meta) +
                CASE.format(minimal=minimal, maps=maps, **fields)}

    lm.check_modules(base, modules(lm.no_digest))
    r.write(folder, args.label, with_cone=False)
    lm.write_modules(base, modules(lm.file_digest))
    print('  wrote the case %s: %s and %s.lean' % (name, folder, folder))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('type')
    ap.add_argument('rank', type=int)
    ap.add_argument('minuscule', type=int, help='the number k of the minuscule weight')
    ap.add_argument('state', help='the cup state of the reference case, "W2 V2 V1 V3 V2 W2"')
    ap.add_argument('--out', help='a folder for cone.json, minimal.json and maps.json')
    ap.add_argument('--case', help='write the data and the Lean module of a case with this name')
    ap.add_argument('--cone', help='with --case: the name of the case of the cone of cubes')
    ap.add_argument('--structure', help='with --case: the Lean name of the structure')
    ap.add_argument('--params', help='with --case: the Lean term of the parameters, which must '
                                     'all be 1: "KLRWParams.one ℤ GRAPH"')
    ap.add_argument('--graph', help='with --case: the Lean term of the diagram')
    ap.add_argument('--imports', default='',
                    help='with --case: modules to import, the first one is also opened')
    lm.add_package_option(ap)
    ap.add_argument('--root', default=os.path.dirname(os.path.dirname(
        os.path.abspath(__file__))), help='with --case: the root of the repository')
    args = ap.parse_args()
    if args.case and not (args.cone and args.structure and args.params and args.graph):
        sys.exit('--case needs --cone, --structure, --params and --graph')
    if args.out and args.case:
        ap.error('--out and --case exclude each other')
    if args.case:
        lm.check_case(args.root, args.case, args.package)
        lm.check_name(args.cone)
        if args.case == args.cone:
            sys.exit('--case and --cone must be different')
        if not os.path.isfile(cone_path(args)):
            sys.exit('there is no cone %s: write it with klrw_cone.py --case' % cone_path(args))
    args.label = '%s%d_w%d' % (args.type, args.rank, args.minuscule)
    args.title = '%s%d, w%d' % (args.type, args.rank, args.minuscule)
    t0 = time.time()
    r = retract(args.type, args.rank, args.minuscule, args.state.split())
    ok = check(r.alg, r.small, r.big, r.f, r.g)
    print('  %s (%.1f s)' % ('all checks passed' if ok else 'A CHECK FAILED', time.time() - t0))
    if ok and args.case:
        write_case(args, r)
    elif ok and args.out:
        r.write(args.out, args.label)
        print('  wrote %s' % args.out)
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    try:
        main()
    except (kb.BraneError, kn.kq.kbc.NoSolution) as err:
        sys.exit('klrw_retract: %s' % err)
