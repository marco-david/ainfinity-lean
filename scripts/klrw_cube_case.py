"""The Lean modules of a case for `scripts/klrw_cube.py --case`: the templates, the reader
`read_part` for cubes of blocks that another generator wrote, and `write_case`, which writes the
data and the modules of the case.  Standard library only."""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_complex as kc  # noqa: E402
import klrw_lean_module as lm  # noqa: E402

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

{blocks_note}

The files of the case are written by

{command}

The script is not trusted: the theorems are about the data that Lean read and checked.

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

{block_last}

end Last

namespace First

{block_first}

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

# The two ways to declare the certificate of a block in the case module, each with its note in
# the module docstring: with its own check (the default), or as data only.
CHECKED_NOTE = """\
The certificates of the blocks are checked here by the command `klrw_certificate`, in compiled
code (`native_decide`). So `cert_summands_length`, `check_cert` and `complex` in the namespaces
`Last` and `First` depend on the axioms that `native_decide` adds. The definition `cert`, and so
the modules `Rows00`, ... and `Resolution`, use only the data of the blocks, not these checks."""

CHECKED_BLOCK = """\
klrw_certificate "{name}/{part}.json" for {structure}
  with {params}"""

UNCHECKED_NOTE = """\
The certificates of the blocks are data only: they are not checked on their own. The checks of
the modules `Rows00`, ... and `Resolution` are about the product `cert`, and they are all that
the theorems of the case use."""

UNCHECKED_BLOCK = """\
/-- The cube of this block: the complex of the export `{part}.json`. It is not checked on its
own: the checks of the case are about the product. -/
def cert : RawCertificate ℤ (Fin {rank}) 2 :=
  certificateOfExport (finOfNat? {rank}) (include_str "{name}/{part}.json")"""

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


def read_part(path, reds, size, base, top):
    """The cube of a block of `size` strands that another generator wrote (the format of
    `klrw_cube.export`); stops if the number of summands is wrong, or the first state (`base`, no
    strand is bound) or the last one (`top`, exactly the strands of the block are bound)."""
    with open(path, encoding='utf8') as f:
        data = json.load(f)
    states = [x['state'] for x in data['summands']]
    if len(states) != 2 ** size:
        sys.exit('klrw_cube: %s has %d summands, but the cube of a block of %d strands has %d'
                 % (path, len(states), size, 2 ** size))
    for what, state, st in (('first', states[0], base), ('last', states[-1], top)):
        if state != kc.state_str(reds, st):
            sys.exit('klrw_cube: %s is not the cube of the block: its %s state is %s, not %s'
                     % (path, what, state, kc.state_str(reds, st)))
    return data


def write_case(args, wt, base, reds, parts):
    """Write the Lean modules and the data of a case (see the docstring of `klrw_cube.py`, whose
    arguments are `args`); `parts` are the pairs of `'last'`, `'first'` and the cube of this block
    as `klrw_cube.export` returns it."""
    name, root = args.case, lm.check_case(args.root, args.case, args.package)
    folder = os.path.join(root, name)
    last, first = (len(data['summands']) for _, data in parts)
    total = last * first
    comps = sum(len(data['differential']) * other
                for (_, data), other in zip(parts, (first, last)))
    extra = [m for m in args.imports.split(',') if m]
    opens = ' '.join(['KLRW'] + [m.split('.')[-1] for m in extra[:1]])
    case = '%s.%s' % (args.package, name)
    common = ['KLRW.Certificate.Command', 'KLRW.Certificate.CubeProduct'] + extra
    meta = common + ['KLRW.Certificate.TypeA']
    strands = lm.wrapped(['.red %d' % x if kind == 'r' else '.black %d' % (x - 1)
                          for kind, x in base], 92, '      ')
    command = lm.command_text(
        'klrw_cube.py', [args.type, args.rank, args.minuscule, args.state],
        [('--weight', args.weight), ('--case', name), lm.package_option(args.package),
         ('--parts', args.parts and os.path.basename(args.parts)),
         ('--structure', args.structure), ('--params', args.params), ('--imports', args.imports),
         ('--no-block-checks', args.no_block_checks),
         ('--row-modules', args.row_modules if args.row_modules != 16 else None),
         ('--jobs', args.jobs if args.jobs != 3 else None)])
    fields = dict(name=name, state=kc.state_str(reds, base), last=last, first=first,
                  total=total, comps=comps, opens=opens, structure=args.structure,
                  params=args.params, strands=strands, rank=wt.rank, command=command)
    block = UNCHECKED_BLOCK if args.no_block_checks else CHECKED_BLOCK
    fields.update(
        blocks_note=UNCHECKED_NOTE if args.no_block_checks else CHECKED_NOTE,
        block_last=block.format(part='last', **fields),
        block_first=block.format(part='first', **fields))
    count = -(-total // args.row_modules)
    ranges = [(lo, min(count, total - lo)) for lo in range(0, total, count)]
    modules = ['%s.Rows%02d' % (case, i) for i in range(len(ranges))]
    chain = ''.join('  replace h := checkRows_append h check_rows_%02d\n' % i
                    for i in range(1, len(ranges)))

    def texts(digest):
        last, first = (digest(os.path.join(folder, part + '.json'))
                       for part in ('last', 'first'))
        out = {name + '.lean': lm.HEADER + lm.imports(
            common + ['KLRW.Certificate.CubeSoundness'], meta) +
            CASE.format(hash_last=last, hash_first=first, **fields)}
        for i, (lo, n) in enumerate(ranges):
            before = [modules[i - args.jobs]] if i >= args.jobs else []
            out['%s/Rows%02d.lean' % (name, i)] = lm.HEADER + lm.imports(
                [case] + before, meta + [case]) + ROWS.format(
                    part='%02d' % i, lo=lo, hi=lo + n - 1, count=n, **fields)
        out[name + '/Resolution.lean'] = lm.HEADER + lm.imports(
            [case, 'KLRW.Certificate.CubeSoundness'] + modules, meta + [case]) + \
            RESOLUTION.format(chain=chain, **fields)
        return out

    lm.check_modules(root, texts(lm.no_digest))
    os.makedirs(folder, exist_ok=True)
    for part, data in parts:
        kc.write_json(os.path.join(folder, part + '.json'), data)
    lm.write_modules(root, texts(lm.file_digest), r'Rows\d{2,}\.lean', name)
    print('%s: the cube of %s as a product, %d x %d summands, %d components, %d row modules'
          % (name, fields['state'], last, first, comps, len(ranges)))
