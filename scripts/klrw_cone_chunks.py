#!/usr/bin/env python3
"""A cone of cubes as a case for Lean with its components in chunks
(`KLRW/Certificate/ConeChunks.lean`).

The input is a cone of cubes as `scripts/klrw_cone.py --out` writes it.  `klrw_cone.py --case`
writes a case in which Lean reads the whole complex in one evaluation.  This script writes a case
with the same theorem in which every evaluation reads only a few chunks of the components:

    python3 scripts/klrw_cone_chunks.py KLRW/Certificate/Sl4Omega2Cone/cone.json \\
        --case Sl4Omega2ConeChunks --label "A3, w2, cone of cubes" --vertices 3 \\
        --structure structureA3 --params "KLRWParams.one ℤ (SimpleGraph.pathGraph 3)" \\
        --imports KLRW.Certificate.Sl4Omega2,KLRW.Certificate.TypeA

Every summand has a label: its homological degree, or with `--chunk-bits T` its number in the
complex without its last `T` binary digits, so that `2^T` summands that follow each other have the
same label.  The chunk `(k, .inl l)` has the components from the summands with the label `l` of
the block (the cube) of the named state `k` that stay inside the block, and the chunk
`(k, .inr l)` has their components to other blocks.  In the folder `KLRW/Certificate/NAME/` the
script writes

* `summands.json`, `blockKK_inLLLL.json` and `blockKK_outLLLL.json`: the summands and the chunks;
* `Setup.lean`: the summands, the named states, the keys of the chunks and the list of the parts;
* `Summands.lean`: the tests that need no component (`checkConeSummands`);
* `DataKKInLLLL.lean`, `DataKKOutLLLL.lean`: the chunks, as functions of `Unit`, so that compiled
  code computes a chunk only when a test asks for it.  With `--data-group G` one module
  `DataKKFromLLLL.lean` has the chunks of `G` labels of a block that follow each other (`LLLL`
  is the first of them), and with `--block-data` one module `DataKK.lean` has all chunks of a
  block;
* `PartNNN.lean`: the tests of one part (`checkConePart`).  There is one part for every block,
  with the tests of the leading maps of the cube, which loads the chunks inside the block, and
  one for every block and label, with the tests of its two chunks and the rows of `d ; d = 0`.
  With `--rows N` the rows are divided further, into parts with at most `N` rows.  With
  `--block-parts` there is one part for every block, with all its tests and rows.  With
  `--parts-per-module M` one module `PartNNNToNNN.lean` tests `M` parts that follow each other,
  one theorem for each.

and, next to the folder, the module `NAME.lean`, which puts the results together by lemmas: it
evaluates nothing.  Every module of a part imports only the modules of the chunks that it loads:
those of its rows and those of the summands that its rows reach in one step.

For a case with many parts, `--block-setup` divides the two modules that would have a definition
or a proof for every part.  `Setup.lean` then has the summands, the named states and the keys only,
and the folder has in addition

* `SetupKK.lean`: the parts of the block `KK` (`blockPartsKK`);
* `Parts.lean`: the list of all parts, `parts`;
* `Comps.lean`: the table of all chunks, `comps`;
* `ChecksKK.lean`: the parts of the block `KK` pass their tests for `comps` (`check_blockPartsKK`).

A module of parts imports `SetupKK` for the blocks of its parts only, and `NAME.lean` refers to the
theorems of the parts through the theorems `check_blockPartsKK`.

For a cone that is too large for one file, `klrw_gen cone --chunks DIR [--chunk-bits T]` writes
the files of the summands and of the chunks itself, with `index.json`, and this script takes the
folder `DIR` in the place of the cone file.  It then reads the index only, and a part loads all
chunks that the targets of its two chunks may need, which can be more than its rows need.

Nothing here is trusted: Lean checks the files.  Components with the same source are written
together, as the reader of Lean expects (`KLRW/Certificate/ExportChunks.lean`).
"""
import argparse
import hashlib
import json
import os
import shutil
import sys
import textwrap
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_complex as kc  # noqa: E402
import klrw_cone as kn  # noqa: E402
import klrw_cube as kq  # noqa: E402


class Part:
    """One part of the work, the fields of `KLRW.Certificate.ConePart`; `title` says what it
    tests, and `block` is the block of its rows or of its cube."""

    def __init__(self, block, title, load, **fields):
        self.block, self.title, self.fields = block, title, fields
        self.load = sorted(load, key=order)

    def lean(self, indent):
        """The part as a Lean term, on lines that start with `indent` after the first one."""
        lines = ['load := ' + key_list(self.load, indent + '    ')]
        for name in ('chunks', 'maps', 'moves', 'lo', 'n', 'labels'):
            if self.fields.get(name):
                value = self.fields[name]
                if name == 'chunks':
                    value = key_list(value, indent + '    ')
                lines.append('%s := %s' % (name, value))
        return '{ ' + (',\n' + indent + '  ').join(lines) + ' }'


def order(key):
    """The order of the keys `(block, inner, label)`: by block and label, first the components
    inside the block."""
    return key[0], key[2], not key[1]


def lean_key(key):
    return '(%d, .%s %d)' % (key[0], 'inl' if key[1] else 'inr', key[2])


def key_list(keys, indent):
    return '[%s]' % kq.wrapped([lean_key(key) for key in keys], 84 - len(indent), indent)


def chunk_name(key):
    """The Lean name of the chunk of a key."""
    return 'chunk%02d%s%04d' % (key[0], 'In' if key[1] else 'Out', key[2])


def chunk_file(key):
    return 'block%02d_%s%04d.json' % (key[0], 'in' if key[1] else 'out', key[2])


class Cone:
    """The data of a cone that the modules need: its blocks, the labels of the summands, and
    for every chunk its size and where its file comes from.  `bits` is the number `T` of
    `--chunk-bits`, or `None` if the labels are the homological degrees.  `chunks` has the
    components of the chunks, if they are in memory, and `targets` the targets of the components
    of a summand; otherwise `reach` lists for a chunk the blocks and labels of its targets."""

    def __init__(self, blocks, lab, bits):
        self.blocks, self.lab, self.bits = blocks, lab, bits
        self.block = [k for k, (_, size, _) in enumerate(blocks) for _ in range(size)]
        if len(self.block) != len(lab):
            sys.exit('klrw_cone_chunks: the blocks do not have as many summands as the complex')
        self.chunks = self.targets = self.reach = self.folder = None
        self.sizes, self.label, self.summands = {}, '', None

    @classmethod
    def from_data(cls, data, bits):
        """The cone of a file of `scripts/klrw_cone.py --out` or `klrw_gen cone --out`."""
        cone = cls([(blk['first'], blk['size'], blk['state']) for blk in data['blocks']],
                   [x['h'] if bits is None else i >> bits
                    for i, x in enumerate(data['summands'])], bits)
        index = {x['id']: i for i, x in enumerate(data['summands'])}
        cone.chunks, cone.targets = defaultdict(list), defaultdict(set)
        for x in data['differential']:
            a, b = index[x['src']], index[x['tgt']]
            cone.chunks[cone.key(a, b)].append(dict(x, src=a, tgt=b))
            cone.targets[a].add(b)
        for chunk in cone.chunks.values():
            chunk.sort(key=lambda x: (x['src'], x['tgt']))
        cone.sizes = {key: len(chunk) for key, chunk in cone.chunks.items()}
        cone.summands = {'summands': [dict(x, id=i) for i, x in enumerate(data['summands'])],
                         'differential': [], 'conventions': data.get('conventions', '')}
        cone.label = data.get('case', '')
        return cone.finish()

    @classmethod
    def from_folder(cls, folder):
        """The cone of a folder of `klrw_gen cone --chunks`.  Only `index.json` is read."""
        with open(os.path.join(folder, 'index.json')) as f:
            index = json.load(f)
        cone = cls([(blk['first'], blk['size'], blk['state']) for blk in index['blocks']],
                   [l for blk in index['blocks'] for l in blk['labels']], index['label_bits'])
        cone.folder, cone.reach, cone.label = folder, {}, index.get('case', '')
        for chunk in index['chunks']:
            key = (chunk['block'], chunk['inner'], chunk['label'])
            if chunk['file'] != chunk_file(key):
                sys.exit('klrw_cone_chunks: unexpected name of a chunk file: ' + chunk['file'])
            cone.sizes[key] = chunk['components']
            cone.reach[key] = [tuple(x) for x in chunk['reach']]
        return cone.finish()

    def finish(self):
        self.keys = sorted(self.sizes, key=order)
        return self

    def lean_label(self):
        """The labels of the summands as a Lean function of the number of the summand."""
        if self.bits is None:
            return '(degreeFrom (summandDegrees (summands ())))'
        return '(· / %d)' % 2 ** self.bits

    def key(self, a, b):
        k = self.block[a]
        return k, k == self.block[b], self.lab[a]

    def source_keys(self, a):
        """The keys of the chunks that may contain components with source `a`."""
        return self.keys_at(self.block[a], self.lab[a])

    def keys_at(self, k, l):
        """The keys of the chunks that may contain components from the block `k` and the
        label `l`."""
        return {key for key in ((k, True, l), (k, False, l)) if key in self.sizes}

    def target_keys(self, k, l, rows):
        """Keys of chunks that contain all components from the targets of the components of
        the rows `rows`, which lie in the block `k` and have the label `l`.  If the components
        are not in memory, this is a bound from the index: all chunks that the targets of the
        two chunks of the rows may need."""
        out = set()
        if self.targets is not None:
            for a in rows:
                for b in self.targets[a]:
                    out |= self.source_keys(b)
            return out
        for key in self.keys_at(k, l):
            for k1, l1 in self.reach[key]:
                out |= self.keys_at(k1, l1)
        return out

    def write_files(self, folder):
        """Write `summands.json` and the files of the chunks into `folder`."""
        if self.folder is None:
            kc.write_json(os.path.join(folder, 'summands.json'), self.summands)
            for key in self.keys:
                kc.write_json(os.path.join(folder, chunk_file(key)),
                              {'differential': self.chunks[key]})
        elif os.path.realpath(self.folder) != os.path.realpath(folder):
            for name in ['summands.json'] + [chunk_file(key) for key in self.keys]:
                shutil.copyfile(os.path.join(self.folder, name), os.path.join(folder, name))

    def rows(self, k):
        """The summands of the block `k`, by their labels."""
        first, size, _ = self.blocks[k]
        out = defaultdict(list)
        for a in range(first, first + size):
            out[self.lab[a]].append(a)
        return sorted(out.items())

    def block_part(self, k):
        """The part with all work for the block `k`: its chunks, the leading maps of its cube,
        the components of the complex of standard modules that start there, and its rows."""
        first, size, _ = self.blocks[k]
        own = [key for key in self.keys if key[0] == k]
        load = set(own)
        for l, rows in self.rows(k):
            load |= self.target_keys(k, l, rows)
        return Part(k, 'all components and rows of the block %d' % k, load, chunks=own,
                    maps=[k], moves=[k], lo=first, n=size,
                    labels=[l for l, _ in self.rows(k)])

    def parts(self, max_rows, by_block=False):
        """The parts of the work: for every block one part with the leading maps of its cube,
        and the parts with its rows, by label.  With `by_block`, one part for every block."""
        if by_block:
            return [self.block_part(k) for k in range(len(self.blocks))]
        out = []
        for k in range(len(self.blocks)):
            out.append(Part(k, 'the leading maps of the cube of the block %d' % k,
                            [key for key in self.keys if key[0] == k and key[1]], maps=[k]))
            for l, rows in self.rows(k):
                step = max_rows or len(rows)
                for i in range(0, len(rows), step):
                    out.append(self.row_part(k, l, rows[i:i + step], i == 0))
        return out

    def row_part(self, k, l, rows, leading):
        """The part with the rows `rows` of the block `k` and the label `l`.  The leading one
        of a label also tests the two chunks of the label."""
        load = self.keys_at(k, l) | self.target_keys(k, l, rows)
        fields = dict(lo=rows[0], n=rows[-1] + 1 - rows[0], labels=[l])
        title = 'the rows with the label %d from %d to %d of the block %d' % (
            l, rows[0], rows[-1], k)
        if leading:
            fields['chunks'] = sorted(self.keys_at(k, l), key=order)
            if fields['chunks']:
                title += ',\nand the components that start at the summands with this label'
            if self.blocks[k][0] in rows:
                fields['moves'] = [k]
        return Part(k, title, load, **fields)


SETUP = """/-! # The case `{label}` in chunks: the summands{comma} the named states and {what}

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

The complex is a cone of cubes with {count} blocks, {summands} summands and {comps} components in
{chunks} chunks. This module has its summands, the named states of the blocks{comma} {contents}

Lake does not track the data files. The SHA-256 hash of `summands.json` is recorded here, so that
this module is rebuilt when the data is regenerated:
`{hash}`
-/

@[expose] public section

namespace KLRW.Certificate.{name}

open {opens}

set_option compiler.extract_closed false in
/-- The summands of the complex, read from `{name}/summands.json`. This is a function,
so that compiled code reads the file only when a test asks for the summands. -/
@[no_expose] def summands (_ : Unit) : List (RawSummand {ring} (Fin {vertices}) 2) :=
  (certificateOfExport (finOfNat? {vertices}) (include_str "summands.json")).summands

/-- The {count} named states, in the order of the blocks of the complex. -/
def states : List (KLRWObject {structure}) :=
  [{states}]
{keys}{parts}
end KLRW.Certificate.{name}
"""

# What the module `Setup` contains, without and with `--block-setup`.
CONTENTS = """the keys of the
chunks, and the {parts_count} parts `part{zero}`, ... that the modules `{first_module}`, ... \
of this
folder test."""

CONTENTS_BLOCK_SETUP = """and the keys of the
chunks. The modules `Setup00`, ... of this folder have the {parts_count} parts of the check,
those of one block each."""

KEYS = """
/-- The keys of the chunks: `(k, .inl l)` for the components from the summands with the label `l`
of the block `k` that stay inside the block, and `(k, .inr l)` for their components to other
blocks. The label of a summand is {label_text}. -/
def keys : List (ℕ × (ℕ ⊕ ℕ)) :=
  {keys}
"""

BLOCK_KEYS = """
/-- The keys of the chunks of the block {block}. -/
def keys{block:02d} : List (ℕ × (ℕ ⊕ ℕ)) :=
  {keys}
"""

PARTS = """
/-- The parts of the check. -/
def parts : List ConePart :=
  [{names}].flatten
"""

BLOCK_PARTS = """
/-- The parts of the block {block}. -/
def blockParts{block:02d} : List ConePart :=
  [{names}].flatten
"""

BLOCK_SETUP = """/-! # The case `{label}` in chunks: the parts of the block {block}

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

The parts {first} to {last} of the check, which test the components and the rows of this block.
-/

@[expose] public section

namespace KLRW.Certificate.{name}
{parts}
end KLRW.Certificate.{name}
"""

ALL_PARTS = """/-! # The case `{label}` in chunks: the parts

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

The list of the {parts_count} parts of the check, block by block.
-/

@[expose] public section

namespace KLRW.Certificate.{name}
{parts}
end KLRW.Certificate.{name}
"""

PART_DEF = """
/-- The part {number} of the check: it tests {title}. -/
def part{number} : ConePart :=
  {part}
"""

GROUP = """
/-- The parts {first} to {last} of the check. -/
def {group} : List ConePart :=
  [{parts}]
"""

SUMMANDS = """/-! # The case `{label}` in chunks: the summands

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

The tests that need no component of the complex. They are compiled evaluations: the two theorems of
this module depend on the axioms that `native_decide` adds for them.
-/

public section

namespace KLRW.Certificate.{name}

open {opens}

/-- The summands were read: the complex has {summands} summands. This is a compiled evaluation: it
depends on an axiom that `native_decide` adds for it. -/
theorem length_summands : (summands ()).length = {summands} := by
  native_decide

/-- The summands are those of the cubes of the named states, and the parts cover all work
(`checkConeSummands`). This is a compiled evaluation: it depends on an axiom that `native_decide`
adds for it. -/
theorem check_summands : checkConeSummands
    ({params}) {structure} (summands ()) keys states
    {deg} parts = true := by
  native_decide

end KLRW.Certificate.{name}
"""

DATA = """/-! # The case `{label}` in chunks: components of the block {block}{labels}

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

The components are functions, so that compiled code reads a file only when a test asks for its
chunk. A file that cannot be read gives no components.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated:
{hashes}
-/

public section

namespace KLRW.Certificate.{name}
{definitions}
end KLRW.Certificate.{name}
"""

CHUNK = """
set_option compiler.extract_closed false in
/-- The components {what} (number: {size}). -/
def {chunk} (_ : Unit) : List (RawComponent {ring} (Fin {vertices}) 2) :=
  componentsOfExport (finOfNat? {vertices}) (include_str "{file}")
"""

PART = """/-! # The case `{label}` in chunks: part {number}

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

This part tests {title}.
It is a compiled evaluation: the theorem of this module depends on an axiom that `native_decide`
adds for it. The part and the table of its chunks are definitions, so that the statement is a
short term: Lean counts the evaluation against the limit of the elaborator and would stop at a
long statement after a long evaluation.
-/

@[expose] public section

namespace KLRW.Certificate.{name}

open {opens}
{checks}
end KLRW.Certificate.{name}
"""

PARTS_MODULE = """/-! # The case `{label}` in chunks: the parts {first} to {last}

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

One theorem for each of these parts; the definition of a part says what it tests. The theorems are
compiled evaluations: each depends on an axiom that `native_decide` adds for it. The parts and the
tables of their chunks are definitions, so that the statements are short terms: Lean counts an
evaluation against the limit of the elaborator and would stop at a long statement after a long
evaluation.
-/

@[expose] public section

namespace KLRW.Certificate.{name}

open {opens}
{checks}
end KLRW.Certificate.{name}
"""

PART_CHECK = """
/-- The chunks that the part {number} loads, by their keys. A chunk is read when it is asked
for. -/
def chunks{number} : ℕ × (ℕ ⊕ ℕ) → List (RawComponent {ring} (Fin {vertices}) 2) :=
  chunkOf
    [{table}]

/-- The tests of the part {number} of `parts` succeed. This is a compiled evaluation: it depends on
an axiom that `native_decide` adds for it. -/
theorem check_part_{number} : checkConePart
    ({params}) {structure} (summands ()) keys
    chunks{number} states {deg} part{number} = true := by
  native_decide
"""

CASE = """/-! # The cup module of the case `{label}`: a projective resolution, checked in chunks

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

The certificate `cert` is a complex of {summands} summands with {comps} components: the cubes of
the {count} named states `states`, one after the other, and the components between them. The
first named state is

`{state}`.

The components are given in {chunks} chunks (`KLRW/Certificate/ConeChunks.lean`), and no evaluation
reads all of them. The modules of the folder of this case run the checks in {parts_count} parts.
This module puts them together by lemmas and evaluates nothing.

* `cert`, `check_cert`: the complex, and the check that its differential squares to zero.
* `check_cone`: the complex is an iterated cone over the named states (`checkCone`).
* `resolution`: **the complex is a projective resolution of the cup module of the first named
  state**, the submodule of `A / A f A` generated by the class of its idempotent, where `f` is
  the violated idempotent. There is no witness of exactness: a complex that is an iterated cone
  over the named states is a resolution (`KLRW/FreeStrand/NamedCone.lean`).

The script is not trusted: the theorems are about the data that Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): the declarations{part_checks}00`, ...,
`check_parts`, `check_cert`, `check_cone`, `resolution` and `resolution_complex` depend on the
axioms that `native_decide` adds for the theorems `check_summands` and `check_part_{zero}`, ...
of the folder, that is, on the correctness of the Lean compiler.
-/

@[expose] public section

namespace KLRW.Certificate.{name}

open CategoryTheory {opens}

{notation}{comps_def}
/-- The certificate: the summands and the components of all chunks. It is marked `noncomputable`
because no evaluation should load the whole certificate. -/
noncomputable def cert : RawCertificate {ring} (Fin {vertices}) 2 :=
  .ofChunks (summands ()) keys comps
{groups}
/-- All parts pass their tests. It depends on the `native_decide` axioms of the theorems
`check_part_{zero}`, ... of the parts. -/
theorem check_parts : ∀ r ∈ parts,
    checkConePart θ₁ {structure} (summands ()) keys comps states deg₁ r = true := by
  simp only [parts, List.forall_mem_flatten, List.forall_mem_cons]
  exact ⟨{group_proofs}, fun _ h => nomatch h⟩

/-- The certificate passes the check: its summands are idempotents, its components are homogeneous
morphisms between them, and the differential squares to zero. It depends on the `native_decide`
axioms of `check_summands` and `check_parts`. -/
theorem check_cert : cert.check θ₁ {structure} = true :=
  check_ofChunks_of_checkConePart check_summands check_parts

/-- The certificate is an iterated cone over the named states. It depends on the `native_decide`
axioms of `check_summands` and `check_parts`. -/
theorem check_cone : checkCone θ₁ {structure} cert states = true :=
  checkCone_ofChunks_of_checkConePart check_summands check_parts

/-- The structure of the case has weight zero. -/
theorem weight_eq_zero : {structure}.weight = 0 := by decide +kernel

/-- **The projective resolution of the cup module of the first named state** that the
certificate describes. It depends on the `native_decide` axioms of `check_cert` and
`check_cone`. -/
noncomputable def resolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ {structure})
      (Submodule.span (KLRWAlg θ₁ {structure})
        {{(Submodule.Quotient.mk (idemMorph θ₁ (states[0]'(by decide))) :
          KLRWAlg θ₁ {structure} ⧸
            (TwoSidedIdeal.span {{violatedIdem θ₁ {structure}}}).asIdeal)}})) :=
  coneCertificateResolution weight_eq_zero (fun _ => isUnit_one) (fun _ => isUnit_one)
    (fun _ => isUnit_one) check_cert check_cone ⟨0, by decide⟩ (by decide +kernel)

/-- The complex of `resolution` is the complex of projective left modules of the certificate.
It depends on the `native_decide` axioms of `check_cert` and `check_cone`. -/
theorem resolution_complex : resolution.complex =
    leftChainComplex (cert.toIdempotentSumComplexOfCheck θ₁ {structure} check_cert) := rfl

end KLRW.Certificate.{name}
"""

NOTATION = """/-- The parameters of the case. -/
local notation "θ₁" => {params}

/-- The labels of the summands: {label_text}. -/
local notation "deg₁" => {deg}
"""

COMPS_DEF = """
/-- The chunks of the components, by their keys. A chunk is read when it is asked for. -/
def comps : ℕ × (ℕ ⊕ ℕ) → List (RawComponent {ring} (Fin {vertices}) 2) :=
  coneChunks
    [{tables}]
"""

COMPS = """/-! # The case `{label}` in chunks: the table of the chunks

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

The components of the complex as a function of the keys of the {chunks} chunks.
-/

@[expose] public section

namespace KLRW.Certificate.{name}
{comps_def}
end KLRW.Certificate.{name}
"""

GROUP_PROOF = """
/-- The parts {first} to {last} pass their tests. It depends on the `native_decide` axioms of the
theorems `check_part_{first}`, ..., `check_part_{last}`. -/
theorem check_{group} : ∀ r ∈ {group},
    checkConePart θ₁ {structure} (summands ()) keys comps states deg₁ r = true := by
  simp only [{group}, List.forall_mem_cons]
  exact ⟨{proofs},
    fun _ h => nomatch h⟩
"""

BLOCK_CHECKS = """/-! # The case `{label}` in chunks: the checks of the block {block}

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

The parts {first} to {last} of the check, those of this block, pass their tests for the table of
all chunks. This module evaluates nothing. Its theorems depend on the axioms that `native_decide`
adds for the theorems `check_part_{first}`, ..., `check_part_{last}`. The proofs by `rfl` look up
every chunk of a part in the table, so their length and their depth grow with the number of chunks,
and the limits of Lean for both are raised here.
-/

public section

set_option maxRecDepth {depth}
-- a long but finite reduction: one lookup in the table for every chunk that a part loads
set_option maxHeartbeats 0

namespace KLRW.Certificate.{name}

open {opens}

{notation}{groups}
/-- The parts of the block {block} pass their tests. It depends on the `native_decide` axioms of
the theorems `check_part_{first}`, ..., `check_part_{last}`. -/
theorem check_blockParts{block:02d} : ∀ r ∈ blockParts{block:02d},
    checkConePart θ₁ {structure} (summands ()) keys comps states deg₁ r = true := by
  simp only [blockParts{block:02d}, List.forall_mem_flatten, List.forall_mem_cons]
  exact ⟨{group_proofs}, fun _ h => nomatch h⟩

end KLRW.Certificate.{name}
"""

# The number of parts in one list of Lean: longer lists reach the recursion limit of Lean.
GROUP_SIZE = 40


def sha256(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def write_module(folder, name, public, meta, text):
    with open(os.path.join(folder, name + '.lean'), 'w') as f:
        f.write(kq.HEADER + kq.imports(public, meta) + text)


def table(keys, indent):
    """The entries of a table of chunks for `KLRW.Certificate.chunkOf`."""
    return kq.wrapped(['(%s, %s)' % (lean_key(key), chunk_name(key)) for key in keys],
                      94 - len(indent), indent)


def data_modules(cone, group, block_data):
    """The data modules: for the name of each, the keys of its chunks and the end of its title.
    A module has one chunk, or the chunks of `group` labels of a block that follow each other, or
    with `block_data` those of all labels of a block."""
    if not group and not block_data:
        return {'Data%02d%s%04d' % (key[0], 'In' if key[1] else 'Out', key[2]): ([key], '')
                for key in cone.keys}
    modules = {}
    for k in range(len(cone.blocks)):
        keys = [key for key in cone.keys if key[0] == k]
        labels = sorted({key[2] for key in keys})
        step = len(labels) if block_data else group
        for i in range(0, len(labels), step or 1):
            some = labels[i:i + step]
            name, title = 'Data%02d' % k, ''
            if not block_data:
                name += 'From%04d' % some[0]
                title = ', labels %d to %d' % (some[0], some[-1])
            modules[name] = [key for key in keys if some[0] <= key[2] <= some[-1]], title
    return modules


def write_data(folder, cone, fields, group, block_data):
    """Write the summands, the chunks and the data modules; the result gives the module of each
    chunk."""
    cone.write_files(folder)
    modules = data_modules(cone, group, block_data)
    for name, (keys, title) in modules.items():
        text = ''
        for key in keys:
            what = 'from the summands with the label %d of the block %d,\n%s' % (
                key[2], key[0], 'inside the block' if key[1] else 'to other blocks')
            text += CHUNK.format(size=cone.sizes[key], what=what, chunk=chunk_name(key),
                                 file=chunk_file(key), **fields)
        hashes = '\n'.join('`%s`' % sha256(os.path.join(folder, chunk_file(key)))
                           for key in keys)
        write_module(folder, name, ['KLRW.Certificate.ExportChunks'], [], DATA.format(
            block=keys[0][0], labels=title, hashes=hashes, definitions=text, **fields))
    return {key: name for name, (keys, _) in modules.items() for key in keys}


class Numbering:
    """The numbers of the parts, the groups of parts that Lean has as one list, and the modules
    that test the parts.  With `block_setup` no group has parts of two blocks; with `wrap` long
    lines of the docstrings of the parts are broken."""

    def __init__(self, parts, per_module, block_setup, wrap):
        self.parts, self.block_setup, self.wrap = parts, block_setup, wrap
        width = max(3, len(str(len(parts) - 1)))
        self.number = ('%%0%dd' % width).__mod__
        self.blocks = defaultdict(list)
        for i, part in enumerate(parts):
            self.blocks[part.block].append(i)
        ranges = self.blocks.values() if block_setup else [range(len(parts))]
        self.groups = [self.group(n, g) for n, g in enumerate(
            some[i:i + GROUP_SIZE] for some in ranges for i in range(0, len(some), GROUP_SIZE))]
        self.modules = {}
        for i in range(0, len(parts), per_module):
            some = range(i, min(i + per_module, len(parts)))
            name = 'Part' + self.number(i)
            if len(some) > 1:
                name += 'To' + self.number(some[-1])
            self.modules[name] = some

    def group(self, n, some):
        return dict(group='parts%02d' % n, first=self.number(some[0]),
                    last=self.number(some[-1]), some=some)

    def groups_of(self, block):
        return [g for g in self.groups if self.parts[g['some'][0]].block == block]

    def modules_of(self, block):
        """The modules that test parts of a block."""
        return [name for name, some in self.modules.items()
                if any(self.parts[i].block == block for i in some)]

    def definitions(self, groups):
        """The parts and the groups of parts as Lean definitions."""
        out = ''
        for i in (i for g in groups for i in g['some']):
            part, number = self.parts[i], self.number(i)
            out += PART_DEF.format(number=number, title=part.title, part=part.lean('  '))
        return (shorten(out) if self.wrap else out) + ''.join(GROUP.format(parts=kq.wrapped(
            ['part' + self.number(i) for i in g['some']], 90, '    '), **g) for g in groups)

    def proofs(self, groups, fields):
        """The theorems for the groups of parts."""
        return ''.join(GROUP_PROOF.format(proofs=',\n    '.join(
            'checkConePart_of_load check_part_%s rfl' % self.number(i) for i in g['some']),
            **g, **fields) for g in groups)


def shorten(text):
    """The text with a line break in every line that is too long for Lean's style."""
    def wrap(line):
        lines = textwrap.wrap(line.replace(' -/', '\0-/'), 100, break_long_words=False)
        return '\n'.join(lines).replace('\0', ' ')
    return '\n'.join(wrap(line) if len(line) > 100 else line for line in text.split('\n'))


def write_setup(folder, cone, num, fields, extra):
    """Write the modules with the summands, the named states, the keys and the parts."""
    reds = [tok for tok in cone.blocks[0][2].split() if tok[0] == 'W']
    states = ',\n    '.join('.ofList [%s] (by decide +kernel)' % kq.wrapped(
        ['.red %d' % x if kind == 'r' else '.black %d' % (x - 1)
         for kind, x in kn.parse_state(reds, st)], 62, '      ') for _, _, st in cone.blocks)
    if num.block_setup:
        comma, what, contents, parts = '', 'the keys', CONTENTS_BLOCK_SETUP, ''
        blocks = range(len(cone.blocks))
        keys = ''.join(BLOCK_KEYS.format(block=k, keys=key_list(
            [key for key in cone.keys if key[0] == k], '    ')) for k in blocks)
        keys += KEYS.format(keys='[%s].flatten' % kq.wrapped(
            ['keys%02d' % k for k in blocks], 80, '    '), **fields)
    else:
        comma, what, contents = ',', 'the parts', CONTENTS
        keys = KEYS.format(keys=key_list(cone.keys, '    '), **fields)
        parts = num.definitions(num.groups) + PARTS.format(
            names=kq.wrapped([g['group'] for g in num.groups], 90, '    '))
    write_module(
        folder, 'Setup', ['KLRW.Certificate.ConeChunks', 'KLRW.Certificate.ExportChunks'] + extra,
        ['KLRW.Certificate.ConeChunks'] + extra,
        SETUP.format(hash=sha256(os.path.join(folder, 'summands.json')), states=states, keys=keys,
                     parts=parts, comma=comma, what=what,
                     contents=contents.format(first_module=next(iter(num.modules)), **fields),
                     **fields))
    if num.block_setup:
        for k, some in num.blocks.items():
            groups = num.groups_of(k)
            write_module(folder, 'Setup%02d' % k, ['KLRW.Certificate.ConeChunks'], [],
                         BLOCK_SETUP.format(
                             block=k, first=num.number(some[0]), last=num.number(some[-1]),
                             parts=num.definitions(groups) + BLOCK_PARTS.format(
                                 block=k, names=kq.wrapped([g['group'] for g in groups], 90,
                                                           '    ')), **fields))
        write_module(folder, 'Parts', [fields['prefix'] + 'Setup%02d' % k for k in num.blocks], [],
                     ALL_PARTS.format(parts=PARTS.format(names=kq.wrapped(
                         ['blockParts%02d' % k for k in num.blocks], 90, '    ')), **fields))


def write_parts(folder, num, module, fields, extra):
    """Write the modules that test the parts; `module` gives the data module of a chunk."""
    prefix = fields['prefix']
    for name, some in num.modules.items():
        blocks = {num.parts[i].block for i in some} if num.block_setup else ()
        used = {'KLRW.Certificate.ConeChunks', prefix + 'Setup'}
        used |= {prefix + 'Setup%02d' % k for k in blocks}
        checks = ''
        for i in some:
            load = [key for key in num.parts[i].load if key in module]
            used |= {prefix + module[key] for key in load}
            checks += PART_CHECK.format(number=num.number(i), table=table(load, '    '), **fields)
        text = PART if len(some) == 1 else PARTS_MODULE
        write_module(folder, name, used, used | set(extra), text.format(
            number=num.number(some[0]), title=num.parts[some[0]].title, checks=checks,
            first=num.number(some[0]), last=num.number(some[-1]), **fields))


def write_case(args, cone):
    """Write the data and the Lean modules of the case (see the docstring of this script)."""
    name, comps = args.case, sum(cone.sizes.values())
    parts = cone.parts(args.rows, args.block_parts)
    # Without the options for many parts the output stays as it was, with some docstrings of
    # more than 100 characters in a line for numbers with many digits.
    wrap = bool(args.block_setup or args.data_group or args.parts_per_module > 1)
    num = Numbering(parts, args.parts_per_module, args.block_setup, wrap)
    root = os.path.join(args.root, 'KLRW', 'Certificate')
    folder, prefix = os.path.join(root, name), 'KLRW.Certificate.%s.' % name
    os.makedirs(folder, exist_ok=True)
    extra = [m for m in args.imports.split(',') if m]
    fields = dict(
        name=name, label=args.label or cone.label or name, params=args.params, ring=args.ring,
        structure=args.structure, vertices=args.vertices, count=len(cone.blocks), prefix=prefix,
        opens=' '.join(m.split('.')[-1] for m in extra[:1]) or 'KLRW',
        summands=len(cone.lab), comps=comps, parts_count=len(parts), chunks=len(cone.keys),
        state=cone.blocks[0][2], deg=cone.lean_label(), zero=num.number(0),
        label_text='its homological degree' if cone.bits is None else
        'its number divided by %d' % 2 ** cone.bits)
    fields['notation'] = NOTATION.format(**fields)
    module = write_data(folder, cone, fields, args.data_group, args.block_data)
    write_setup(folder, cone, num, fields, extra)
    checks = ['KLRW.Certificate.ConeChunks', prefix + 'Setup']
    if num.block_setup:
        checks.append(prefix + 'Parts')
    write_module(folder, 'Summands', checks, checks + extra, SUMMANDS.format(**fields))
    write_parts(folder, num, module, fields, extra)
    tables = ',\n    '.join('[%s]' % table([key for key in cone.keys if key[0] == k], '      ')
                           for k in range(len(cone.blocks)))
    comps_def, data = COMPS_DEF.format(tables=tables, **fields), sorted(set(module.values()))
    if num.block_setup:
        write_module(folder, 'Comps', ['KLRW.Certificate.ConeChunks'] + [prefix + m for m in data],
                     [], COMPS.format(comps_def=comps_def, **fields))
        for k, some in num.blocks.items():
            groups = num.groups_of(k)
            write_module(
                folder, 'Checks%02d' % k, [prefix + m for m in ['Comps', 'Setup', 'Setup%02d' % k]
                                           + num.modules_of(k)], [],
                BLOCK_CHECKS.format(
                    block=k, depth=max(4000, 20 * max(len(parts[i].load) for i in some)),
                    first=num.number(some[0]), last=num.number(some[-1]),
                    groups=num.proofs(groups, fields), group_proofs=kq.wrapped(
                        ['check_' + g['group'] for g in groups], 80, '    '), **fields))
        names = ['Summands'] + ['Checks%02d' % k for k in num.blocks]
        comps_def = groups = ''
        proofs = ['check_blockParts%02d' % k for k in num.blocks]
        part_checks = '\n`check_blockParts'
    else:
        names = ['Summands'] + data + list(num.modules)
        groups = num.proofs(num.groups, fields)
        proofs = ['check_' + g['group'] for g in num.groups]
        part_checks = ' `check_parts'
    write_module(root, name, ['KLRW.Certificate.ConeSoundness'] + [prefix + m for m in names], [],
                 CASE.format(comps_def=comps_def, groups=groups,
                             group_proofs=kq.wrapped(proofs, 70 if num.block_setup else 80,
                                                     '    '),
                             part_checks=part_checks, **fields))
    largest = max(sum(cone.sizes.get(key, 0) for key in r.load) for r in parts)
    print('wrote the case %s: %d summands, %d components in %d chunks, %d parts; a part loads at '
          'most %d components' % (name, len(cone.lab), comps, len(cone.keys), len(parts),
                                  largest))
    print('%d data modules, %d modules of parts' % (len(set(module.values())), len(num.modules)))


def positive(text):
    """A positive number, for the options that give the size of a group."""
    if int(text) < 1:
        raise argparse.ArgumentTypeError('not a positive number: ' + text)
    return int(text)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('data', help='the cone: a JSON file of scripts/klrw_cone.py or klrw_gen '
                    'cone --out, or a folder of klrw_gen cone --chunks')
    ap.add_argument('--case', required=True, help='the name of the case')
    ap.add_argument('--label', help='the title of the case (default: the one in the data)')
    ap.add_argument('--structure', required=True, help='the Lean name of the structure')
    ap.add_argument('--params', required=True, help='the Lean term of the parameters')
    ap.add_argument('--vertices', required=True, type=int,
                    help='the number `n` of vertices of the graph, whose type is `Fin n`')
    ap.add_argument('--ring', default='ℤ', help='the ring of the parameters (default: ℤ)')
    ap.add_argument('--imports', default='',
                    help='modules to import, the first one is also opened')
    ap.add_argument('--chunk-bits', type=int, metavar='T',
                    help='label a summand by its number without the last T binary digits, '
                    'not by its degree (for a cone file; a folder has its labels)')
    ap.add_argument('--rows', type=int, default=0,
                    help='the largest number of rows of a part (default: no bound)')
    ap.add_argument('--block-parts', action='store_true',
                    help='one part for every block, with all its tests and rows (small cases)')
    data = ap.add_mutually_exclusive_group()
    data.add_argument('--data-group', type=positive, metavar='G',
                      help='one data module for the chunks of G labels of a block that follow '
                      'each other (default: one for every chunk)')
    data.add_argument('--block-data', action='store_true',
                      help='one data module for all chunks of a block')
    ap.add_argument('--parts-per-module', type=positive, default=1, metavar='M',
                    help='test M parts that follow each other in one module (default: 1)')
    ap.add_argument('--block-setup', action='store_true',
                    help='for every block a module with its parts and one that puts its checks '
                    'together (cases with many parts)')
    ap.add_argument('--root', default=os.path.dirname(os.path.dirname(
        os.path.abspath(__file__))), help='the root of the repository')
    args = ap.parse_args()
    if os.path.isdir(args.data):
        cone = Cone.from_folder(args.data)
    else:
        with open(args.data) as f:
            cone = Cone.from_data(json.load(f), args.chunk_bits)
    write_case(args, cone)


if __name__ == '__main__':
    main()
