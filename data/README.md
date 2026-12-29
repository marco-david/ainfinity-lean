# Data computed outside Lean

This folder holds the complexes exported by `klrw_project`, which the build reads, and data
that is too large to keep unpacked next to the Lean modules, which the default build does not
use.

## `kosz26_*.json`: the exported complexes

Copies of the exports of the repository `ivan-danilenko/klrw_project` (commit `e476d20`, folder
`experiments/cup_brane/proofs/checks/26_data/`). They are the input of the cases that use an
export: Lean
reads them (`KLRW.Certificate.certificateOfExport`, with `include_str`), and so does the script
`scripts/klrw_homotopy.py` that computes the witnesses of exactness. Lean checks what it reads;
nothing is assumed about these files.

| file | case | SHA-256 |
| --- | --- | --- |
| `kosz26_A3_w2.json` | `sl₄`, `ω₂` | `fad0fef7ced15ab353de5132fbd687115ba7dcaa4b4613b04efa90e1f2cd5906` |
| `kosz26_A4_w2.json` | `sl₅`, `ω₂` | `51e9bd83eb337724cf776191140b4dee353d857bda7493d81229ba44de2cb8d7` |
| `kosz26L_D4_w1.json` | `so₈`, `ω₁` (stored upstream as `.json.gz`) | `cabb2dc7f122cc390c52ad631ff44788cd2bf5985e67c0240b4eb5d8c717abd6` |

The first two are identical to the upstream files, the third to the unpacked upstream file.
`KLRW/Certificate/Cases/Sl4Omega2Data.lean` is the first one converted to a Lean term by
`scripts/klrw_certificate_to_lean.py` (made for a check by the kernel; since the straightening
is defined by well-founded recursion, that check is a compiled evaluation too); the other two
cases read the export directly.

## `sl5_omega2.tar.xz`, `d4_omega1.tar.xz`: witnesses of exactness for the cases with 8 strands

Each archive holds the complete data from which Lean proves that the complex of a case is a
projective resolution, together with the generated Lean modules that check it:

| archive | case | case file (in the build) | folder in the archive |
| --- | --- | --- | --- |
| `sl5_omega2.tar.xz` | `sl₅`, `ω₂`, over `ℤ` | `KLRW/Certificate/Cases/Sl5Omega2.lean` | `Sl5Omega2/` |
| `d4_omega1.tar.xz` | `so₈` (type `D₄`), `ω₁`, over `ℚ` | `KLRW/Certificate/Cases/D4Omega1.lean` | `D4Omega1/` |

The result, once an archive is unpacked and built, is the theorem
`KLRW.Certificate.Sl5Omega2.exists_projectiveResolution` (or `…D4Omega1…`), of the same form as
`KLRW.Certificate.Sl4Omega2.exists_projectiveResolution` for `sl₄`, and
`exists_projectiveResolution_baseChange`, the same over every commutative ring with a
homomorphism from `ℤ` (from `ℚ` for `D₄`).

The data is the output of `scripts/klrw_homotopy.py` on the exports above (36 and 39 minutes
on 4 cores):

```
python3 -I scripts/klrw_homotopy.py data/kosz26_A4_w2.json --all --reduce --jobs 3 \
  --orders non-violated-first --near-only --no-prune \
  --json-dir KLRW/Certificate/Sl5Omega2 --chunk 1 \
  --lean-prefix KLRW.Certificate.Sl5Omega2 --lean-title '`sl₅`, `ω₂`' --lean-vertices 4
python3 -I scripts/klrw_homotopy.py data/kosz26L_D4_w1.json --all --reduce --jobs 3 \
  --orders non-violated-first --near-only --no-prune \
  --json-dir KLRW/Certificate/D4Omega1 --chunk 1 \
  --lean-prefix KLRW.Certificate.D4Omega1 --lean-title '`so₈`, `ω₁`' --lean-vertices 4
```

The Lean modules of the archives were written again from the same data files with
`--modules-only` after the commands changed; the data files were not computed again.

| | `sl5_omega2.tar.xz` | `d4_omega1.tar.xz` |
| --- | --- | --- |
| Size | 22 113 880 bytes | 24 879 704 bytes |
| SHA-256 | `9fe83ab11a40e01e6d2fef3752df9a42f5543edacbebfe0dbdeaaf849306a3ed` | `5438a2a653b880247ffdd77c77ffe077447fba43ac4c3ce52d1edccd02dd61ec` |
| Contents | 289 files, 348 MB | 251 files, 426 MB |
| `states_NNN.json` | witnesses at 143 base states: 142 contracting homotopies, one comparison with the Koszul complex (at the cup state) | witnesses at 124 base states: 123 contracting homotopies, one comparison (at the cup state) |
| `reductions.json` | the chain of 4897 reductions of the other states | the chain of 4916 reductions of the other states |
| `factorizations.json` | the factorizations through violated states for the check in degree 0 | the same |
| `StatesNNN.lean`, `Resolution.lean` | generated modules `KLRW.Certificate.Sl5Omega2.*`: one `klrw_witnesses` per data file, and `klrw_resolution` | generated modules `KLRW.Certificate.D4Omega1.*` |

**Status of the check.** Both archives were built once, with the Lean code of commit
`4919c5f`, in a copy of the repository with `precompileModules = true` for the library
`KLRW`, on 4 cores:

| | `sl₅`, `ω₂` | `so₈`, `ω₁` |
| --- | --- | --- |
| Modules | 144 | 125 |
| Time | 53 minutes (112 CPU-minutes) | 73 minutes (119 CPU-minutes) |
| Axioms of `exists_projectiveResolution` | `propext`, `Classical.choice`, `Quot.sound` and 148 axioms of `native_decide` | the same three and 129 axioms of `native_decide` |

(The sizes of the unpacked folders, here and below, are as `du -sm` reports them.) There was
no `sorry`, and `exists_projectiveResolution_baseChange` has the same axioms. The
axioms of `native_decide` are one for each module of witnesses (143 and 124) and five for the
other checks. Other jobs were running on the machine, so the times are upper bounds: on 4
free cores an earlier check of `sl₅` took 24 minutes (86 CPU-minutes). The commands of
`KLRW/Certificate/Command.lean` (and of the four files that it re-exports) that the
modules use have not changed since that commit
(later commits changed how the commands start the scripts, and added `klrw_complex`). These
checks are **not** part of the build or of CI, and they have not been run without compiled
modules (estimated 5.5 CPU-hours for `sl₅`).

**To check an archive again.**

```
tar -xJf data/sl5_omega2.tar.xz -C KLRW/Certificate
lake build KLRW.Certificate.Sl5Omega2.Resolution
```

(and the same with `d4_omega1` and `D4Omega1`). For the compiled check, write
`lake -f lakefile.compiled.toml build` in place of `lake build` (see "Compiled checks"
below); Lake then compiles the C code of all of Mathlib once. The unpacked files are ignored by
git (`.gitignore`). Remove them before running `lake exe mk_all`, which would otherwise add
the modules to `KLRW.lean` and so to the default build. If the commands of
`KLRW/Certificate/Command.lean` (or of the four files that it re-exports) have changed since,
write the Lean modules again from the data:
the command above with `--modules-only` in place of `--all --reduce --jobs 3` and the options
of the second line.

**The smaller format.** The archives hold the contracting homotopies in full. The same
command with `--modules-only --mod-dots` rewrites the data files of an unpacked folder modulo
the dots (kind `"homotopy_mod_dots"`, checked by
`KLRW.Certificate.checkStateHomotopyModDots`; `docs/plan-ten-strands.md`, §6.1) and writes the
modules again; with `--mod-dots-images` the boundaries are left out and Lean computes them.
For `sl₅`, `ω₂` the folder is then 69 MB, or 31 MB without the boundaries, instead of
348 MB. The check from the form with boundaries was run once (2026-12-18, Lean code of commit
`c5e62bb`, compiled modules): `exists_projectiveResolution` and
`exists_projectiveResolution_baseChange` with the axioms of the table above, in 46 minutes on
two cores (92 CPU-minutes). On 20 of the states, checked in the three forms in one run, the
form with boundaries took 0.88 times the time of the full form and the form without them 1.6
times. The form without boundaries was not run on all states of this case.

## `sl5_omega2_families.tar.xz`, `d4_omega1_computed_families.tar.xz`: family witnesses

The same two statements over `ℤ`, for the same complexes, from the other kind of data: one
contracting homotopy for each *family* of states (`KLRW/Certificate/Family.lean`,
`docs/plan-ten-strands.md`, §6.2), and a comparison with a Koszul complex at each state of the
cup class. There are no reductions. This is the data that `klrw_resolve` and `klrw_cup_case`
compute when a case has none.

| | `sl5_omega2_families.tar.xz` | `d4_omega1_computed_families.tar.xz` |
| --- | --- | --- |
| Case | `sl₅`, `ω₂`, over `ℤ` | `so₈` (type `D₄`), `ω₁`, over `ℤ` |
| Certificate (in the build) | `KLRW.Certificate.Sl5Omega2.check_cert`, from `data/kosz26_A4_w2.json` | `KLRW.Certificate.D4Omega1Computed.check_cert`, from `KLRW/Certificate/Cases/D4Omega1Computed/complex.json` |
| Size | 2 033 504 bytes | 1 058 120 bytes |
| SHA-256 | `a0613788ba377700937bcad684daadd87b39c4a23b790cdc3a44e253bbe8f028` | `d65f2a428707bbadc459132a2b981f067803598d896dbd4aa464e03ce5d5f8b2` |
| Contents | folder `Sl5Omega2Families/`, 15 files, 23 MB | folder `D4Omega1ComputedFamilies/`, 15 files, 12 MB |
| `families_NNN.json` | 20 family witnesses in 5 files (13 MB), for 5035 of the 5040 states | 18 family witnesses in 5 files (8 MB), for 5038 of the 5040 states |
| `states_000.json` | comparisons with a Koszul complex at the 5 states of the cup class (10 MB) | comparisons at the 2 states of the cup class (5 MB) |
| `reductions.json`, `factorizations.json` | no reductions; the factorizations for the check in degree 0 | the same |
| `FamiliesNNN.lean`, `States000.lean`, `Resolution.lean` | generated modules `KLRW.Certificate.Sl5Omega2Families.*` | generated modules `KLRW.Certificate.D4Omega1ComputedFamilies.*` |

The results are `KLRW.Certificate.Sl5Omega2Families.exists_projectiveResolution` and
`KLRW.Certificate.D4Omega1ComputedFamilies.exists_projectiveResolution`, each the statement
of the archive above for the same certificate, and `exists_projectiveResolution_baseChange`.

The data is the output of `scripts/klrw_families.py` (2026-12-18 and 2026-12-19, two
processes on this machine: 20 minutes for `sl₅`, 6 minutes for `D₄`):

```
python3 -I scripts/klrw_families.py data/kosz26_A4_w2.json --jobs 2 \
  --json-dir KLRW/Certificate/Sl5Omega2Families \
  --lean-prefix KLRW.Certificate.Sl5Omega2Families --lean-cert KLRW.Certificate.Sl5Omega2 \
  --lean-title '`sl₅`, `ω₂`' --lean-vertices 4
python3 -I scripts/klrw_families.py KLRW/Certificate/Cases/D4Omega1Computed/complex.json --jobs 2 \
  --json-dir KLRW/Certificate/D4Omega1ComputedFamilies \
  --lean-prefix KLRW.Certificate.D4Omega1ComputedFamilies \
  --lean-cert KLRW.Certificate.D4Omega1Computed --lean-title '`so₈`, `ω₁`' --lean-vertices 4
```

(The modules of the archives were written afterwards, with `--modules-only`, from the data
files of these runs.)

**Status of the check.** Both archives were built once (2026-12-19, Lean code of commit
`f44a084`), in the copy of the repository with `precompileModules = true`, on two cores:

| | `sl₅`, `ω₂` | `so₈`, `ω₁` |
| --- | --- | --- |
| Modules | 7 | 7 |
| Time | 60 minutes (93 CPU-minutes) | 23 minutes (42 CPU-minutes) |
| Memory of a Lean process | 3.4 GB | 3.3 GB |
| Axioms of `exists_projectiveResolution` | `propext`, `Classical.choice`, `Quot.sound` and 11 axioms of `native_decide` | the same three and 11 axioms of `native_decide` |

There was no `sorry`, and `exists_projectiveResolution_baseChange` has the same axioms: one
of `native_decide` for the certificate, one for each of the six modules of witnesses, and
four for the other checks. Against the archives above, for the same cases: the data is 15 and
24 times smaller (23 MB for 348 MB, 12 MB for 287 MB), the solver takes less time (20
minutes on two processes for 36 minutes on three, and 6 minutes for 33), and the check takes
the same time for `sl₅` (93 for 92 CPU-minutes in the form modulo the dots) and half the time
for `D₄` (42 for 86 CPU-minutes). The time of the check is the time of a few families whose
homotopies have many terms: for `sl₅` one module, with four of the 20 families, takes 59 of
the 60 minutes (`docs/plan-ten-strands.md`, §6.2). These checks are **not** part of the build
or of CI.

Since commit `6e86d2d` a check evaluates its parts as parallel tasks
(`KLRW/Certificate/Parallel.lean`), so a module uses all the cores that it is given. The
archive of `sl₅` was built again with that code (2026-12-19, three cores): 37 minutes (110
CPU-minutes), and 28 minutes in place of 59 for the module with the four dense families.

Since commit `90dd683` the checks run as the library is compiled (see "Times of the checks"
at the end of this file). The archive of `sl₅` was built once more with that code, on three
cores: 11 minutes (32 CPU-minutes), 10.5 minutes for the module with the four dense
families, and the same axioms for both theorems.

Since commit `b1bd6bb` the straightening has no bound on its steps and uses tables of
straightened words, and the check of a family runs on one core (see "Times of the checks").
The archive of `sl₅` was built with the code of commit `3fab4e4` (2026-12-19, four cores):
2.3 minutes (137 s, 5.7 CPU-minutes), 114 s for the module with the four dense families and
73 s for the comparisons, and the same axioms for both theorems.

**To check an archive again.**

```
tar -xJf data/sl5_omega2_families.tar.xz -C KLRW/Certificate
lake build KLRW.Certificate.Sl5Omega2Families.Resolution
```

(and the same with `d4_omega1_computed_families` and `D4Omega1ComputedFamilies`), with the
remarks of the first section on compiled modules, on `.gitignore` and on `lake exe mk_all`.

## `d4_omega1_computed.tar.xz`: `so₈`, `ω₁` over `ℤ`, from a complex computed here

The export of `klrw_project` for `so₈` and `ω₁` has coefficients `±1/2`, so the archive
`d4_omega1.tar.xz` gives the resolution over `ℚ` only. The complex that
`scripts/klrw_complex.py` computes for the same case has integer coefficients, and for it the
solver finds witnesses and reductions over `ℤ`. In this case nothing comes from
`klrw_project`: the input is the type and the state.

| | `d4_omega1_computed.tar.xz` |
| --- | --- |
| Case | `so₈` (type `D₄`), `ω₁`, over `ℤ` |
| Case file (in the build) | `KLRW/Certificate/Cases/D4Omega1Computed.lean` |
| Complex (in the repository, not in the archive) | `KLRW/Certificate/Cases/D4Omega1Computed/complex.json`: 554 summands, 3770 components |
| Size | 18 486 572 bytes |
| SHA-256 | `3ff5b36dc47e4f53f5f6730bf25e84c5f1bdf4932400fc976321e5d3b166e138` |
| Contents | folder `D4Omega1Computed/`, 251 files, 287 MB |
| `states_NNN.json` | witnesses at 124 base states: 123 contracting homotopies, one comparison with the Koszul complex (at the cup state) |
| `reductions.json` | the chain of 4916 reductions of the other states |
| `factorizations.json` | the factorization through a violated state for the check in degree 0 |
| `StatesNNN.lean`, `Resolution.lean` | generated modules `KLRW.Certificate.D4Omega1Computed.*` |

The result is `KLRW.Certificate.D4Omega1Computed.exists_projectiveResolution`, over `ℤ`, and
`exists_projectiveResolution_baseChange`, over every commutative ring.

The complex is written by the command `klrw_complex` of the case file (17 seconds; it is the
output of `python3 -I scripts/klrw_complex.py --case D4_w1 --state "W1 V1 V2 V3 V4 V2 V1 W1"
--out FILE`), and the data by the solver (33 minutes on 4 cores; for a case of this size the
script chooses the options `--orders non-violated-first --near-only --no-prune` itself):

```
python3 -I scripts/klrw_homotopy.py KLRW/Certificate/Cases/D4Omega1Computed/complex.json \
  --all --reduce --jobs 3 --json-dir KLRW/Certificate/D4Omega1Computed --chunk 1 \
  --lean-prefix KLRW.Certificate.D4Omega1Computed --lean-title '`so₈`, `ω₁`' --lean-vertices 4
```

**Status of the check.** The archive was built once, with the Lean code of commit `b5d94c0`
and the case file `KLRW/Certificate/Cases/D4Omega1Computed.lean`, in the copy of the repository
with `precompileModules = true`, on 4 cores: 125 modules, 25 minutes (86 CPU-minutes), no
`sorry`. The axioms of `exists_projectiveResolution` and of
`exists_projectiveResolution_baseChange` are `propext`, `Classical.choice`, `Quot.sound` and
129 axioms of `native_decide` (one for each of the 124 modules of witnesses, and five for the
other checks). It took less time than the check over `ℚ` (73 minutes, 119 CPU-minutes), but
the two were not measured under the same conditions: other jobs were running during that
one. It is **not** part of the build or of CI.

**To check it again.**

```
tar -xJf data/d4_omega1_computed.tar.xz -C KLRW/Certificate
lake build KLRW.Certificate.D4Omega1Computed.Resolution
```

with the same remarks as above. The file `complex.json` is in the folder of the case file,
`KLRW/Certificate/Cases/D4Omega1Computed/`, and not in the archive; the files of the unpacked
folder `KLRW/Certificate/D4Omega1Computed/` are ignored by git.

More on the method and the numbers: `docs/plan-structure-theorem.md`, §5.4, §5.5 and §9.6.

## `d4_omega3.tar.xz`, `d4_omega4.tar.xz`: `so₈` with `ω₃` and `ω₄`, over `ℤ`

The other two minuscule weights of `D₄`, each run from the type and the weight alone: the
cup state is computed in Lean (`klrw_cup_case?`), the complex by `scripts/klrw_complex.py`,
the witnesses and reductions by `scripts/klrw_homotopy.py`. Nothing comes from
`klrw_project`, and neither case is part of the build: each archive holds its case file next
to the folder of the data, the complex included.

| | `d4_omega3.tar.xz` | `d4_omega4.tar.xz` |
| --- | --- | --- |
| Case | `so₈`, `ω₃`, over `ℤ` | `so₈`, `ω₄`, over `ℤ` |
| State | `W3 V3 V2 V1 V4 V2 V3 W3` | `W4 V4 V2 V1 V3 V2 V4 W4` |
| Size | 17 173 548 bytes | 15 795 708 bytes |
| SHA-256 | `859bbfa4ec3b5397bfb0ca0ed62437135185170d697e464c8316ad0f25045cff` | `ce9d4a4ccd9833c0a657aaceef8b71b3dee42ddb8d6a462131beb220c114756e` |
| Contents | `D4Omega3.lean` and the folder `D4Omega3/`: 13 files, 262 MB | `D4Omega4.lean` and the folder `D4Omega4/`: 253 files, 238 MB |
| Case file | the one command `klrw_cup_case "D4_w3" in "D4Omega3" using 3` | `klrw_complex`, the structure and `klrw_certificate`: the text that `klrw_cup_case? "D4_w4" in "D4Omega4"` shows, without its last command |
| `complex.json` | 554 summands, 3874 components; SHA-256 `3b56464bb1feb103db52d303cdbc42afb96d77d82963521b7a3ae9f52c0b77bc` | 554 summands, 3878 components; SHA-256 `8a38fb467ed68b31cd8f0e1fd9a80b62a7f1c26f4e29db9af8894c2b30343d1d` |
| `states_NNN.json` | witnesses at 124 base states, in 9 files | witnesses at 124 base states, one per file |
| `reductions.json` | the chain of 4916 reductions of the other states | the same number |
| `factorizations.json` | the factorization through a violated state for the check in degree 0 | the same |
| Lean modules | none: the command of the case file reads the data | `StatesNNN.lean`, `Resolution.lean`: modules `KLRW.Certificate.D4Omega4.*` |

In both complexes the summands are `1, 9, 26, 35, 83, 76, 94, 76, 83, 35, 26, 9, 1` in the
degrees `0` to `12`, as for `ω₁`. The results are
`KLRW.Certificate.D4Omega3.exists_projectiveResolution` and
`KLRW.Certificate.D4Omega4.exists_projectiveResolution`, over `ℤ`, and
`exists_projectiveResolution_baseChange`, over every commutative ring. The automorphisms of
the Dynkin diagram exchange the three weights `ω₁`, `ω₃`, `ω₄`; this is not formalized, so
the three cases are checked separately.

**How they were computed.** `ω₃`: the case file alone, with an empty folder; its command
ran both scripts (the complex in 12 seconds, the solver in 28 minutes with `--chunk 15`).
`ω₄`: the command `klrw_complex` of the case file (12 seconds), then the solver with one
file per witness (25 minutes on 4 cores):

```
python3 -I scripts/klrw_homotopy.py KLRW/Certificate/D4Omega4/complex.json \
  --all --reduce --jobs 3 --json-dir KLRW/Certificate/D4Omega4 --chunk 1 \
  --lean-prefix KLRW.Certificate.D4Omega4 --lean-title '`so₈`, `ω₄`' --lean-vertices 4
```

**Status of the check.** Each archive holds exactly the files that were checked (compared
file by file after packing). Both checks were run once, on 2026-12-17, with the Lean code
of commit `9f1e40b`, in the copy of the repository with `precompileModules = true`, on 4
cores, with no `sorry`:

| | `ω₃` | `ω₄` |
| --- | --- | --- |
| Lean modules | 1 (one process checks everything) | 125 |
| Time of the check | about 57 minutes (the whole run without the scripts) | 16 minutes (60 CPU-minutes) |
| Whole run, with the scripts | 85 minutes (117 CPU-minutes) | 41 minutes |
| Axioms of `exists_projectiveResolution` | `propext`, `Classical.choice`, `Quot.sound` and 14 axioms of `native_decide` | the same three and 129 axioms of `native_decide` |

`exists_projectiveResolution_baseChange` has the same axioms. For `ω₄` the commands that the
modules use have not changed since that commit. For `ω₃` the command `klrw_cup_case` has
changed once since (commit `2f650e1`: it now waits for the proofs of each command that it
generates, so that it stops at the first error). The check of `ω₃` was therefore repeated
on the same day with the commands of commit `0cc7d35`, on the files of the archive: the
build succeeded in 65 minutes (one process, on a machine that ran other programs), both
theorems have the same axioms as before, and the command left the data files unchanged.
These checks are **not** part of the build or of CI.

**To check them again.**

```
tar -xJf data/d4_omega3.tar.xz -C KLRW/Certificate
lake build KLRW.Certificate.D4Omega3
tar -xJf data/d4_omega4.tar.xz -C KLRW/Certificate
lake build KLRW.Certificate.D4Omega4.Resolution
```

with the same remarks as for the first two archives (compiled modules; the unpacked files
are ignored by git; remove them before `lake exe mk_all`). The command of `D4Omega3.lean`
finds the data and does not start the scripts.

## `d4_omega3_families.tar.xz`: `so₈` with `ω₃` again, by the one command as it is now

The case of `d4_omega3.tar.xz`, run again on 2026-12-19 from an empty folder with the
commands as they are since commit `6e86d2d`: `klrw_cup_case` computes family witnesses
unless told otherwise, and the checks evaluate their parts as parallel tasks. The case file
is the one command `klrw_cup_case "D4_w3" in "D4Omega3F" using 3`, followed by
`#eval IO.println cert.summary` and `#print axioms`.

| | `d4_omega3_families.tar.xz` |
| --- | --- |
| Case | `so₈`, `ω₃`, over `ℤ`, at the state `W3 V3 V2 V1 V4 V2 V3 W3` |
| Size | 1 083 656 bytes |
| SHA-256 | `ba9feb6e058a5dfc2221cd5d89a6e6d84db98239e2e45be839f84bfd15ba56c9` |
| Contents | `D4Omega3F.lean` and the folder `D4Omega3F/`: 9 files, 12 MB |
| `complex.json` | the file of `d4_omega3.tar.xz`, byte for byte (554 summands, 3874 components) |
| `families_NNN.json` | 18 family witnesses in 5 files (8 MB, 15 512 entries), for 5038 of the 5040 states |
| `states_000.json` | comparisons with a Koszul complex at the 2 states of the cup class (4 MB) |
| `reductions.json`, `factorizations.json` | no reductions; the factorization for the check in degree 0 |

**Status of the check.** The build of the case file was run once, in the copy of the
repository with `precompileModules = true`, with three threads (`LEAN_NUM_THREADS=3`) on a
machine with 4 cores of which one was busy, with no `sorry`:

| | 2026-12-19, this archive | 2026-12-17, `d4_omega3.tar.xz` |
| --- | --- | --- |
| The complex (`scripts/klrw_complex.py`) | 12 seconds | 12 seconds |
| The solver | 4.4 minutes (`scripts/klrw_families.py`, 3 processes) | 28 minutes (`scripts/klrw_homotopy.py`, 3 processes) |
| Whole run | 25 minutes (72 CPU-minutes) | 85 minutes (117 CPU-minutes) |
| Memory of the Lean process | 3.2 GB | 4 GB |
| Data | 12 MB | 262 MB |
| Axioms of `exists_projectiveResolution` | `propext`, `Classical.choice`, `Quot.sound` and 11 axioms of `native_decide` | the same three and 14 of `native_decide` |

`exists_projectiveResolution_baseChange` has the same axioms. The archive holds exactly the
files of that run (compared after packing). The same file was run a second time on the same
day, from an empty folder, with the code of commit `90dd683` (the checks run as the library
is compiled): the whole run took 13 minutes (35 CPU-minutes, of which the solver 4.6
minutes), the data files were those of the archive, byte for byte, and the axioms the same.
This check is **not** part of the build or of CI. To check it again:

```
tar -xJf data/d4_omega3_families.tar.xz -C KLRW/Certificate
lake build KLRW.Certificate.D4Omega3F
```

with the same remarks as for the first two archives. The command finds the data and does
not start the scripts.

## `sl8_omega1.tar.xz`: `sl₈` with `ω₁`, over `ℤ`, the first case with 9 strands

Run on 2026-12-17 from the type and the weight, like `so₈ ω₄` above, after two changes of
the solver that a case with 181 440 states needs (`docs/plan-ten-strands.md`, §5, items 1
and 2). Nothing comes from `klrw_project`, and the case is not part of the build: the
archive holds its case file next to the folder of the data, the complex included.

| | `sl8_omega1.tar.xz` |
| --- | --- |
| Case | `sl₈` (type `A₇`), `ω₁`, over `ℤ` |
| State | `W1 V1 V2 V3 V4 V5 V6 V7 W7`: 9 strands, 181 440 arrangements |
| Size | 9 765 692 bytes |
| SHA-256 | `4885f9ead16d8841db3c68c9b1b2908cbd20bae1d11b6a8e6bf680c4d3e66f43` |
| Contents | `Sl8Omega1.lean` and the folder `Sl8Omega1/`: 106 files, 126 MB |
| Case file | the structure and `klrw_certificate`: the text that `klrw_cup_case? "A7_w1" in "Sl8Omega1"` shows, without its first and its last command |
| `complex.json` | 1024 summands, 7168 components; SHA-256 `8eae259ec837bafb04f84a6053c213bfce75dd96cdb11782f6868af08564fb14` |
| `states_NNN.json` | witnesses at 255 base states, five per file: 254 contracting homotopies, one comparison with the Koszul complex (at the cup state) |
| `reductions.json` | the chain of 181 185 reductions of the other states |
| `factorizations.json` | empty: the check in degree 0 needs no factorization here |
| Lean modules | `StatesNNN.lean` (51) and `Resolution.lean`: modules `KLRW.Certificate.Sl8Omega1.*` |

The summands are `1, 8, 29, 64, 99, 120, 127, 128, 127, 120, 99, 64, 29, 8, 1` in the degrees
`0` to `14`. The results are `KLRW.Certificate.Sl8Omega1.exists_projectiveResolution`, over
`ℤ`, and `exists_projectiveResolution_baseChange`, over every commutative ring.

**How it was computed.** The complex by the generator (31 seconds; its limit on the number
of arrangements was 50 000 then and was raised by hand; it is 250 000 now, so that the command
`klrw_complex` computes this file):

```
python3 -I scripts/klrw_complex.py --case A7_w1 --state "W1 V1 V2 V3 V4 V5 V6 V7 W7" \
  --max-states 300000 --out KLRW/Certificate/Sl8Omega1/complex.json
```

then the solver (34 minutes on 4 cores, at most 2.7 GB: 6 minutes in one process for the
choice of the 255 base states and the reductions, then the witnesses, 8 to 77 seconds each;
for a case of this size the script chooses the options `--orders non-violated-first
--near-only --no-prune` itself):

```
python3 -I scripts/klrw_homotopy.py KLRW/Certificate/Sl8Omega1/complex.json \
  --all --reduce --jobs 3 --json-dir KLRW/Certificate/Sl8Omega1 --chunk 5 \
  --lean-prefix KLRW.Certificate.Sl8Omega1 --lean-title '`sl₈`, `ω₁`' --lean-vertices 7
```

**Status of the check.** The archive holds exactly the files that were checked (compared
file by file after packing). The check was run once, on 2026-12-17, with the Lean code of
commit `aa1addd`, in the copy of the repository with `precompileModules = true`, with no
`sorry`: the case file in 29 seconds, the 51 modules of witnesses in 28 to 94 seconds each,
and `Resolution.lean`, which checks the 181 185 reductions and that all 181 440 states are
covered, in 33 seconds; 28 minutes in all, with two modules at a time, and at most 4.6 GB
for one process. The axioms of `exists_projectiveResolution` and of
`exists_projectiveResolution_baseChange` are `propext`, `Classical.choice`, `Quot.sound` and
56 axioms of `native_decide` (one for each of the 51 modules of witnesses, and five for the
other checks). It is **not** part of the build or of CI.

**To check it again.**

```
tar -xJf data/sl8_omega1.tar.xz -C KLRW/Certificate
lake build KLRW.Certificate.Sl8Omega1.Resolution
```

with the same remarks as for the first two archives (compiled modules; the unpacked files
are ignored by git; remove them before `lake exe mk_all`).

## `sl8_omega1_families.tar.xz`: `sl₈` with `ω₁` again, 9 strands in one command

The case of `sl8_omega1.tar.xz`, run on 2026-12-19 from an empty folder with the commands as
they are now (family witnesses by default; the checks compiled and not specialized, the
checks of the witnesses as parallel tasks). The case file is the one command
`klrw_cup_case "A7_w1" in "A7Omega1F" using 3`, followed by `#eval IO.println cert.summary`
and `#print axioms`. It is the first case with 9 strands that the one command has proved.

| | `sl8_omega1_families.tar.xz` |
| --- | --- |
| Case | `sl₈`, `ω₁`, over `ℤ`, at the state `W1 V1 V2 V3 V4 V5 V6 V7 W7` |
| Size | 1 241 908 bytes |
| SHA-256 | `42e35afa5f2a33db0ef1c8b28dffb99049a1deb914ff326ff15846d9904d72ec` |
| Contents | `A7Omega1F.lean` and the folder `A7Omega1F/`: 13 files, 14 MB |
| `complex.json` | the file of `sl8_omega1.tar.xz`, byte for byte (1024 summands, 7168 components) |
| `families_NNN.json` | 35 family witnesses in 9 files (12 MB, 35 840 entries), for 181 439 of the 181 440 states |
| `states_000.json` | the comparison with a Koszul complex at the cup state (0.6 MB) |
| `reductions.json`, `factorizations.json` | no reductions; the factorization for the check in degree 0 |

**Status of the check.** The build of the case file was run once, in the copy of the
repository with `precompileModules = true`, with three threads (`LEAN_NUM_THREADS=3`) on a
machine with 4 cores of which one was busy, with no `sorry`:

| | 2026-12-19, this archive | 2026-12-17, `sl8_omega1.tar.xz` |
| --- | --- | --- |
| The complex (`scripts/klrw_complex.py`) | half a minute | half a minute |
| The solver | 83 seconds (`scripts/klrw_families.py`, 3 processes) | 34 minutes (`scripts/klrw_homotopy.py`, 4 cores) |
| Whole run | 4.8 minutes (10 CPU-minutes) | 35 minutes of scripts and 28 minutes of Lean |
| Memory of the largest process | 3.2 GB | 4.6 GB |
| Data | 14 MB | 126 MB |
| Axioms of `exists_projectiveResolution` | `propext`, `Classical.choice`, `Quot.sound` and 15 axioms of `native_decide` | the same three and 56 of `native_decide` |

`exists_projectiveResolution_baseChange` has the same axioms. The archive holds exactly the
files of that run (compared after packing). The Lean code was that of commit `90dd683` with
the two changes of the commit that added this archive (the rows of `d ≫ d = 0` checked one
after the other, the paths of two steps of a row computed once). This check is **not** part
of the build or of CI. To check it again:

```
tar -xJf data/sl8_omega1_families.tar.xz -C KLRW/Certificate
lake build KLRW.Certificate.A7Omega1F
```

with the same remarks as for the first two archives. The command finds the data and does
not start the scripts.

## `sl9_omega1_families.tar.xz`: `sl₉` with `ω₁`, the first case with 10 strands

Run on 2026-12-19 from an empty folder. The case file is the one command
`klrw_cup_case "A8_w1" in "A8Omega1G" using 3`, followed by `#eval IO.println cert.summary`
and `#print axioms`: the command computed the cup state, the complex and the family
witnesses, and proved both theorems. No colour is repeated in this case; the two other cases with 10
strands, `sl₆ ω₂` and `D₅ ω₁`, have repeated colours. `sl₆ ω₂` was checked in full on 2026-12-20
(37 family witnesses and one comparison, 16.6 CPU-hours), and `D₅ ω₁` on 2026-12-21 (28 family
witnesses and one comparison, 5.5 CPU-hours). They are the next two archives of this file
(`docs/plan-ten-strands.md`, §6.2).

| | `sl9_omega1_families.tar.xz` |
| --- | --- |
| Case | `sl₉`, `ω₁`, over `ℤ`, at the state `W1 V1 V2 V3 V4 V5 V6 V7 V8 W8` |
| Size | 3 945 552 bytes |
| SHA-256 | `319c4a20bbe298d90bf6f676741a1a1d4b128185b059a39eb4933ce97c149be3` |
| Contents | `A8Omega1G.lean` and the folder `A8Omega1G/`: 15 files, 45 MB |
| `complex.json` | 2304 summands in the degrees 0 to 16, 18 432 components (3 MB) |
| `families_NNN.json` | 44 family witnesses in 11 files (40 MB, 101 376 entries), for 1 814 399 of the 1 814 400 states |
| `states_000.json` | the comparison with a Koszul complex at the cup state (2 MB) |
| `reductions.json`, `factorizations.json` | no reductions; the factorization for the check in degree 0 |

**Status of the check.** The build of the case file was run once, in the copy of the
repository with `precompileModules = true`, with three threads (`LEAN_NUM_THREADS=3`) on a
machine with 4 cores of which one was busy, with no `sorry`: 23.5 minutes in all (44
CPU-minutes), of which the complex takes 3.5 minutes (`scripts/klrw_complex.py`, 0.7 GB), the
solver 6.9 minutes (`scripts/klrw_families.py`, 3 processes) and the checks 13 minutes; the
Lean process needs 5.3 GB. The axioms of `exists_projectiveResolution` and of
`exists_projectiveResolution_baseChange` are `propext`, `Classical.choice`, `Quot.sound` and
17 axioms of `native_decide`. The archive holds exactly the files of that run (compared
after packing). The Lean code was that of the commit that added this archive. An hour
before, the same data, computed by the scripts by hand, had been checked with the planner of
the normalizer as it was until then: the checks took 19 minutes.

The archive was checked again later on 2026-12-19, with the code of commit `b1bd6bb`: the
straightening without a bound on its steps, with tables of straightened words, and the check
of a family on one core (`docs/plan-ten-strands.md`, §6.2). The build of the case file with
`lakefile.compiled.toml` took 14.3 minutes (859 s) on one core and 5.3 GB, with no `sorry` and
the same 17 axioms of `native_decide`.

This check is **not** part of the build or of CI. To check it again:

```
tar -xJf data/sl9_omega1_families.tar.xz -C KLRW/Certificate
lake build KLRW.Certificate.A8Omega1G
```

with the same remarks as for the first two archives. The command finds the data and does
not start the scripts.

## `sl6_omega2_families.tar.xz`: `sl₆` with `ω₂`, 10 strands with repeated colours

Checked on 2026-12-20 as a tree of modules (see "Large cases" below) and stored on
2026-12-21. The case file is the one command
`klrw_cup_case "A5_w2" in "A5Omega2F" with modules using 3`, followed by
`#eval IO.println cert.summary` and two `example`s that state the KLRW structure and the cup
state again. The folder holds the data and the 39 modules that the command had the solver
write: `Families000` to `Families036`, `States000` and `Resolution`. The theorems
`exists_projectiveResolution` and `exists_projectiveResolution_baseChange` are those of
`Resolution`.

| | `sl6_omega2_families.tar.xz` |
| --- | --- |
| Case | `sl₆`, `ω₂`, over `ℤ`, at the state `W2 V2 V1 V3 V2 V4 V3 V5 V4 W4` |
| Size | 86 702 576 bytes |
| SHA-256 | `839f94654c962b15f9b4ad13337ba629b5fa3a320b5270ffe9ca1a74267fc1da` |
| Contents | `A5Omega2F.lean` and the folder `A5Omega2F/`: 81 files, 1278 MB |
| `complex.json` | 4273 summands in the degrees 0 to 16, 42 373 components (7 MB) |
| `families_NNN.json` | 37 family witnesses, one in a file (2 to 103 MB, 1130 MB together, 358 932 rows), for 226 786 of the 226 800 states |
| `states_000.json` | the comparison with a Koszul complex at the cup state (141 MB) |
| `reductions.json`, `factorizations.json` | the reductions of the 13 other states of the cup class; the factorization for the check in degree 0 |
| `FamiliesNNN.lean`, `States000.lean`, `Resolution.lean` | the 39 generated modules; each records the SHA-256 hash of its data |

**Status of the check.** The case was built once with `lakefile.compiled.toml` and the code
of commit `7b2547a`, on a machine with 4 cores and 16 GB, with no `sorry`. Lean accepted every
module: 16.6 CPU-hours and 4.8 hours in all. Of these the complex takes 3.8 CPU-minutes, the
comparison at the cup state 2.4 CPU-hours (52 minutes on four cores, 5.9 GB), the 37 families
14.2 CPU-hours (each on one core, with 0.5 to 2.9 GB) and the module `Resolution` 55 seconds;
the table is in `docs/plan-ten-strands.md`, §6.2. The solver had written the witnesses the
day before, in 4.5 hours on three processes. The axioms of `exists_projectiveResolution` and
of `exists_projectiveResolution_baseChange` are `propext`, `Classical.choice`, `Quot.sound`
and 43 axioms of `native_decide`: one for each of the 38 modules of witnesses, and five for
the checks of the case file and of `Resolution`. The archive holds exactly the files of that
build: the hashes that the modules record are those of the data files, a build of
`Resolution` right before packing rebuilt nothing, and the unpacked archive was compared with
the folder of the build file by file.

This check is **not** part of the build or of CI. To check it again:

```
tar -xJf data/sl6_omega2_families.tar.xz -C KLRW/Certificate
lake -f lakefile.compiled.toml build KLRW.Certificate.A5Omega2F
lake -f lakefile.compiled.toml build KLRW.Certificate.A5Omega2F.Resolution
```

The unpacked files are ignored by git. The commands find the data and do not start the
scripts. The second build checks the modules of the witnesses, as many at a time as the
machine has cores. That needs about 3 GB for each core, and 6 GB for `States000`; with less
memory, build the modules by name, a few at a time (see "Large cases" below).

## `d5_omega1_families.tar.xz`: `D₅` with `ω₁`, 10 strands with repeated colours

Checked on 2026-12-21 as a tree of modules (see "Large cases" below), in the same way as
`sl₆ ω₂`. The case file is the one command
`klrw_cup_case "D5_w1" in "D5Omega1F" with modules using 3`, followed by
`#eval IO.println cert.summary` and two `example`s that state the KLRW structure and the cup
state again. The folder holds the data and the 30 modules that the command had the solver
write: `Families000` to `Families027`, `States000` and `Resolution`. The theorems
`exists_projectiveResolution` and `exists_projectiveResolution_baseChange` are those of
`Resolution`.

| | `d5_omega1_families.tar.xz` |
| --- | --- |
| Case | `so₁₀` (type `D₅`), `ω₁`, over `ℤ`, at the state `W1 V1 V2 V3 V4 V5 V3 V2 V1 W1` |
| Size | 29 275 544 bytes |
| SHA-256 | `21b7cff5b2ee0c9792bf7713fde8fe51ced628e50c889ce8e04a9a6166a884da` |
| Contents | `D5Omega1F.lean` and the folder `D5Omega1F/`: 63 files, 457 MB |
| `complex.json` | 2854 summands in the degrees 0 to 16, 26 816 components (5 MB) |
| `families_NNN.json` | 28 family witnesses, one in a file (1.4 to 42 MB, 334 MB together, 171 240 rows), for 226 798 of the 226 800 states |
| `states_000.json` | the comparison with a Koszul complex at the cup state (118 MB) |
| `reductions.json`, `factorizations.json` | the reduction of the other state of the cup class; the factorization for the check in degree 0 |
| `FamiliesNNN.lean`, `States000.lean`, `Resolution.lean` | the 30 generated modules; each records the SHA-256 hash of its data |

**Status of the check.** The case was built once with `lakefile.compiled.toml` and the code
of commit `a9fad73` (the Lean files and the scripts are those of `7b2547a`), on a machine with
4 cores and 16 GB, with no `sorry`. Lean accepted every module: 5.5 CPU-hours and 1.7 hours in
all. Of these the complex takes 2.3 CPU-minutes, the comparison at the cup state 1.8 CPU-hours
(56 minutes, 7.9 GB), the 28 families 3.6 CPU-hours (each on one core, with 0.5 to 1.5 GB) and
the module `Resolution` 38 seconds; the table is in `docs/plan-ten-strands.md`, §6.2. The
solver wrote 27 of the family witnesses on 2026-12-19, and the last one and the comparison on
the day of the check: 3.3 hours of process time in all. The axioms of
`exists_projectiveResolution` and of `exists_projectiveResolution_baseChange` are `propext`,
`Classical.choice`, `Quot.sound` and 34 axioms of `native_decide`: one for each of the 29
modules of witnesses, and five for the checks of the case file and of `Resolution`. The
archive holds exactly the files of that build: the hashes that the modules record are those
of the data files, a build of `Resolution` right before packing rebuilt nothing, and the
unpacked archive was compared with the folder of the build file by file.

This check is **not** part of the build or of CI. To check it again:

```
tar -xJf data/d5_omega1_families.tar.xz -C KLRW/Certificate
lake -f lakefile.compiled.toml build KLRW.Certificate.D5Omega1F
lake -f lakefile.compiled.toml build KLRW.Certificate.D5Omega1F.Resolution
```

The unpacked files are ignored by git. The commands find the data and do not start the
scripts. The second build checks the modules of the witnesses, as many at a time as the
machine has cores. `States000` needs 8 GB and a family up to 1.5 GB; on 16 GB the one call
had at least 2.6 GB free. With less memory, build `States000` by name first and the other
modules after it (see "Large cases" below).

## `e7_omega7_presentation.tar.xz`: `E₇` with `ω₇`, the presentation of the cup module

This archive is of another kind than the ones above: it holds no resolution. For type `E`
the states of the algebra cannot be listed (`E₇ ω₇` has 29 strands and 1.2 × 10²¹ states), so
there are no witnesses of exactness. The case proves the first step alone, the presentation
`P₁ → A e_X → L → 0` of the cup module `L = A e_X / A f A e_X`, by the argument of
`KLRW/Certificate/CupSpan.lean`, whose data grows only with the number of states of the cup
class (`docs/plan-type-e.md`, §7; `docs/commands.md`, `klrw_presentation`). The same statement
for `E₆ ω₁` is part of the build (`KLRW/Certificate/Cases/E6Omega1Presentation.lean`).

The case file states the KLRW structure and the cup state and runs two commands,
`klrw_certificate` for the summands of degree 0 and 1 and `klrw_presentation`. Its theorems
are `cokernelEquiv` (the cokernel of `∂ : P₁ → P₀` is `L`, with 38 summands `A e_Z` in `P₁`),
`exists_sub_mem_span_violatedIdem` (`e_X A` is spanned modulo `A f A` by 13 110 elements) and
`mem_span_violatedIdem_of_forall_ne` (the morphisms to `X` from every state outside the cup
class lie in `A f A`). It is exactness at `P₀` only.

| | `e7_omega7_presentation.tar.xz` |
| --- | --- |
| Case | type `E₇`, `ω₇`, over `ℤ`, at the state `W7 V7 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4 V2 V6 V5 V4 V3 V1 V7 V6 V5 V4 V2 V3 V4 V5 V6 V7 W7` |
| Size | 157 636 bytes |
| SHA-256 | `274dafbb2b6ee2de5aac46f3383fa997be09ada6fc0f84de7502eae33660b24a` |
| Contents | `E7Omega7Presentation.lean` and the folder `E7Omega7Presentation/`: 4 files, 2.6 MB |
| `complex.json` | 39 summands: the cup state in degree 0 and 38 states in degree 1, with 38 components (19 KB) |
| `factorizations.json` | the 36 components that do not start at a violated state, written through violated states: 528 words (69 KB) |
| `presentation.json` | the tree of the 13 110 states of the cup class, the 27 dots of the cup state as known boundaries, and 38 trees for the crossings that leave the class (2.5 MB); Lean computes the 747 270 rows of the check from them |

The data is written by
`python3 -I scripts/klrw_presentation.py E 7 7 --out KLRW/Certificate/E7Omega7Presentation`
in 15 seconds; the script is not trusted.

**Status of the check.** The case file was built on 2026-12-22 with `lakefile.compiled.toml`
and the Lean code of commit `ba1d833`, on one core, with no `sorry`: 8.5 minutes (511 s) for
the module and 3.4 GB. The archive was then packed (with two sentences of the docstring of
the case file changed) and checked from the packed files by `scripts/klrw_check_archive.py`,
with the Lean code of commit `3a83b11`: accepted in 557 s. The axioms of `cokernelEquiv` are
`propext`, `Classical.choice`, `Quot.sound` and 5 axioms of `native_decide` (the check of the
certificate, `checkDegreeZero_cert`, `checkSpanWitness_cert`, `spanWitness_not_violated`,
`cupObject_toList`); the two other theorems depend on a subset of them.

This check is **not** part of the build. To check it again:

```
python3 scripts/klrw_check_archive.py data/e7_omega7_presentation.tar.xz
```

or by hand:

```
tar -xJf data/e7_omega7_presentation.tar.xz -C KLRW/Certificate
lake -f lakefile.compiled.toml build KLRW.Certificate.E7Omega7Presentation
```

The unpacked files are ignored by git. In the default build, where the checks are interpreted,
the same module would take about 95 minutes (extrapolated from the rows of 100 of the 13 110
states, 41 s, and from the check of the factorizations, 122 s; not run to the end).

## `sl5_omega2_cone.tar.xz`, `sl6_omega2_cone.tar.xz`: cup modules as cones of cubes

Two cases of the kind of `KLRW/Certificate/Cases/D4Omega1Cone.lean` (`docs/plan-type-e.md`, §11.11):
the projective resolution of a cup module as a cone of the cubes of the standard modules, with
no witness of exactness. Each archive holds the module `Case.lean` (written by
`scripts/klrw_cone.py --case`), the complex `Case/cone.json` and the KLRW structure
`Case/Structure.lean` (written by hand; the red strands are those of the mirror image of the
state of the scripts). The theorem of a case is

```
Sl6Omega2Cone.resolution :
  ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ structureA5)
    (Submodule.span (KLRWAlg θ₁ structureA5) {Submodule.Quotient.mk (idemMorph θ₁ states[0])}))
```

the cup module of the first named state: the submodule of `A / A f A` generated by the class of
its idempotent, for the parameters `1` over `ℤ`; and `resolution_complex` says that its complex
is the complex of the data.

| | `sl5_omega2_cone.tar.xz` | `sl6_omega2_cone.tar.xz` |
| --- | --- | --- |
| Case | `sl₅`, `ω₂`, 8 strands | `sl₆`, `ω₂`, 10 strands |
| State of the scripts | `W2 V2 V1 V3 V2 V4 V3 W3` | `W2 V2 V1 V3 V2 V4 V3 V5 V4 W4` |
| First named state in Lean | `W3 V3 V4 V2 V3 V1 V2 W2` | `W4 V4 V5 V3 V4 V2 V3 V1 V2 W2` |
| Cubes | 10 | 15 |
| Summands | 640 | 3840 |
| Components | 5430 (3374 between cubes) | 60 136 (43 360 between cubes) |
| Terms, by coefficient | 5831, all `±1` | 74 518 with `±1`, 311 with `±2`, 9 with `±3` |
| Generation of `cone.json` | 0.2 s | 11 s |
| Lean, compiled (`check_cert`, `check_cone`) | 15 s | 392 s |
| Size | 50 468 bytes | 631 576 bytes |
| SHA-256 | `011e0b847ea70429dd1bd9b387f82fe6e757ddde28c489590e2d743494a5058e` | `1c73d3e004eb50c5607a8aaf97cf54073fff8b33d213bd6aaa7c4d3e9697119e` |

The data was written by the compiled generator `scripts/klrw_gen` (§11.13 of the plan), which is
not trusted; for `sl₅ ω₂` its output is equal to that of `scripts/klrw_cone.py --product`:

```
cargo build --release --manifest-path scripts/klrw_gen/Cargo.toml
scripts/klrw_gen/target/release/klrw_gen cone A 5 2 "W2 V2 V1 V3 V2 V4 V3 V5 V4 W4" \
    --out cone.json
python3 scripts/klrw_cone.py A 5 2 "W2 V2 V1 V3 V2 V4 V3 V5 V4 W4" --data cone.json \
    --case Sl6Omega2Cone --structure structureA5 \
    --params "KLRWParams.one ℤ (SimpleGraph.pathGraph 5)" \
    --imports KLRW.Certificate.Sl6Omega2Cone.Structure,KLRW.Certificate.TypeA
```

**Status of the checks.** Built on 2026-12-24 with `lakefile.compiled.toml` in a separate
checkout at the commit `7946fc4`, with no `sorry`; then packed and accepted by
`scripts/klrw_check_archive.py` from the finished build (2 theorems, 2 checks by
`native_decide` each). The axioms of `resolution` are `propext`, `Classical.choice`,
`Quot.sound` and the two axioms of `native_decide` of `check_cert` and `check_cone`.

**What this is next to `sl6_omega2_families.tar.xz`.** The same cup module up to the mirror
image of the state (the two structures differ by the order of the red strands, and no theorem
in Lean relates the two). That archive proves that the *minimal* complex of the reference
construction (4273 finer summands) is a resolution, with 1.1 GB of witnesses of exactness and
16.6 CPU-hours. This one is a larger resolution with fewer, larger summands (3840 modules
`A e_Y`), not minimal, proved to be a resolution by its shape alone in 7 CPU-minutes.

These checks are **not** part of the build. The one of `sl5_omega2_cone` is in the list of the
workflow on GitHub since 2026-12-28, the other is not. To check one again:

```
python3 scripts/klrw_check_archive.py data/sl6_omega2_cone.tar.xz
```

## `e6_omega1_cube13.tar.xz`: `E₆` with `ω₁`, the resolution of one standard module

This archive is of a third kind: the complete projective resolution of a **standard module**,
with no witness of exactness. A state whose blocks are minuscule words has a resolution whose
terms are known (one summand `A e_Z` for each set of its black strands,
`KLRW.KLRWObject.cubeStates`), and a complex with these terms is a resolution as soon as its
differential squares to zero, lowers the position in the list and has prescribed leading
components (`KLRW.Certificate.cubeCertificateResolution`; `docs/plan-type-e.md`, §11). The
standard modules of the 27 weights are the pieces from which the resolution of the cup module
of `E₆ ω₁` is glued; this is the one for the weight 13 of 27, in the middle. It is not the
resolution of the cup module.

The data is two small certificates: the cubes of the two blocks of the state, each with the
strands of the other block bound. Lean forms their product
(`KLRW.Certificate.RawCertificate.cubeProduct`) and checks the product. The theorem of the case
is

```
E6Omega1Cube13.resolution :
  ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ structureE6) (standardModule θ₁ base))
```

for the parameters `1` over `ℤ`, with `resolution_complex`: its complex is the complex of the
product.

| | `e6_omega1_cube13.tar.xz` |
| --- | --- |
| Case | type `E₆`, `ω₁`, over `ℤ`, the state `W1 V1 V3 V4 V5 V6 V2 V4 V5 W6 V6 V5 V4 V2 V3 V1 V4 V3` (18 strands) |
| Size | 24 488 bytes |
| SHA-256 | `3cceee9d83880d3f6b0a80df6e8de938f0996768df19a9ac55f6bea2f5b4ec98` |
| Contents | `E6Omega1Cube13.lean` and the folder `E6Omega1Cube13/`: 19 files, 0.5 MB |
| `last.json`, `first.json` | the cubes of the two blocks: 256 summands and 1168 components each (250 KB each) |
| the product, formed by Lean | 65 536 summands in degrees 0 to 16, 598 016 components |
| `Rows00.lean`, …, `Rows15.lean` | the check of `d ∘ d = 0` on 4096 rows each |
| `Resolution.lean` | the checks of the summands, of the components and of the cube, and the theorem |

The data and the modules are written by

```
python3 scripts/klrw_cube.py E 6 6 "W6 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4 V2 V6 V5 V4 V3 V1 W1" \
    --weight 13 --case E6Omega1Cube13 --structure structureE6 \
    --params "KLRWParams.one ℤ (dynkinE 6)" \
    --imports KLRW.Certificate.E6Omega1Presentation,KLRW.Certificate.TypeE
```

in a second (the reference case is that of the dual weight because the cube is the mirror image
of a stable envelope); the script is not trusted.

**Status of the check.** Built on 2026-12-24 with `lakefile.compiled.toml` and the Lean code of
the commit that added this archive, on 4 cores, with no `sorry`: 31 minutes, 74 CPU-minutes
with the rebuild of the compiled library; the 16 row modules took 170 to 383 s each (three at a
time, 3.4 GB resident each) and `Resolution` 305 s. The archive was then packed and accepted by
`scripts/klrw_check_archive.py` from the finished build (2 theorems, 20 checks by
`native_decide`). The axioms of `resolution` are `propext`, `Classical.choice`, `Quot.sound`
and these 20 axioms of `native_decide`: one for each row module, and `length_summands`,
`check_summands`, `check_components`, `check_cube`.

This check is **not** part of the build, and not in the list of the workflow on GitHub. To check
it again:

```
python3 scripts/klrw_check_archive.py data/e6_omega1_cube13.tar.xz
```

or by hand:

```
tar -xJf data/e6_omega1_cube13.tar.xz -C KLRW/Certificate
lake -f lakefile.compiled.toml build KLRW.Certificate.E6Omega1Cube13.Resolution
```

The unpacked files are ignored by git. The row modules are chained so that at most three are
built at a time (`--jobs` of the script).

## `e6_omega1_cubeNN.tar.xz`: `E₆` with `ω₁`, the resolutions of further standard modules

Archives of the same kind as `e6_omega1_cube13.tar.xz`, for other weights `NN` of the 27: the
complete projective resolution of the standard module of the state in the table, as the product
of the cubes of its two blocks, checked by Lean in the same way. The theorem of each case is

```
E6Omega1CubeNN.resolution :
  ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ structureE6) (standardModule θ₁ base))
```

for the parameters `1` over `ℤ`, with `resolution_complex`. Each product has 65 536 summands. The
files are written by the command of the section above with `--weight NN --case E6Omega1CubeNN`
and the value of `--jobs` in the table (how many row modules are built at a time); the script is
not trusted. None of these is the resolution of the cup module.

| weight | state (18 strands) | summands of the two cubes | components of the product | `--jobs` | CPU-minutes | bytes | SHA-256 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 3 | `W1 V1 V3 V4 V5 V6 V2 V4 V5 V3 V4 V1 V3 V2 W6 V6 V5 V4` | 8 × 8192 | 789 312 | 3 | 45 | 796 964 | `a9b28019eb70bd32d540eba63dc75c19709ce1bf648ddcfe36d694a56f691584` |
| 4 | `W1 V1 V3 V4 V5 V6 V2 V4 V5 V3 V4 V2 V1 W6 V6 V5 V4 V3` | 16 × 4096 | 698 880 | 3 | 18 | 321 540 | `0bbaf6fbf843bffc82642905030df2484de832cd736c3dd3058177732fcb7b72` |
| 5 | `W1 V1 V3 V4 V5 V6 V2 V4 V5 V3 V4 V1 V3 W6 V6 V5 V4 V2` | 16 × 4096 | 743 680 | 3 | 22 | 350 044 | `2e25d2c1781eb4d7572b0adb157ec8751edc13901d1de61d7e1909f9e6295d5c` |
| 6 | `W1 V1 V3 V4 V5 V6 V2 V4 V5 V3 V4 V1 W6 V6 V5 V4 V2 V3` | 32 × 2048 | 665 088 | 3 | 14 | 144 572 | `17b717e2f9bf35b62d3154c5be56906d03bc031ca9675be4283676985b470310` |
| 7 | `W1 V1 V3 V4 V5 V6 V2 V4 V5 V3 V4 V2 W6 V6 V5 V4 V3 V1` | 32 × 2048 | 677 376 | 3 | 14 | 148 168 | `ac2226d905d90bf988e73081c30eb12910ba5f7f867940f1dbad5349f7476542` |
| 8 | `W1 V1 V3 V4 V5 V6 V2 V4 V5 V3 V1 W6 V6 V5 V4 V3 V2 V4` | 64 × 1024 | 612 352 | 3 | 95 | 60 312 | `933c73ea7b82e2191540932e9619e9ab0e70170a3e0e0867bd980dbc35377fc6` |
| 9 | `W1 V1 V3 V4 V5 V6 V2 V4 V5 V3 V4 W6 V6 V5 V4 V2 V3 V1` | 64 × 1024 | 644 096 | 3 | 28 after the restart | 66 468 | `bd2f8da3f60e70d2980d121c6176c73401aba1f6f78e2678dfc35d47badb9e57` |
| 10 | `W1 V1 V3 V4 V5 V6 V2 V4 V3 V1 W6 V6 V5 V4 V3 V2 V4 V5` | 128 × 512 | 606 208 | 3 | 82 | 32 180 | `fbe1b520a7d9fd7a1c5d66e7f519122e31e83a34ad23b0cf2252639bc9e57003` |
| 11 | `W1 V1 V3 V4 V5 V6 V2 V4 V5 V3 W6 V6 V5 V4 V2 V3 V1 V4` | 128 × 512 | 595 968 | 3 | 78 | 32 120 | `3e5afecc4e348126ef7c5e3983a1de0babfba289b7475e9499810e19b64dbdfe` |
| 12 | `W1 V1 V3 V4 V5 V2 V4 V3 V1 W6 V6 V5 V4 V3 V2 V4 V5 V6` | 256 × 256 | 622 592 | 3 | 94 | 25 316 | `9b2d2e79bb423fcac41b56921803bd79cedb68cb2a82c3f121ab7bbefe2e8dbb` |
| 14 | `W1 V1 V3 V4 V5 V6 V2 V4 V3 W6 V6 V5 V4 V3 V2 V4 V5 V1` | 256 × 256 | 589 824 | 3 | 83 | 24 408 | `531ed7ce67d96ac4e07c5c5a44d0486edcba37b76cf30b75f06cf465be7d783e` |
| 15 | `W1 V1 V3 V4 V5 V6 V2 V4 W6 V6 V5 V4 V2 V3 V1 V4 V3 V5` | 512 × 128 | 595 968 | 3 | 83 | 31 204 | `bbee203da186cbaa303efe5889545fa50bcd241246a13d56dffd43244e57dc42` |
| 16 | `W1 V1 V3 V4 V5 V2 V4 V3 W6 V6 V5 V4 V3 V2 V4 V5 V6 V1` | 512 × 128 | 606 208 | 3 | 82 | 31 084 | `13244b8f45a6a46c2f770c4a6ac5ce8bd49e2e568586a71961390359f716124c` |
| 17 | `W1 V1 V3 V4 V5 V6 V2 W6 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4` | 1024 × 64 | 644 096 | 3 | 22 | 63 412 | `65ebbcc2d983769fef461bb1cae9815c8350c023634d50506a92c5cda7241ec4` |
| 18 | `W1 V1 V3 V4 V5 V2 V4 W6 V6 V5 V4 V3 V2 V4 V5 V6 V1 V3` | 1024 × 64 | 612 352 | 3 | 15 | 58 088 | `2dbf1fa9cda5285326a61a835233ea5e1cba8f683fd30f413898c0bc0dc8b8d9` |
| 19 | `W1 V1 V3 V4 V5 V2 W6 V6 V5 V4 V3 V2 V4 V5 V6 V1 V3 V4` | 2048 × 32 | 665 088 | 3 | 14 | 140 464 | `98a8e2267cf8869e764ceb0e77ca0c846176a32103840febe72cd1b311add604` |
| 20 | `W1 V1 V3 V4 V5 V6 W6 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4 V2` | 2048 × 32 | 677 376 | 3 | 15 | 142 632 | `601242ed86f685cbc68ea33c98ca826168e64d1d53e4e662ddedd47481ed1531` |
| 21 | `W1 V1 V3 V4 V2 W6 V6 V5 V4 V3 V2 V4 V5 V6 V1 V3 V4 V5` | 4096 × 16 | 743 680 | 3 | 23 | 342 052 | `bcf1814a8452d56698865886da7c928608389a322cf2404f5863695e560ce1fb` |
| 22 | `W1 V1 V3 V4 V5 W6 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4 V2 V6` | 4096 × 16 | 698 880 | 3 | 26 | 312 436 | `683e910f0d5e87b5a511a3535bee075a15e0527e564db9c2d261cc4c25751a04` |
| 23 | `W1 V1 V3 V4 W6 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4 V2 V6 V5` | 8192 × 8 | 789 312 | 3 | 47 | 775 700 | `1e89873cee11110528fd32a5f1eff988254edd9c08c2c990ab737592d72bc10f` |

**Status of the checks.** Built on 2026-12-24 and 2026-12-25 with `lakefile.compiled.toml` in
a separate checkout at the commit `e0c91e0`, one case after the other, with no `sorry`; each
archive was then packed and accepted by `scripts/klrw_check_archive.py` from the finished build
(2 theorems, 20 checks by `native_decide`, as for the weight 13). The CPU time of a row is that
of its generation, its build and this check together; the sum of the rows is 15.0 CPU-hours. The
machine ran other work at the same time, so the times are upper bounds. The machine was
restarted during the build of the weight 9, after 14 of its 16 row modules; the build was
finished from these modules, and the time before the restart (about an hour of CPU) is not in
the table.

The weights 8 to 12 and 14 to 16 were built with the checks as they were at that commit. The
others were built after the checks got their tables (`docs/plan-type-e.md`, §11.16), in the same
checkout with `KLRW/Certificate/Basic.lean`, `Soundness.lean` and `Cube.lean` replaced by the new
versions (for the weight 17, only `Basic.lean` with the table for the rows). The statements are
the same; for blocks of the same sizes the checks take a sixth of the time. With the weight 13
these are all cubes of `E₆ ω₁` whose blocks have at most 13 strands, 21 of the 27.

These checks are **not** part of the build. The one of `e6_omega1_cube06` is in the list of the
workflow on GitHub since 2026-12-28, the others are not. To check one again:

```
python3 scripts/klrw_check_archive.py data/e6_omega1_cube12.tar.xz
```

## `e6_omega1_cubeNN.tar.xz`, large blocks: `E₆` with `ω₁`, a block of 14 to 16 strands

The same kind of archive and the same theorem as in the section above, for the weights whose
state has a block of 14 to 16 strands (the weights 0, 1, 2 and 24, 25, 26 of the 27). The
Python script cannot write the cubes of these blocks in reasonable time; they come from the
compiled generator (`scripts/klrw_gen`, by triangular lifting, `docs/plan-type-e.md`, §11.14),
and the Python script writes the Lean case from its two files:

```
scripts/klrw_gen/target/release/klrw_gen cube E 6 6 \
    "W6 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4 V2 V6 V5 V4 V3 V1 W1" --weight NN --out PREFIX
python3 scripts/klrw_cube.py E 6 6 "W6 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4 V2 V6 V5 V4 V3 V1 W1" \
    --weight NN --case E6Omega1CubeNN --parts PREFIX --structure structureE6 \
    --params 'KLRWParams.one ℤ (dynkinE 6)' --jobs J \
    --imports KLRW.Certificate.E6Omega1Presentation,KLRW.Certificate.TypeE
```

For the weights 0 and 26 the script was called with `--no-block-checks` in addition: the
case then declares the cubes of the two blocks as data, without the checks of each block on
its own, which the theorems of a case do not use (`docs/plan-type-e.md`, §11.17).

Neither program is trusted. None of these is the resolution of the cup module.

| weight | state (18 strands) | summands of the two cubes | components of the product | `--jobs` | CPU-minutes | bytes | SHA-256 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | `W1 V1 V3 V4 V5 V6 V2 V4 V5 V3 V4 V1 V3 V2 V4 V5 V6 W6` | 1 × 65536 | 1 257 622 | 2 | 229 | 12 677 256 | `160e508154b58d2a0d5bb3745c5a4c0d27aec98e86cc672d163c91ab91db4d99` |
| 1 | `W1 V1 V3 V4 V5 V6 V2 V4 V5 V3 V4 V1 V3 V2 V4 V5 W6 V6` | 2 × 32768 | 1 191 744 | 2 | 281 | 5 804 552 | `8664989f770879c50ffee2034c0a1049b62c393ce718348dcc212fa6ae5ed3c5` |
| 2 | `W1 V1 V3 V4 V5 V6 V2 V4 V5 V3 V4 V1 V3 V2 V4 W6 V6 V5` | 4 × 16384 | 1 003 604 | 3 | 92 | 2 260 540 | `6161aa716135ee8af917a4d9ec653c33e6c423b07d8ffe42bde171c3d8d1b99e` |
| 24 | `W1 V1 V3 W6 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4 V2 V6 V5 V4` | 16384 × 4 | 1 007 632 | 3 | 104 | 2 257 424 | `3d51bf76d7b35114dd08391896c55de59f968ed4dd19aa3f2b15f23a6fc1fbc9` |
| 25 | `W1 V1 W6 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4 V2 V6 V5 V4 V3` | 32768 × 2 | 1 186 140 | 2 | 283 | 5 680 324 | `8d4d3c72b852c5694fbc577787d0178c2bae41f13bc072e7839a54df3ccb2887` |
| 26 | `W1 W6 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4 V2 V6 V5 V4 V3 V1` | 65536 × 1 | 1 252 144 | 2 | 170 | 12 502 044 | `327c6809561ecc288b2163e2c24c82e727f268f0c98592e123f3c2c2df710b20` |

**Status of the checks.** Built from 2026-12-25 to 2026-12-27 with `lakefile.compiled.toml` in a
separate checkout at the commit `e0c91e0` with `KLRW/Certificate/Basic.lean`, `Soundness.lean` and
`Cube.lean` replaced by the versions with tables (`docs/plan-type-e.md`, §11.16), one case after the
other, with no `sorry`; each archive was then packed and accepted by `scripts/klrw_check_archive.py`
from the finished build (2 theorems, 20 checks by `native_decide`). The CPU time of a row is that of
the generator, the script, the build and this check together; the sum of the rows is 19.3 CPU-hours.
A Lean process of the weight 2 used about 3.6 GB, one of the weight 0 6.8 GB, one of the weight 26
7.1 GB. The build of the weight 26 was interrupted once, when the machine restarted after about 22
minutes: its first module and four of its 16 row modules were finished by then and were not built
again, and their time (at most 0.75 CPU-hours, two jobs) is not in its row. These checks are **not**
part of the build, and not in the list of the workflow on GitHub.

## Compiled checks

The checks are proved by `native_decide`, which runs the code of the imported modules as it
finds it. The default build has no native code for the modules of this project, so there
the checks are interpreted; that is fine up to 7 strands and slow from 8 on. The file
`lakefile.compiled.toml` at the root of the repository is the same package with
`precompileModules = true` for the library `KLRW` and a build directory of its own,
`.lake/build-compiled`, so it does not disturb the default build. The CI build does not read
it; the workflow "Archived cases" does:

```
lake -f lakefile.compiled.toml build KLRW.Certificate.MyCase
```

The first such build compiles the C code of Mathlib (which `lake exe cache get` has
downloaded) and the modules of this project. Measured on 2026-12-19, after a default build,
on 4 cores: 14 minutes (35 CPU-minutes), 7 GB of memory at the peak, 0.5 GB more in the
build directory of Mathlib and 0.6 GB in `.lake/build-compiled`. After that, with three
threads, `klrw_cup_case "A7_w1" in "A7Omega1F" using 3` from an empty folder took 3.4
minutes (6.8 CPU-minutes) in the main checkout and wrote, byte for byte, the files of
`sl8_omega1_families.tar.xz`.

The runs that this file describes as made "in the copy of the repository with
`precompileModules = true`" were made before this file existed, in a clone with that line
added to `lakefile.toml`; the two are the same configuration.

**Large cases: `with modules`.** A Lean process that reads the witnesses of all families
needs too much memory from 10 strands on (5.3 GB for the 42 MB of `sl₉ ω₁`). With

```
klrw_cup_case "A5_w2" in "MyCase" with modules using 3
```

in the file `KLRW/Certificate/MyCase.lean`, the command computes and checks the complex, has
the solver write the witnesses, and has it write one Lean module for each file of witnesses
and a module `Resolution` into the folder `MyCase`; it does not check the witnesses itself.
Two builds then do the case, the first for the file and the second for the modules that
it wrote, which Lake checks in parallel, each in a process of its own:

```
lake -f lakefile.compiled.toml build KLRW.Certificate.MyCase
lake -f lakefile.compiled.toml build KLRW.Certificate.MyCase.Resolution
```

The theorems `exists_projectiveResolution` and `exists_projectiveResolution_baseChange` are
those of the module `Resolution`. `KLRW/Certificate/Cases/Sl3Omega1Modules.lean` is a small case of
the build that is done in this way. The solver solves each family in a process of its own;
at 10 strands with a repeated colour such a process takes up to 4.8 GB, so the number after
`using` is limited by the memory. The same holds for the second build: the check of a family
of `sl₆ ω₂` needs up to 2.9 GB and the comparison at its cup state 5.9 GB (that of `D₅ ω₁`
7.9 GB), and Lake starts as many modules as there are cores without regard to their memory.
On a machine with little memory, build the modules by name, a few at a time
(`lake -f lakefile.compiled.toml build KLRW.Certificate.MyCase.Families016`); calls for
different modules can run side by side. The module `Resolution` itself is small (48 seconds and
1.3 GB for `sl₆ ω₂`), because a module of witnesses keeps no parsed data in its compiled code.

## Checking an archive again

Neither the default build nor `Lean Action CI` reads the archives, so a change of the Lean
code, of Lean or of Mathlib can break a stored case without anyone noticing. The script
`scripts/klrw_check_archive.py` checks an archive with the code as it is now:

```
python3 scripts/klrw_check_archive.py data/sl8_omega1_families.tar.xz
python3 scripts/klrw_check_archive.py --list data/*.tar.xz
```

For each archive it

1. unpacks the files into `KLRW/Certificate/` (it refuses to overwrite a file that differs),
2. builds the case with `lakefile.compiled.toml`: the module `Resolution` of the folder if
   there is one, and the case file otherwise,
3. has Lean print the axioms of `exists_projectiveResolution` and of
   `exists_projectiveResolution_baseChange` (for a case of `klrw_presentation`, which has no
   resolution: of `cokernelEquiv`, `exists_sub_mem_span_violatedIdem` and
   `mem_span_violatedIdem_of_forall_ne`; for the cube of a standard module and for a cone of
   cubes: of `resolution` and `resolution_complex`), and accepts `propext`, `Classical.choice`,
   `Quot.sound` and the axioms that `native_decide` adds for declarations of the namespace
   `KLRW.Certificate`; any other axiom fails the check, and so does a `sorry` (`sorryAx`),
4. removes what it unpacked (`--keep` leaves the files).

`--list` only names the module that would be built, and `--lakefile ''` uses the default
build, where the checks are interpreted (for small cases only). The exit status is 0 if every
archive was accepted. The script proves nothing and nothing in it is trusted: Lean reads and
checks the files, as in the commands of the sections above. Lake reuses modules that are
already built and does not see a change of the data alone, so delete `.lake/build-compiled/`
for a check from scratch.

**The two folders.** An archive unpacks into `KLRW/Certificate/`; the case files of the build are in
`KLRW/Certificate/Cases/`. An archive that uses a case file of the build imports it as
`KLRW.Certificate.Sl5Omega2`, `KLRW.Certificate.D4Omega1`, `KLRW.Certificate.D4Omega1Computed`
or `KLRW.Certificate.E6Omega1Presentation`. These four modules of `KLRW/Certificate/` only import
the case file of the same name in `Cases/`; the names of the declarations do not change.

**On GitHub.** The workflow `.github/workflows/archives.yml` ("Archived cases") runs the
script: from the Actions tab with a list of archives, every Monday, on pull requests into
`master` that change `lean-toolchain` or `lake-manifest.json` (those of the workflow
`Update Mathlib`), a Lake file, the script or the workflow, and on a push that changes
`lakefile.compiled.toml`, the script or the workflow. Without a list it
checks `d4_omega3_families`, `d4_omega1_computed_families`, `sl5_omega2_families`,
`sl8_omega1_families`, (since 2026-12-22) `e7_omega7_presentation` and (since 2026-12-28)
`sl5_omega2_cone` and `e6_omega1_cube06`, a few minutes each (the presentation about 10)
after about 15 minutes for the C code of Mathlib. Three of the seven import a case file of the
build through its module at the old name (see "The two folders").
GitHub starts the weekly run and offers the button of the Actions tab only for a workflow
that is on `master`, so until this branch is merged only the push runs it. Its first run, on
2026-12-21 for commit `b4a9454`, accepted the four archives in 16 minutes in all (11 minutes
for the first archive, which includes the C code of Mathlib and of this project, then 68, 110
and 83 seconds).

**Re-checks of 2026-12-21.** With the Lean code of commit `c26cfd4` (the Lean files are those
of `7b2547a`), through the script, on 4 cores and 16 GB, the compiled library being built
already:

| Archive | Strands | Result | Checks by `native_decide` | Elapsed |
| --- | --- | --- | --- | --- |
| `d4_omega3_families` | 8 | accepted | 11 | 139 s |
| `d4_omega1_computed_families` | 8 | accepted | 11 | 93 s |
| `sl5_omega2_families` | 8 | accepted | 11 | 159 s |
| `sl8_omega1_families` | 9 | accepted | 15 | 114 s |
| `sl9_omega1_families` | 10 | accepted | 17 | 722 s |

The largest process of each run had 5.9 to 6.6 GB resident. For `sl5_omega2_families` and
`d4_omega1_computed_families` the time is that of the build; the script of that run then
refused the axiom of the case file of the repository (`Sl5Omega2.check_cert`,
`D4Omega1Computed.check_cert`), which was an error of the script and not of the case, and
the corrected script accepted both from the finished build (23 s and 49 s). The two large
archives were checked with the same Lean files on 2026-12-20 and 2026-12-21
(`sl6_omega2_families`, 16.6 CPU-hours; `d5_omega1_families`, 5.5 CPU-hours). The six
archives of state-by-state witnesses (`d4_omega1`, `d4_omega1_computed`, `d4_omega3`,
`d4_omega4`, `sl5_omega2`, `sl8_omega1`) were not checked again since the runs that their
sections describe; `--list` names for each of them the module of its section.

**After the change of `klrw_resolution` (2026-12-21, commit `bcc30c2`).** The command now also
states, for every case, the resolution for all parameters that are units, the grading of the
resolution and its minimality (`docs/commands.md`, §3), so an archive that is checked again
proves these theorems too. `d4_omega3_families` and `sl5_omega2_families` were checked again
with this code: accepted, in 198 s (which includes the changed modules of the compiled
library) and 158 s, and the command left out none of the new statements for either case (it
would say so in a message). The other archives were not checked again with this code.

**After the change of the script for presentations (2026-12-22).** The script now also knows
the theorems of a case of `klrw_presentation`. With it, and the Lean code of commit `3a83b11`:
`e7_omega7_presentation` accepted in 557 s (3 theorems, 5 checks by `native_decide`), and
`d4_omega1_computed_families` accepted in 71 s (2 theorems, 11 checks), the compiled library
being built already. The push of that change started the workflow on GitHub (commit `accb0ff`),
which accepted all five archives of its list, `e7_omega7_presentation` in 427 s.

**After the change of the script for cubes (2026-12-24).** The script now also knows the
theorems of a case of `scripts/klrw_cube.py --case`. `e6_omega1_cube13` was accepted from the
finished build (13 s; the build itself is described in its section).

**After the review of the library (2026-12-27, commit `eab2ecc`).** The review moved many
lemmas between modules and split some modules, keeping the modules and the public names that
existed before it (`docs/plan-structure-theorem.md`, §13.4). Seven archives, at least one of
each kind, were checked again through the script, on 3 cores:

| Archive | Result | Checks by `native_decide` | Elapsed | CPU |
| --- | --- | --- | --- | --- |
| `sl5_omega2_cone` | accepted | 2 | 303 s, with the changed modules of the compiled library | 771 s |
| `d4_omega3_families` | accepted | 11 | 120 s | 170 s |
| `d4_omega1_computed_families` | accepted | 11 | 80 s | 182 s |
| `e7_omega7_presentation` | accepted | 5 | 473 s | 476 s |
| `sl6_omega2_cone` | accepted | 2 | 285 s | 287 s |
| `e6_omega1_cube06` | accepted | 20 | 276 s | 637 s |
| `d4_omega1_computed` | accepted | 129 | 788 s | 2315 s |

No run printed a warning. `d4_omega1_computed` is the first of the six archives of
state-by-state witnesses to be checked again. The other 36 archives were not built again.

**After the decisions of 2026-12-28 (commit `082cd5d`).** The bodies of some checks and readers
changed, 73 declarations have new names with the old ones as deprecated aliases, and the case
files moved to `KLRW/Certificate/Cases/`, with a module at the old name for the four cases
that archives import (`docs/plan-structure-theorem.md`, §13.5). The same seven archives were
checked again in the same way:

| Archive | Result | Checks by `native_decide` | Elapsed | CPU |
| --- | --- | --- | --- | --- |
| the compiled library, all modules | built | | 524 s | 1502 s |
| `sl5_omega2_cone` | accepted | 2 | 29 s | 33 s |
| `d4_omega3_families` | accepted | 11 | 123 s | 154 s |
| `d4_omega1_computed_families` | accepted | 11 | 81 s | 175 s |
| `e7_omega7_presentation` | accepted | 5 | 553 s | 555 s |
| `sl6_omega2_cone` | accepted | 2 | 365 s | 368 s |
| `e6_omega1_cube06` | accepted | 20 | 404 s | 961 s |
| `d4_omega1_computed` | accepted | 129 | 845 s | 2481 s |

No run printed a warning. Three rows are slower than the day before. That is the machine and
not the library: built at the same time, one core each, by the library of `eab2ecc` and by
that of `082cd5d`, the module `Sl6Omega2Cone` took 352 s and 358 s, `E7Omega7Presentation`
516 s and 524 s, and four modules of `e6_omega1_cube06` the same time to the second. The
other 36 archives were not built again; their last complete check is older than the changes
of the checks (commit `5bae3c3`).

## Times of the checks

The times in this file are those of the runs that it describes, with the Lean code of the
commits named there. Three changes of 2026-12-19 make the same checks faster, and no archive
was changed by them:

* Since commit `6e86d2d` the check of a witness evaluates its parts as parallel tasks
  (`KLRW/Certificate/Parallel.lean`), so one module, or the one command of a case, uses all
  the cores of its Lean process. (That commit did the same for the check of `d ≫ d = 0`,
  which a later commit of the same day took back: with tasks it was slower in compiled code at
  10 strands.)
* Until commit `90dd683` the checks were interpreted, also in the copy of the repository
  with compiled modules: `native_decide` compiles in the module of the case, and the
  compiler put copies of the checks, specialized for the ring and the graph of the case,
  into that module, where code is run by the interpreter. The functions that the commands
  evaluate are now marked `@[nospecialize]`, and a case runs the compiled code of the
  library. Measured on `sl5_omega2_families.tar.xz`: 32 CPU-minutes in place of 110.
* Since commit `b1bd6bb` the straightening has no bound on its steps, the checks straighten
  with tables of straightened words, and the check of a family witness runs on one core
  again, with one table for each source state (`docs/plan-ten-strands.md`, §6.2). Measured on
  one large family of `sl₆ ω₂`: an eighth of the CPU time. The checks of the witnesses at
  single states keep their tasks.

So a time of a Lean check above that was measured before these commits is too high: by about
3.5 in CPU time, and by more in elapsed time on a machine with several cores. The times of
the scripts are not affected. The default build interprets all code of this project and
takes as long as before.
