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
`KLRW/Certificate/Sl4Omega2Data.lean` is the first one converted to a Lean term by
`scripts/klrw_certificate_to_lean.py`, so that the kernel can check that certificate; the
other two cases read the export directly.

## `sl5_omega2.tar.xz`, `d4_omega1.tar.xz`: witnesses of exactness for the cases with 8 strands

Each archive holds the complete data from which Lean proves that the complex of a case is a
projective resolution, together with the generated Lean modules that check it:

| archive | case | case file (in the build) | folder in the archive |
| --- | --- | --- | --- |
| `sl5_omega2.tar.xz` | `sl₅`, `ω₂`, over `ℤ` | `KLRW/Certificate/Sl5Omega2.lean` | `Sl5Omega2/` |
| `d4_omega1.tar.xz` | `so₈` (type `D₄`), `ω₁`, over `ℚ` | `KLRW/Certificate/D4Omega1.lean` | `D4Omega1/` |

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
`KLRW/Certificate/Command.lean` that the modules use have not changed since that commit
(later commits changed how the commands start the scripts, and added `klrw_complex`). These
checks are **not** part of the build or of CI, and they have not been run without compiled
modules (estimated 5.5 CPU-hours for `sl₅`).

**To check an archive again.**

```
tar -xJf data/sl5_omega2.tar.xz -C KLRW/Certificate
lake build KLRW.Certificate.Sl5Omega2.Resolution
```

(and the same with `d4_omega1` and `D4Omega1`). For the compiled check, first add
`precompileModules = true` to the `[[lean_lib]]` entry of `KLRW` in `lakefile.toml`; Lake then
compiles the C code of all of Mathlib once (32 CPU-minutes). The unpacked files are ignored by
git (`.gitignore`). Remove them before running `lake exe mk_all`, which would otherwise add
the modules to `KLRW.lean` and so to the default build. If the commands of
`KLRW/Certificate/Command.lean` have changed since, write the Lean modules again from the data:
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

## `d4_omega1_computed.tar.xz`: `so₈`, `ω₁` over `ℤ`, from a complex computed here

The export of `klrw_project` for `so₈` and `ω₁` has coefficients `±1/2`, so the archive
`d4_omega1.tar.xz` gives the resolution over `ℚ` only. The complex that
`scripts/klrw_complex.py` computes for the same case has integer coefficients, and for it the
solver finds witnesses and reductions over `ℤ`. In this case nothing comes from
`klrw_project`: the input is the type and the state.

| | `d4_omega1_computed.tar.xz` |
| --- | --- |
| Case | `so₈` (type `D₄`), `ω₁`, over `ℤ` |
| Case file (in the build) | `KLRW/Certificate/D4Omega1Computed.lean` |
| Complex (in the repository, not in the archive) | `KLRW/Certificate/D4Omega1Computed/complex.json`: 554 summands, 3770 components |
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
python3 -I scripts/klrw_homotopy.py KLRW/Certificate/D4Omega1Computed/complex.json \
  --all --reduce --jobs 3 --json-dir KLRW/Certificate/D4Omega1Computed --chunk 1 \
  --lean-prefix KLRW.Certificate.D4Omega1Computed --lean-title '`so₈`, `ω₁`' --lean-vertices 4
```

**Status of the check.** The archive was built once, with the Lean code of commit `b5d94c0`
and the case file `KLRW/Certificate/D4Omega1Computed.lean`, in the copy of the repository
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

with the same remarks as above. The file `complex.json` of the folder is tracked by git and
is not in the archive; the other files of the folder are ignored.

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
