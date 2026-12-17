# Data computed outside Lean

This folder holds the complexes exported by `klrw_project`, which the build reads, and data
that is too large to keep unpacked next to the Lean modules, which the default build does not
use.

## `kosz26_*.json`: the exported complexes

Copies of the exports of the repository `ivan-danilenko/klrw_project` (commit `e476d20`, folder
`experiments/cup_brane/proofs/checks/26_data/`). They are the input of everything else: Lean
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

There was no `sorry`, and `exists_projectiveResolution_baseChange` has the same axioms. The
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

More on the method and the numbers: `docs/plan-structure-theorem.md`, §5.4 and §5.5.
