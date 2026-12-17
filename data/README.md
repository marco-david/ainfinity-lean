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

## `sl5_omega2.tar.xz`: witnesses of exactness for `sl₅`, `ω₂`

The complete data from which Lean proves that the complex of `KLRW/Certificate/Sl5Omega2.lean`
is a projective resolution (of the same form as `KLRW.Certificate.Sl4Omega2.projectiveResolution`
for `sl₄`), together with the Lean modules that check it. It is the output of

```
python3 scripts/klrw_homotopy.py kosz26_A4_w2.json --all --reduce --jobs 3 \
  --orders non-violated-first --near-only --no-prune \
  --json-dir KLRW/Certificate/Sl5Omega2 --chunk 1 \
  --lean-prefix KLRW.Certificate.Sl5Omega2 --lean-structure structureA4 \
  --lean-title '`sl₅`, `ω₂`'
```

(36 minutes on 4 cores; the input is the export of `klrw_project`, see the header of
`KLRW/Certificate/Sl5Omega2Data.lean`). An earlier, independent run on one core produced the
same data files.

| | |
| --- | --- |
| Archive | 22 114 500 bytes, SHA-256 `fc4e9ea9d87f94c4b1d1cc5dfb8cf9ab9ea9ff7a75b884665e906ce6b180bdce` |
| Contents | one folder `Sl5Omega2/` with 289 files, 364 MB |
| `states_000.json` … `states_142.json` | the witnesses at the 143 base states: 142 contracting homotopies, one comparison with the Koszul complex (at the cup state) |
| `reductions.json` | the chain of 4897 reductions of the other states |
| `factorizations.json` | the factorizations through violated states for the check in degree 0 |
| `States000.lean` … `States142.lean`, `Resolution.lean` | generated Lean modules `KLRW.Certificate.Sl5Omega2.*` that read and check the data; the last one defines `KLRW.Certificate.Sl5Omega2.projectiveResolution` |

**Status of the check.** All 144 modules were built once, at the Lean code of commit `c70faca`
(the later commits up to the one that added this archive changed no Lean code), in a
copy of the repository with `precompileModules = true` for the library `KLRW`: 24 minutes on 4
cores, 86 CPU-minutes. The result had no `sorry` and depended on `propext`, `Classical.choice`,
`Quot.sound` and 436 axioms of `native_decide`. This check is **not** part of the build or of
CI, and it has not been run without compiled modules (estimated 5.5 CPU-hours).

**To check it again.**

```
tar -xJf data/sl5_omega2.tar.xz -C KLRW/Certificate
lake build KLRW.Certificate.Sl5Omega2.Resolution
```

For the compiled check, first add `precompileModules = true` to the `[[lean_lib]]` entry of
`KLRW` in `lakefile.toml`; Lake then compiles the C code of all of Mathlib once (32
CPU-minutes). The unpacked files are ignored by git (`.gitignore`). Remove them before running
`lake exe mk_all`, which would otherwise add the 144 modules to `KLRW.lean` and so to the
default build.

More on the method and the numbers: `docs/plan-structure-theorem.md`, §5.4 and §5.5.
