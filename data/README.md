# Data that is not part of the build

This folder holds data computed outside Lean that is too large to keep unpacked next to the
Lean modules, and that the default build does not use.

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
