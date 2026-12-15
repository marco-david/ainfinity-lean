# Certificate examples that need external data

`Sl4Omega2.lean` and `Sl5Omega2.lean` check two complexes computed by the `klrw_project`
cup-brane scripts (repository `ivan-danilenko/klrw_project`, branch
`claude/youthful-ride-a6dudi`, commit `e476d20`). They import data modules
`KLRW.Certificate.Sl4Omega2Data` and `KLRW.Certificate.Sl5Omega2Data`, which are generated from
JSON files of that repository. The upstream repository is licensed under GPL-3, so the
generated data files are not part of this repository, and the two files live here rather than
in `KLRW/Certificate/`, where they would break the build.

To build them, generate the data and move the files into the library:

```bash
U=path/to/klrw_project/experiments/cup_brane/proofs/checks/26_data
python3 scripts/klrw_certificate_to_lean.py $U/kosz26_A3_w2.json \
  KLRW/Certificate/Sl4Omega2Data.lean KLRW.Certificate.Sl4Omega2 'SOURCE NOTE'
python3 scripts/klrw_certificate_to_lean.py $U/kosz26_A4_w2.json \
  KLRW/Certificate/Sl5Omega2Data.lean KLRW.Certificate.Sl5Omega2 'SOURCE NOTE'
cp scripts/certificate_examples/Sl?Omega2.lean KLRW/Certificate/
lake exe mk_all
lake build KLRW.Certificate.Sl4Omega2 KLRW.Certificate.Sl5Omega2
```

| File | Complex | Check | Time |
| --- | --- | --- | --- |
| `Sl4Omega2.lean` | type `A₃`, black strands `α₁ + 2α₂ + α₃`, red strands `ω₂, ω₂`; 100 summands, 432 components | Lean kernel (`decide +kernel`), no extra axioms | about 200 s |
| `Sl5Omega2.lean` | type `A₄`, black strands `α₁ + 2α₂ + 2α₃ + α₄`, red strands `ω₂, ω₃`; 692 summands, 4847 components | compiled evaluation (`native_decide`), which adds one axiom per use | about 180 s, plus 56 s for the data |

Both are over `ℤ` with all parameters equal to `1`, and give a chain complex over every
commutative ring by base change (`complexOver`).
