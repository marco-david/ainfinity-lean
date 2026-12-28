# Plan: the cases with 10 strands (`sl₆ ω₂`, `D₅ ω₁`), and what lies beyond

Written on 2026-12-17, at your request, after the cases with at most 8 strands
(`docs/plan-structure-theorem.md`, §9.3 item 5). Everything marked *measured* was run on that
day on the machine of the session (4 cores, 15 GB of memory); everything else is an estimate
and is marked as one.

## 1. Summary

* **The two cases with 10 strands are within reach of the present method.** They need no new
  mathematics in Lean, and a machine with more cores than this one: my estimate is about
  700 CPU-hours for `sl₆ ω₂` and half of that for `D₅ ω₁`, for the solver and the Lean
  check together, and 50 GB of data per case, 2.5 GB compressed (§4). That estimate was for
  witnesses state by state. With family witnesses `sl₆ ω₂` took under 10 CPU-hours for the
  solver and 16.6 for the check, on this machine, and `D₅ ω₁` 3.3 and 5.5 (below).
* **Measured.** The generator of this repository computes the complex of `sl₆ ω₂`: 4273
  summands, 42 373 components, 20 minutes. It also computes the complexes of `D₅ ω₁` (2854
  summands, 15 minutes) and `sl₈ ω₁` (1024 summands, 30 seconds), and Lean has accepted all
  three as complexes of projective modules (`klrw_certificate`: 24 minutes for `sl₆ ω₂`;
  4 minutes with the code of 2026-12-19, §6.2).
  The solver finds a witness at one state of `sl₆ ω₂` in 31 minutes and 4.1 GB, and Lean
  checks it in 41 minutes and 4.7 GB: 60 to 90 times a witness at 8 strands. The number of
  base states (the states that need a witness) is predicted by a count in representation
  theory that equals the solver's number in eleven of the twelve cases run so far (255 for
  `sl₈ ω₁`): 561 for `sl₆ ω₂`, 449 for `D₅ ω₁`.
* **`sl₈ ω₁` is done, the first case with 9 strands** (§4, §5 items 1 and 2): after two
  changes of the solver, the scripts need 35 minutes and Lean 28 minutes on this machine,
  and Lean proves `exists_projectiveResolution` over `ℤ` and over every commutative ring.
  The data is in `data/sl8_omega1.tar.xz` (10 MB). With family witnesses the same case is
  one command and 4.8 minutes (2026-12-19, §6.2; `data/sl8_omega1_families.tar.xz`, 1 MB).
* **`sl₉ ω₁` is done, the first case with 10 strands (2026-12-19, §6.2).** It has no
  repeated colour, 2304 summands and 1 814 400 states. One command computes the complex and
  44 family witnesses and proves both theorems from an empty folder in 23.5 minutes on this
  machine (`data/sl9_omega1_families.tar.xz`, 4 MB). The two cases of the title have repeated
  colours.
* **`sl₆ ω₂` is done, the first case with 10 strands and repeated colours (2026-12-20, §6.2).**
  The solver finds all 37 family witnesses in 4.5 hours on this machine. Lean has checked the
  complete case, that is the complex, the 37 families and the comparison at the cup state, in
  16.6 CPU-hours (4.8 hours on the 4 cores of this machine, at most 5.9 GB in a process), and
  proves both theorems. The case and its witnesses (1.3 GB) are in
  `data/sl6_omega2_families.tar.xz` (87 MB).
* **`D₅ ω₁` is done, the second case with 10 strands and repeated colours (2026-12-21,
  §6.2).** The solver finds its 28 family witnesses and the comparison at the cup state in
  3.3 hours of process time. Lean has checked the complete case in 5.5 CPU-hours (1.7 hours
  on the 4 cores of this machine, at most 7.9 GB in a process), and proves both theorems.
  The case and its witnesses (457 MB) are in `data/d5_omega1_families.tar.xz` (29 MB).
* **Two smaller formats for the witnesses** (§6). Storing the homotopy modulo the dots cuts
  the data of the witnesses by 5, or by 12 if Lean computes the boundary modulo the dots
  itself. This format is done (§6.1): the solver writes it, Lean checks it
  (`KLRW/Certificate/HomotopyModDots.lean`), and it is the format of the cases in the build.
  For `sl₅ ω₂` Lean accepts the resolution from it; the check takes 0.9 times the time of
  the full format, or 1.6 times if Lean computes the boundaries. So it makes the data
  smaller and the check no faster. One witness for a family of states, linear over a
  subalgebra, has 53
  times fewer rows for `sl₆ ω₂`, 60 times fewer for `D₅ ω₁` and 23 000 times fewer for `E₆ ω₁`
  (counted). In Lean the format needed a new basis statement, which is proved: the basis
  theorem for any choice of reduced words (`KLRW.reducedBasis`), and from it the basis of
  diagrams inside blocks followed by a shuffle (`KLRW.blockBasis`). **The format is built
  (2026-12-18, §6.2):** the solver `scripts/klrw_families.py`, the checker
  `KLRW.Certificate.checkFamilyWitness`, its soundness
  (`KLRW.Certificate.hasContractingHomotopy_of_checkFamilyWitness`, with no axioms beyond
  the three standard ones), and the commands (`klrw_families`; `klrw_resolve` and
  `klrw_cup_case` run the solver of family witnesses when a case has no data). `sl₄ ω₂` is
  proved from 10 family witnesses in the build (`KLRW/Certificate/Cases/Sl4Omega2Families.lean`).
* **The checks were interpreted, and are compiled now (2026-12-19, §6.2).** The commands
  prove a check by `native_decide`, and the compiler put specialized copies of the checks
  in the module of each case, where code is interpreted. With `@[nospecialize]` on the six
  functions that the commands evaluate, and with the parts of a check run as parallel
  tasks, `sl₅ ω₂` is checked in 11 minutes on three cores (32 CPU-minutes) where it took
  60 minutes on two (93 CPU-minutes). The times of Lean checks in this document that were
  measured before are too high by about 3.5 in CPU time.
* **Both cases with 8 strands are proved from family witnesses (2026-12-19, §6.2).**
  `sl₅ ω₂`: 20 families and 5 comparisons, 23 MB in place of 348 MB (69 MB modulo the
  dots), the solver 20 minutes on two processes in place of 36 on three, the Lean check 93
  CPU-minutes, as before. `so₈ ω₁`: 18 families and 2 comparisons, 12 MB in place of
  287 MB, the solver 6 minutes in place of 33, the Lean check 42 CPU-minutes in place of
  86. So the data is 15 to 24 times smaller and the solve faster, and the time of the check
  is that of a few families whose homotopies have many terms. The archives are
  `data/sl5_omega2_families.tar.xz` (2 MB) and `data/d4_omega1_computed_families.tar.xz`
  (1 MB).
* **`E₆`** (§7). With both formats its certificate is of the order of 10¹¹ numbers, on a
  complex of about 2 million summands that has itself to be computed on a cluster. The
  notes of `klrw_project` have a criterion that needs no witnesses, but its proof rests on
  the literature on canonical bases and Koszul duality, which Lean does not have.
* **The generator now chooses its method by itself** (§7): the linear strand where it
  applies, and otherwise a port of `standard_ebranes` of `klrw_project`, which is complete
  for every simply-laced type and far too slow for `sl₆ ω₃` or `E₆` in Python. Lean has
  accepted its output for `sl₄ ω₂` and for `so₈ ω₁` as projective resolutions.

## 2. The cases

The cup state of a minuscule weight `ω` is the red strand `ω`, the black strands along the
lowest-weight path of `V(ω)`, and the red strand `ω*` (`klrw_cup_case?` computes it). "States"
is the number of arrangements of these strands. "Base states" is the count of §3. "Summands"
is the number of summands of the complex.

| Case | Strands | States | Base states | Summands | Status |
| --- | --- | --- | --- | --- | --- |
| `sl₅ ω₂` | 8 | 5 040 | 143 (found: 143) | 692 | checked |
| `so₈ ω₁` | 8 | 5 040 | 124 (found: 124) | 554 | checked |
| `sl₈ ω₁` | 9 | 181 440 | 255 (found: 255) | 1024 (measured) | checked |
| `sl₉ ω₁` | 10 | 1 814 400 | 511 | 2304 (measured) | checked (family witnesses) |
| `sl₆ ω₂` | 10 | 226 800 | 561 | 4273 (measured) | checked (family witnesses, 2026-12-20) |
| `D₅ ω₁` | 10 | 226 800 | 449 | 2854 (measured) | checked (family witnesses, 2026-12-21) |
| `sl₆ ω₃` | 11 | 831 600 | 1 120 | about 11 000 | a colour three times: general method only |
| `D₅ ω₅` | 12 | 4 989 600 | 1 630 | about 18 000 | a colour three times: general method only |
| `D₆ ω₁` | 12 | 14 968 800 | 1 624 | about 14 000 | not tried |
| `sl₇ ω₂` | 12 | 14 968 800 | 2 122 | about 24 000 | not tried |
| `E₆ ω₁` | 18 | 4.6 × 10¹¹ | 50 604 | about 2 million | a cluster computation (§7) |

* The cup states: `sl₈ ω₁` is `W1 V1 V2 V3 V4 V5 V6 V7 W7`, `sl₉ ω₁` is
  `W1 V1 V2 V3 V4 V5 V6 V7 V8 W8`, `sl₆ ω₂` is
  `W2 V2 V1 V3 V2 V4 V3 V5 V4 W4`, `D₅ ω₁` is `W1 V1 V2 V3 V4 V5 V3 V2 V1 W1`.
* The expected numbers of summands are `dim V(ω) · 2^(black strands)`, times 1.1 when a
  colour is repeated. For `sl_n ω₁` the product is exact in the eight cases computed (`sl₂`
  to `sl₉`: 80 for `sl₅`, 1024 for `sl₈`, 2304 for `sl₉`); with repeated colours the ratio was 1.04
  (`sl₄ ω₂`), 1.08 (`sl₅ ω₂`, `so₈ ω₁`) and 1.11 (`sl₆ ω₂`, `D₅ ω₁`).
* `sl₆ ω₃` and `D₅ ω₅` (`W5 V5 V3 V2 V1 V4 V3 V2 V5 V3 V4 W4`) have a colour three times,
  which the linear strand of the generator does not treat (`docs/plan-structure-theorem.md`,
  §9.3 item 6); its general method does, and is too slow for them (§7).

## 3. The number of base states

The present method proves exactness at every state `Y`: at a *base state* by a witness (a
contracting homotopy, or at the cup state a comparison with a Koszul complex), at every other
state by a reduction `e_Y = Σ c · u · v` through states that are already done. A witness is
expensive and a reduction is cheap, so the number of base states is the first factor of the
cost.

The estimate is

    N(ω) = Σ p(μ − ν),  the sum over the weights μ, ν of V(ω) with μ − ν ≥ 0,

where `p` is Kostant's partition function (the number of ways to write a weight as a sum of
positive roots). This is the dimension of the weight-zero space of `U⁻ ⊗ V(ω) ⊗ V(ω*)`. The
reason to expect it: the projectives of the base states must contain every indecomposable
projective of the algebra as a summand, and the Grothendieck group of the algebra without the
quotient by the violated diagrams should be this weight space. I have not checked this
statement against the literature. It is not a lower bound for the number of base states (a
base state can carry several indecomposable projectives). If the statement holds, then over
a field `N(ω)` states suffice, one for each indecomposable projective; this bounds the best
choice, not the choice that the solver makes. What I can say is that it agrees with what the
solver found:

| Case | `N(ω)` | Base states found by the solver |
| --- | --- | --- |
| `sl_n ω₁` for `n = 2, …, 7` | `2ⁿ − 1`: 3, 7, 15, 31, 63, 127 | the same |
| `sl₅ ω₂` | 143 | 143 |
| `so₈ ω₁`, `ω₃`, `ω₄` | 124 | 124 |
| `sl₄ ω₂` | 34 | 28 |

For `sl₄ ω₂` the solver tries several orderings and prunes the base afterwards; for the
cases with 5040 states or more it does not (one ordering, reductions through nearby states,
no pruning), so a smaller base may exist there too. The predictions: `sl₈ ω₁` 255,
`sl₆ ω₂` 561, `D₅ ω₁` 449, `sl₆ ω₃` 1120, `D₅ ω₅` 1630, `D₆ ω₁` 1624, `sl₇ ω₂` 2122,
`E₆ ω₁` 50 604.

(The earlier plan, §5.5, gave 125 for `sl₅ ω₂`. That count took both red strands to be
`ω₂`; the second one is `ω₃`. It is corrected there.)

## 4. What the present method costs at 10 strands

Reference, measured at 8 strands (`so₈ ω₄`, 554 summands, 5040 states, 124 base states):

| Step | Time | Remarks |
| --- | --- | --- |
| Generator | 12.5 s | |
| Solver: choice of the base states and reductions | 578 s | one process; 0.11 s per state |
| Solver: one witness | about 21 s | 124 of them, in parallel |
| Lean: one witness, compiled | 28.5 s on average | at most 44 s |
| Lean: 4916 reductions and the final theorem | 23 s | one module |
| Data | 238 MB | 1.9 MB per witness; 16 MB as `.tar.xz` |

Measured at 10 strands (`sl₆ ω₂`):

| Step | Result |
| --- | --- |
| Generator | 4273 summands, 42 373 components, 1183 s, 2.9 GB (2.8 GB of it the table of the next row), a file of 7.3 MB |
| Solver and generator: start of each process | a table of all `10!` permutations, about 2.8 GB of memory |
| Solver: one witness | 1835 s, 4.1 GB; a basis of 34 184 elements; 2 012 324 terms; 87 MB of JSON (4.2 MB as `.xz`) |
| Lean: check of the complex (`klrw_certificate`) | accepted: 1430 s, 3.3 GB, compiled (23 s for `sl₅ ω₂`); 250 s with the code of 2026-12-19 |
| Lean: one witness, compiled | accepted: 2468 s (41 minutes), 4.7 GB; 1072 s on three threads (2825 CPU-seconds) with the code of 2026-12-19 |

The state of the witness is `V2 V1 V3 V2 V4 V3 V5 V4 W2 W4`, a violated state (all black
strands to the left of the red ones). I take it as typical, which is an assumption: at 8
strands the witnesses differed by a factor of 2.

The three complexes, each computed by `scripts/klrw_complex.py` with `--max-states 300000`
and then read and checked by `klrw_certificate` in a scratch file of the copy of the
repository with compiled modules (the structure as `klrw_cup_case?` suggests it, over `ℤ`,
parameters 1). So Lean has accepted each of them once as a complex of projective modules;
whether it is exact is what the rest of this plan is about. None of this is in the build,
and the files are not stored (the generator reproduces them).

| | `sl₈ ω₁` | `sl₆ ω₂` | `D₅ ω₁` |
| --- | --- | --- | --- |
| Summands | 1024 | 4273 | 2854 |
| Components | 7 168 | 42 373 | 26 816 |
| Length | 14 | 16 | 16 |
| Generator | 30 s, 0.3 GB | 1183 s, 2.9 GB | 916 s, 2.9 GB |
| File | 1.1 MB | 7.3 MB | 4.7 MB |
| SHA-256 | `8eae259e…8564fb14` | `31490598…1080adca` | `c22d9c75…6e0031e3` |
| Lean check | 30 s | 1430 s, 3.3 GB | 680 s, 3.2 GB |

The summands by degree: `sl₈ ω₁` has `1, 8, 29, 64, 99, 120, 127, 128, 127, 120, 99, 64, 29,
8, 1`; `sl₆ ω₂` has `1, 15, 42, 118, 207, 367, 481, 619, 573, 619, 481, 367, 207, 118, 42,
15, 1`; `D₅ ω₁` has `1, 12, 52, 105, 145, 279, 316, 352, 330, 352, 316, 279, 145, 105, 52,
12, 1`. The generator lists all states in each of the three cases; this is not what
makes it slow at 10 strands (30 s for the 181 440 states of `sl₈ ω₁`).

Before the change of §5, item 2, the choice of the base states (the first step of the solver,
from the algebra alone) was tried for `sl₈ ω₁`, with 181 440 states, and stopped after 15
minutes, as planned. By then it had 15 base states (of 255 expected) and had settled 6393
states, 3.5% of them: 17 states per second in the first minutes, fewer than 5 at the end. In
that form this step would have taken a day or more for `sl₈ ω₁` in one process. It took 10
minutes at 5040 states (`so₈ ω₄`) and less than 28 minutes at 20 160 states (`sl₇ ω₁`).

**`sl₈ ω₁`, run in full on 2026-12-17** (after the changes of §5, items 1 and 2; details and
the commands in `data/README.md`):

| Step | Result |
| --- | --- |
| Generator | 31 s, 85 MB |
| Solver: choice of the base states and reductions | 366 s, one process: 255 base states, 181 185 reductions |
| Solver: 255 witnesses | 8 to 77 s each, 18 s in the middle; 76 CPU-minutes |
| Solver in all | 34 minutes with three processes, at most 2.7 GB |
| Lean: the complex | 29 s |
| Lean: 51 modules of five witnesses | 28 to 94 s each |
| Lean: 181 185 reductions, all 181 440 states covered, the final theorem | 33 s, one module |
| Lean in all | 28 minutes, two modules at a time, at most 4.6 GB for one process |
| Data | 126 MB; 9.8 MB as `.tar.xz` |

Both theorems (`exists_projectiveResolution` and `…_baseChange`) have the three standard
axioms and 56 of `native_decide`, and no `sorry`. The case is not in the build. Two things
that this run shows for the larger cases: the final module is not the bottleneck that item 3
of §5 feared (181 185 reductions in 33 s, because without repeated colours a reduction is one
term of at most four generators; with repeated colours they are longer), and the number of
states by itself is not an obstacle at 200 000.

The estimates for the three cases, from the numbers at 8 and 10 strands (the column of
`sl₈ ω₁` is kept as it was estimated; measured, it is 1.1 hours in all):

| | `sl₆ ω₂` | `D₅ ω₁` | `sl₈ ω₁` |
| --- | --- | --- | --- |
| Base states (§3) | 561 | 449 | 255 |
| Basis at one state | 34 184 | 22 832 | 1 024 |
| Solver, one witness | 31 min (measured) | about 20 min | under 1 min |
| Solver, all witnesses | 290 CPU-hours | 150 CPU-hours | a few CPU-hours |
| Lean, one witness | 41 min (measured) | about 27 min | under 1 min |
| Lean, all witnesses | 385 CPU-hours | 200 CPU-hours | a few CPU-hours |
| Choice of base states, reductions | about 7 hours, one process | the same | 6 min (measured) |
| Lean, reductions and final theorem | about 1 hour | about 1 hour | about 1 hour |
| Data | 49 GB, 2.4 GB compressed | about 25 GB | under 1 GB |
| **Total** | **about 700 CPU-hours** | **about 350 CPU-hours** | **a few CPU-hours** |

How the columns were obtained. The basis at a state is the number of summands times the number of
words between two states (8 for the two cases with three colours twice, 1 for `sl₈ ω₁`). `sl₆ ω₂`:
the measured witness times the number of base states; the Lean time per witness is the time the
measurement of the table above (it is 87 times the 28.5 s of `so₈ ω₄`; the number of composites
with the differential grows by 22, from 15 512 to 338 984). `D₅ ω₁`: the same with a basis and a
complex of two thirds of the size. The choice of the base states: 0.11 s per state, as at 8 strands
with repeated colours, now that the time no longer grows with the square of the number of states
(§5, item 2); this is an estimate. `sl₈ ω₁`: no colour is repeated, so a witness is smaller than at
8 strands with repeated colours (7168 composites per state against 15 512); its cost is the number
of states. The data: 87 MB per witness as measured, and the ratio of compression measured on that
file.

## 5. Stage A: the present method on a larger machine

Nothing here changes a statement or a proof in Lean. The items, in the order in which they
block:

1. **The table of permutations. Done.** `scripts/klrw_homotopy.py` built a table of all
   `n!` permutations of the strands with their normal words (`FastWords`), in every process,
   and the generator uses the same class: 2.8 GB at 10 strands, before any work. The word of
   a permutation and its place in the list are now computed directly
   (`word_of_permutation`). The output is the same, byte for byte, on the stored case
   `sl₄ ω₂` (complex, witnesses, reductions) and on the complex of `sl₈ ω₁`, whose generator
   now needs 85 MB and not 322 MB.
2. **The choice of the base states at 200 000 states. Done for 9 strands.** After every new
   base state the solver looked again at all states that were not settled, and copied the set
   of settled states for each of them, so the time grew with the square of the number of
   states: at 181 440 states it had settled 3.5% of them after 15 minutes (§4). It now looks
   only at the states near a state that changed, in the same order as before, so that it
   makes the same choices: the base states and reductions are the same on `sl₄ ω₂` (all
   orderings, with pruning). For `sl₈ ω₁` it finishes in 6 minutes and 2.4 GB, with 255 base
   states, the number predicted in §3. With repeated colours the time is in the solves for
   the reductions, 0.11 to 0.15 s per state at 8 strands (measured), which would be 7 to 10
   hours in one process at 10 strands (estimate); these solves could run in parallel.
3. **The reductions in several modules.** The final module checks all reductions, and that
   every state is covered, in two evaluations: 4916 reductions in 23 s at 8 strands, so
   226 000 reductions are of the order of an hour in one process (estimate). It works as it
   is, but it should be split into modules like the witnesses, so that Lake runs them in
   parallel and a failure names its part. Size S. For `sl₈ ω₁` the module took 33 s for
   181 185 reductions (§4): there every reduction is one word of at most four crossings, so
   this says little about the cases with repeated colours.
4. **The limit of the generator. Done.** The linear strand refused a state with more than
   50 000 arrangements. The default is now 250 000, which covers `sl₈ ω₁` and the two cases
   with 10 strands; a larger limit is given to the script by hand (`--max-states`), and the
   command `klrw_complex` accepts the file that it finds. Beyond the limit, or with a colour
   three times, the script turns to its general method by itself (§7).
5. **Where the data goes.** A witness at 10 strands is 87 MB of JSON, so a case is about
   50 GB, or 2.5 GB compressed. This does not belong in the repository (the archives of the
   cases with 8 strands are 16 to 25 MB). Either the data is stored elsewhere, with its hash in
   `data/README.md`, or it is not stored and can be recomputed at the cost of the solver
   run. Storing only the homotopies and recomputing the boundaries in Lean would cut the
   data by about 70% (`docs/plan-structure-theorem.md`, §7 question 2; not built).
6. **The machine.** The witnesses are independent, in the solver and in Lean (one module per
   witness, as for `so₈ ω₄`). A solver process needs 4.1 GB at 10 strands
   (1.3 GB after item 1); the Lean check of the complex alone needs 3.3 GB. With 64 cores
   and 256 GB of memory, and after item 1, `sl₆ ω₂` takes about half a day; on a machine
   like the present one (4 cores, 15 GB) it takes a week, with three processes at a time.

Order: `sl₈ ω₁` first; it is done (§4), with items 1 and 2 and the generator started by
hand because of item 4. Then `D₅ ω₁`, which has the smaller complex and fewer base states,
then `sl₆ ω₂`.

## 6. Stage B: smaller witnesses

Two changes of the format of the witnesses, independent of each other. Both were counted or
measured on 2026-12-17. The first is done (2026-12-18); of the second, the basis statements are
proved and the checker is being built.

### 6.1 The homotopy modulo the dots

The complex at a state `Y` is free over the polynomial ring `R` of the dots at `Y`, and the
solver already works modulo the dots: there the complex is one of free abelian groups of small
rank, a contraction `h₀` is found by small integer solves, and it is lifted to a contraction
`h` of the complex itself by a finite series (`scripts/klrw_homotopy.py`, "Method"). The
certificate stores `h` and its boundary. It could store `h₀` alone: if Lean knows that
`D₀ h₀ + h₀ D₀ = G₀` modulo the dots, the series gives the contraction.

*Measured* on the 142 stored homotopies of `sl₅ ω₂`: of the 2 607 637 terms of the
homotopies, 420 401 have no dots, and of the 6 405 185 terms of the boundaries that are stored
next to them, 1 064 057. The terms without dots of a contracting homotopy that commutes with
the dots are a contraction modulo the dots, so nothing new has to be computed. The data
shrinks by a factor of 6 if the boundary modulo the dots is stored, and by 21 if it is not
(3.5 and 13 for `sl₄ ω₂`). The solver spends its time on the differential at the state (20
to 30 s), not on the solve (0.1 s) or the lift (0.5 s).

*How Lean can check it* (corrected on 2026-12-18; an earlier version said that Lean would
read the boundary modulo the dots off the normal form of a composite). The normalizer of
`KLRW/Straightening/` is only proved to preserve the value of an element: nothing is proved
about the shape of its output, and its reduced words are not those of the basis theorem. So
Lean cannot read coordinates off its output. It can test a claim modulo the dots: straighten
the difference of the two sides, drop every term that begins with a dot at the state, and
test that nothing is left. So either the witness stores the boundary modulo the dots (factor
6), or Lean computes a candidate for it, by reducing the straightened boundary against the
straightened basis elements, and tests the candidate (factor 21); the soundness proof is the
same for both. The check must also test that the homotopy preserves the internal degree.
This is not a formality: the complex `R → R`, `1 ↦ 1 + y`, is contractible modulo `y` and not
exact. With the degrees, the error of the lift raises the number of dots and lowers the
degree of the basis element, so it is nilpotent and the series is finite.

*What was built (2026-12-18).*

* The check, `KLRW.Certificate.checkStateHomotopyModDots`
  (`KLRW/Certificate/HomotopyModDots.lean`): for every basis element without dots, the witness
  stores the image of the homotopy and the boundary, both modulo the dots, and the check tests
  that the images have the right internal degree, that the stored boundary is the boundary
  modulo the dots, and that `D h + h D = G` holds modulo the dots.
  `checkStateHomotopyModDotsAuto` is the form without stored boundaries: it computes a
  candidate for each boundary and runs the same check.
* Soundness, `KLRW.Certificate.hasContractingHomotopy_of_checkStateHomotopyModDots`
  (`HomotopyModDotsSoundness.lean`): a witness that passes gives a contracting homotopy of
  the complex at the state. The error of the lift is nilpotent because it lowers a weight
  that is bounded on each degree; the lifting statement itself is
  `KLRW.exists_mul_add_mul_eq_of_isNilpotent` (`KLRW/Exactness/NilpotentLift.lean`). No
  axioms beyond the three standard ones.
* A third kind of witness, `RawStateWitness.homotopyModDots`, next to the homotopy and the
  comparison; the JSON kind `"homotopy_mod_dots"`; the solver options `--mod-dots` (boundaries
  stored) and `--mod-dots-images` (not stored), which also convert stored witnesses
  (`--modules-only`). The command `klrw_resolve` asks the solver for the form with
  boundaries.
* The cases in the build use it: `Sl2Omega1`, `Sl3Omega1`, `Sl5Omega1` and
  `Sl4Omega2Computed` with boundaries, `Sl4Omega1` without. Their state files are 0.9, 0.7,
  0.5, 0.36 and 0.34 times the former size. `Sl4Omega2` (the export of `klrw_project`) keeps
  the full format, so the first check stays in the build.

*Measured on `sl₅ ω₂` (2026-12-18, compiled copy of the library, this machine).* The 143
state files are 363 MB in the full format, 71 MB with the boundaries modulo the dots and
31 MB without them: factors 5 and 12 (the factors 6 and 21 above count terms). From the
format with boundaries Lean proves `exists_projectiveResolution` and its base change, with
the same axioms as before; the check of all states took 92 CPU-minutes (46 minutes on two
cores, 4.0 GB), against 86 to 112 CPU-minutes measured for the full format. For a direct
comparison, 20 states were checked in the three formats in one run: 46 s per state in the
full format, 41 s with boundaries (0.88 times), 73 s without (1.6 times). So the format with
boundaries is the one to use; the check is dominated by the straightening of the composites
with the differential, which the format does not change, and not by the size of the data.

*What this means at 10 strands.* The data of `sl₆ ω₂` would be about 10 GB instead of 49 GB
(estimated with the factor 5), and the time of the check about the same as in §4. The
homotopy modulo the dots does not bring the cases with 10 strands closer in time; §6.2 would.

### 6.2 One witness for a family of states

*The idea.* Fix a content `P` (some of the strands) and a strand `a`, and take all states
whose first strands are those of `P`, in any order, followed by `a`: the family `(P | a |
rest)`. The diagrams that keep the three blocks apart form a subalgebra
`B = A(P) ⊗ ℤ[y] ⊗ A(rest)` of `A`, which acts on the sum of `e_Y P_n` over the states `Y` of
the family, compatibly with the differential. For a summand `A e_X` this sum is free over `B`:
one generator for each way to choose which strands of `X` go to which block, the diagram that
takes them there without crossing two strands of one block (the Mackey decomposition of KLR
algebras; I rely on it for red strands too, and the prototype tests this). That is
`∏ binom(m_c, p_c) · (m_a − p_a)` generators, if the colour `c` occurs `m_c` times and `p_c`
times in `P`. If the complex of `B`-modules is exact, it is contractible over `B`, and a
`B`-linear homotopy is determined by its values on the generators. One such homotopy is a
witness for every state of the family. The same holds for the mirrored families `(rest | a |
S)`.

*Which families.* The complex at a state is exact where the cup module is zero, that is
outside the cup class (the states that differ from the cup state by crossings of degree
zero; I assume that the cup module is zero elsewhere, as the solver does, and a wrong
assumption cannot give a wrong proof). A family `(P | a | rest)` avoids the cup class exactly
when no cup state begins with the strands of `P` followed by `a`. Walking from both ends of
the cup states gives a covering: at a node `(P, S)`, with `P` the content of a beginning and
`S` of an ending of a cup state, choose a side; each strand `a` that is still free either
continues a cup state, which gives the node `(P + a, S)`, or it does not, which gives the
family `(P | a | rest)`. Every state outside the cup class is in one of these families and no
cup state is: *checked* by listing all states for `sl₄ ω₂`, `sl₅ ω₂`, `so₈ ω₁`, `sl₈ ω₁`
and `sl₉ ω₁`.

The rows of the witnesses, in units of the number of summands of the complex (a witness at
one state has as many rows per summand as there are words between two states):

| Case | Now: witnesses × words = rows | Families | Rows | Fewer rows by | Largest family |
| --- | --- | --- | --- | --- | --- |
| `sl₄ ω₂` | 28 × 2 = 56 | 10 | 12 | 5 | 2 |
| `sl₅ ω₂` | 143 × 4 = 572 | 20 | 32 | 18 | 2 |
| `so₈ ω₁` | 124 × 4 = 496 | 18 | 28 | 18 | 2 |
| `sl₈ ω₁` | 255 × 1 = 255 | 35 | 35 | 7 | 1 |
| `sl₉ ω₁` | 511 × 1 = 511 (predicted) | 44 | 44 | 12 | 1 |
| `sl₆ ω₂` | 561 × 8 = 4 488 | 37 | 84 | 53 | 4 |
| `D₅ ω₁` | 449 × 8 = 3 592 | 28 | 60 | 60 | 4 |
| `sl₆ ω₃` | 1 120 × 24 = 26 880 | 48 | 270 | 100 | 12 |
| `D₅ ω₅` | 1 630 × 48 = 78 240 | 45 | 354 | 221 | 24 |
| `D₆ ω₁` | 1 624 × 16 = 25 984 | 40 | 124 | 210 | 8 |
| `sl₇ ω₂` | 2 122 × 16 = 33 952 | 66 | 220 | 154 | 8 |
| `E₆ ω₁` | 50 604 × 6 912 = 3.5 × 10⁸ | 101 | 15 036 | 23 000 | 864 |

(An earlier version of this section fixed the endings strand by strand. That gives many more
rows, 216 for `sl₆ ω₂` and a million for `E₆ ω₁`, because every fixed strand of a repeated
colour multiplies the generators; a block with a content does not.)

*What a row costs: measured on 2026-12-17.* A value of the homotopy on a generator is an
element of the complex at one state, as now, and next to it the row stores the image of the
generator under the differential in the form `Σ b · (generator)` with `b` in `B`. The
prototype `scripts/klrw_families.py` computes the covering from the export of a
complex, solves over `ℤ` for the values on the generators, and tests the result in two ways.
At a state of the family it extends the homotopy to the basis of the whole complex and tests
`D H + H D = G` with the solver's complex at that state, which knows nothing of families. And
it checks every row again with normal forms alone, as Lean would, and counts the applications
of rewriting rules. (On 2026-12-17 it wrote no certificate. Now it does, and Lean checks
it: see "What is built in Lean" below.)

| Case | Families solved | Rows | Terms: homotopy + boundary | Now: rows | Now: terms | Fewer rows by | Fewer terms by |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `sl₃ ω₁` | 5 of 5 | 60 | 35 + 136 | 72 | 212 | 1.2 | 1.2 |
| `sl₄ ω₂` | 10 of 10 | 1 200 | 1 217 + 7 391 | 5 400 | 51 743 | 4.5 | 6.0 |
| `sl₅ ω₂` | 19 of 20 | 20 760 | 54 466 + 225 374 | 393 056 | 9 012 822 | 18.9 | 32.2 |

("Now" is the stored witnesses at the base states that have a homotopy; the comparison at
the cup state stays in both formats. The 20th family of `sl₅ ω₂` has 1 384 more rows: with
it the factors are 17.8 for the rows and, at the same terms per row, about 30.)

* *Homotopies over `ℤ` exist.* Every family that was solved has a `B`-linear homotopy with
  integer coefficients. All tests passed: for `sl₃ ω₁` and `sl₄ ω₂` at every state outside
  the cup class (11 and 178 states), for `sl₅ ω₂` at two states of each family (38 states),
  and for every row. A homotopy that is doubled on one generator fails both tests (tried on
  one family of `sl₄ ω₂`).
* *The description by three blocks holds, with red strands.* Every family has the number of
  generators of the formula above, and a red strand can be the middle strand `a`. For every
  pair of states that occurred, the products of a word inside the blocks and a shuffle have
  distinct leading terms with coefficient 1 in the normal form, so the change to the basis
  of the basis theorem is triangular.
* *Size.* The rows are fewer by the counted factor (18 for `sl₅ ω₂` in the table above). A
  row has 2.9 terms at 4 strands, 7.2 at 6 and 13.5 at 8; at 8 strands 10.9 of them are the
  boundary. The boundary is determined by the complex; it is stored, as now, so that the
  check compares it and does not have to compute coordinates over `B`.
* *Work of a check.* 1 600 applications of rules per row, against 4 100 and 5 300 per row at
  two base states of `sl₅ ω₂` now: in total 3.3 × 10⁷ against about 1.8 × 10⁹, 50 times less.
  For `sl₄ ω₂` it is 10 times less. (This count was for 19 families in the prototype's
  rewriting and did not predict the Lean check, which takes as long as before for
  `sl₅ ω₂`: see "Where the time of the check goes" below.)
* *The solve is the weak point of the prototype* (replaced on 2026-12-18, see "The solver in
  block coordinates" below). For each row it solves an integer system
  on a whole slice of the complex at the state of the generator, of up to 7 316 unknowns in
  the 19 families: 0.30 s per row, against 0.009 s per row for the present solver, which
  works modulo the dots (§6.1). For `sl₅ ω₂` that is 104 minutes for 19 families against
  about an hour for the 142 homotopies now (two of them timed, 23 s and 26 s), and the 20th
  family, `(V2 W0 | V2 | rest)`, did not finish in 25 minutes (slices of up to 12 486
  unknowns). A solver for families at 10 strands has to work modulo dots first, as in the
  next paragraph. That is not tried.

*Both together.* The centre of `B` contains the symmetric polynomials in the dots of each
block, and the argument of §6.1 works with them in place of all dots: a homotopy modulo these
polynomials lifts. So a family witness can also be stored modulo dots, up to the finitely
many monomials that are not symmetric. The prototype does not do this, so the size of such a
witness is not measured.

*What is built in Lean (2026-12-18).* The four items that this section listed as needed are
done, in a form without the algebra `B` as an object of its own.

1. *The diagrams inside the blocks* (`KLRW/Basis/BlockSpan.lean`). In place of a subalgebra
   `B` there is, for every pair of states, the submodule `KLRW.blockHom` of the morphisms
   that are spanned by words whose crossings are inside the blocks. Products stay in it
   (`KLRW.mul_mem_blockHom`), and it is spanned by the dots followed by normal words inside
   the blocks (`KLRW.blockHom_eq_span_conormalMorph`). For the second statement the proof of
   the spanning half of the basis theorem was made relative to a set of allowed crossings
   (`KLRW.wordMorph_mem_span_normalMorph_of_crossingsIn`): straightening a word never
   introduces a crossing at a place where the word had none.
2. *The basis statement* (`KLRW/Basis/`): the basis theorem for any choice of reduced words
   (`KLRW.reducedBasis`, `KLRW.coreducedBasis`), the unique factorization of a permutation
   as a permutation of the blocks times a shuffle (`KLRW.exists_blocks_mul`,
   `KLRW.eq_of_mul_eq_mul_of_blocks`), and from them `KLRW.blockBasis`: dots at `Y`, then a
   normal word inside the blocks of `Y`, then the normal word of a shuffle. In the form the
   soundness proof uses: the products of a diagram inside the blocks and the diagram of a
   shuffle span the morphisms (`KLRW.klrwHom_le_span_shuffleMorph_mul`), and a linear map on
   the morphisms from `Y` can be prescribed on the shuffles, linearly over the diagrams
   inside the blocks (`KLRW.exists_linearMap_of_shuffles`).
3. *The checker and the format* (`KLRW/Certificate/Family.lean`, `FamilyBlocks.lean`,
   reader in `Json.lean`). A family witness (`KLRW.Certificate.RawFamilyWitness`) has the
   sizes of the blocks, one state of the family, and one entry for each generator: a
   summand `a` and a shuffle `σ` into its state whose source is in the family. The entry
   stores the value `H(a, σ)` of the homotopy and the differential of the generator as a
   sum of terms `c · (β ; ψ_τ)` with `β` inside the blocks and `τ` a shuffle.
   `KLRW.Certificate.checkFamilyWitness` enumerates the generators itself (so a missing
   entry fails the check) and tests for each, by straightening, that the stored boundary is
   the differential of the generator and that `D H(a, σ) + Σ c · β ; H(b, τ)` is the
   generator.
4. *Soundness* (`KLRW/Certificate/FamilySoundness.lean`):
   `KLRW.Certificate.hasContractingHomotopy_of_checkFamilyWitness`. A checked family witness
   gives a contracting homotopy of the complex of morphisms from every state of the family.
   The proof uses only the three standard axioms.
5. *The covering and the commands* (`KLRW/Certificate/FamilyStates.lean`, `Command.lean`).
   Lean lists the states of each family (`RawFamilyWitness.states`: the permutations inside
   the blocks, a few hundred or thousand states for each family), and
   `RawCertificate.hasWitnessesAtStates_of_checkFamilyWitnesses` gives witnesses at all of
   them. That is the statement the existing commands use, so the proof of the resolution is
   unchanged: `klrw_families "file" for check_cert` reads a file of family witnesses, and
   `klrw_resolve … from` and `klrw_cup_case "A3_w2" in "Dir"` run the solver
   `scripts/klrw_families.py --json-dir` and check its data (since 2026-12-19 without the
   words `with families`, which are the default). States that no
   solved family holds (the cup class, and the states of a family the solver gave up on)
   get single witnesses as before; with all families solved there are no reductions.
   Since 2026-12-19 only the cup state gets a witness (a comparison), and the other states
   of the cup class are reduced to it, each by a double crossing that is the identity
   (`cup_reductions`): a comparison is expensive at 10 strands, and `sl₆ ω₂` has 14 states in
   the cup class.

*Checked in Lean.* `sl₄ ω₂` is in the build in this form
(`KLRW/Certificate/Cases/Sl4Omega2Families.lean`, for the complex of `Sl4Omega2Computed`): 10
families with 1 200 entries hold 178 of the 180 states, the other two have comparisons. The
data is 348 kB against 536 kB for the 28 base states modulo the dots and their reductions,
and the check of exactness takes 17 s against 33 s (both on one core, with the time for the
imports subtracted; 2026-12-18). `sl₂ ω₁`, `sl₃ ω₁` and `sl₅ ω₁` (80 summands, 13 families)
pass through the one command `klrw_cup_case`. A changed coefficient, a
deleted entry and a deleted family each make the check fail (tried on `sl₄ ω₂`).

*The solver in block coordinates (2026-12-18).* A profile of the prototype's solve showed
83% of its time in composing every basis element of a slice with the differential in the
whole algebra, and 6% in the integer solver. `FamilySolver.solve` now writes an element at
a state of the family as a combination of (diagram inside the blocks) ; (generator), and
the differential, the idempotents and the homotopy as maps that are linear over the
diagrams inside the blocks, given on the generators; it needs only products of diagrams
inside the blocks. A family of `sl₅ ω₂` that took 94 s takes 27 s, and the family that did
not finish before takes 8 minutes. The earlier solve was kept as `--conormal` for
cross-checks until 2026-12-26, when the review removed it as unused.

*The two cases with 8 strands (2026-12-19).* Both were solved with two processes, and
checked in Lean in the copy of the repository with compiled modules, on two cores.

| | `sl₅ ω₂` | `so₈ ω₁` (complex of this repository, over `ℤ`) |
|---|---|---|
| families, all solved | 20, for 5035 of 5040 states | 18, for 5038 of 5040 states |
| other witnesses | 5 comparisons (cup class) | 2 comparisons |
| solver | 20 minutes (36 CPU-minutes for the families, 23 to 498 s each) | 6 minutes (12 CPU-minutes) |
| solver before | 36 minutes on three processes | 33 minutes on three processes |
| entries (generators) | 22 144 | 15 512 |
| terms of the images / of the boundaries | 165 462 / 253 859 | 72 041 / 163 034 |
| data | 23 MB (13 MB families, 10 MB comparisons); 2 MB compressed | 12 MB (8 MB, 5 MB); 1 MB compressed |
| data before | 348 MB; 69 MB modulo the dots | 287 MB |
| Lean check | 60 minutes, 93 CPU-minutes, 3.4 GB | 23 minutes, 42 CPU-minutes, 3.3 GB |
| Lean check before | 92 CPU-minutes (modulo the dots), 112 (full) | 86 CPU-minutes |
| axioms of `native_decide` | 11 (148 before) | 11 (129 before) |

Lean proves `exists_projectiveResolution` and `exists_projectiveResolution_baseChange` for
both, with the three standard axioms and those of `native_decide`
(`data/README.md` has the commands and the hashes).

*Where the time of the check goes.* Not where the count of §6.2 above put it: the check is
no faster than before for `sl₅ ω₂`. Timed on single families (a compiled harness that runs
the parts of `checkFamilyEntry` one by one): enumerating the generators and looking up the
entries is under 1% (so the linear search for an entry does not matter at this size);
comparing the stored boundary with the differential of the generator is 5 to 10%; the rest
is the straightening of `D(H(a, σ))` and of the terms `β ; H(b, τ)`, in equal parts. The
time is proportional to the number of products that are straightened, about 9 for each term
of an image (one for each component of the differential that leaves its summand) and one
for each pair of a boundary term and a term of the image it refers to, at one to two
milliseconds each; collecting like terms costs nothing measurable (straightening every
product by itself takes the same time). So the check of a family costs what its images
have in terms, and these are unevenly spread: in `sl₅ ω₂` the families with blocks `7, 1`
have 2 terms for each entry, and the six with blocks such as `2, 1, 5` have 12 to 26, up to
323 in one image. Four of them are one module, which takes 59 of the 60 minutes. (These
shares and the milliseconds are of the code that the checks ran until 2026-12-19, which was
interpreted: see "Interpreted copies of the checks" below. An earlier version of this
paragraph blamed the instance that decides adjacency in `SimpleGraph.pathGraph` for a
factor of 2.5; in compiled code the two instances take the same time.)

*What would make the check faster.* (1) Sparser homotopies for the dense families: the
solver takes the solution that its elimination order gives (unknowns with fewer dots and
shorter words first), and does not try to shorten it with elements of the kernel. Not done.
(2) A check in block coordinates, as the solver now works: `D(H(a, σ))` is a combination of
the stored, checked boundaries of the generators in `H(a, σ)`, so only products of two
diagrams inside the blocks would have to be straightened. Measured on 2026-12-19 from the
solver's own data, before writing any Lean, and it does not pay: the homotopy has exactly as
many terms in block coordinates as in the basis that is stored now (1650 and 1650 for a light
family of `sl₅ ω₂`; 35 478 and 35 478 for the densest), and the number of products to
straighten is not smaller (for the densest family 441 086 for `D(H)` in place of 326 184, and
the same 420 672 for the terms `β ; H`). Only the words of the second kind of product would
be half as long. Since it would also need a second soundness proof of the size of the first,
this is dropped. (3) More cores: done, see the next paragraph. (4) Compiled code: the largest
gain, found by accident, see "Interpreted copies of the checks" below. (5) A cheaper planner
in the normalizer: done, see "The planner" below. What is left after these: (1); a copy of
the checks that is compiled *and* specialized for the ring and the graph (a factor near 1.5);
and for the check of `d ≫ d = 0` a table of the components by source (below).

*The parts of a check as tasks (2026-12-19).* The check of a family witness is a conjunction
over the summands of the complex, and so is the check of a homotopy at a state (in full or
modulo the dots). These conjunctions are now written with
`KLRW.Certificate.allAsync` (`KLRW/Certificate/Parallel.lean`): the same Boolean as
`List.all` (a `simp` lemma, so the soundness proofs change by one rewrite), which compiled
code evaluates with one task for each summand, on as many cores as the Lean process has
threads. Nothing new is trusted. So one command, or one module, uses all the cores, and the
time of a case no longer depends on how its data is cut into modules. (The check of a family
witness went back to one core later the same day, when it got its tables: §6.2, "One table for
each source state, and no tasks". The checks at single states keep their tasks.) Measured on
`sl₅ ω₂` with the same data, in the copy with compiled modules, on three cores (a fourth
was busy): 37 minutes for the whole check, where it was 60 on two cores, and 28 minutes in
place of 59 for the module with the four densest families, which had been one core's work.
The CPU time went up from 93 to 110 minutes, which is the price of the shared data and of
more threads than cores while several modules are checked at once.

*The check of `d ≫ d = 0` stays sequential.* It is a conjunction over the summands too, and
commit `6e86d2d` gave it tasks as well. That helped where the code is interpreted (the
certificates of the build with 8 strands took a third less time) and hurt where it is
compiled: the certificate of `sl₆ ω₂` (10 strands, 4273 summands), which had taken 24
minutes, had not finished after 60 CPU-minutes. A row of that check reads the list of all
components of the certificate several times (`cert.outgoing` filters it for each summand, and
the two-step elements are collected for each target). The certificate is a definition of the
module of the case, so it is ordinary data on the heap; as soon as tasks share it, its
reference counts are updated atomically by all threads, and they slow each other down. (A
harness with the certificate in an imported, compiled module, where it is persistent data
without reference counts, gains from tasks: 2.5 s in place of 7.5 s for `sl₅ ω₂`.) So the rows
are checked one after the other again. With compiled, unspecialized checks (next paragraph)
the certificate of `sl₆ ω₂` then took 10 minutes.

*The row check read the components too often.* For every summand `c` that is reached from
`a` in two steps, the composite `d ≫ d` from `a` to `c` was collected by filtering the list
of all components again, once for `a` and once for the target of every component that leaves
`a`: about 500 passes over 42 373 components for one row of `sl₆ ω₂`. Now the paths of two
steps from `a` are computed once for the row (`RawCertificate.twoStepPaths`, about 11 passes),
and the composites and their targets are read off that list. The certificate of `sl₆ ω₂` is
checked in 250 seconds (4 minutes) on one core, where it took 598 seconds before this change
and 24 minutes on 2026-12-17. The default build, which interprets the checks, gains as much:
the certificate of `sl₅ ω₂` (`KLRW/Certificate/Cases/Sl5Omega2.lean`) takes 63 seconds, where it
took 123 with the rows as tasks and about 190 without. What is left is still linear in the
number of components for each row; a table of the components by source would remove that
too, and is not built.

*A witness at a single state at 10 strands gains little.* The stored witness of `sl₆ ω₂`
(§4) was checked again with all of this: 18 minutes on three threads (1072 s) and 47
CPU-minutes (2825 s), where the interpreted check on one thread had taken 41 minutes. With
`LEAN_NUM_THREADS=1` it took 22 minutes (1316 s) and 40 CPU-minutes (2429 s): that setting
does not make the tasks sequential, the process still used two threads. So the elapsed time
is 2.3 times shorter and the CPU time is no smaller, although the code is compiled now. The
time of this check on one thread with no tasks was not measured, so the reason is not
established. My guess is that the tasks slow each other down: they share the table of
straightened basis elements and the homotopy, which are data of the module of the witness,
with atomic reference counts, as the rows did. The family witnesses at 8 strands do not show
this (32 CPU-minutes on three cores in 11 minutes).

*Interpreted copies of the checks (found 2026-12-19).* A harness that calls the check of a
family from a compiled module took 19 s for four families of `sl₅ ω₂` whose module took 286 s.
The reason: a case file proves a check by `native_decide`, which compiles an auxiliary
definition in the module of the case. The checks are polymorphic in the ring and the graph,
so the compiler specialized them for the ring and the graph of the case, and the specialized
copies, of the whole check down to the straightening, belonged to the module of the case,
where code is run by the interpreter even when every imported module is compiled. So the
"compiled" checks of 8 strands and more were interpreted. The six functions that the
commands evaluate (`RawCertificate.check`, `checkStateWitnesses`, `checkFamilyWitnesses`,
`checkDegreeZero`, `checkStateReductionChain`, `coversAllStates`) are now marked
`@[nospecialize]`: the case calls the function of the library, as it is compiled. Measured
with the same data on three cores (a fourth was busy):

| `sl₅ ω₂`, family witnesses | 2026-12-18 | with tasks | with tasks, not specialized |
|---|---|---|---|
| whole check | 60 minutes (two cores) | 37 minutes | 11 minutes |
| CPU time | 93 minutes | 110 minutes | 32 minutes |
| module of the four densest families | 59 minutes | 28 minutes | 10.5 minutes |

The default build, which interprets all code of this project, takes the same time as before
(module by module). In compiled code a product is straightened in about 0.2 ms (12 934
products of a light family in 2.7 s, 48 rewriting steps for each, 4 μs a step, half of it
in the planner that finds the next step). A copy specialized for the ring and the graph
*and* compiled would be faster again, by a factor that the harness puts near 1.5; it would
need a compiled module for each case, or library functions for the common rings and graphs.
That is not done.

*The planner (2026-12-19).* The normalizer asks a planner for the next rewriting step, once
for every step, and the planner took half of the time of a step: it walked through the word
three times and computed the state after every crossing each time. It needs the state only
to see red strands and to choose the rule at the pattern that it finds. Now it follows the
positions of the red strands alone, finds the patterns on the generators, and computes the
state at the pattern when the rule depends on it (`KLRW/Straightening/Planner.lean`). The
planner needs no proof, since every step it proposes is checked by `applyAt`; the new one
returns the same plan as the old one on 560 000 random words that reach every rule. Measured
on `sl₅ ω₂` from family witnesses, compiled, three cores: 25 CPU-minutes in place of 32, and
8.4 minutes in place of 11; in the default build the certificate of `sl₅ ω₂` takes 51 seconds
in place of 63.

*What this changes in the estimates.* Every time of a "compiled" Lean check in this
document and in `data/README.md` that was measured before commit `90dd683` is the time of
interpreted code, and is too high by a factor of about 3.5 in CPU time (more in elapsed time,
with the tasks). That includes the 7 ms per composite at 10 strands of §2 and the estimates
for 10 strands and for type `E` that are derived from it.

*At 9 strands the family witnesses make the case a matter of minutes (2026-12-19).*
`sl₈ ω₁` has 35 families, one block of states each because no colour is repeated, which
cover all 181 440 states but the cup state. The solver takes 83 seconds on three processes
(34 minutes for the witnesses at 255 base states before), the data is 14 MB (126 MB), and
the one command `klrw_cup_case "A7_w1" in "A7Omega1F" using 3` proves both theorems from an
empty folder in 4.8 minutes, in the copy with compiled modules
(`data/sl8_omega1_families.tar.xz`).

*The first case with 10 strands: `sl₉ ω₁` (2026-12-19).* It has no repeated colour, so its
families are single blocks, as for `sl₈ ω₁`: 44 families cover all 1 814 400 states but the
cup state. Three things were in the way, and none of them in Lean. The generator refused
more than 250 000 arrangements; its limit is now 2 000 000 when no colour is repeated (with
a repeated colour it keeps a table of all permutations, and the limit stays). Measured: the
complex (2304 summands in the degrees 0 to 16, 18 432 components) in 3.4 minutes and 0.7 GB;
the list of the families in 66 seconds; the solver in 6.9 minutes on three processes (9.3 on
two), 42 MB of witnesses with 101 376 rows. The Lean checks take 13 minutes with the new
planner (19 with the old one) and 5.3 GB. The one command
`klrw_cup_case "A8_w1" in "A8Omega1G" using 3` proves both theorems from an empty folder in
23.5 minutes (44 CPU-minutes), in the copy with compiled modules, with 17 axioms of
`native_decide` (`data/sl9_omega1_families.tar.xz`). The witnesses at single states would
have been 511 by the count of §3, with a list of 1.8 million reductions. `sl₁₀ ω₁` (11
strands, 19 958 400 states, 5120 summands) is the next case of this kind; it is beyond the
limit of the generator, and was not tried.

*At 10 strands with repeated colours the solver gets through, and the check is what costs
(2026-12-19).* For `sl₆ ω₂` the covering has 37 families for 226 786 of the 226 800 states (14 are
in the cup class), with 358 932 rows in all: 18 families with a block of 8 or 9 strands (1 or 2 rows
at a summand, 119 644 rows, 2 to 14 MB each) and 19 families with blocks of 7, 1, 2 to 2, 1, 7
strands (2 or 4 rows at a summand, 239 288 rows, 14 to 103 MB each). A first attempt on the first
family alone had not finished after 2 hours and 13 minutes: its linear systems have up to 15 886
unknowns. The solver now solves by the number of dots, on the elements without dots, and each family
in a process of its own (`scripts/klrw_families.py`): all 37 families and the comparison at the cup
state in about 4.5 hours on three processes (the families 9 to 36 and the comparison: 3.6 hours, 5.7
CPU-hours, at most 4.8 GB in a process; the comparison alone 15 minutes), with 1.3 GB of JSON (87 MB
as `.tar.xz`, in `data/` since 2026-12-21, see below). Of the 14 states of the cup class one has a
witness, the comparison, and 13 have reductions. For `D₅ ω₁` Lean accepted the complex (105 s), and
the solver had 27 of its 28 families (292 MB) when it was stopped; the case was finished on
2026-12-21 ("The complete check of `D₅ ω₁`" below).

*The Lean check of `sl₆ ω₂`, and the end of the fuel (2026-12-19).* `klrw_cup_case "A5_w2" in
"A5Omega2F" with modules using 3` checks the complex in 4.5 minutes and writes the 39 modules of the
case. The modules of the families 0 to 8 were accepted: 133 to 2880 CPU-seconds each, 2.3 CPU-hours
together, 3.2 GB each. Family 9 (blocks of 7, 1 and 2 strands, 8546 rows, 28 MB) was rejected after
50 minutes, and not because of its witness. The straightening had a bound of 100 000 steps on each
component, its fuel, and kept the unprocessed terms when the bound was reached, so that a check that
needed more steps failed. In the summands 0 to 2199 of this family four components, of 270 to 372
terms, need more; with 10⁶ steps each of them straightens to zero in under a second. The bound is
gone now: the straightening is a recursion on a well-founded order, and every step of the planner is
proved to decrease it (`KLRW/Straightening/Termination.lean`). The same diagnosis showed that the
generators of a family were listed once for every candidate source, 21 946 times for the 8546 rows
of this family; they are listed once now (`RawFamilyWitness.generators`). With both changes family 9
is accepted: 3.2 CPU-hours, 67 minutes on three threads, 3.8 GB (measured with the bound at 10¹⁸
steps, in the code just before the bound was removed, which makes the same steps).

*What the complete check would cost.* By rows the 19 large families are 28 times family 9, and by
the size of their data 36 times: 90 to 115 CPU-hours. The 18 small families add about 5, and the
comparison at the cup state (141 MB) about 1, if it is like the witness at a single state of §4.
That is more than a day on this machine with its 4 cores, and it was not run. The families are
modules of their own, so a machine with many cores checks them side by side, 4 GB each. For
comparison, the estimate of §1 for the witnesses state by state was 700 CPU-hours for the solver and
the check; with family witnesses it is under 10 for the solver and about 100 for the check.

*Where the time goes, and a straightening with a table (built 2026-12-19).* At a large summand of
family 9 the equations of the rows have 600 to 700 components together, and their straightening goes
through 2 million terms, of which 1.4 to 1.7 million are different words (counted inside each
component); the largest components, of 300 terms, go through 100 000 terms, 50 000 different words
among them, and end in 40 to 60 normal words that cancel. So merging equal words inside one
straightening would gain less than a factor of 2. What gains more is to read a word one generator at
a time, with the part that was read kept straightened, and to keep a table of the straightenings of
"a straightened word, then one generator" (`KLRW/Straightening/StepTable.lean`: `normalizeStepwise`,
`NormalTable`). The table carries the proof that its values are those of `normalize`, so the result
does not depend on it, and soundness follows from `interp_normalize`. The test for zero of a raw
family, `RawVec.isZero`, now straightens in this way, with one table for the family, that is for one
equation of one row. Measured in the compiled build on nine summands of family 9, against the test
with `normalize` on whole words, with the same verdicts: 2.2 s in place of 7.0 s, 2.3 for 8.3, 1.0
for 2.9, 0.42 for 1.3, 0.65 for 2.4, 2.2 for 8.0, 0.18 for 0.46, and no difference at two small
summands (10 ms); 9.0 s in place of 30.4 s together. Reading one generator at a time without a table
gains only a tenth, so it is the table that counts.

*One table for each source state, and no tasks (built 2026-12-19).* The rows whose generators have
the same source state are made of words from that state and share most of their sub-words: in a
prototype, a summand whose neighbour had filled the table took 0.7 s in place of 9.2 s. So the check
of a family now looks up the entries of all generators first, checks their shapes, and then
straightens the equations of the rows by source state, with one table for each source state
(`checkFamilyWitnessByState`, `allZeroStepwiseBatches` in `KLRW/Certificate/Family.lean`; it has the
value of the check as it was, `checkFamilyWitnessByState_eq`, so soundness is unchanged). Family 9
has 346 source states, with 1 to 234 rows each. On five of them, in one thread, this was 2.2 to 2.5
times faster than a table for each equation (6.4 s for 14.4 s, 0.7 for 1.5, 3.4 for 8.4, 1.0 for
2.5, 7.6 for 17.3).

Family 9 was checked again with each version, in the compiled build, and accepted each time:

| Zero test in the check of family 9 | CPU time | Time |
| --- | --- | --- |
| `normalize` on whole words; the summands as tasks | 11 472 s | 67 min on three threads |
| a table for each equation; the summands as tasks | 5626 s | 31 min |
| a table for each source state; the source states as tasks | about 4450 s | 20.6 min on four cores |
| a table for each source state; no tasks | 1421 s | 23.7 min on one core |

On the whole family the table for each equation gains a factor of 2.0, not the 3 of the nine
summands above. The table for each source state gained little as long as the source states were
tasks: the tasks share the witness and the instances, whose reference counts are then updated
atomically by all threads (the effect that §5 describes for `d ≫ d = 0`). Without tasks the same
check takes a third of the CPU time, and 15% longer on one core than it took on four. Separate
processes do not have this cost: four copies of a sample of the check (50 of the source states),
each in a process of its own, took 106 to 108 s side by side, where one alone took 100 s. So the
check of a family now runs on one core, and the cores are used by checking the families side by
side, each family being a module of its own (`with modules`).

*What this makes of the complete check.* An eighth of the estimate above for the families (11 to
14 CPU-hours for the 19 large ones, under one for the 18 small ones), and the comparison as before
(about 1): 13 to 16 CPU-hours, about four hours on the 4 cores of this machine, if the other large
families gain what family 9 did. Only family 9 had been checked with the final code when this was
written; the complete check was run the next day (below).

*A complete case with the final code.* The stored case `sl₉ ω₁` (10 strands, no repeated colour,
44 family witnesses) was checked again from its archive, as one command: 14.3 minutes on one core
(859 s for the module of the case, 5.3 GB), where the checks had taken 13 minutes on three threads.
So the one command loses nothing by the check of a family running on one core. The stored case
`sl₅ ω₂` (8 strands, a repeated colour, seven modules) took 2.3 minutes and 5.7 CPU-minutes, where
it had taken 11 minutes and 32 CPU-minutes in the morning.

*The complete check of `sl₆ ω₂` (2026-12-20).* Run on this machine (4 cores, 16 GB) in the
compiled build (`lakefile.compiled.toml`), from the witnesses that the solver had written the
day before. Lean accepted every part:

| Part | CPU time | Elapsed | Memory |
| --- | --- | --- | --- |
| The complex (the file of the case, `check_cert`) | 3.8 minutes | 3.3 minutes | 3.3 GB resident |
| The comparison at the cup state (`States000`, 141 MB) | 2.36 hours | 52 minutes on four cores | 5.9 GB |
| The 20 families of 3 to 15 MB | 1.03 hours | 21 minutes, four at a time | 0.5 to 0.8 GB each |
| The 17 families of 21 to 103 MB | 13.14 hours | 3.5 hours, four at a time | 0.8 to 2.9 GB each |
| The module `Resolution` | 55 seconds | 48 seconds | 1.3 GB |
| **Total** | **16.6 hours** | **4.8 hours** | |

The memory is the largest anonymous memory of the Lean process, sampled every 10 seconds (for the
file of the case, the resident size, which includes the mapped files of Mathlib). A large family
takes about 45 seconds of one core for each MB of its witness (4670 s for the 103 MB of family
16). The estimate of 13 to 16 CPU-hours held for the families, which took 14.2; the comparison
took 2.4 CPU-hours where the estimate had 1. `exists_projectiveResolution` and
`exists_projectiveResolution_baseChange` depend on `propext`, `Classical.choice`, `Quot.sound` and
43 axioms of `native_decide`: one for each of the 37 families, one for the comparison, and five for
the checks of the file of the case and of `Resolution` (`check_cert`, the object of the cup state,
`checkDegreeZero`, the chain of reductions, and that the families and the cup class are all
states). The case file, the generated modules and the witnesses are stored in
`data/sl6_omega2_families.tar.xz` (87 MB, added on 2026-12-21 at your word; `data/README.md`
has its hash and how to check it again). Before packing, the hashes that the modules record
were compared with the data files, and a build of `Resolution` rebuilt nothing.

*What the run needed first: a module of witnesses keeps no parsed data in compiled code.* A
module that is compiled (`precompileModules`) initializes all its compiled constants when its
code is loaded, and `Resolution` loads the code of all 38 modules of witnesses, because it
evaluates their lists of states. While the witnesses were a compiled constant of their module,
each module would have read its file again and kept the parsed witnesses: 9.2 MB of memory for
each MB of JSON (258 MB for the 28 MB of family 9), about 12 GB for this case before the
strings and the parser, on a machine with 16. Since commit `7b2547a`, `klrw_families` and
`klrw_witnesses` declare the witnesses as `noncomputable` definitions, which have no compiled
code; the checks unfold them for `native_decide`. `klrw_families` writes the blocks and the
first state of each family, its shape, into the module, the lists of states are computed from
the shapes, and the check compares the shapes with those of the file
(`checkFamilyWitnessesWithShapes`, sound by `familyStates_congr`). `Resolution` then needed 48
seconds and 1.3 GB. A check that `native_decide` has evaluated is not part of the compiled code
of its module, so loading a module does not repeat it.

*How the modules were run.* The check of a family is one Lean process on one core. Lake starts
as many jobs as there are cores and does not know their memory, which was enough for the 20
small modules (one call of `lake build` with their names). The 17 large ones were started by a
script, each as a `lake build` of its own on the same build directory, at most four at a time
and only when 600 MB and 45 MB for each MB of the witness were free beyond a reserve of 2 GB.
Four of the largest side by side held about 1.5 GB each for most of their time. The comparison
is a witness at a single state, whose check still uses tasks: of the four cores it used 2.7 on
average.

*The complete check of `D₅ ω₁` (2026-12-21).* The solver had been stopped on 2026-12-19 with 27
of its 28 families. It keeps every solved family in a file (`--keep-families`), so the run of
2026-12-21 solved the last family (15 minutes) and the comparison at the cup state (13 minutes)
and nothing else. The covering has 28 families for 226 798 of the 226 800 states, with 171 240
rows in all (1, 2 or 4 rows at a summand; 1.4 to 42 MB each, 334 MB together). The two other
states are the cup class: the cup state has the comparison (118 MB), the other one a reduction.
The solver took 48 to 1306 seconds for a family and 3.3 hours of process time for everything,
with at most 2.3 GB in a process; its three runs took about 2.1 hours together. Lean then
accepted every part, in the compiled build, with the code that had checked `sl₆ ω₂` (no Lean
file and no script has changed since commit `7b2547a`):

| Part | CPU time | Elapsed | Memory |
| --- | --- | --- | --- |
| The complex (the file of the case, `check_cert`) | 2.3 minutes | 5.5 minutes | 3.2 GB resident |
| The comparison at the cup state (`States000`, 118 MB) | 1.81 hours | 56 minutes | 7.9 GB |
| The 28 families of 1.4 to 42 MB | 3.62 hours | 93 minutes, four modules at a time | 0.5 to 1.5 GB each |
| The module `Resolution` | 34 seconds | 38 seconds | 1.0 GB |
| **Total** | **5.5 hours** | **1.7 hours** | |

The time of the file of the case includes the script that writes the 30 modules. The witnesses
were checked by one call of `lake build` for `Resolution`, which ran four modules at a time: the
comparison and three families at first, and the comparison used 1.9 cores on average. The least
free memory during that call was 2.6 GB. A large family again takes about 45 seconds of one core
for each MB of its witness (1907 s for the 42 MB of family 27). The comparison needs more memory
than that of `sl₆ ω₂`, 7.9 GB for 118 MB against 5.9 GB for 141 MB, so its memory does not follow
the size of its file; it is the module that decides how much memory a machine needs for this
case. `exists_projectiveResolution` and `exists_projectiveResolution_baseChange` depend on
`propext`, `Classical.choice`, `Quot.sound` and 34 axioms of `native_decide`: one for each of the
28 families, one for the comparison, and the same five as for `sl₆ ω₂`. The case file, the
generated modules and the witnesses are stored in `data/d5_omega1_families.tar.xz` (29 MB), after
the same comparisons as for `sl₆ ω₂`: the recorded hashes against the data files, a build of
`Resolution` that rebuilt nothing, and the unpacked archive against the folder.

*Tried and not built.* A copy of the check that is compiled for the ring and the graph of the case,
in place of the code of the library, which works through the instances: 1123 s for family 9 in
place of about 1410 s, a factor of 1.26. It would need a definition in the module of each case. A
table with the crossing part of a word alone as its key gained a factor of 1.3 over the table for
each equation in a prototype, and a table of prefixes 1.18; the table for each source state gains
more than both. The lookup of the entries by a linear search, the listing of the generators and
the checks of the shapes are 10 s of the 1421 together.

*What is not built.* The family witnesses are stored in full, not modulo dots ("Both
together" above). `--family-time-limit` lets the solver give up on a family, whose states
then get single witnesses. The check looks an entry up by a linear search, which costs
little (see above).

## 7. Type E, and the smallest certificate

*Added 2026-12-21.* A study of this question is in [`plan-type-e.md`](plan-type-e.md): the
sizes of `E₆ ω₁` and `E₇ ω₇` (`E₇ ω₇`: 29 strands, 1.2 × 10²¹ states, 15 302 509
indecomposable projectives, 256 families with 20 795 034 rows per summand; counted by
`scripts/study/count.py`), a cost model of the present method for both, the smaller formats,
the structural routes, and a staged plan. Its estimate for `E₆ ω₁` is higher than the one
below (10⁶ to 4 × 10⁶ CPU-hours at the least), because it uses the times measured at 10
strands on 2026-12-19 to 2026-12-21. One correction to what was said in this session:
`E₆` has two minuscule weights, `ω₁` and `ω₆`, which the automorphism of the diagram
exchanges, so one computation serves both; `E₇` has one, `ω₇`, and `E₈` none. And one fact
from the notes of the reference project that every plan for `E₆` has to respect: the
projective `A e_X` of its cup state is decomposable, so the minimal resolution does not start
with `A e_X` (`plan-type-e.md`, §5.4 (d)).

*Added 2026-12-22.* The first step of the resolution is now proved in Lean for `E₆ ω₁`, by a
method that needs no list of states: the presentation `P₁ → A e_X → L → 0` of the cup module
(`KLRW/Certificate/Cases/E6Omega1Presentation.lean`; `plan-type-e.md`, §7). None of the estimates of
this section for the whole resolution change.

You asked for the format with the smallest certificate for type `E`, even if it needs a
cluster. What I know on 2026-12-17:

*The complex.* `E₆ ω₁` has 18 strands, 4.6 × 10¹¹ states and colours up to four times. The
construction of `klrw_project` (`klrw/standard_ebranes.py`: a stable envelope for each of the
27 weights, glued by cones) gives a complex of `27 · 2¹⁶ = 1 769 472` projectives of states,
with no idempotents; the minimal resolution has about as many summands but needs
indecomposable projectives that are not cut out by divided powers ("complement types" in the
notes of `klrw_project`, `experiments/cup_brane/proofs/40_main_theorem.md`, §4.3: they occur
from `sl₆ ω₃` on). A port of that construction to this repository, without Sage, is now the
general method of `scripts/klrw_complex.py`, which the script chooses by itself when the
linear strand does not apply (`scripts/klrw_brane.py`; `docs/plan-structure-theorem.md`,
§9.7). It is correct on the cases that can be run: Lean has accepted its complexes for
`sl₄ ω₂` and for `so₈ ω₁` (512 summands, a minute) as projective resolutions. In pure
Python it does not finish for `sl₆ ω₃` (stopped in its
first cone after 25 minutes) and for `E₆` it cannot: the first of 27 cubes has 65 536
summands, and its first correction step 5.6 × 10⁸ pairs of summands. The notes of
`klrw_project` report runs up to `sl₆ ω₃` and `sl₇ ω₃` with Sage, compiled code and hours of
computing. So the complex of `E₆` is itself a computation for a cluster, with compiled code,
for which the port is the reference. Its output is also not the smallest complex: with
repeated colours the summands `A e_Y` are sums of several indecomposables, and the minimal
resolution would have to be extracted from it by splitting idempotents and cancelling.

*A certificate without witnesses exists on paper, and Lean cannot use it.* The notes of
`klrw_project` contain a criterion (`26_whole_states.md`, Lemma 26.15, and
`40_main_theorem.md`, Corollary 40.4): a complex of the right shape, with components of
degree 1, `d² = 0`, injective maps on generators and the right numbers of summands, is the
minimal resolution. Its certificate is the complex and nothing else. But its proof uses that
a linear resolution exists, and this comes from the literature on canonical bases and
Koszul duality for these algebras (Webster, Varagnolo–Vasserot and others; the notes say
that the refereeing was internal to that project). In Lean this would be a hypothesis, and
this repository uses none. It becomes usable if that theory is formalized, which is far
larger than everything here. The same notes confirm the count of §3: the number of
indecomposable projectives is the dimension of the weight-zero space, and their numbers
(34, 124, 143, 449, 561, 1624) are the `N(ω)` of §3.

*So exactness is certified by witnesses, and the smallest format I know is §6.1 and §6.2
together.* For `E₆ ω₁`:

| | Now | With §6.2 | With §6.1 and §6.2 |
| --- | --- | --- | --- |
| Rows per summand | 3.5 × 10⁸ | 15 036 | 15 036 |
| Rows | 7 × 10¹⁴ | 3 × 10¹⁰ | 3 × 10¹⁰ |
| Terms per row (as measured at 8 strands) | 23 | 13.5 | 1 to 2, if as in §6.1 |
| Numbers to store | 10¹⁶ | 10¹² or more | about 10¹¹ |

These are estimates from 2 million summands and the measurements at 8 strands; the terms per
row at 18 strands are a guess (for a family witness they grow with the strands: 2.9, 7.2 and
13.5 at 4, 6 and 8), and the last column has not been tried at any size. The check must
compute at least one composite with the differential for every row and component: about
3 × 10¹¹ products of diagrams with 18 strands. The present Lean check takes 7 ms per
composite at 10 strands (2468 s for 338 984), which would be 600 000 CPU-hours; a check
written for this format should be faster, by how much I cannot say (in the prototype a row
of a family witness needs a third of the rewriting of a row now, at 8 strands). This is a
cluster computation, as you expected, and the same is true of the solver, which would have
to be compiled code and not Python.

One more reduction exists if storage is the limit: store, in place of the homotopy, only the
order in which a Gaussian elimination cancels the generators in pairs, and let the check
perform the elimination. That is one or two numbers per row, at the price of a check that
does the solver's work again and of a soundness proof for the elimination.

*What this means for the cases in between.* `sl₆ ω₃` and `D₅ ω₅` (11 and 12 strands, a
colour three times), `D₆ ω₁` and `sl₇ ω₂` (12 strands) have 124 to 354 rows per summand with
§6.2, fewer than `sl₅ ω₂` has now (572), on complexes of 11 000 to 24 000 summands. They
become cases for one machine with many cores, not for a cluster.

## 8. Decisions for you

1. **Is a case with 10 strands worth about 700 CPU-hours and a larger machine now?** Or
   should the format of §6.1 come first, which makes the data 6 to 21 times smaller and
   probably the Lean check faster? I would do §6.1 first. (You asked for both formats on
   2026-12-18. §6.1 is done: the data is 5 times smaller and the check takes the same time,
   so the answer to this question is unchanged by it. The basis statement of §6.2 is proved.)
2. **The family witnesses of §6.2** decide whether cases with 11 and 12 strands, and in the
   end `E₆` on a cluster, are certificates at all. They cost a basis theorem of size L in
   Lean and a new solver. The prototype's numbers speak for them: the witnesses exist over
   `ℤ`, and at 8 strands they are about 30 times smaller and 50 times cheaper to check (by
   a count of rewriting steps; measured later, 15 to 24 times smaller and not cheaper). I
   would build them, after §6.1 (which the solver for families needs anyway). The basis
   statement in Lean, which was the uncertain part, is proved (2026-12-18), and so are the
   checker, its soundness and the commands (§6.2, "What is built in Lean"). The solver was
   rewritten in block coordinates and both cases with 8 strands are proved from family
   witnesses (2026-12-19): the data is 15 to 24 times smaller, the solve faster, the check
   as long as before or half as long. The commands now compute family witnesses unless
   told otherwise (`with reductions`). At 10 strands with repeated colours the solver gets through
   `sl₆ ω₂` in 4.5 hours, and the Lean check is the expensive part (§6.2): about 100
   CPU-hours as it was on 2026-12-19, and 16.6 with the straightening with tables. You asked
   for the run on 2026-12-20, and the case is proved (§6.2, "The complete check").
   `D₅ ω₁` followed on 2026-12-21, at your word, in 5.5 CPU-hours.
3. **Where large data goes:** 2.5 GB compressed per case at 10 strands in the present
   format does not belong in the repository. With family witnesses `sl₆ ω₂` is 87 MB
   compressed, and you had it stored in `data/` on 2026-12-21, which held 115 MB before.
   GitHub refuses a file of more than 100 MB, so a larger case needs another place or an
   archive in parts. `D₅ ω₁` (29 MB) is stored beside it since the same day: I added it
   with the check, as for the other cases, and you confirmed that it stays.
