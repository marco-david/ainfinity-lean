# Type `E`: what stands between the present method and `E₆ ω₁`, `E₇ ω₇`

Written on 2026-12-21 as a study, by a subagent, at your question about type `E`; I checked
its counts for `D₅ ω₁`, `E₆ ω₁` and `E₇ ω₇` by running its script, and that the stored
complexes it names exist, and nothing else. It changes no code. The counting scripts are in
`scripts/study/` (`count.py`, `twoblock.py`, `verify_cover.py`); they read no data file, import
only the covering of `scripts/klrw_families.py`, and run in seconds (`E₇` in 4 s, the coverings
checked by listing states in 3 minutes).

**Status marks.** Every number carries one of three marks.

* **measured**: a time, a size or a memory taken from a run. Unless said otherwise these come
  from the sessions recorded in `docs/plan-ten-strands.md` (§4 on 2026-12-17, §6.2
  on 2026-12-19 to 2026-12-21) or from the notes of `klrw_project` (the reference project of
  Ivan Danilenko, read as data only), with the file named.
* **counted**: an exact count, made by a script of `scripts/study/` (named) or quoted from a
  document that says it was counted.
* **extrapolated**: an estimate. It says from what.

## 0. Summary

1. **Sizes (§2).** `E₆ ω₁` has 18 strands (16 black, colours 2, 2, 3, 4, 3, 2 times),
   4.6 × 10¹¹ states, 6 912 words between two states, 50 604 indecomposable projectives (the
   count of §3 of `plan-ten-strands.md`), and a complex of 1 769 472 summands `A e_Y` in the
   construction of the reference project; the minimal resolution has about 2.6 to 3.2 million
   indecomposable summands (extrapolated). `E₇ ω₇` has 29 strands (27 black, colours 2, 3, 4,
   6, 5, 4, 3 times), 1.2 × 10²¹ states, 3.6 × 10⁹ words between two states, **15 302 509**
   indecomposable projectives (counted here, not in the documents), and 7.5 × 10⁹ summands in
   the construction of the reference project. All counts of the documents that I could
   reproduce are reproduced exactly (§2.3).
2. **The family witnesses of §6.2 need 15 036 rows per summand for `E₆ ω₁`** (101 families,
   counted, as in the documents) and **20 795 034 for `E₇ ω₇`** (256 families, counted). A
   variant with two blocks in place of three (§5.4) halves this: 7 468 for `E₆`, 7 379 028 for
   `E₇` (counted; the covering checked by listing all states in six smaller cases).
3. **Where the pipeline stops (§3).** No mathematics is missing on the Lean side for the
   present method: the checks and their soundness hold for any multiplicity and any
   idempotent. What is missing is algorithms (a generator for colours that occur three or four
   times, a covering proof that does not list all states, splitting a family and the
   comparison at the cup state into parts) and, above all, computing time.
4. **`E₆ ω₁` by the present method (§5.1) costs at least 10⁶ to 4 × 10⁶ CPU-hours of Lean
   checks and 80 to 270 TB of raw witnesses even if a row cost no more at 18 strands than at
   10**, which it will (about a factor of 2 per strand from 8 to 10 strands, measured).
   Extrapolated with that growth: 10⁸ to 4 × 10⁹ CPU-hours. The comparison at the cup state
   alone is as large as all the families together. I do not think this is a realistic cluster
   project.
5. **`E₇ ω₇` cannot be reached by any certificate that lists the complex and its witnesses.**
   The family witnesses alone would be 5 × 10¹⁶ rows; at the cost of a row at 10 strands that
   is 10¹² CPU-hours. Even its complex (7.5 × 10⁹ summands or more) is at the edge of what can
   be stored. What can still be proved about it is in §6.2.
6. **The reference project computed no complex for `E₆` or `E₇`** (§4): only the counts of
   types (40 051 "whole" types and a deficit of 10 553 "complement" types for `E₆`), the fact
   that the projective of the cup state of `E₆` is decomposable, geometric cell counts, and
   local pieces of stable envelopes. Its gluing maps are computed by solving equations; its
   closed rules cover none of the gluing steps of `E₆` or `E₇`. Its exactness criterion rests
   on Koszulity and canonical bases from the literature.
7. **The intermediate cases `sl₆ ω₃` (11 strands) and `D₅ ω₅` (12 strands) are within reach,
   and their complexes are already in the clone of `klrw_project`** (§5.2): minimal complexes
   with explicit complement idempotents, 12 366 and 20 108 summands. They need splitting of
   large witnesses in Lean, and about 10² to 2 × 10³ CPU-hours each (extrapolated).
8. **Structural proofs (§5.3)** are the only route to `E₆` that I can see at a reasonable cost,
   and the only route of any kind to `E₇`. None of them is ready: each needs mathematics that
   is not written down (the stable envelopes as resolutions of standard modules, or the
   pieces of the brane as induced complexes). I rate them XL with high risk.
9. **Recommendation (§6):** `sl₆ ω₃` and `D₅ ω₅` from the stored complexes, with the Lean work
   they need (splitting, a covering proof without listing states, two-block families); then a
   measurement of the cost of one row at 18 strands on a small piece of `E₆`; then, only if
   that measurement is far below my extrapolation, a truncated statement for `E₆` (the first
   two or three steps of the resolution). In parallel, a structural pilot on `sl_n ω₁` for all
   `n`, whose proof is written in the reference notes.

10. **Added 2026-12-22: the first step of the resolution is proved in Lean for `E₆ ω₁`** (§7):
    the presentation `P₁ → A e_X → L → 0` of the cup module, with 22 generators of `P₁`, by a
    method that lists only the 78 states at which `L` is not zero. It is in the build
    (`KLRW/Certificate/Cases/E6Omega1Presentation.lean`, about 10 seconds). The same is proved for
    `E₇ ω₇` (13 110 states, 38 generators; 8.5 minutes with compiled modules), outside the
    build, stored as `data/e7_omega7_presentation.tar.xz` (§7.4). This is exactness at `P₀`
    only, and it changes none of the estimates above for the whole resolution.
11. **Added 2026-12-22: the same presentation as a theorem without data** (§8), for every
    minuscule state of every simple graph, over every commutative ring and for all parameters
    that are units: the relations are the covering pairs of the heap of the state
    (`KLRW/Minuscule/`). The kernel checks that the cup states of `E₆ ω₁` and `E₇ ω₇` are
    minuscule states, with 22 and 38 covering pairs. Still exactness at `P₀` only.
12. **Added 2026-12-22: the cup module is free, with a basis** (§8.5). For a minuscule state
    `X` of a structure of weight zero, the canonical morphisms from `X` to the states of its
    far class are a basis of `A e_X / A f A e_X` over the ring of coefficients
    (`KLRW/Minuscule/Rank.lean`). The cup modules of `E₆ ω₁` and `E₇ ω₇` are free of rank 78
    and 13 110, over every nontrivial commutative ring and all unit parameters; the kernel
    counts the states.
13. **Added 2026-12-22: the pilot `sl_n ω₁` is proved for all `n`, and it does not scale to
    `E₆`** (§9). The whole resolution of the cup module of `sl_{n+2}`, `ω₁` is a theorem for
    all `n`, without a certificate; it is minimal and linear, and `Ext^k(L, L)` is computed
    (`KLRW/SlOmega1/`). The proof uses in every step that each label has one black strand;
    the cup state of `E₆ ω₁` has labels with up to 4. Nothing new is proved about `E₆`.
14. **Added 2026-12-23: the test on `sl₄ ω₂` has started, and points to a resolution by
    standard modules for every case** (§10). The pilot's complex has the index set of a
    filtration by one standard module for each weight of the representation. An argument on
    paper says that these modules resolve the cup module in every simply-laced minuscule case,
    `E₆ ω₁` with its 27 weights included; the rank identity it implies is proved and tested.
    A second agent refereed the argument and repaired two of its steps, and a computation
    confirms it on actual modules in the small cases (§10.7); no person has read it. Nothing
    of this is in Lean. It would not give the minimal
    resolution: the projective resolution it leads to has `27 · 2^16` summands for `E₆ ω₁` and
    a differential that is not explicit.

One correction of a premise: `E₆` has two minuscule fundamental weights, `ω₁` and `ω₆`
(both 27-dimensional, dual to each other); the diagram automorphism exchanges them, so a
proof for one transports to the other (§5.3 (d)). `E₇` has one (`ω₇`, 56-dimensional), `E₈`
none.

## 1. Terms

* *State*: a sequence of strands, black strands labelled by vertices of the Dynkin diagram
  ("colours") and two red strands, the first labelled `ω` and the last `ω*`; red strands never
  cross, so they keep their order. *Words between two states*: the bijections of the strands
  that preserve colours, `∏_c m_c!` if the colour `c` occurs `m_c` times; this is the rank, over
  the polynomial ring of the dots, of `e_Y A e_X` (basis theorem).
* *Cup state* `X`: the red strand `ω`, the black strands along a maximal chain of weights of
  `V(ω)` from `ω` to the lowest weight, the red strand `ω*`. The *cup module* is
  `L = A e_X / A f A e_X`, `f` the sum of the idempotents of the violated states. *Cup class*:
  the states reached from `X` by crossings of degree 0 (the linear extensions of the minuscule
  heap, with the red strands fixed).
* *Summand*: a term `A g` of the complex, `g` an idempotent at a state. In the construction of
  the reference project (`klrw/standard_ebranes.py`; the port `scripts/klrw_brane.py`) every
  summand is `A e_Y`. In the minimal resolution the summands are indecomposable; with a colour
  twice they are `A g` with divided-power idempotents of pairs; with a colour three times or
  more some of them are *complement types* (§4.2).
* *Type*: an isomorphism class of indecomposable graded projectives (up to shift). Their
  number is `N(ω) = Σ_{μ,ν} p(μ − ν)`, over the weights of `V(ω)` with `μ − ν ≥ 0`, `p`
  Kostant's partition function (`plan-ten-strands.md` §3; the reference project derives the
  same number from Webster's results).
* *Family* `(P | a | rest)` (`plan-ten-strands.md` §6.2): the states whose first strands have
  the content `P`, followed by the strand `a`, followed by the rest; a *family witness* is one
  homotopy for all its states, linear over the diagrams inside the blocks, given by its values
  on the *generators* (shuffles into the state of a summand). A *row* is one generator at one
  summand: the rows of a family are `(number of summands) × ∏_c binom(m_c, p_c) · (m_a − p_a)`.
* *Comparison at the cup state*: the witness at `X`, where the complex has homology
  `R_X/(y)` and is compared with a Koszul complex; it has one row per summand and word, so
  `(summands) × ∏ m_c!` rows.

## 2. Sizes (question 1)

### 2.1 The two cases

Counted by `scripts/study/count.py` unless marked.

| | `E₆ ω₁` (and `ω₆`) | `E₇ ω₇` |
| --- | --- | --- |
| Cup state | `W1 V1 V3 V4 V2 V5 V4 V3 V1 V6 V5 V4 V2 V3 V4 V5 V6 W6` | `W7 V7 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4 V2 V6 V5 V4 V3 V1 V7 V6 V5 V4 V2 V3 V4 V5 V6 V7 W7` |
| Strands (black + red) | 18 (16 + 2) | 29 (27 + 2) |
| Multiplicity of the colours 1, …, n (Bourbaki) | 2, 2, 3, 4, 3, 2 | 2, 3, 4, 6, 5, 4, 3 |
| `dim V(ω)` | 27 | 56 |
| States | 463 134 672 000 ≈ 4.6 × 10¹¹ | 1 233 786 750 830 393 760 000 ≈ 1.2 × 10²¹ |
| Words between two states | 6 912 | 3 583 180 800 ≈ 3.6 × 10⁹ |
| Cup class | 78 states | 13 110 states |
| Types `N(ω)` (indecomposable projectives; the "base states" of §3) | 50 604 | **15 302 509** (new) |
| Summands `A e_Y` of the reference construction, `dim V · 2^(black)` | 1 769 472 | 7 516 192 768 ≈ 7.5 × 10⁹ |
| Summands of the minimal resolution | 2.6 to 3.2 million (extrapolated, §2.2) | 1.5 to 3 × 10¹⁰ (extrapolated, a guess) |
| Families of §6.2 (three blocks) | 101 | 256 |
| Rows per summand (three blocks) | 15 036 | 20 795 034 |
| Largest family, rows per summand | 864 | 388 800 |
| States of the largest family | 1.0 × 10¹¹ | 2.6 × 10²⁰ |
| Families with two blocks (§5.4): rows per summand, largest | 7 468, 288 | 7 379 028, 97 200 |
| Rows of the family witnesses, three blocks | 2.7 × 10¹⁰ (1.77 M summands) to 4.8 × 10¹⁰ (3.2 M) | 1.6 × 10¹⁷ (7.5 × 10⁹ summands) or more |
| Rows, two blocks | 1.3 × 10¹⁰ to 2.4 × 10¹⁰ | 5.5 × 10¹⁶ or more |
| Rows of the comparison at the cup state (summands × words) | 1.2 × 10¹⁰ to 2.2 × 10¹⁰ | 2.7 × 10¹⁹ or more |

The rows are products of counted numbers (rows per summand, words) with the numbers of
summands, so they inherit the status of the latter: counted for the reference construction,
extrapolated for the minimal resolution.

`E₆ ω₆` has the same numbers (counted); its cup state is the image of that of `ω₁` under the
automorphism of the diagram. `E₆ ω₁` matches the cup state that the reference project uses
(`29_missing_projectives.md` §4.9) and the one in `docs/plan-structure-theorem.md` §9.3.

*A structural observation (counted).* The cup states are nested. The cup state of `E₇ ω₇` is
`W7 V7 [the 16 black strands of the cup state of E₆ ω₆] V7 [V6 V5 V4 V2 V3 V4 V5 V6] V7 W7`,
and that of `E₆ ω₁` is `W1 [V1 V3 V4 V2 V5 V4 V3 V1] V6 [V5 V4 V2 V3 V4 V5] V6 W6`, where the
first bracket is the cup word of `D₅ ω₁` under the relabelling `1, 3, 4, 2, 5 → 1, 2, 3, 4, 5`.
This is what §5.3 (b) builds on.

### 2.2 The number of summands of the minimal resolution

The documents of this repository take "about 2 million" for `E₆` (`dim V · 2^black` times 1.1).
The reference project has exact numbers of summands for larger cases than this repository,
and they show that the factor grows with the multiplicities:

| Case | Black strands, largest multiplicity | `dim V · 2^black` (counted) | Minimal resolution | Ratio |
| --- | --- | --- | --- | --- |
| `sl_n ω₁` | no repetition | `n · 2^(n−1)` | the same (measured, `plan-ten-strands.md` §2) | 1 |
| `sl₆ ω₂`, `D₅ ω₁` | 8, 2 | 3 840, 2 560 | 4 273, 2 854 (measured here) | 1.11 |
| `D₆ ω₁` | 10, 2 | 12 288 | 14 020 (counted by `klrw_project`, `40_main_theorem.md` §4.4) | 1.14 |
| `sl₆ ω₃` | 9, 3 | 10 240 | 12 366 (counted, same source; the stored file has them) | 1.21 |
| `D₅ ω₅` | 10, 3 | 16 384 | 20 108 (counted, same source; the stored file has them) | 1.23 |
| `sl₇ ω₃` | 12, 3 | 143 360 | 191 770 (counted, `39_sl7_w3.md`; stored) | 1.34 |
| `D₆ ω₆` | 15, 4 | 1 048 576 | 1 666 274 (counted, `29_missing_projectives.md` §6.1) | 1.59 |
| `E₆ ω₁` | 16, 4 | 1 769 472 | not computed (`42_d6w6_preparation.md` §5.4) | 1.5 to 1.8 (extrapolated) |

`D₆ ω₆` has the same largest multiplicity (4) and the same kind of colour counts (1, 2, 3, 4,
2, 3 against 2, 2, 3, 4, 3, 2), so I take a ratio of 1.5 to 1.8 for `E₆ ω₁`: **2.6 to 3.2
million summands, extrapolated from `D₆ ω₆` and `sl₇ ω₃`**. For `E₇ ω₇` (multiplicities up to
6) a ratio of 2 to 4 is a guess, not an extrapolation from anything comparable.

The components of the differential: 9 to 10 per summand at 10 strands (measured: 42 373 for
4 273 summands, 26 816 for 2 854), 13.8 for `sl₆ ω₃` and 15.8 for `D₅ ω₅` (counted in the stored
files by a script of this study), 22.6 for `sl₇ ω₃` (counted, stored file), about 29 for
`D₆ ω₆` (extrapolated by the reference project, `42` §5.3). For `E₆` about 30 per summand,
**8 × 10⁷ to 10⁸ components** (extrapolated from `D₆ ω₆`).

### 2.3 What the counting script reproduces

`count.py` uses the covering of `scripts/klrw_families.py` (its `leaves` calls `leaf_blocks` of
that script) and has the count of §3. So the agreement of the family numbers is not an
independent test of the covering; `verify_cover.py` tests the covering itself. The script
reproduces every number of the documents that it can, exactly:

| Case | `N(ω)` | Families | Rows per summand | Largest | Source of the documented value |
| --- | --- | --- | --- | --- | --- |
| `sl₄ ω₂` | 34 | 10 | 12 | 2 | `plan-ten-strands.md` §3, §6.2 |
| `sl₅ ω₂` | 143 | 20 | 32 | 2 | same |
| `so₈ ω₁` | 124 | 18 | 28 | 2 | same |
| `sl₈ ω₁`, `sl₉ ω₁` | 255, 511 | 35, 44 | 35, 44 | 1 | same |
| `sl₆ ω₂` | 561 | 37 | 84 | 4 | same; 358 932 = 84 × 4 273 rows measured |
| `D₅ ω₁` | 449 | 28 | 60 | 4 | same; 171 240 = 60 × 2 854 rows measured |
| `sl₆ ω₃` | 1 120 | 48 | 270 | 12 | same |
| `D₅ ω₅` | 1 630 | 45 | 354 | 24 | same |
| `D₆ ω₁` | 1 624 | 40 | 124 | 8 | same |
| `sl₇ ω₂` | 2 122 | 66 | 220 | 8 | same |
| `E₆ ω₁` | 50 604 | 101 | 15 036 | 864 | same |
| `sl₇ ω₃`, `D₆ ω₆` | 7 914, 32 948 | 98, 114 | 1 704, 12 198 | 72, 432 | `N(ω)` as in `klrw_project` (`26` §1.4); the rest new |
| `E₇ ω₇` | 15 302 509 | 256 | 20 795 034 | 388 800 | new |

The cup states that the script computes (the chain that always takes the smallest colour)
are the ones of the documents in every case listed there.

## 3. Where the present pipeline stops (question 2)

The pipeline has three stages: the generator of the complex (`scripts/klrw_complex.py`, with
the fast "linear strand" and the general method `scripts/klrw_brane.py`), the solver for the
witnesses (`scripts/klrw_families.py`, and `scripts/klrw_homotopy.py` for witnesses at single
states and the comparison at the cup state), and the Lean checks (`RawCertificate.check`,
`checkFamilyWitness`, the comparison, `coversAllStates`). For each obstacle: **M** =
mathematics that is not known, **A** = an algorithm that is not implemented, **T** = computing
time and memory alone.

### 3.1 The generator

| Obstacle | Kind | Details |
| --- | --- | --- |
| The linear strand refuses a colour three times | A (and some M) | `klrw_complex.py` line 434 refuses `blacks.count(tok) > 2`. Its candidates for the summands are products of the divided-power idempotents of *pairs*, and its lattice of morphisms uses polynomials symmetric in the two dots of each pair. For three or more it needs (i) the primitive idempotents of `NH₃`, `NH₄` (known mathematics, not implemented), (ii) the complement types (§4.2): 117 for `sl₆ ω₃`, 76 for `D₅ ω₅`, 10 553 for `E₆`, explicit in the reference project only under hypotheses that are checked case by case, and never constructed for `E₆`, (iii) morphism lattices `g_Y A_d g_Z` for these idempotents. That the candidates are all the indecomposables is not needed for a correct certificate (Lean checks what comes out), but a missing candidate makes the linear strand stop. |
| The linear strand also stops at `E₆` before it starts | A | It requires that the endomorphisms of `A e_X` of degree at most 0 be scalars. For `E₆ ω₁` they are not: `A e_X` is the cover of `L` plus a second indecomposable summand (`29_missing_projectives.md` §4.9: `[q⁰]G = 2` at the cup state of `D₆ ω₆`, `E₆ ω₁`, `sl₈ ω₄`; counted by the reference project). The minimal resolution then starts with a complement type, not with `A e_X`. Lean's statement has `P₀ = A e_X`; a resolution that starts with `A e_X` is not minimal but is still a resolution, so either the generator keeps `A e_X` in degree 0, or Lean needs the statement for `A g_c` (that `A g_c / A f A g_c ≅ A e_X / A f A e_X`, true because the other summand lies in `A f A e_X`; a small lemma, not written). |
| The linear strand lists all states | A | It lists all states (`plan-ten-strands.md` §4: "the generator lists all states"). At 4.6 × 10¹¹ that is impossible; the reference project works with commutation classes in normal form (`26_whole_states.md` §1.5: 91 007 normal forms for `E₆`, 20 s, counted there). |
| The general method (port of `standard_ebranes`) is too slow | T, then A | It is complete for every multiplicity (it uses `A e_Y` only). It stopped at `sl₆ ω₃` in the first `Ext⁰` (770 006 unknowns, 25 minutes, 3.5 GB) and cannot start `E₆` (the first cube has 65 536 summands, its first correction 5.6 × 10⁸ pairs of summands; measured and counted, `plan-structure-theorem.md` §9.7). A compiled implementation that splits the linear systems by the full multigrading would be needed; the reference project itself did not run it for `E₆`. |
| No formula for the gluing or for the corrected envelopes of `E₆` | M (as a formula), T (by solving) | §4.3: the stable envelopes of the last weights of `E₆` and `E₇` have cyclic configurations, where the closed "tree formula" is incomplete, and no closed gluing rule covers any step of `E₆` or `E₇`. Both are computed by solving linear equations; this is enough for a certificate (nothing is trusted), but it is computation, not a formula. |
| Size of the output | T | 2.6 to 3.2 million summands and about 10⁸ components for `E₆` (extrapolated, §2.2): a file of 10 to 20 GB in the present JSON format (extrapolated from 7.3 MB for 42 373 components at 10 strands). |

The reference project has its own route to minimal complexes ("Koszul route": types, Cartan
matrix, Ext polynomials, relation spaces, linear algebra; files 26, 29, 39, 41, 42). It produced
the complexes of `sl₆ ω₃`, `D₅ ω₅` and `sl₇ ω₃` (stored, §5.2) and prepared `D₆ ω₆`
(1 666 274 summands; `42` §5.3 estimates 111 CPU-hours for its relations, 4 to 12 for the
complex, and the run was planned, not started, on 2026-12-04). For `E₆` it estimates 250 to
350 CPU-hours for the relations alone (`42` §5.4, extrapolated by its authors), and the
completion of the 10 553 complement types was never run (`29` §7: 0.5 to 1.5 hours estimated).
So **the complex of `E₆` is a computation of the order of 10³ CPU-hours with the reference
project's code (extrapolated by its authors), not done**.

### 3.2 The solver

| Obstacle | Kind | Details |
| --- | --- | --- |
| Witnesses at single states | T | Any multiplicity is accepted (the summands may carry any idempotent). But the basis at a state is summands × 6 912 words for `E₆`: 50 604 base states × 6 912 = 3.5 × 10⁸ rows per summand (counted; `plan-ten-strands.md` §6.2). Hopeless. |
| Family witnesses: multiplicity | none | The Mackey generators are `∏ binom(m_c, p_c) · (m_a − p_a)` for any multiplicities; the solve by the number of dots and in block coordinates does not depend on them. |
| Family witnesses: the list of all states | A | `klrw_families.py` builds the list of all states of the certificate (`family_case`) to test the covering and to validate. At 4.6 × 10¹¹ this must go; the covering can be tested on contents (as `count.py` does). |
| One family in one process | A | The largest family of `E₆` has 864 rows per summand, 1.5 × 10⁹ rows on 1.77 million summands (counted × counted). At 10 strands a family of 33 000 rows took up to 4.8 GB. The solve of a family goes by homological degree, and in one degree the generators are independent given the lower degrees, so it can be split by degree and by blocks of generators. Not built. |
| Python | T | 0.03 to 0.07 s per row at 10 strands (measured: 3.1 CPU-hours for the 171 240 rows of `D₅ ω₁`), growing with the strands. At `E₆` scale a compiled solver is not optional. |
| Comparison at the cup state | T, and possibly A | It is one witness at one state: `summands × 6 912` rows, 1.2 to 2.2 × 10¹⁰ for `E₆`, as many as all the families. At 10 strands it already took 5.9 to 7.9 GB in one Lean process (measured). It must be split, or replaced by a family version (§5.4 (c)), which needs a new soundness proof. |
| Integrality | M (risk) | The solver works over `ℤ`. So far every family had an integral homotopy (measured up to 10 strands). A complex that is exact over `ℚ` but not over `ℤ` would need `ℚ` (the stored complex of `D₅ ω₅` already has rational coefficients: 11 477 of its 329 572 terms, counted). |

### 3.3 The Lean checks

| Obstacle | Kind | Details |
| --- | --- | --- |
| Soundness for multiplicities 3, 4, 6 | none | `RawSummand` carries an arbitrary idempotent (`KLRW/Certificate/Basic.lean`), checked to be idempotent and homogeneous of degree 0; the basis theorem and `KLRW.blockBasis` hold for all states; the family check enumerates generators for any block contents. Nothing in the statements restricts multiplicities. |
| `coversAllStates` and `RawFamilyWitness.states` list states | A | The final module lists all states, and the states of each family (`KLRW/Certificate/FamilyStates.lean`: `rearrangements` inside the blocks). For `E₆`: 4.6 × 10¹¹ states, 1.0 × 10¹¹ in the largest family. Needs a covering statement proved from the contents: "every state either has a prefix of content `P + a` for one of the families, or is in the cup class", by recursion over the nodes of the covering (55 nodes for `E₆`, 95 for `E₇`, counted). Size M, no new mathematics. |
| One module per family | A | The check of a family is one module (one process). For `E₆` a family is up to 1.5 × 10⁹ rows; at 10 strands a module of 33 000 rows took up to 2.9 GB. The check is a conjunction over generators, so a lemma that a family is checked in parts, and the commands to write the parts, would do. Size S to M. |
| The comparison in one module | A | Same remedy, or the family version (§5.4 (c)). Size M. |
| `d ≫ d = 0` | A, then T | Each row of the check passes over the list of all components (`plan-ten-strands.md` §6.2: "linear in the number of components for each row"), which is quadratic in total: harmless at 42 373 components, impossible at 10⁸. A table of components by source (not built, size S), and the certificate in parts in compiled, imported modules (size M). Then about 6 ms per component at 10 strands (measured: 250 s for 42 373), so 10⁸ components are about 160 CPU-hours times the growth per component (extrapolated). |
| Time and storage | T | §5.1. |

### 3.4 Answer in one paragraph

For a colour that occurs three or four times, the **generator** is the first stage that stops:
its fast method by design (an algorithm not implemented, resting on constructions of the
reference project that are proved only under per-case hypotheses), its general method for time.
The **solver** and the **Lean checks** have no mathematical obstacle; they need engineering (no
lists of all states, splitting of families and of the comparison, a compiled solver) and then
time. The time is what decides: §5.1.

## 4. What the reference project knows about type `E` (question 3)

Read from `experiments/cup_brane/` of the clone (commit `e476d20`), as data.

### 4.1 Computed for `E₆` and `E₇`

* **No complex.** `40_main_theorem.md` §4.4: "*Nothing computed*: `E_6 ω_1`, `sl_8 ω_4`,
  `E_7 ω_7` beyond the whole-class counts — but Theorem 40.1 applies to them". The established
  objects stop at `sl₇ ω₃` (191 770 summands) and `D₆ ω₁` (14 020); `D₆ ω₆` is prepared, not run.
* **Types of `E₆ ω₁`** (`26_whole_states.md` §1.4, counted there): 91 007 normal forms of states,
  89 314 of them "whole", 40 051 classes of whole states, against 50 604 simples: a deficit of
  10 553 complement types, never completed (the completion was "not run"). For `E₇` the
  enumeration was not started (`26` §9: "≫ 10⁹ nodes expected"; "impossible by enumeration of
  bijections; needs a DP / branch-and-bound over double cosets").
* **The cup state of `E₆` is not "whole"** (`29_missing_projectives.md` §4.9, counted there):
  `A e_X` has two indecomposable summands; the cover of `L` is a complement type. The same
  holds for `D₆ ω₆` and `sl₈ ω₄`, and not in the smaller cases.
* **The predicted Ext polynomial of the cover** (`26` §10.0): `1,1,1,1,2,2,2,2,3,2,2,2,2,1,1,1,1`,
  the Poincaré polynomial of the Cayley plane `E₆/P₁` (a prediction; "not tested").
* **Geometry** (`23_minres_combinatorics.md`): numbers of components of a variety `Λ` per
  Schubert cell of `E₆/P₁` for the cells 0 to 16, equal to the predictions (computed there);
  the remaining cells did not finish.
* **Stable envelopes** (`checks/13_logs/pieces_*E6*`): local pieces of the differentials of
  `E₆` stacks with 15 and 16 slots, with `d² = 0` on the pieces (computed there).
* **Gluing rules** (`checks/12_logs/scale_E6_w1.log`): the rule that generates the gluing maps
  for a repeated moving colour fails at every step of `E₆` that was tested.
* **Hypothesis (HI)** (a rule for relations at whole types): holds at every whole class of
  `E₆ ω₁`, **false** at whole states of `E₇ ω₇` (`38`, R38 §3.10; `40` §4.3 "Refuted").
* **Cyclic configurations** (`NOTES.md`, `03` Thm. E): the minimal cyclic order ideals have 14
  slots in `E₆` and 15 in `E₇`; beyond them the closed "tree formula" for the differential of
  a stable envelope is incomplete. In `E₆` this concerns the stacks of the last two or three
  weights.
* **Costs** they estimated for `E₆` (not run): completion of the types 0.5 to 1.5 hours, the
  leading-state recipe 2 to 5 hours, the terms (numbers of summands) 2.5 to 5 times the run of
  `D₆ ω₆` (about 5 hours measured there for half the levels), the relations 250 to 350
  CPU-hours (`29` §7, `42` §5.4). Their Cartan matrix of `E₆` would need 2.6 × 10⁹ pairs of
  types × 6 912 bijections ("days in C"), and their canonical-basis code is "not feasible as
  written" beyond about 2 000 types.

### 4.2 Complement types

A state `s` is *whole* if its projective `A g_s` (with the divided-power idempotents of its runs
of one colour) is indecomposable; the criterion is `[q⁰] G_{ss} = 1` for the graded dimension
`G_{ss}` of `End(A g_s)`, computed from the bijections of the state alone (`26` Prop. 26.2,
proved there given positivity). When every colour occurs at most twice, every type is
`A g_s` for a whole state (`sl₄ ω₂` to `D₆ ω₁`, computed there). From a colour three times on,
some types are not: their canonical-basis elements are not monomials. These *complement types*
are found as `g_x − Σ (idempotents of whole summands)` at a state `x` whose projective
decomposes into known types plus exactly one new one (Algorithm 26.9). There is an explicit
formula, `g_T = g_x − Σ_V a_V b_V / λ_V` with "sandwich" elements and scalars given by a closed
formula in many cases (`35_complement_types.md` Thm. 35.2, hypothesis (H1), "R35 is not
finished: provisional"; verified for all 117 of `sl₆ ω₃` and all 76 of `D₅ ω₅`), and a
non-recursive version for any multiplicity, prepared for `D₆ ω₆` (`42` Thm. 42.2; 10 170 types
certified, 14 with "shifted summands" open). **So: an explicit description exists, under
hypotheses that are checked per case, verified up to `D₅ ω₅` and `sl₇ ω₃`; for `E₆` none was
constructed.** For the present method this matters only for the generator; a certificate with
summands `A e_Y` needs no complement types (it is then larger as a sum of indecomposables,
but has fewer summands to list).

### 4.3 The gluing of the cubes

* For `sl_{n+1} ω₁` the whole complex is a closed formula, proved for every `n`, together with
  the statement that it resolves `L` (`02_omega1_ibrane.md`, Thm. D; refereed inside that
  project). The proof of exactness is structural: at every state the complex is a filtered
  product of small cubes, and a spectral sequence of the filtration by weights does the rest.
* For a moving colour that occurs once, a closed rule is proved (`12` Thm. 2.3). The steps of
  this kind: "none in `sl₆ ω₃`, `sl₇ ω₃`, `sl₈ ω₃`, `D₅ ω₅`, `D₆ ω₆`, `E₆`, `E₇`" (`GLUING.md` §5).
* For a repeated moving colour there is a rule with a known range (`12` Conj. 6.2), failing at
  `D₅ ω₅` and at every tested step of `E₆`.
* Otherwise the gluing map is computed by solving: the class in `Ext⁰` of the shifted envelope
  into the brane so far, asserted to be of rank 1 (`klrw/standard_ebranes.py`; the port does
  the same and checks it).

**So the gluing for type `E` is computed by solving equations, not given by a formula.**

### 4.4 What the exactness criterion needs

Lemma 26.15 / Corollary 40.4: a complex `X_h = ⊕_T P′_T⟨h⟩ ⊗ E_h(T)` with `X₀` the cover, whose
components lie in the degree-1 morphisms, with `d² = 0`, injective maps on generators, and the
predicted numbers of summands, is the minimal resolution. Its proof needs:

* that the `P′_T` are all the indecomposable projectives, self-dual, pairwise non-isomorphic,
  as many as `dim V₀` (canonical bases: Varagnolo–Vasserot, Webster),
* positivity: no morphisms of negative degree, scalars in degree 0 (Webster, geometric),
* linearity of the minimal resolution (the Calabi–Yau property of `L`, Koszulity of the
  cyclotomic quotients, a homological epimorphism; Webster's papers),
* characteristic 0.

`docs/plan-structure-theorem.md` §3–4 has the references and the judgement that formalizing this
is many person-years; I agree, and add nothing. The criterion is attractive because its
certificate is the complex alone, but for `E₆` it would still need the complex (10⁸ components)
and `d² = 0` on it, and for `E₇` even that is out of reach.

## 5. Options, with cost models (question 4)

### 5.1 (a) The present method on a cluster

**The rates, measured on 2026-12-20/21 (`plan-ten-strands.md` §6.2).**

| | `D₅ ω₁` | `sl₆ ω₂` |
| --- | --- | --- |
| Rows of the families | 171 240 | 358 932 |
| Witness data | 334 MB: **1.95 kB per row** | 1 130 MB: **3.15 kB per row** |
| Lean, families | 3.62 CPU-hours: **0.076 s per row** | 14.2 CPU-hours: **0.142 s per row** |
| Lean per MB | 39 s | 45 s |
| Solver, families | about 3.1 CPU-hours: 0.06 s per row | 4.5 hours on three processes |
| Comparison at the cup state | 22 832 rows, 118 MB, 1.81 CPU-hours, 7.9 GB: 0.29 s and 5.2 kB per row | 34 184 rows, 141 MB, 2.36 CPU-hours, 5.9 GB: 0.25 s and 4.1 kB per row |

(The per-row figures are divisions of measured numbers.) **Growth with the strands**: a row of a
family witness was 0.52 to 0.59 kB at 8 strands (`so₈ ω₁`, `sl₅ ω₂`, measured) and 1.95 to 3.15 kB
at 10: a factor 3.3 to 6 for two strands, about 1.8 to 2.4 per strand. Lean's time per MB stayed
near 45 s. I use the data per row as the proxy for the time per row and call the factor
between 10 strands and the case `g`: about 2 for 11 strands, 3.3 to 6 for 12, and
`(1.8 to 2.4)⁸ ≈ 10² to 10³` for 18 (extrapolated, eight strands beyond the measurements; it
may be wrong either way).

**`E₆ ω₁`**, families with two blocks on the 1.77 million summands of the reference
construction (the cheapest variant) up to three blocks on 3.2 million (the dearest):

| | at `g = 1` (no growth: a floor, not an estimate) | at `g = 10² to 10³` (extrapolated) |
| --- | --- | --- |
| Rows of the families | 1.3 × 10¹⁰ to 4.8 × 10¹⁰ | the same |
| Lean, families | 2.8 × 10⁵ to 1.9 × 10⁶ CPU-hours | 3 × 10⁷ to 2 × 10⁹ |
| Lean, comparison at the cup state | 8.5 × 10⁵ to 1.8 × 10⁶ CPU-hours (1.2 to 2.2 × 10¹⁰ rows) | 8 × 10⁷ to 2 × 10⁹ |
| **Lean, together** | **1.1 × 10⁶ to 3.7 × 10⁶ CPU-hours** | **10⁸ to 4 × 10⁹** |
| Solver (Python) | 1.1 × 10⁵ to 9 × 10⁵ CPU-hours | ×`g`; a compiled solver gains perhaps 10 to 50 |
| Witness data, raw JSON | 26 to 150 TB families, 50 to 115 TB comparison | ×`g` |
| Data compressed (`.tar.xz`, ×15 to 16 as measured for `sl₆ ω₂` and `D₅ ω₁`) | 5 to 18 TB | ×`g` |
| Data in the format modulo dots (§6.1 of the plan; ×5 smaller, measured at 8 strands) | 15 to 50 TB raw | ×`g` |
| Lean: the complex (`d ≫ d = 0`, with a table by source) | about 160 CPU-hours | ×(growth per component) |
| Memory per process | unbounded unless families and the comparison are split; with parts of 30 000 rows, 3 to 8 GB (as at 10 strands) and **10⁵ to 10⁶ modules** | |
| Generator | about 10³ CPU-hours with the reference project's route (extrapolated by its authors), not done | |

Known gains that do not change the order of magnitude: two blocks (×2, counted, included
above), specialised compiled checks (×1.26 measured, ×1.5 estimated), modulo dots (data ×5, time
×1, measured), the multigrading for the solver (memory and solve time only).

**Verdict for `E₆`:** even the floor, which assumes that a row of 18 strands costs what a row of
10 strands costs, is one to four million CPU-hours and a hundred terabytes or more; the
extrapolation is 10⁸ to 4 × 10⁹ CPU-hours. Possible in principle with a national allocation
if the floor were right; not a realistic plan.

**`E₇ ω₇`:** 5.5 × 10¹⁶ rows at least (two blocks, 7.5 × 10⁹ summands), 1.2 × 10¹² CPU-hours at
the floor, and 2.7 × 10¹⁹ rows for the comparison at the cup state. The complex itself, 7.5 × 10⁹
summands and some 10¹¹ components, would be of the order of 10 to 100 TB to store and 10⁵ to 10⁶
CPU-hours to check for `d² = 0` (extrapolated). **Not possible in this way, at any scale.**

### 5.2 (b) The intermediate milestones `sl₆ ω₃` and `D₅ ω₅`

**The complexes exist.** The clone of `klrw_project` holds them, in the export format that
`klrw_case?` and the reader of `KLRW/Certificate/Export.lean` read (keys `case`, `conventions`,
`differential`, `parameters`, `source`, `summands`; inspected by a script of this study, not
imported):

| File (under `experiments/cup_brane/proofs/checks/`) | Case | Summands | Components | Terms | Idempotents of more than one term | Coefficients |
| --- | --- | --- | --- | --- | --- | --- |
| `26_data/kosz26p1_A5_w3.json.gz` | `sl₆ ω₃`, parameters 1 | 12 366 | 170 887 | 183 229 | 887 | integers |
| `26_data/kosz26L_D5_w5.json.gz` | `D₅ ω₅`, Laurent | 20 108 | 318 706 | 329 572 | 650 | rational (11 477 terms) |
| `39_data/kosz_A6_w3.json.gz` | `sl₇ ω₃` | 191 770 | 4 339 666 | | (another format: types and arrows; the idempotents are in other files) | |

(All counted by a script of this study.) The summands by homological degree are
`1, 21, 62, 171, 377, 670, 1028, 1353, 1678, 1644, 1678, …, 1` for `sl₆ ω₃` (length 18) and
`1, 26, 109, 211, 496, 773, 1312, 1567, 2253, 2103, 2406, …, 1` for `D₅ ω₅` (length 20). They are
untrusted data like the export of `sl₄ ω₂`, and they are minimal: complement types included. The
reference project certifies them only through the literature (§4.4), and states that no direct
exactness check of them exists. A Lean proof of exactness from witnesses would be new.

**What must be built** (in the order in which it blocks):

1. *Import.* Read the two files (the reader drops the Laurent monomials; `D₅ ω₅` is then a
   complex over `ℚ`). `RawCertificate.check` on 170 887 and 318 706 components: the check is
   quadratic in the components (§3.3); from 250 s at 42 373 components that is about one hour
   and four hours (extrapolated); a table by source (S) makes it minutes.
   One thing to check first: the files carry no field `offset`, so the reader computes the
   grading shift of each summand from its state, which is right for divided powers of pairs and
   probably wrong for runs of three and for complement types (their shifts `o_T` are data of
   the reference project). `RawCertificate.check` tests that every component is homogeneous for
   these shifts, so a wrong shift makes the check fail, not pass; the import script would have
   to add the field `offset` (S).
2. *Splitting a family and the comparison into parts* (Lean S to M, scripts S). The largest
   family of `sl₆ ω₃` has 12 rows per summand, 148 392 rows (counted × counted), five times the
   largest of `sl₆ ω₂`, and the comparison has 296 784 rows (12 366 × 24), nine times the one
   that needed 5.9 GB. For `D₅ ω₅`: 482 592 rows in the largest family, 965 184 in the
   comparison (20 108 × 48).
3. *Two-block families* (§5.4 (a)): 180 in place of 270 rows per summand for `sl₆ ω₃`, 223 in
   place of 354 for `D₅ ω₅` (counted). Supported by the Lean format already (a family is any
   composition into blocks); to be measured first on a stored case, `sl₆ ω₂` or `D₅ ω₁`.
4. *The solver* must accept idempotents that are not divided powers (it already composes with
   the stored idempotent `g` of each summand, so this is likely to work; not tried) and must
   handle families of 10⁵ to 5 × 10⁵ rows in parts.
5. *Lean listing of states*: 831 600 and 4 989 600 states (counted). `sl₉ ω₁` with 1.8 million
   worked; 5 million should, with memory to watch. Not a blocker here.

**Costs** (rows counted, rates measured at 10 strands, growth `g` extrapolated: 1.8 to 2.4 for
`sl₆ ω₃`, 3.3 to 6 for `D₅ ω₅`):

| | `sl₆ ω₃` | `D₅ ω₅` |
| --- | --- | --- |
| Rows of the families (two blocks / three blocks) | 2.2 × 10⁶ / 3.3 × 10⁶ | 4.5 × 10⁶ / 7.1 × 10⁶ |
| Rows of the comparison | 3.0 × 10⁵ | 9.7 × 10⁵ |
| Lean, families | 85 to 320 CPU-hours | 310 to 1 700 CPU-hours |
| Lean, comparison | 40 to 55 CPU-hours | 240 to 430 CPU-hours |
| Solver | 35 to 150 CPU-hours (Python) | 130 to 830 |
| Data, raw | 8 to 30 GB | 45 to 160 GB |
| Data, `.tar.xz` | 0.5 to 2 GB: above GitHub's 100 MB limit, so stored elsewhere | 3 to 11 GB |
| Memory per process, after splitting | 4 to 8 GB | 4 to 8 GB |
| Machine | 64 cores for one to three days | 64 cores for one to two weeks |

**What carries over to `E₆`:** the splitting of families and comparisons, the two-block
families, a solver for arbitrary idempotents, the import of complement idempotents, and
experience with the growth `g` at 11 and 12 strands (which is the most important unknown of
§5.1). What does not: multiplicity 4, the covering proof without listing states (needed only
from about 10⁸ states on), the decomposable cup projective, and above all the size. These
milestones are worth doing for themselves (the first resolutions with a colour three times
proved from witnesses, by anyone), not as steps that make `E₆` cheap.

A third milestone of the same kind would be `sl₇ ω₃` (14 strands, complex stored): 2 × 10⁸ rows
(two blocks), 4 × 10³ to 1.3 × 10⁴ CPU-hours at `g = 1`, and with `g ≈ 10 to 30` (extrapolated)
4 × 10⁴ to 4 × 10⁵ CPU-hours and 4 to 30 TB. That is already a cluster campaign, and it is where
the present method ends in practice.

### 5.3 (c) Structural or compositional proofs

For each: what Lean would need, what would still be computed and checked, whether the result
is an explicit complex, a size and a risk. Sizes as in the documents of this repository (S, M,
L, XL); risk is my estimate that the plan fails for a mathematical reason.

**(a) The brane as an iterated cone of resolutions of standard modules.** The construction of
the reference project is a filtration of the complex by the 27 (or 56) weights, with
subquotients the stable envelopes (cubes of `2^16` or `2^27` summands with corrections). If each
cube resolves a "standard module" `Δ_μ`, the spectral sequence of the filtration has first page
`⊕ Δ_μ[ℓ(μ)]`, a BGG-type complex of standard modules, and exactness of the brane reduces to
exactness of that complex of 27 (56) modules. This is exactly how `02_omega1_ibrane.md` Thm. D
proves exactness for `sl_{n+1} ω₁` for every `n`.
*Lean:* the filtration argument by long exact sequences (Mathlib has the homology sequence of a
short exact sequence of complexes); the statement that each cube resolves `Δ_μ`; the
identification of the `E₁` page. *Computed:* the cubes with their corrections and the gluing
maps (§4.3: by solving), unless formulas are found. *Explicit complex:* yes, but not listed
if the cubes have a proof by formula.
*The catch:* certifying a cube by witnesses costs what the whole brane costs (27 cubes of 65 536
summands each, the same rows per summand), so the gain exists only if the cubes are proved
structurally, and for the last weights of `E₆` and `E₇` there is no formula even for their
differentials (cyclic configurations). The standard modules of the non-cyclotomic algebra with
two red strands are not described in the notes I read. *Size:* XL. *Risk:* high. *Pilot:* the
case `sl_{n+1} ω₁` for all `n`, whose proof is written (L; low risk; it would be the first
theorem of this repository for infinitely many cases, and it tests the filtration technique).

**(b) Parabolic induction: `D₅ ⊂ E₆` (`27 = 1 + 16 + 10`) and `E₆ ⊂ E₇` (`56 = 1 + 27 + 27 + 1`).**
The cup states are nested (§2.1): the cup word of `E₇ ω₇` contains that of `E₆ ω₆`, and that of
`E₆ ω₁` contains that of `D₅ ω₁`. The weights of `V(ω)` split by the coefficient of the removed
simple root, the cone can be taken along a linear extension compatible with this, and the
brane becomes an iterated cone of 3 (resp. 4) sub-complexes. If each sub-complex were induced
from a complex of the Levi subalgebra (diagrams inside blocks, the subalgebra `B` of the family
witnesses), its exactness would follow from that of the smaller one, because `A` is free over
`B` (the Mackey basis, `KLRW.blockBasis`, already proved) and induction is therefore exact.
*Lean:* induction along a block decomposition and its exactness (S to M given `blockBasis`);
the cone lemmas; the identification of each piece as induced (not known); the homology of each
piece and the maps between them (module-level, still checked on states). *Computed:* the
resolutions of the Levi cases (`D₅ ω₁` is proved; `D₅ ω₅` is milestone (b); for `E₇` the whole of
`E₆`), the gluing maps between the pieces. *Explicit complex:* yes, as an expression in induced
complexes; not listed. *The catch:* I found no statement in the reference project that the
pieces are induced, and the stable envelopes contain the strands of the removed colour, which
cross everything; the middle pieces are not cup modules of the Levi but other modules with red
strands. A test is cheap: compare, for `sl_{n+1} ω₁ ⊃ sl_n ω₁` and `D₅ ω₁ ⊃ D₄ ω₁`, the
sub-complexes of the stored complexes with the induced ones. *Size:* XL. *Risk:* high. This is
nonetheless the only idea I see that could give an explicit theorem for `E₇` without listing
anything of size 10⁹.

**(c) Self-duality.** The minimal complex is palindromic (`P_h ↔ P_{2N−h}`; proved in the
reference project, `29` §6.1, `30` Cor. 30.10). Duality relates the homology of `P` to
`Ext^*(L, A)`, which is a different statement; I see no lemma that turns exactness of one half
into exactness of the other. At best the solver could build half of the homotopies and dualize
them (a factor ≤ 2) at the price of listing an isomorphism `P^∨ ≅ P[2N]`. *Size:* S to M. *Gain:*
≤ 2. *Risk of no gain:* high.

**(d) The diagram automorphism.** For `E₆` it exchanges `ω₁` and `ω₆` (the cup state of `ω₁`
maps to a cup state of `ω₆`, which differs from the script's by degree-0 crossings), so one case
gives the other through an isomorphism of KLRW algebras induced by a graph automorphism (a Lean
lemma, S to M; I did not check whether it exists). Inside one case there is no automorphism that
fixes the cup state, only the anti-involution reflection composed with it (`KLRW/Flip.lean`),
which exchanges left and right modules and so does not halve the checks. `E₇` has no
automorphism. *Gain:* `E₆ ω₆` for the price of `E₆ ω₁`. *Risk:* low.

**(e) Exactness at a generating set of projectives.** Exactness of `P` follows from exactness
at states whose projectives generate all others (the reductions of `StateReduction.lean`); at
least `N(ω) = 50 604` such states for `E₆`, 15 302 509 for `E₇` (counted), each with a witness of
summands × words rows: 3.5 × 10⁸ rows per summand for `E₆`, 23 000 times the family witnesses.
The family witnesses are the better form of this idea already. *No gain.*

**(f) A Lean-side elimination in place of stored homotopies** (`plan-ten-strands.md` §7, last
paragraph). The checker performs the elimination and the certificate stores its order. Storage
×10 to 100 smaller, time at least the solver's, soundness of a verified sparse elimination (M
to L). Changes the storage, not the CPU-hours. *Risk:* medium.

### 5.4 (d) Other findings

**(a) Families with two blocks.** A family `(P | a | rest)` can be replaced by `(P + a | rest)`:
its states are those whose first `|P| + 1` strands have the content `P + a`. The prefix contents
of the cup states are the order ideals of the minuscule heap, which are determined by their
content, so `P + a` is not such a content when `a` does not continue a cup state from `P`, and
no cup state is in the family; every state outside the cup class is in one, by the same walk.
*Checked by listing all states* (`verify_cover.py`): for `sl₄ ω₂`, `sl₅ ω₂`, `so₈ ω₁`, `sl₆ ω₂`,
`D₅ ω₁` and `sl₆ ω₃` both coverings hold every state outside the cup class and no state of it.
The generators per summand drop by the factor `p_a + 1`:

| Case | Rows per summand, three blocks | two blocks | Largest family, three / two |
| --- | --- | --- | --- |
| `sl₆ ω₂`, `D₅ ω₁` | 84, 60 | 78, 60 | 4 / 4 |
| `sl₆ ω₃`, `D₅ ω₅` | 270, 354 | 180, 223 | 12 / 6, 24 / 12 |
| `sl₇ ω₃`, `D₆ ω₆` | 1 704, 12 198 | 1 044, 6 294 | 72 / 36, 432 / 144 |
| `E₆ ω₁` | 15 036 | 7 468 | 864 / 288 |
| `E₇ ω₇` | 20 795 034 | 7 379 028 | 388 800 / 97 200 |

(counted, `twoblock.py`). The Lean format and soundness already allow any composition into
blocks. Whether a row costs the same (the first block is larger, so the coordinates over it may
have more terms) is not measured; a rerun of `D₅ ω₁` or `sl₆ ω₂` would tell (a few CPU-hours).

**(b) Truncated statements.** Exactness in homological degrees `≤ k` needs witnesses only on the
summands of degree `≤ k + 1`: the theorem "`P_{k+1} → … → P₀ → L → 0` is exact", for `k = 1` an
explicit presentation of `L` with the relations among the generators. In Lean: a check of the
homotopy identity in degrees `≤ k` only (S to M), on top of the covering proof without listing
states (M). For `E₆` the summands of degree `≤ 2` are about 800 to 1 200 (extrapolated from
`D₆ ω₆`: 1 + 124 + 677, counted there), so about 6 to 9 × 10⁶ rows of families (two blocks) and
6 to 8 × 10⁶ of the comparison: about 10³ CPU-hours × `g` (half of it the comparison, which (c)
below would cut), that is 10⁵ to 10⁶ CPU-hours at `g = 10² to 10³`. Feasible only if `g` turns
out much smaller than I extrapolate. The degree-`≤ 2` part of the complex itself needs a
generator that handles multiplicity 4 in low degree only, which is much less than the whole.
For `E₇` the same truncation is 10¹⁰ rows or more (7 × 10⁶ rows per summand times the
summands of degree `≤ 2`, of which there are surely more than 10³): not feasible.

**(c) A family version of the comparison at the cup state.** All 78 cup states of `E₆` begin
`W1 V1 V3 V4` and end `V4 V5 V6 W6` (counted; for `E₇` the first and last five strands are
fixed), so a comparison with a Koszul complex linear over the diagrams inside the blocks
`(W1 V1 V3 V4 | middle | V4 V5 V6 W6)` would have 2·3·4 × 3·3·2 = 432 generators per summand in
place of 6 912, a factor 16 (counted by hand from the multiplicities). The family also holds
states outside the cup class, where the complex is exact, so what has to be compared is the
complex over `B` with a resolution of the restriction of `L` to the family, a `B`-module that
is not just `R/(y)`. It needs a new soundness proof, size M, and mathematics that is plausible
but not written.

**(d) The cup projective of `E₆` is decomposable** (§3.1, second row). Any plan for `E₆` must
decide whether `P₀` is `A e_X` or the cover `A g_c`.

**(e) Rational coefficients.** The stored complex of `D₅ ω₅` has rational coefficients; if a
family of it has no integral homotopy, the solver must work over `ℚ` (the Lean side accepts
`ℚ`).

## 6. Recommendation (question 5)

### 6.1 Stages

| Stage | What | Delivers | Resources | Where it can fail |
| --- | --- | --- | --- | --- |
| **E0** (S, done 2026-12-22) | Put the counts of §2 into `plan-ten-strands.md` (with `N(E₇ ω₇) = 15 302 509`), correct "one minuscule representation of `E₆`", record that the cup projective of `E₆` is decomposable, and keep `count.py` (or its logic) next to `klrw_families.py` as a predictor | Honest numbers for every later decision | minutes | — |
| **E1** (S) | Two-block families, measured on a stored case (`D₅ ω₁`): solver and Lean check | The factor per row; if neutral, ×1.5 to ×2.8 fewer rows from `sl₆ ω₃` on | 5 to 20 CPU-hours, this machine | rows may cost more in the larger block |
| **E2** (M) | Lean: a family checked in parts; the comparison checked in parts; a table of components by source for `d ≫ d = 0`. Scripts: the solver and the module writer for parts | Cases with 10⁵ to 10⁶ rows per family | Lean work, then small tests | memory of the solver per part |
| **E3** (cluster, small) | `sl₆ ω₃` from `kosz26p1_A5_w3.json.gz`: import, check of the complex, family witnesses (two blocks), comparison | The first resolution with a colour three times proved from witnesses; the growth `g` at 11 strands | 150 to 550 CPU-hours (extrapolated), 4 to 8 GB per process, 64 cores for one to three days, 1 to 2 GB of archive outside GitHub | no integral homotopy for some family; the stored idempotents fail the check (they are claimed exact over the Laurent ring, never checked by anyone but their author at parameters 1) |
| **E4** (cluster, medium) | `D₅ ω₅` from `kosz26L_D5_w5.json.gz`, over `ℚ` | The second; the growth `g` at 12 strands | 700 to 3 000 CPU-hours (extrapolated), the same per process, 64 cores for one to two weeks | as E3, and rational coefficients |
| **E5** (M) | Lean: the covering proved from the contents (no list of all states); exactness in degrees `≤ k` | The tools for anything beyond about 10⁸ states | Lean work | — |
| **E6** (measurement) | One family of `E₆` in low homological degree (summands of degree `≤ 2`, from a generator restricted to low degree, or a few cubes of the brane), solved and checked | The cost of a row at 18 strands: decides whether anything of `E₆` is a certificate | hours to days; needs a low-degree generator with multiplicity 4 (A) | the generator |
| **E7** (only if E6 gives `g ≤ 10`) | `E₆ ω₁`: "the first two steps of the resolution are exact", by families and a family comparison | A theorem about type `E` | up to 10⁴ CPU-hours | `g`; the family comparison |
| **S1** (L, in parallel, low risk) | Formalize `02_omega1_ibrane.md` Thm. D: the explicit complex resolves `L` for `sl_{n+1} ω₁`, every `n` | The first structural theorem; tests the filtration technique of §5.3 (a) | person-months | the proof uses a presentation over a ring of parameters that differs from Lean's (to be matched) |
| **S2** (research) | Test the parabolic idea of §5.3 (b) on stored complexes (`sl_n ω₁ ⊂ sl_{n+1} ω₁`, `D₄ ω₁ ⊂ D₅ ω₁`), and only then think about `D₅ ⊂ E₆` | Whether the pieces of the brane are induced | days of computation, then mathematics | likely false in the naive form |

I would not start a full `E₆ ω₁` certificate. If you want it anyway, the order is
E1 to E5, then the complex of `E₆` (about 10³ CPU-hours with the reference project's route, or a
compiled port of the brane), then the families on a cluster, with the costs of §5.1 and the
measurement of E6 first.

### 6.2 `E₇ ω₇`

**No certificate that lists the complex and its witnesses can reach `E₇ ω₇`**: 7.5 × 10⁹
summands at least, 5.5 × 10¹⁶ rows of family witnesses at least, 10¹² CPU-hours at the floor
rate (§5.1). Even its truncation to the first two steps is 10¹⁰ rows or more. What can still be
proved about it:

* *Combinatorial and representation-theoretic statements*: the cup state, the Dynkin data, the
  number of types (15 302 509), the predicted Euler characteristic of the resolution in the
  Grothendieck group, all checkable by computation in Lean at small cost.
* *That pieces of a candidate complex are complexes*: `d² = 0` for the low degrees of the brane,
  or for one cube with its corrections.
* *A general theorem*: exactness for all minuscule cases at once, by a structural proof (§5.3 (a)
  or (b)). This is research mathematics before it is formalization.
* *A conditional theorem*: the criterion of the reference project with the structure theorem as
  a hypothesis. The repository uses no such hypotheses today, and the criterion still needs the
  complex, which for `E₇` cannot be listed.

### 6.3 Where I am least sure

In short: the growth `g` from 10 to 18 strands; the number of summands of
the minimal resolution of `E₆` (and of `E₇`); whether the stored complexes of `sl₆ ω₃` and
`D₅ ω₅` pass the Lean checks at parameters 1 and whether their families have integral
homotopies; whether two-block rows cost the same; the family version of the comparison; and the
reference project's own estimates, which are its authors' extrapolations.

## 7. A first result: the presentation of the cup module (2026-12-22)

*Written by me on 2026-12-22, after your "Try to make progress on type E". Unlike the sections
above it reports code that is in the repository and checks that were run; each number is
measured or counted as marked.*

### 7.1 The statement

For `E₆ ω₁`, over `ℤ` with all parameters 1, with the cup state `X` of §2.1 and the violated
idempotent `f`, Lean now proves (`KLRW/Certificate/Cases/E6Omega1Presentation.lean`):

* `cokernelEquiv`: the cokernel of `∂ : P₁ → P₀ = A e_X` is the cup module
  `L = A e_X / A f A e_X`, where `P₁` is a sum of 22 modules `A e_Z` and the 22 components of
  `∂` are explicit words of crossings (right multiplication by the mirror images of the 22
  morphisms `Z → X` of the certificate, as in every complex of left modules of this project);
* `exists_sub_mem_span_violatedIdem`: the right module `e_X A` is spanned over `ℤ`, modulo
  `A f A`, by 78 elements, the isomorphisms to `X` from the 78 states of the cup class
  (§5.4 (c)); by the symmetry that reverses diagrams the same holds for `L`, which the case
  file does not state;
* `mem_span_violatedIdem_of_forall_ne`: every morphism to `X` from one of the other
  4.6 × 10¹¹ states lies in `A f A`.

This is stage E7 of §6.1 cut down to its first step ("the first step of the resolution is
exact"), by a route that §6.1 did not have. It is **not** a resolution: nothing is said about
`ker ∂`. It is also not proved that the 78 elements are linearly independent modulo `A f A`
(that `L` is free of rank 78), nor that 22 is the least number of generators. The module
`P₀ = A e_X` need not be the projective cover of `L`: by the notes of the reference project the
projective of the cup state of `E₆` is decomposable (§5.4 (d)). What the Lean statement gives
on this point (it follows from `exists_sub_mem_span_violatedIdem`, and is not stated as a
theorem): modulo `A f A`, the ring `e_X A e_X` is spanned by `e_X`, since the identity is the
only one of the 78 spanning elements that starts at `X`.

### 7.2 Why no list of states is needed

The general theorem needs, for exactness at `P₀`: (1) the components of `∂` lie in `A f A`,
and (2) for every violated state `Z`, every morphism `Z → X` is a sum of composites
`h ≫ d_a`. Until now (2) came from a witness at every state. The new argument
(`KLRW/Certificate/CupSpan.lean`, 680 lines, no `native_decide`, standard axioms only):

* Let `φ_Y : Y → X` be the isomorphisms from the states `Y` of the cup class, and let `K` be
  the span of the `φ_Y` and of all sums of composites `h ≫ d_a`. If, for every `Y` and every
  dot or crossing `s` that ends at `Y`, the composite `s ≫ φ_Y` is again in `K`, then `K` is
  a right ideal that contains `e_X`, so it is all of `e_X A`. This uses the theorem that the
  words span the algebra (`span_wordMorph_eq_top`).
* A morphism from a state `Z` outside the class is `x e_Z`, and `φ_Y e_Z = 0`. So it is a sum
  of composites `h ≫ d_a`: this is (2), for *all* states outside the class at once.

The finite data is one row for each pair (state of the class, generator of the algebra):
2 730 rows for `E₆` (counted: 78 × 35), each a straightening of words of at most 12 letters
at 18 strands (counted). The rows follow a pattern (a dot slides to `X`; a crossing of commuting
strands stays in the class; any other crossing is the crossing of a covering pair of the
heap), so the certificate stores only trees of states and Lean computes the rows
(`KLRW/Certificate/CupSpanTrees.lean`): 12 KB for `E₆` (measured).

For (1), the script writes each of the 22 components as a combination of words through
violated states. It finds them by the induction that is usual for cyclotomic quotients: after
the crossing, the upper strand of a covering pair has pairing 0 with the weight on its left,
and a strand with pairing ≤ 0 is moved to the red strand by commuting crossings, the braid
relation `ψ_aψ_bψ_a − ψ_bψ_aψ_b = ± e` and the nilHecke relations. The same is done from the
right, and the shorter result is kept: 72 words in all for `E₆` (counted), the longest of 24
letters. Lean checks these with the existing `checkDegreeZero`; the induction itself is not
formalized.

### 7.3 Measurements

| Case | strands | states of the cup class | generators of `P₁` | rows | words for (1) | script | certificate | Lean check |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `sl₆ ω₃` | 11 | 42 | 14 | 882 | 20 | 0.1 s | — | not run in Lean |
| `D₅ ω₅` | 12 | 12 | 14 | 276 | 24 | 0.1 s | — | not run in Lean |
| `E₆ ω₁` | 18 | 78 | 22 | 2 730 | 72 | 0.4 s | 27 KB in three files | 3.4 s for the two checks, 12 s for the module, in the default build (interpreted) |
| `E₆ ω₆` | 18 | 78 | 22 | 2 730 | 72 | 0.4 s | — | not run in Lean |
| `E₇ ω₇` | 29 | 13 110 | 38 | 747 270 | 528 | 15 s | 2.6 MB (158 KB packed) | 8.5 minutes, compiled, one core, 3.4 GB; outside the build (§7.4) |

(All counted or measured on 2026-12-22, on this machine. The script verifies every identity
with the reference normalizer before it writes; for `E₇` it verified the rows of every 500th
state only, 1 539 rows.) The cost of a row at 18 strands is about 0.9 ms interpreted
(measured: 2.4 s for 2 730 rows), which answers the question of stage E6 of §6.1 for this
kind of row: straightening words of crossings of commuting strands does not grow by a factor
2 per strand. It says nothing about the rows of family witnesses, which are of another kind.

### 7.4 `E₇ ω₇`

The same script computes the data for `E₇ ω₇` in 15 s (measured): a cup class of 13 110
states, 38 generators of `P₁`, 528 words through violated states for (1) (the longest of 42
letters), and 747 270 rows, of which 235 980 are crossings that leave the cup class
(counted). The certificate is 2.6 MB, because it stores trees of states and not rows.

**Lean accepted the complete check on 2026-12-22**, with compiled modules
(`lakefile.compiled.toml`), on one core: 8.5 minutes (511 s) for the case file, 3.4 GB. So the
three statements of §7.1 hold for `E₇ ω₇` as well, with 38 generators of `P₁` and 13 110
spanning elements: the cokernel of `∂ : P₁ → A e_X` is the cup module, `e_X A` is spanned
modulo `A f A` by 13 110 elements, and the morphisms to `X` from every other of the
1.2 × 10²¹ states lie in `A f A`. The case is not in the build of the project; it is stored
with its data as `data/e7_omega7_presentation.tar.xz` (158 KB; `data/README.md` has the
command), and it is in the list of the workflow "Archived cases", which checks the stored
cases again with the code as it is then.

Interpreted, as in the default build, the same check would take about 95 minutes
(extrapolated; measured on one core: the check of the complex 1 s, `checkDegreeZero` 122 s,
building the witness 8 s, and the rows of 100 of the 13 110 states 41 s, that is 7 ms per row).
The compiled check is 0.6 ms per row.

### 7.5 What this opens, and what it does not

* The same command works for every minuscule cup state (`klrw_presentation`,
  `docs/commands.md`); `E₆ ω₆` is the mirror image of `E₆ ω₁` and was not added as a second
  module. With `E₆ ω₁` and `E₇ ω₇` the statement holds for a minuscule weight of every
  exceptional type that has one.
* *Higher steps.* The argument is special to degree 0, where the target `e_X A / (boundaries)`
  is spanned by few elements. For exactness at `P₁` one would need generators of `ker ∂` and a
  spanning set of `P₁` modulo boundaries, which is no longer supported on few states. I see no
  cheap extension; §5 still describes the cost of the whole resolution.
* *A structural proof.* The pattern of the rows and the induction for (1) are uniform in the
  type. A proof in Lean for all minuscule weights at once ("the cup module is presented by
  the covering pairs of its heap") looks feasible, of size L: it needs the heap of a fully
  commutative element and the cyclotomic induction as theorems. It would replace the
  certificates of this section, and it is the first structural statement of §5.3 that I
  would now try.
  **Done on 2026-12-22: §8.**
* *Freeness.* That `L` has rank 78 would follow from a non-zero module on which `A f A` acts
  by zero, for instance from the polynomial representation; not attempted.

## 8. The structural proof (2026-12-22)

*Written by me on 2026-12-22, after your choice "Structural proof". It reports code that is in
the repository; every statement below is a Lean theorem unless it is marked as not proved.*

### 8.1 The statement

The third item of §7.5 is now a theorem, for all minuscule states at once and without any
data. Let `Γ` be any simple graph, let the labels of the red strands be arbitrary, let the
ring of coefficients be any commutative ring, and let the parameters `r`, `t`, `u` be units.

A state `X` is **minuscule** (`KLRW.KLRWObject.IsMinuscule`, `KLRW/Minuscule/Basic.lean`) if
its red strands are exactly its first and its last strand and every black strand, with label
`j`, has pairing `⟨α_j^∨, μ⟩ = 1` with the weight `μ` of the strands on its left. The cup
state of a minuscule weight is of this kind (§8.3). For a minuscule state `X`
(`KLRW/Minuscule/Presentation.lean`, namespace `KLRW.KLRWObject.IsMinuscule`):

* `exists_sub_mem_span_violatedIdem`: modulo `A f A`, the right module `e_X A` is spanned by
  the isomorphisms to `X` from the states of the *far class* of `X`, the states reached from
  `X` by crossings of black strands with distinct, non-adjacent labels (the cup class of
  §5.4 (c));
* `mem_span_violatedIdem_of_not_isFarReachable`: every morphism to `X` from a state outside
  the class lies in `A f A`;
* `pairCokernelEquiv`: the cup module `A e_X / A f A e_X` is the cokernel of
  `∂ : P₁ → P₀ = A e_X`, where `P₁` has one summand for each **covering pair of the heap** of
  `X`. The heap is the partial order on the positions of `X` generated by the pairs `p < q`
  whose strands do not commute (they are not black with distinct, non-adjacent labels); a
  covering pair is such a pair, not of two red strands, with no position between them in the
  heap. `KLRW.KLRWObject.Exit.mem_range_pair_iff` (`KLRW/Minuscule/Heap.lean`) proves, for
  every state, that these are the pairs of strands that become neighbours, at a crossing that
  is not far, in some state of the class;
* `cokernelEquiv`: more generally the same holds for every family of exits that generates.

### 8.2 The proof, and where it is

| File | Lines | Content |
| --- | --- | --- |
| `KLRW/Minuscule/Basic.lean` | 465 | the pairing, minuscule states, far crossings and far words |
| `KLRW/Minuscule/Crossing.lean` | 205 | positions and strands at a crossing: the strands after one crossing, after a word, and after the crossings of a braid |
| `KLRW/Minuscule/Transfer.lean` | 336 | left and two-sided ideals, and the relations at one crossing that move an idempotent or a dot into the ideal |
| `KLRW/Minuscule/PairingCross.lean` | 243 | the pairings and the minuscule states after a crossing |
| `KLRW/Minuscule/Weight.lean` | 98 | the pairings of all strands of a state add up to the pairing with the weight of the structure |
| `KLRW/Minuscule/Vanishing.lean` | 298 | `e_M ∈ A f A` if a strand after a minuscule prefix has pairing `≤ 0`, and `y e_M ∈ A f A` if it has pairing `1`: the induction that is usual for cyclotomic quotients (nilHecke relations, the bigons, the braid relation with its correction term) |
| `KLRW/Minuscule/FarWord.lean` | 215 | two words of far crossings with the same endpoints are equal in the algebra, for every ring and all parameters (through the polynomial representation, which is faithful for the universal parameters) |
| `KLRW/Minuscule/FarCycle.lean` | 149 | the cycles that move one strand: when they are words of far crossings, and the strands after a far cycle to the right |
| `KLRW/Exactness/SpanningFamily.lean` | 209 | the argument of §7.2 without a certificate: morphisms that span modulo the boundaries give exactness in degree 0 and the cokernel; `KLRW/Certificate/CupSpan.lean` now derives its theorems from it |
| `KLRW/Basis/RightIdeal.lean` | 154 | right ideals of the KLRW algebra, and morphisms that span modulo a right ideal (the general part of the spanning argument, in its own file since the review of 2026-12-26) |
| `KLRW/Minuscule/FarClass.lean` | 289 | the far class and its canonical isomorphisms |
| `KLRW/Minuscule/Exit.lean` | 340 | the exits of the class (the crossings that are not far), the pair of strands of an exit, and: two exits `e`, `e'` with the same pair have morphisms with `e' = e z` for an element `z` (commutation of distant crossings, the braid relation without correction, induction on inversions) |
| `KLRW/Minuscule/Presentation.lean` | 519 | dots are boundaries; the presentation |
| `KLRW/Minuscule/Heap.lean` | 271 | the heap of a state and its covering pairs; far words are isomorphisms of heaps; the two strands of a covering pair become neighbours in some state of the class |
| `KLRW/Minuscule/HeapCheck.lean` | 210 | the covering pairs computed from the list of strands, with one pass for each position |
| `KLRW/Minuscule/HomogeneousRep.lean` | 614 | §8.5: the representation on the free module on a homogeneous set of states (dots act by zero, far crossings by matrix units), with all relations checked |
| `KLRW/Minuscule/Rank.lean` | 242 | §8.5: the far class of a minuscule state of weight zero is homogeneous; independence, the basis, the rank |
| `KLRW/Minuscule/FarClassCheck.lean` | 339 | §8.5: the far class computed from the list of strands (by the strands that can move to the front), so that the kernel counts its states |
| `KLRW/Minuscule/Check.lean`, `TypeE.lean` | 124, 149 | a list check of minuscule states that the kernel evaluates; the cup states of `E₆ ω₁` and `E₇ ω₇` |

Nothing is computed outside Lean, no file of data is read, and no proof uses a compiled
evaluation: all these theorems depend on the three standard axioms only.

### 8.3 Type `E`

`KLRW/Minuscule/TypeE.lean` proves that the cup states of `E₆ ω₁` (18 strands; the state of
the certificate of §7) and of `E₇ ω₇` (29 strands) are minuscule, by a kernel evaluation of
the list check. So the statements of §8.1 hold for both, over every commutative ring and all
unit parameters. Compared with §7:

* for `E₆ ω₁` the two statements about spanning and vanishing of §7.1 are now the case `ℤ`,
  parameters 1, of theorems without `native_decide`;
* for `E₇ ω₇` the statement is in the default build. The compiled check of §7.4 (8.5 minutes,
  outside the build) is no longer needed for it; its archive stays, as a test of the checker;
* the certificates of §7 give 22 and 38 explicit words of crossings as relations, found by
  the script. The structural theorem has one relation for each covering pair, and the kernel
  counts the covering pairs of the two cup states (`card_range_pair_cupObject`): 22 and 38,
  the same numbers. The relation of a covering pair is the crossing of its two strands in a
  state of the class in which they are neighbours; which state is chosen does not matter up
  to an isomorphism of the summand (`Exit.exists_morph_eq_morph_mul`).

### 8.4 What is not proved

* In this build: that the cup state of *every* minuscule weight is a minuscule state; here it
  is checked for each state by evaluation, which takes no time. The general statement is
  proved against the definitions of the branch `L_lambda` and waits for that branch (§8.6).
* That the number of relations is minimal. (The independence of the spanning isomorphisms,
  which this list named until 2026-12-22, is now proved: §8.5.)
* Anything about `ker ∂`: this is still exactness at `P₀` only.
* Parameters that are not units. The proof divides by `r_j`, `t_{ij}`, `u_j` (and uses `u_j`
  only for the labels next to a red strand).
* The identification of `A e_X / A f A e_X` with the module `L_λ` of the project.

### 8.5 The rank (added 2026-12-22, after your choice "Prove rank of L")

Let `X` be a minuscule state of a structure of **weight zero**: the labels of the red
strands add up to the sum of the simple roots of the black strands. Then
(`KLRW/Minuscule/Rank.lean`, namespace `KLRW.KLRWObject.IsMinuscule`):

* `linearIndependent_mk_farMorph`: the canonical morphisms `X → Y`, one for each state `Y` of
  the far class, are linearly independent modulo `A f A`. This holds for every commutative
  ring and **all** parameters, units or not;
* `span_mk_farMorph`: for unit parameters they span the left module `A e_X / A f A e_X` (this
  is the spanning statement of §8.1, reflected by the anti-involution of the algebra; it does
  not need the weight zero);
* `farMorphBasis`, `finrank_span_mk_idemMorph`: so they are a basis, the module is free over
  the ring of coefficients, and its rank is the number of states of the far class.

The proof of independence is a module on which `A f A` acts by zero
(`KLRW/Minuscule/HomogeneousRep.lean`): on the free module with one basis vector for each
state of the far class, let every dot act by zero, a far crossing take the basis vector of a
state to that of the crossed state, and every other crossing act by zero. All defining
relations of the KLRW algebra hold if no state of the set has one of the configurations at
which a relation has a constant term (two neighbours with the same label; `i`, `j`, `i` with
`i`, `j` adjacent; a red strand between two equal labels; a red strand next to a black strand
that pairs to zero with it). Without red strands these are the homogeneous representations of
Kleshchev and Ram. A minuscule state has none of the first three configurations, and the
weight zero excludes the last one at the right end: the black strand `i` next to the last red
strand `λ'` has `1 - 2 + λ'(i) = 0`.

**The weight zero is needed.** For `sl₃`, the state with the strands `ω₁`, `1`, `ω₂` is
minuscule in the sense of §8.1, but its black strand pairs to zero with `ω₂` and crosses it
freely, so `e_X` factors through a violated state and the module is zero, while the far class
has one state. The cup states have weight zero.

For type `E` (`KLRW/Minuscule/TypeE.lean`): both structures have weight zero, and the kernel
counts the far classes with `KLRW.KLRWObject.card_isFarReachable`
(`KLRW/Minuscule/FarClassCheck.lean`; 0.5 s for `E₆`, 10 s for `E₇`). So

* `E6Omega1Presentation.finrank_span_mk_idemMorph_cupObject`: the cup module of `E₆ ω₁` is
  free of rank **78**;
* `E7Omega7.finrank_span_mk_idemMorph_cupObject`: the cup module of `E₇ ω₇` is free of rank
  **13 110**;

over every nontrivial commutative ring and for all unit parameters, with the three standard
axioms only. These are the numbers of states that the scripts of §7 listed.

### 8.6 Cup objects are minuscule states (2026-12-22; waits for the branch `L_lambda`)

*After your question "Can you also prove that every cup state is minuscule?" and your answer
"Wait for master".*

Mathlib has nothing on minuscule weights. The team's branch `L_lambda` defines minuscule
weights (`KLRW.IsMinuscule`: every weight of the Weyl orbit has labels in `{-1, 0, 1}`),
complete minuscule words, and cup objects (`KLRW.IsCupObject` in `KLRW/CupModule.lean`: not
violated, and the black word is a complete minuscule word for `λ`). The statement belongs to
these definitions, so it is proved against them, on a merge of `L_lambda` (commit `be739d3`)
into this branch (commit `0a9a4b2`) that is **not pushed**. For a structure `P` with two red
strands:

* `KLRW.KLRWObject.isMinuscule_iff_isMinusculeWord`: a state is minuscule (§8.1) if and only
  if it is not violated and its black word is a minuscule word for the first red label;
* `KLRW.IsCupObject.isMinuscule`: every cup object of the first red label is a minuscule
  state;
* `KLRW.IsCupObject.weight_eq_zero`: if `λ` is a minuscule weight, the Cartan matrix is
  nondegenerate and the red strands are `λ` and `λ*`, the structure of a cup object has weight
  zero;
* `KLRW.isCupObject_iff_isMinuscule`: in a structure of weight zero, the cup objects are
  exactly the minuscule states.

So §8.1 and §8.5 hold for every cup object of every minuscule weight. The file is
`docs/pending/CupObject.lean` (237 lines, no `sorry`, the three standard axioms). It is not in
the build of this branch, because it imports `KLRW.CupModule`. When `L_lambda` is in master:
merge master, move the file to `KLRW/Minuscule/CupObject.lean`, add it to `KLRW.lean`, build.

What the trial merge showed: only `KLRW.lean` and `formalization.yaml` conflict; the whole
project builds; the only new warnings are the 13 open proofs of the team's sketch files (9 in
`KLRW/CupModule.lean`, 4 in `KLRW/CupFunctor.lean`). From their statements, most of the 9 in
`CupModule.lean` should follow from §8.5 (the cup objects are one far class, the part of the
cup module at a cup object has rank one and at any other object is zero); this is not
attempted. Their statements assume that the `u_i` are units; the spanning step of §8.5 also
needs the `r_i` and `t_{ij}`.

Not proved on either branch: that a given weight, such as `ω₁` of `E₆`, is minuscule in the
sense of `KLRW.IsMinuscule` (the definition quantifies over the Weyl orbit). The two cases of
type `E` do not need it: their states are checked directly (§8.3).

## 9. The pilot `sl_n ω₁` for all `n`, and what it says about `E₆` (2026-12-22)

*After your instruction "Run the pilot for sl n omega 1 for all n, and if it works try
scalling it up to E6 independently".*

**In one paragraph.** The pilot works: the whole resolution of the cup module of `sl_{n+2}`,
`ω₁` is proved in Lean for all `n` at once, without a certificate, and it is minimal and
linear. The proof does not scale to `E₆ ω₁`, and not for a reason of size: it uses in every
step that each label has one black strand, and `E₆ ω₁` has labels with 2, 3 and 4 strands.
No part of the resolution of `E₆ ω₁` beyond `P₁ → P₀ → L → 0` (§7, §8) is proved. What I did
for `E₆` is in §9.2 to §9.4: it is an assessment with counts, not a theorem.

**Status marks** as at the top of this document, and two more: *proved* (in Lean, in the
build, with the three standard axioms) and *my reasoning* (not proved in Lean and not checked
against a reference).

### 9.1 The pilot: what is proved

For every `n`, every commutative ring `S` and all parameters `t`, `u` that are units, with `A`
the KLRW algebra of `sl_{n+2}` with red strands `ω₁`, `ω_{n+1}` and one black strand of each
label, `X` the cup state and `L = A e_X / A f A e_X` (all *proved*):

| Statement | Lean | Commit |
| --- | --- | --- |
| An explicit complex with `(n + 2) 2^{n+1}` summands is a projective resolution of `L` | `KLRW.SlOmega1.projectiveResolution` | `f8814fa` |
| It is minimal: `Hom_A(P_k, L) → Ext^k_A(L, L)` is a bijection | `projectiveResolution_extMk_bijective` | `8de35d1` |
| `Ext^{2j}(L, L) ≅ S` for `j ≤ n + 1`, and `Ext^k(L, L) = 0` otherwise | `nonempty_ext_addEquiv`, `subsingleton_ext` | `a1f75c7` |
| It is linear: every component of the differential has `q`-degree 1 | `isGradedComplex_cupComplex` | `1243b2c` |
| The ring `Ext^*(L, L)` is `S[x]/(x^(n+2))`, with `x` of degree 2 (§11.28) | `extAlgEquiv` | 2026-12-29 |

The summands are the pairs `(R, j)` of a set `R` of edges of the path
`ω₁ — 1 — 2 — … — n+1 — ω_{n+1}` and a number `j` with `|R| + j ≤ n + 1`, in degree `|R| + 2j`,
at the state in which exactly the edges of `R` are reversed. The ranks of `Ext` are those of
the cohomology of `P^{n+1}`, and the ring is its cohomology ring. For parameters that are not
units the complex is in general not a resolution: §9.6.

The proof has three ingredients (blueprint, Section "The resolution for `sl_n` and `ω₁`"):

* **(I1) Morphisms are polynomials.** If every label has exactly one black strand, the
  morphisms between two states are a free module of rank one over the polynomials in the
  dots, and composition multiplies the polynomials (`KLRW.sourceEquiv`,
  `KLRW.sourceEquiv_mul`; `KLRW/MultiplicityFree/`, for every simple graph).
* **(I2) States are orientations.** Up to isomorphism a state is the set of edges of the path
  whose two strands are reversed (`exists_reversedEdges_eq`).
* **(I3) A closed formula and a commutative model.** With (I1) and (I2) the complex of
  morphisms from a state is a complex of polynomial rings, the same for all `n`
  (`KLRW/SlOmega1/Model.lean`); it has a contraction unless the state is the cup state, where
  it retracts onto the Koszul complex of the variables.

The proof does **not** use the filtration by weights of §5.3 (a). So the pilot did not test
that technique, contrary to what §5.3 (a) and §6 expected of it.

### 9.2 Why this proof does not reach `E₆ ω₁`

* **(I1) fails.** The cup state of `E₆ ω₁` has 2, 2, 3, 4, 3, 2 black strands of the six
  labels; between two states there are `2!·2!·3!·4!·3!·2! = 6 912` basis words over the
  polynomials (*counted*, §2), and composition is not commutative. The only cup states with
  one strand of each label are those of `sl_n` with `ω₁` and, by symmetry, `ω_{n-1}`
  (*counted* by `scripts/study/framing.py` for `sl_n` with `n ≤ 8`, `D_n` with `n ≤ 7`, `E₆`
  and `E₇`).
* **(I2) fails.** The diagram of `E₆` branches and labels repeat, so a state is not a set of
  reversed edges. There are 4.6 × 10¹¹ states (*counted*, §2).
* **(I3) has no analogue.** No closed formula for the complex of `E₆ ω₁` is known, to me or
  in the reference project (§4.3), and the complex has never been computed.

**The stored complexes show the difference already at 6 strands** (*counted* by reading the
three files `data/kosz26*.json`, the minimal complexes exported by the reference project,
which are the complexes checked in Lean for these cases). In the pilot
every component of the differential is a unit times the diagram without dots and without
double crossings, and every summand is `A e_Y` for a state `Y`.

| Case | Summands | of which `A e` for an idempotent `e ≠ e_Y` | Components | of which with dots |
| --- | --- | --- | --- | --- |
| `sl₄ ω₂` | 100 | 40 | 432 | 130 |
| `sl₅ ω₂` | 692 | 464 | 4 847 | 2 698 |
| `D₄ ω₁` | 554 | 372 | 3 888 | 2 238 |

**The cup states fall into three kinds** (*counted* by `scripts/study/framing.py`). A red
strand `ω_k` meets the black strands like one more strand, of a new label joined to `k`, that
occurs once (*my reasoning*: I compared the relations by hand). So add two vertices to the
diagram, at `k` and at its dual, and let `β` be the number of strands of each label, with 1 at
the two new vertices. The script computes `(β, β)` for the Cartan matrix of the extended
diagram and the signature of that matrix. The names of the affine diagrams are read off by
hand.

| Cup state | `(β, β)` | Extended diagram | Proved in this project |
| --- | --- | --- | --- |
| `sl_n ω₁` (`n ≤ 8`) | 2 | finite, type `A`; `β` has all coefficients 1 | for all `n`, structurally (§9.1) |
| `sl_n ω₂` (`4 ≤ n ≤ 8`) | 0 | affine `D̃_n`; `β` spans the radical | `n = 4, 5, 6` by certificates |
| `D_n ω₁` (`4 ≤ n ≤ 7`) | 0 | affine `D̃_{n+1}`; `β` spans the radical | `n = 4, 5` by certificates |
| `D₄ ω₃`, `D₄ ω₄`, `D₅ ω₅` | 0 | affine `D̃₅`, `D̃₅`, `Ẽ₆` | `D₄` by certificates |
| **`E₆ ω₁`** | **0** | **affine `Ẽ₇`; `β` spans the radical** | `P₁ → P₀ → L → 0` only |
| `sl₆ ω₃`, `sl₇ ω₃`, `sl₈ ω₃`, `D₆ ω₆`, `D₇ ω₇` | −2 | indefinite | no |
| **`E₇ ω₇`** | **−2** | **indefinite** | `P₁ → P₀ → L → 0` only |
| `sl₈ ω₄` | −4 | indefinite | no |

So `E₆ ω₁` is of the same kind as every case with a repeated label that is proved so far (all
by certificates), and `E₇ ω₇` is of a third kind. In the language of root systems the content
of the pilot is a real root in which every simple root occurs once, and the content of
`E₆ ω₁` is the smallest imaginary root of `Ẽ₇`.

**The literature stops at the same place** (the titles and abstracts of these papers were
read on arxiv.org on 2026-12-22; the papers themselves were not). Brundan, Kleshchev and
McNamara (arXiv:1210.6900) "construct some Koszul-like projective resolutions of standard
modules corresponding to multiplicity-free positive roots"; the pilot is of this kind (*my
reasoning*). For affine types the homological theory exists (McNamara, arXiv:1407.7304;
Kleshchev and Muth, arXiv:1312.6104 and arXiv:1511.05905, where "the smallest imaginary
stratum is Morita equivalent to Huerfano-Khovanov's zigzag algebra tensored with a polynomial
algebra in one variable"), but I know no explicit projective resolution for an imaginary
root. The cup module of a minuscule state is a homogeneous module in the sense of Kleshchev
and Ram (arXiv:0809.0557), which is the setting of §8 (*my reasoning*).

### 9.3 What the cases with repeated labels show (evidence for `E₆`, not a proof)

For a minimal resolution, `Ext^k(L, L) = Hom_A(P_k, L)`, and `L` is free of rank one at each
state of the far class of the cup state and zero elsewhere (§8.5). So the rank of
`Ext^k(L, L)` is the number of summands of `P_k` at states of the far class.
`scripts/study/ext_shape.py` counts these in the three stored minimal complexes (*counted*):

| Case | Summands of degree `0, 2, 4, …` at the far class | Weights of `V` by depth |
| --- | --- | --- |
| `sl₄ ω₂` | 1, 1, 2, 1, 1 | 1, 1, 2, 1, 1 |
| `sl₅ ω₂` | 1, 1, 2, 2, 2, 1, 1 | 1, 1, 2, 2, 2, 1, 1 |
| `D₄ ω₁` | 1, 1, 1, 2, 1, 1, 1 | 1, 1, 1, 2, 1, 1, 1 |

In odd degrees there are none. The two columns agree, as in the pilot (`1, 1, …, 1`). This
is a count on data, not a theorem. The complex of `sl₄ ω₂` is a case of the build, with its
minimality proved (`docs/plan-structure-theorem.md`, "M3, done"), so there the count would
become the theorem "`Ext^k(L, L)` is free of this rank" with one general lemma that is not
written: that
`Hom_A(P_k, L)` is the sum, over the summands `A e` of `P_k`, of the modules `e L`
(`KLRW/Exactness/HomLeftModule.lean` has the case of a single summand that contributes,
which is all the pilot needs).

*Extrapolated* to `E₆ ω₁`: the resolution has length 32, and 27 of its summands are at the 78
states of the far class, in the degrees `2d` with multiplicities
`1, 1, 1, 1, 2, 2, 2, 2, 3, 2, 2, 2, 2, 1, 1, 1, 1` for `d = 0, …, 16` (the weights of the
27-dimensional representation by depth, *counted*). The total number of summands does not
follow such a rule: it differs from `dim V · 2^b` in every degree but the first and the last
(*counted*, same script).

### 9.4 The routes to `E₆ ω₁` after the pilot

Nothing here changes the costs of §5; the pilot removes one unknown (that a structural proof
can be carried through in Lean at all, in about 4 400 lines for the multiplicity-free case)
and none of the mathematical ones.

1. **Certificates (§5.1).** Unchanged: 10⁶ CPU-hours at the very least, 10⁸ or more
   *extrapolated*, and the complex itself has to be computed first.
2. **A closed formula for `E₆`.** There is none, and §9.2 says why the pilot gives no hint of
   one. This would be new mathematics.
3. **The filtration by the 27 weights (§5.3 (a)) or parabolic induction (§5.3 (b)).** Still
   the only routes I see at a reasonable cost, still with mathematics that is not written
   down, and not tested by the pilot. The smallest honest test is now clear: a case with a
   repeated label proved **without** a certificate. The smallest are `sl₄ ω₂` (6 strands,
   `D̃₄`, one label with two strands; 100 summands) and then the two families `sl_n ω₂` and
   `D_n ω₁`, which belong to the same affine diagrams. For these the complexes exist as data,
   so a formula can be looked for and tested before anything is proved. On 2026-12-22 I had
   not started this; its first phase is §10 (2026-12-23).
4. **Statements about `E₆` that need no resolution.** The presentation and the rank of `L`
   are proved (§7, §8). `Ext¹_A(L, L) = 0` would follow at once from the presentation and is
   of no interest. The next real statement, exactness at `P₁`, needs `P₂` and witnesses at
   18 strands for all 101 families; §6 puts a measurement of one such row first, and I did not
   run it.

### 9.5 What is left to you

* Which route to take for `E₆`: the test of route 3 on `sl₄ ω₂` and the two affine families
  (started in §10), the cluster project of route 1, or stopping at the presentation and the
  rank.
* Whether "all parameters that are units" is enough as "generic parameters" (the pilot, like
  §8, needs units; what holds without them is in §9.6).
* The merge of the branch `L_lambda` (you said "Wait for master") and a pull request for this
  branch: neither is done.

### 9.6 Parameters that are not units (2026-12-28)

You asked for the theorems at parameters that are not units ("Run 1 and 2", item 2). For
`sl_{n+2} ω₁` the question is now answered in Lean as far as the complex `cupComplex θ c` of the
pilot goes. Five modules, no change to existing declarations (commit `1665483`):
`KLRW/Exactness/ExactAtIff.lean`, `KLRW/SlOmega1/Model/Unit.lean`,
`KLRW/SlOmega1/UnitCoefficients.lean`, `KLRW/SlOmega1/AllParameters.lean`,
`KLRW/SlOmega1/OneStrand.lean`.

| statement | Lean |
| --- | --- |
| For all parameters, `e_Y L = 0` for `Y ≠ X`, and `L ≅ S[x_1..x_{n+1}] / (Q_0, …, Q_{n+1})` as an `S`-module, with the edge polynomials `Q_e` | `idemMorph_smul_cupModule_eq_zero`, `cupModuleEquiv`, `cupPolyIdeal_eq_edgeIdeal` |
| Over the polynomial ring in the parameters no dot acts by zero on the class of `e_X` | `polyToCupModule_X_ne_zero_univParams` |
| The complex is exact in degree 0 away from `X` for all parameters, so its first differential presents `L` | `isExactInDegree_zero_cupComplex`, `ker_leftEvalMk_cupComplex` |
| If the complex is exact in degree `n + 1`, every coefficient `c_e` is a unit | `isUnit_of_isExactInDegree`, `isUnit_of_projectiveResolution` |
| Then the two parameters at each black strand (`u_1` and `t_{1,2}` at the first one) differ by a unit | `associated_edgeHead_edgeTail` |
| For `n ≥ 1`, over the polynomial ring in the parameters, the complex is the complex of no projective resolution, for any coefficients | `complex_ne_leftChainComplex_univParams` |
| `sl₂`: the complex resolves `L` if and only if `c_0, c_1` are units and `u` is not a zero divisor | `exists_projectiveResolution_oneStrand_iff`, `cupResolutionOneStrand` |
| `sl₂`: `L = S[y]/(u y)`; the dot class is zero iff `u` is a unit; `L` is finite over `S` iff `u` is a unit; for `u` not a zero divisor, `L` is flat iff `u` is a unit | `dotClass_eq_zero_iff`, `finite_cupModule_iff`, `flat_cupModule_iff` |

So "units" can be weakened, but not to "all parameters":

* For `sl₂` the right hypothesis is "`u` is not a zero divisor". With `c = (1, -1)` the complex is
  a resolution over `k[u]`. The coefficients `edgeCoeff = (u, -u)` of the library are not units
  there, so `projectiveResolution` as stated does not cover this case; `cupResolutionOneStrand`
  does. The module that is resolved is no longer free of rank one over `S`.
* For two or more black strands the complex of the pilot is a resolution only if the parameters
  at each strand agree up to units. This is a statement about this complex. It does **not** say
  that `L` has no finite projective resolution over the polynomial ring in the parameters.

*Not in Lean* (the agent's report, kept outside the repository, has the arguments):

* On paper: if the `c_e` are units and `Q_0, …, Q_n` is a regular sequence, the complex resolves
  `L`. Example: one variable `s_i` for each strand `i`, all parameters at the strand `i` equal to
  `s_i`, `c = (1, -1, 1, …)`. Computed for `sl₃` up to bidegree (4, 3): no positive homology; with
  `s_0 = s_1` there is `H₁ ≠ 0`, so "not a zero divisor" alone is not enough.
* Computed, `sl₃` with generic polynomial parameters and `c = edgeCoeff`, modulo 32003, bidegrees
  up to (6, 4): `H₂ ≠ 0` at the cup object and at objects with one and two reversed edges.
* On paper, for every certificate case: clearing denominators in the generic resolution over the
  Laurent ring gives a complex over the polynomial ring whose positive homology is killed by a
  power of the product of the parameters. In general it is not exact.
* A candidate for the right object at all parameters: `M = A e_X / (A · exits + A · dots)`. On
  paper (an outline) the far morphisms are a basis of `M` for all parameters, so `M` commutes
  with base change, and `M = L` at units. Neither this nor a resolution of `M` is formalized.
* Guesses: which hypothesis the general theorems (standard modules, binding a strand, the cubes)
  need. For `sl₂` each of them is "unit" or "not a zero divisor" (table in the report); in general
  it is open.

The script of the computed items ran again with the same output (0.1 s). The paper arguments
were not read by a second reader.

*Only `r` zero* (2026-12-28, computed). `r_i` enters the relations only where two strands have
the same label `i`, so it does not occur for `sl_n ω₁`. With `r_i = 0` for one repeated label and
all other parameters generic units, the complex of standard modules stays exact in positive
degrees, and its cokernel has rank one at the states of the far class and rank zero elsewhere:
`python3 -I scripts/study/standard_modules.py A3_w2 r2=0` and `... D4_w1 r2=0`, `... D4_w1 r1=0`
(seconds; over ℚ). In Lean the exactness of that complex in positive degrees now has no
hypothesis on `r` (`map_standardDifferential_standardDegreePart_add_two`). The proofs use that
`r` is a unit in two places: the transfer of vanishing dots (`KLRW/Minuscule/Transfer.lean`),
and the composite of the two maps that bind a strand (`KLRW/FreeStrand/BindStrandInjective.lean`).
Whether the cubes resolve the standard modules at `r = 0`, and whether the cokernel is still
`A e_X / A f A e_X` there, is not computed.

## 10. The `sl₄ ω₂` test: a resolution by standard modules (2026-12-23)

This is the first, cheap phase of the test named in §9.4: reading, counting and an argument on
paper. The argument of §10.4 has since been checked by a second agent and by a computation
on four cases (§10.7, the same day), and then proved in Lean for two red strands and weight
zero (§10.12, the same day): `KLRW.standardComplex_exact`. §10.1 to §10.7 are the text of
the first phase, before the proof. For §10.5 (projective modules) only the reduction to the
standard modules is in Lean; the design of the rest is §10.13.

### 10.1 Outcome

* The complex of the pilot has the index set of a filtration by `n + 2` *standard modules*, one
  for each weight of `V(ω₁)`. The same modules exist for every minuscule weight (§10.2).
* If the standard modules resolve `L`, the ranks at each state satisfy an alternating identity.
  It holds at every state I tested, `E₆ ω₁` included, and it has a short proof for all
  simply-laced minuscule cases (§10.3).
* The proof of the identity lifts to an argument on paper that the complex of standard modules
  is exact, for all simply-laced minuscule cases and unit parameters (§10.4). `sl₄ ω₂` is its
  smallest case with a repeated label; `E₆ ω₁` and `E₇ ω₇` are cases of it.
* For `E₆ ω₁` this would be a resolution of `L` of length 16 by 27 standard modules. It is not
  a projective resolution. Each standard module has one, but with a differential that is not
  explicit (§10.5).
* Lean has the block form of the basis and the theory of §8. It lacks induction from two blocks
  and §8 for one red strand at every weight (§10.6).

### 10.2 Standard modules

`λ` is the minuscule weight, `λ*` its dual, `f` the red strand of `λ` and `g` the red strand of
`λ*`; the cup state is `f b g`. For a weight `μ` of `V(λ)`, of depth `d(μ)` below `λ`:

* a *left word* is `i_m … i_1 f` with `λ, λ − α_{i_1}, …, μ` a chain of weights of `V(λ)`;
* a *right word* is `j_r … j_1 g` with `λ*, λ* − α_{j_1}, …, −μ` a chain of weights of
  `V(λ*)`.

The left words are the states of a KLRW algebra with the one red strand `f`, the right words
of one with the red strand `g`. Each of these two algebras has a module that is free of rank
one at each such word and zero at the other states: the module of §8.5 for one red strand,
mirrored. `Δ_μ` is the module over `A` induced from the tensor product of these two modules.
By the block form of the basis, `e_Z Δ_μ` is free with one basis element for each *cut* of the
state `Z`: a set of positions of `Z` that reads a left word of `μ` and whose complement reads a
right word of `μ`. `Δ_λ` is induced from the red strand `f` alone and the module at the words
`b g`, and `L` is the quotient of `Δ_λ` by its part at the states in which `f` is not the first
strand. These are the modules `Δ_J` of the reference notes (see §10.4).

**The pilot.** For `sl_{n+2} ω₁` the weights are `μ_0, …, μ_{n+1}`, the left word of `μ_k` is
`k … 1 f` and the right word is `k+1 … n+1 g`. Number the `n + 2` edges of the path
`f, 1, …, n+1, g` from `0`. The generator state of `Δ_k` reverses the edges `0, …, k − 1`, and
a cube over the other edges, except edge `k`, gives `2^{n+1}` states: the sets `R'` of reversed
edges with `k ∉ R'`, in degree `k + |R' Δ {0, …, k−1}|`. The map `(k, R') ↦ (R', j)` with
`j = |{0, …, k−1} ∖ R'|` is a bijection onto the index set `CupIndex n` of §9.1, and the degree
becomes `|R'| + 2j` (checked by hand). So the `(n + 2)·2^{n+1}` summands of §9.1 are
(number of weights) · 2^(number of black strands), and the filtration by `k` is the one the
reference notes use to prove exactness (`02_omega1_ibrane.md`: "filter by `k`"). I did not
check in Lean that the subquotients of the complex of §9.1 resolve the `Δ_k`.

### 10.3 The rank identity

**Statement.** For every state `Z`, with `N_μ(Z)` the number of cuts of `Z` for `μ`:

    Σ_μ (−1)^{d(μ)} N_μ(Z) = 1 if Z is in the far class of the cup state, and 0 otherwise.

**Proof.** If the first strand of `Z` is `f`, the left word of a cut is `f` alone, so `μ = λ`
and `Z = f b g` with `b g` a right word of `λ`: these are the states of the far class of the
cup state, with one cut each. If the first strand of `Z` is black with label `i`, moving it
from the left word to the right word, or back, takes a cut for `μ` to a cut for `μ + α_i` or
`μ − α_i`: the strand is the last step of the chain of the left word or the last step of the
chain of the right word, and both chains remain chains. This pairs the cuts of `Z` with
opposite signs. ∎

**Tests** (`scripts/study/shuffle_character.py`; written before I had the proof, kept as a
guard against a wrong formulation).

| case | weights | states tested | failures |
|---|---|---|---|
| `sl₂`, `sl₃`, `sl₄`, `sl₅` with `ω₁` | 2, 3, 4, 5 | all: 3, 12, 60, 360 | 0 |
| `sl₄ ω₂` | 6 | all 180 | 0 |
| `sl₅ ω₂`, `D₄ ω₁` | 10, 8 | all 5 040 | 0 |
| `sl₆ ω₂`, `D₅ ω₁` | 15, 10 | all 226 800 | 0 |
| `D₅ ω₅`, `sl₆ ω₃`, `D₆ ω₆` | 16, 20, 32 | samples of 3 281, 3 543, 2 816 distinct states | 0 |
| `E₆ ω₁` | 27 | 84 358 distinct: the 78 states of the cup class and random shuffles | 0 |

The samples are random shuffles, and a state can be drawn more than once. The script used to
count the draws (9 982, 9 938, 2 833 and 100 271) and tested a repeated state again; it now
tests each state once. The three smaller samples were run again with this count; for `E₆` only
the states were counted again, and its test is the earlier run on the same states.

### 10.4 The argument for exactness (on paper, mine, not refereed)

**Claim.** Let all parameters be units. There are maps `Δ_μ → Δ_{μ+α_i}`, for all `μ` and `i`
with both weights in `V(λ)`, and signs, such that

    0 → ⊕_{d(μ)=N} Δ_μ → … → ⊕_{d(μ)=1} Δ_μ → Δ_λ → L → 0

is exact; `N` is the number of black strands (16 for `E₆ ω₁`, 27 for `E₇ ω₇`).

1. **The maps.** Take a left word `i u' f` of `μ` and a right word `v g`. Then `u' f` is a left
   word of `μ' = μ + α_i` and `i v g` is a right word of `μ'`. The map sends the generator of
   `Δ_μ` at `i u' f v g` to `τ` times the generator of `Δ_{μ'}` at `u' f i v g`, where `τ`
   carries the first strand over `u'` and `f`. This is the basis element of the cut of §10.3
   after the move. It is well defined if every exit of the two heaps of `μ` (§8) kills the
   image. An exit that does not use the new strand slides through `τ` and is an exit for
   `μ'`. *(Corrected 2026-12-23. I had written "without correction, because its two strands
   have different labels". That is false: there is a correction when one strand of the exit has
   the label `i` of the new strand and the other has an adjacent label or is `f`. In the
   correction the strand with label `i` is carried to the left over the strands of `u'` before
   it, and one of these has a label adjacent to `i`; this is a non-far crossing in the left
   block of `μ'`, so the correction is zero.)* An exit of the new strand with a strand `q` gives
   a double crossing, a combination of the dot on `q` and the dot on the new strand. The first
   acts on the left block of `μ'` and is zero. The second slides down `τ` to the right block,
   where it is zero, with one correction for each strand `r` of `u'` with label `i`; in each
   correction the left block is acted on by a diagram that crosses `r` with a strand of a label
   adjacent to `i`, which is zero (between two successive strands with label `i` of a minuscule
   word there are exactly two strands with adjacent labels; one is `q`, and `r` still crosses
   the other).
2. **Squares.** For `i` and `j` adjacent, `μ + α_j` is not a weight and the composite
   `Δ_μ → Δ_{μ+α_i} → Δ_{μ+α_i+α_j}` is zero: it ends with a crossing of the adjacent strands
   `i`, `j` at the start of a right word, up to corrections, one for each strand with label
   `i` of the left word, that are zero for the reason given in step 1 *(the corrections were
   missing before 2026-12-23)*. For `i` and `j` not adjacent the two composites agree.
   The weights form the lattice of order ideals of the minuscule poset, so the usual signs of a
   cube make every square anticommute.
3. **At a state whose first strand is `f`** only `Δ_λ` is not zero, and `Δ_λ → L` is an
   isomorphism there: both are free of rank one on the far class of the cup state (§8.5).
4. **At a state `Z` whose first strand is black with label `i`.** If `⟨μ, α_i^∨⟩ = 0` then
   `e_Z Δ_μ = 0` (no cuts). Call `μ` *lower* if `μ + α_i` is a weight and *upper* if `μ − α_i`
   is. For lower `μ` the map `e_Z Δ_μ → e_Z Δ_{μ+α_i}` is onto, because every basis element of
   the target is a diagram times `τ` times the generator (far crossings inside a block slide
   through `τ`), and both sides are free of the same finite rank by the pairing of §10.3; so it
   is bijective. No other part of the differential goes from a lower weight to an upper weight:
   for `j ≠ i`, `μ + α_j` is lower or not a weight. A complex with `C_n = B_n ⊕ T_n` in which
   the component `B_n → T_{n−1}` is bijective for all `n` is exact.

The argument uses: the basis of an induced module by cuts; the rank and the presentation by
exits of the block modules, which §8 has for the cup state only (its minuscule states begin
and end with a red strand); and the computations of steps 1 and 2. The mirror image (red
strands first in their blocks, last strand of `Z` instead of the first) gives standard modules
that vanish at the states whose first strand is black. *(Corrected 2026-12-23: I had written
that they are modules over `A / A f A`. They are not: `f` in this repository also contains the
states whose last strand is black, `KLRW.IsViolated`.)*

**What the reference notes say** (from a survey by a subagent of
`klrw_project/experiments/cup_brane/proofs/`; I did not read these notes myself, and they are
not refereed sources). Their note 20 calls the complex "a BGG-type resolution of `L` by the
standard-type modules", *computed* for `sl₄ ω₂`, `D₄ ω₁` and `sl₅ ω₂`, and states it as a
conjecture (their Conj. 7.2) for cases in which every label occurs at most twice; exactness in
general is listed as open, and for non-invertible parameters it is false. Their note 24 cites a
resolution of the cup by standard modules from Webster's work, for the quotient `A / A f A`.
If §10.4 is right it proves the exactness part of that conjecture, with no bound on the
labels. That is a strong claim for one day's work on paper; please read it as unrefereed.

### 10.5 From standard modules to projective modules

Induction from blocks is exact (the block form of the basis), so a projective resolution of
`Δ_μ` follows from resolutions of the two block modules over the algebras with one red strand.
Two sources:

* The literature: Kang and Kashiwara (arXiv:1102.4677), Theorem 4.7, have a short exact
  sequence `0 → F̄_i M → F_i M → F_i^Λ M → 0` for a module `M` over a cyclotomic quotient, where
  `F_i` and `F̄_i` add a strand on the two sides. (I cited it from memory; the second agent of
  §10.7 opened the paper and reports: it is functorial in `M`, holds over a nonnegatively
  graded commutative ring when the leading coefficients of the `Q_ij` are units, and is about
  algebras without a red strand. So it gives the sequence here at the states in which the red
  strand is the last strand of its block; at the other states the third term is zero and the
  first map is a bijection of bases, by that agent's argument.) Applied once for each strand
  of a word it gives a resolution of the block module with `2^m` terms `A e_Y`, one for each
  subset of the `m` strands. The differential comes from lifting maps and is not explicit.
* The reference notes (same survey): a formula for that cube when each label occurs at most
  twice, with `d² = 0` proved; exactness proved after inverting a discriminant, and otherwise
  by machine.

Together with §10.4 this gives a projective resolution of `L` with
(number of weights) · 2^(number of black strands) summands `A e_Y`: 96 for `sl₄ ω₂`,
`27 · 2^16 = 1 769 472` for `E₆ ω₁`, `56 · 2^27` for `E₇ ω₇`. It is not minimal (for `sl₄ ω₂`
the notes pass by an elimination from 96 summands `A e_Y` to the minimal resolution, which has
100 indecomposable summands), and its differential is not explicit. It would
prove that `L` has projective dimension at most twice the number of black strands (32 for
`E₆ ω₁`, the length extrapolated in §9.3). It would not be "the minimal linear resolution with
its differential".

**A check against the stored complexes.** In that resolution the summands `A e_Y` with `Y` in
the far class of the cup state are one for each weight `μ`, in degree `2 d(μ)`: all strands of
the left word moved across `f`, none of the right word moved. They are the only summands with
a map to `L`, and all lie in even degrees, so `Ext^{2d}(L, L)` would be free of rank the number
of weights of depth `d`, and zero in odd degrees. This is what the three stored minimal
complexes show (§9.3: `1,1,2,1,1` for `sl₄ ω₂`, `1,1,2,2,2,1,1` for `sl₅ ω₂`,
`1,1,1,2,1,1,1` for `D₄ ω₁`) and what is proved for `ω₁` (§9.1).

### 10.6 What Lean has, and what is missing

Lean has `KLRW.blockBasis` (the algebra as a free module over the diagrams inside two blocks,
with the shuffles as a basis) and §8 (minuscule states, far classes, exits, the presentation,
the homogeneous representation, the rank of `L`) for the cup state.

| missing | why | size (my guess) |
|---|---|---|
| induction from two blocks: the algebra map from the tensor product of the two block algebras to `A`, with image the diagrams inside the blocks | the modules `Δ_μ`, and the proof that the cuts are linearly independent | done by another route on 2026-12-23 (§10.8): the standard module is a quotient of `A e_Y`, with its basis (`KLRW.KLRWObject.IsStandard.standardBasis`); no tensor product, no change to the base definitions |
| the block modules: homogeneous representations (`KLRW.homogeneousRep`) of the far class of a state with one red strand | `KLRW.KLRWObject.IsMinuscule` asks for a red strand at both ends; the quotient by `A f A` is of no use here, since a state with one red strand is itself violated | done on 2026-12-23: the definition allows one red strand, `IsMinuscule.isHomogeneousClass` holds for weight zero or one red strand, and `KLRW/Minuscule/E6Omega1Prefix.lean` is an instance with labels that occur twice (12 states, kernel) |
| the maps, with the action of every generator and the corrections of §10.4 steps 1 and 2; the signs; the lemma on `B_n ⊕ T_n` | §10.4 | done on 2026-12-23 (§10.12): `KLRW.standardComplex_exact` |
| the sequence of Kang and Kashiwara for minuscule blocks, and cones | §10.5 | about 6 500 lines by my estimate of 2026-12-23 (§10.13); the reduction of `L` to the standard modules is done (`KLRW.hasProjectiveDimensionLT_span_mk_idemMorph`) |

The first three rows together are, by my guess, two to three times the pilot (4 400 lines).

I tested one shortcut for the first row and it fails: a homogeneous representation of `A` on
the class of the generator state of `Δ_μ` would give the linear independence without block
algebras, but that class contains a forbidden pattern (`i R i` with a red strand `R` of label
`i`, or `i j i`) for 1 of the 6 weights of `sl₄ ω₂`, 3 of 10 for `sl₅ ω₂`, 2 of 8 for `D₄ ω₁`
and 18 of 27 for `E₆ ω₁` (`python3 -I scripts/study/shuffle_character.py A3_w2 heads`).

### 10.7 The check of §10.4 (2026-12-23)

You asked for the check and the formalization in parallel. The check had two parts, both by
agents working apart from me; neither is a person, and neither is a proof in Lean.

**A second agent as referee.** It was told to look for errors, and it compared every step with
the relations of `KLRW/KLRWAlgebra.lean`. Its verdict: the claim of §10.4 is true, and two of
my justifications were false as written, in step 1 and in step 2. Both miss correction terms
of the braid relation, and both are repaired by one argument; the corrections are now in the
text of §10.4. It confirmed the corrections by computation in a polynomial representation
(over a prime field, random unit parameters) for all six maps of `sl₄ ω₂`: the correction is
not zero in the algebra and is zero in `Δ`. Its other findings:

* The first strand's move sends basis elements to basis elements if the reduced words are
  chosen suitably, so step 4 does not need the count of ranks; and the lemma on `B_n ⊕ T_n`
  needs only `d² = 0`.
* If `Δ_μ` is defined as the module induced from the two modules of rank one per word, units
  are not used anywhere: the complex then resolves the homogeneous module, and units are needed
  only to identify that module with `A e_X / A f A e_X` (§8.5).
* Two statements of mine about `A / A f A` were wrong and are corrected in §10.4 and §10.6
  (`f` is two-sided here).
* Reference notes: their Conj. 7.2 has several parts, over a Laurent ring, and §10.4 is only
  its part on exactness; their statement that exactness fails for non-invertible parameters is
  computed for their own `Δ`, defined as a cokernel, and does not contradict the point above.

**A computation on actual modules** (`scripts/study/standard_modules.py`, exact arithmetic over
ℚ, written by a third agent; I ran it again myself). It builds each `Δ_μ` as the free module
on the cuts with the action of the generators computed by the normalizer of
`scripts/klrw_reference_check.py`, tests every defining relation of the algebra on every basis
element (the relations are written a second time in the script, from the Lean file), and then
tests the maps, the signs and the homology. Each case was run with all parameters 1 and with a
different prime for each parameter; the results are the same.

| | `sl₃ ω₁` | `sl₄ ω₂` | `sl₅ ω₂` | `D₄ ω₁` |
|---|---|---|---|---|
| states, weights | 12, 3 | 180, 6 | 5 040, 10 | 5 040, 8 |
| states where the rank is not the number of cuts | 0 | 0 | 0 | 0 |
| maps; places where a map is not `A`-linear | 2; 0 | 6; 0 | 12; 0 | 8; 0 |
| `d² = 0` with the signs below | yes | yes | yes | yes |
| homology in positive degrees | 0 | 0 | 0 | 0 |
| states where the cokernel is not rank one on the cup class, zero elsewhere | 0 | 0 | 0 | 0 |

* The sign of `Δ_μ → Δ_{μ+α_i}` is `(−1)^(number of strands with a label below i in the left
  word of μ + α_i)`; without signs the squares commute.
* The maps of step 4 that should be bijective have determinant 1 in every case.
* For `sl₃ ω₁` and `sl₄ ω₂` the rank was computed a second time as the rank of a quotient of
  `A e_Y`, without the cuts; it agrees.
* Controls: flipping one sign breaks `d² = 0`; changing a parameter in the relations but not in
  the modules makes the relation test fail (for `sl₄ ω₂`: `r₂`, `u₂`, `t₂₁`, `t₂₃`; the other
  parameters do not enter these modules).
* With one parameter set to 0 (`sl₄ ω₂`: `u₁`, `u₂`, `t₁₂`, `t₂₁` or `r₂`) the complex stays
  exact, which fits the referee's remark on units.

**A label three times.** In the four cases above no label occurs more than twice, and the
repaired steps of §10.4 are about the strands between two successive strands with one label.
So I ran two cases in which a label occurs three times, with generic parameters. They have too
many states for the full enumeration (831 600 for `sl₆ ω₃`). The complex is zero at a state
where no module has a cut, so the script (third argument `support`) runs all tests at the
states where some module is not zero, and compares the rank with the number of cuts at 20 000
random other states.

| | `sl₆ ω₃` | `D₅ ω₅` |
|---|---|---|
| weights; states where a module is not zero | 20; 4 512 | 16; 3 926 |
| relations of the algebra that fail on a module | 0 | 0 |
| states where the rank is not the number of cuts | 0 | 0 |
| maps; places where a map is not `A`-linear | 30; 0 | 20; 0 |
| `d² = 0` | yes | yes |
| homology in positive degrees | 0 | 0 |
| states where the cokernel is not rank one on the cup class (42 and 12 states), zero elsewhere | 0 | 0 |
| determinants of the maps of step 4 | all 1 | all 1 |

**What the check does not cover.** No person has read the argument. The computation builds the
modules from the cuts, so it tests §10.2 to §10.4 against the relations of the algebra and
against each other, not against an independent construction of an induced module (except for
the second computation of the rank in the two small cases). `E₆ ω₁`, where a label occurs up
to four times, is far out of its reach: there the evidence is the rank identity of §10.3 and
the argument. §10.5 is not tested at all.

### 10.8 Lean, stage 2: the basis of a standard module (2026-12-23)

After your choice "Do both in parallel". Stage 1 is the second row of the table of §10.6. This
section is the first row, by another route. **The theorem is in the build:**
`KLRW.KLRWObject.IsStandard.standardBasis` (`KLRW/Standard/Basis.lean`), with the linear
independence for every commutative ring and all parameters
(`KLRW.KLRWObject.IsStandard.linearIndependent_mk_standardMorph`). Full build, no `sorry`, no
axioms beyond the three standard ones. The Lean was written by five subagents from my
statements; I read every file, moved general lemmas to the files of their definitions, and ran the
build and the axiom check myself.

**Orientation.** Lean uses the mirror image of §10.2 (last paragraph of §10.4): a red strand
is the *first* strand of its block. This fits `KLRW.KLRWObject.IsMinuscule`, where the weight of
a strand is counted from the left. A *standard state* is `Y = R₀ a₀ R₁ a₁ …` in which every
`R_m a_m` is a minuscule word for the label of `R_m`.

**The module.** Far crossings cross two black strands, so the far class of `Y` never moves a red
strand: it is the product of the far classes of the blocks. `N_Y` is the left ideal generated by
the crossings of the states of this class that are not far and whose right strand is black
(each composed with the far morphism from `Y`). The standard module is `∇_Y = A e_Y / N_Y`.
The crossings left out are those of a black strand with the red strand to its right, which
carry a strand to the next block. This is a presentation; the induced module of §10.2 is not
constructed, and the tensor product of the block algebras does not appear.

**The theorem.** For every state `Z`, `e_Z ∇_Y` is free, with one basis element for each
shuffle `σ` of the blocks into `Z` whose source `W_σ` is in the far class of `Y`: the class of
(shuffle `σ`) · (far morphism `Y → W_σ`). These are the cuts of §10.2. In Lean the index set is
`KLRW.KLRWObject.standardIndexSet Y` (pairs `(Z, σ)`), the elements are `KLRW.standardMorph θ Y c`,
and `∇_Y` is the left ideal generated by the class of `e_Y` in `A / N_Y`, as in §8.5. The rank
(`finrank_span_mk_idemMorph`) is the number of pairs. The hypothesis is `Y.IsStandard`: three
conditions on the far class. They hold if every block is a minuscule word
(`KLRW.KLRWObject.isStandard_of_blockPairingBefore_eq_one`, `KLRW/Standard/BlockMinuscule.lean`).

**Spanning** needs the parameters `t` and `u` to be units, as in §8: dots are in `N_Y` (the
argument of §8.2, which only looks at the left neighbour of a strand), so a diagram inside the
blocks is a far morphism or in `N_Y`, and `KLRW.klrwHom_le_span_shuffleMorph_mul` does the rest.
*In the build:* `KLRW/Standard/Basic.lean` (`KLRW.KLRWObject.redBlock`, `IsStandard`,
`KLRW.standardIdeal`; a minuscule state is standard) and `KLRW/Standard/Spanning.lean`
(`KLRW.klrwHom_le_span_shuffleMorph_mul_farMorph_sup`). The dot argument of §8.2 is now stated
for every right ideal that contains the exits with a black right strand
(`KLRW/Minuscule/Presentation.lean`), and both uses follow from it.

**Linear independence** holds for every commutative ring and all parameters. It is the hard
half, for the reason given at the end of §10.6: the far class of `Y` is not a homogeneous set of
states of `A` (in `i R i` with pairing `1` the braid relation has a correction without a dot),
so there is no representation of `A` on it. The plan:

1. *Other red labels.* Let `P'` be the same data with every red label replaced by a weight that
   pairs to `2` with every simple coroot. Its states, words and far crossings are those of `P`.
   For `P'` the far class of `Y` is a homogeneous set of states, now that
   `IsHomogeneousClass` forbids a red strand between two strands with the same label only when
   the pairing is `1` (commit `456cc7f`; for pairing at least `2` every term of the correction
   has a dot). So `KLRW.homogeneousRep` gives a representation of `A_{P'}` on the class.
2. *Transfer.* The polynomial representation depends on the red labels only where a black
   strand crosses a red strand. So a word that never crosses a red strand acts by the same
   operator for `P` and for `P'`. Over the universal ring of parameters the representation is
   faithful (`KLRW.polyRepHom_injOn_klrwHom`), hence a linear relation among such words in `A_P`
   also holds in `A_{P'}`. With the basis of `KLRW.conormalBasis` and base change
   (`KLRW.KLRWAlg.toTensor`) this gives, for every ring and all parameters, a linear functional
   `ψ` on `A_P` whose value on a word from `Y` to `W` that crosses no red strand is `1` if the
   word consists of far crossings and `0` otherwise. *In the build:*
   `KLRW/Standard/RedLabels.lean` (`KLRW.exists_linearMap_wordMorph_withRedStrands`) and
   `KLRW/Standard/HomogeneousFunctional.lean` (`KLRW.exists_linearMap_blockWord_eq_ite`).
3. *Relative block decomposition.* A diagram inside the blocks may cross a red strand with the
   black strands of its own block, which step 2 does not cover. For two monotone block
   functions, one finer than the other: a diagram inside the coarse blocks is a combination of
   (shuffles of the fine blocks inside the coarse blocks) · (diagrams inside the fine blocks),
   and the same with the shuffles on the other side. Take the fine blocks with every red strand
   alone. Then (i) a diagram inside the blocks between two states with the red strands in the
   same places crosses no red strand; (ii) a diagram inside the blocks that starts at a state
   `i R …` and ends with `R` first factors through the crossing back to `R i …`.
   *In the build, the decomposition:* `KLRW/Basis/RelativeBlock.lean`
   (`KLRW.blockHom_le_span_shuffleMorph_mul`, `KLRW.blockHom_le_span_mul_flip_shuffleMorph`); the
   step from a reduced word to its normal word (`KLRW/Basis/WordChange.lean`) is now relative to
   a set of crossings. (i) and (ii) are `KLRW.blockHom_redBlock_le_blockHom_fineBlock` and
   `KLRW.exists_eq_mul_wordMorph_cross_of_mem_blockHom_redBlock` (`KLRW/Standard/FineBlock.lean`).
4. *Assembly.* Fix a shuffle `σ₀` into `Z`. `KLRW.exists_linearMap_of_shuffles` gives a linear
   map `E` on the morphisms `Y → Z` with `E(σ · u) = [σ = σ₀] ψ(u)` for `u` inside the blocks.
   `E` is `1` on the element of `σ₀` and `0` on those of the other shuffles. It vanishes on
   `N_Y`: a generator is a crossing `g` that is not far, with black right strand, hence inside a
   block, and `E(x g) = ψ(u g)` for some `u` inside the blocks. If the left strand of `g` is
   black, `u g` crosses no red strand by (i) and contains a crossing that is not far. If it is
   red, `u g = u' g' g` by (ii) with `g' g` a double crossing of a red strand and a black strand
   with pairing `1`, which is `u_i` times a dot. In both cases `ψ` gives `0`. *In the build:*
   `KLRW/Standard/Independence.lean` (the functional `ψ`:
   `IsStandard.exists_linearMap_farMorph_eq_one`; the dual family:
   `IsStandard.exists_linearMap_standardMorph`) and `KLRW.exists_linearMap_shuffleMorph_mul`
   (`KLRW/Basis/BlockSpan.lean`).

**Routes I gave up.**

* *The degree.* If the identity were the only diagram without dots from the cup state to itself
  of degree at most `0`, a count of degrees would show that `e_X ∉ N_X` with no representation
  at all. This holds for the cup words of `sl₄ ω₂`, `sl₅ ω₂`, `D₄ ω₁`, `sl₆ ω₃` and `D₅ ω₅`. It
  fails for `E₆ ω₁`: the word `1 3 4 2 5 4 3 1 6 5 4 2 3 4 5 6` has one more permutation of
  degree `0` that keeps the labels (it exchanges the two strands `3`, the strands `4` in pairs
  and two strands `5`; 8 crossings of equal labels, 16 of adjacent labels, 16 others).
  `python3 -I scripts/study/permutation_degrees.py E6_w1 zero` prints it, in under a second.
* *The algebra map from the tensor product of the block algebras* (first row of §10.6): every
  statement would carry the bookkeeping of two index sets, and step 3 is needed in any case.
* *Two copies of the Dynkin diagram*, one for each block: the number of strands is then equal
  to the old one only up to a proof, and every object needs a cast.

**After the basis theorem** the third row of §10.6 remains: the maps with the corrections of
§10.4, the signs, `d² = 0`, and exactness. The condition "every block is a minuscule word" is
used through its consequences for the far class (no two neighbouring strands with the same
label, no `i j i`, pairing `1` after a red strand); it implies them for any number of blocks
(`KLRW/Standard/BlockMinuscule.lean`, in the build since 2026-12-23).

### 10.9 Lean, stage 3: the maps between standard modules (design, 2026-12-23)

**In the build:** a state whose blocks are minuscule words is standard
(`KLRW.KLRWObject.isStandard_of_blockPairingBefore_eq_one`, `KLRW/Standard/BlockMinuscule.lean`),
so §10.8 applies to states with several red strands. **Not in the build:** everything below.
It is my design for step 1 of §10.4, checked on paper only.

**Orientation.** Lean is the mirror image of §10.2: a block is a red strand and the black
strands to its *right*. A state of the complex is `Y = (R₀ a₀)(R₁ a₁)` with `R₀ a₀` and `R₁ a₁`
minuscule words. The moving strand is the *last* strand of `Y`. For `Y = (R₀ a₀)(R₁ a₁ i)` put
`Y' = (R₀ a₀ i)(R₁ a₁)` and let `τ : Y' → Y` carry the strand `i` to the right over `R₁` and
`a₁`. In Lean `τ = conormalMorph θ Y' [] (cycleWord a ℓ)`, with `a` the position of `R₁` in `Y`
and `ℓ` the last position; it is the element `standardMorph θ Y' (Y, σ)` of the basis of §10.8.
The map `∇_Y → ∇_{Y'}` is right multiplication by `τ`. It is well defined if and only if
`N_Y τ ⊆ N_{Y'}`, that is `g τ ∈ N_{Y'}` for every generator
`g = (crossing k at W)(far morphism Y → W)` of `N_Y = standardIdeal θ Y`.

**Notation.** For a state `W` and positions `a ≤ q`: `W'` is `W` with the strand at `q` moved
left to `a`, and `ρ(W, a, q) : W' → W` moves it back. So `τ = ρ(Y, a, ℓ)`.

**Step I (far morphisms slide through `τ`).** For every `W` in the far class of `Y` there is a
position `q > a` such that: the strand at `q` is the moving strand; every strand to the right
of `q` is far from it; `W'` is in the far class of `Y'`; and

    (far morphism Y → W) τ = ρ(W, a, q) (far morphism Y' → W').

Induction over the far word, one crossing `k` at a time, with four cases: `k` away from the
path (it commutes); `k` between two strands that the moving strand has passed (braid relation;
there is no correction, because the two strands are far from each other); `k` between the
moving strand and its left neighbour (a far double crossing is the identity, `q` drops by one);
`k` between the moving strand and its right neighbour (`q` grows by one). A far crossing never
involves the red strand at position `a`. Needs only that the strand at `a` is red.

**Step II (generators).** Let `(W, k)` be an exit of `Y` whose right strand is black, and `q`
as in step I. Then `g τ = (crossing k at W) ρ(W, a, q) (far morphism Y' → W')`, and:

| position of `k` | what happens | why the result is in `N_{Y'}` |
|---|---|---|
| left of `a`, or right of `q` | commutes with `ρ` | `(W', k)` is an exit of `Y'` |
| between `a` and `q`, no braid correction | slides through `ρ` to `k + 1` | `(W', k + 1)` is an exit of `Y'` |
| the same, with correction: right strand `y` has the label `i`, left strand is adjacent or `R₁` | extra term: the moving strand stops, `y` moves right to `q` | lemma R; `y` meets a strand that is not far from it, else `Y` has two neighbours `i i` |
| left neighbour `z` of the moving strand, black | double crossing `= t·(dot on z) + t'·(dot on i)` | dots are in `N_{Y'}` (§10.8); the dot on `i` slides down `ρ` with one extra term for each strand `s` with label `i`, handled by lemma R, else `Y` has neighbours `i z i` |
| left neighbour is `R₁` | double crossing `= u_i·(dot on i)`, since the pairing is `1` | dots are in `N_{Y'}`; no extra terms |
| right neighbour of the moving strand | far by step I | not an exit |

**Lemma R.** Let `V` be in the far class of `Y'` and `w` a word of crossings inside the blocks
that is *not* a far word at `V`. Then `(diagram of w)(far morphism Y' → V) ∈ N_{Y'}`: the first
crossing that is not far is an exit. No hypothesis on the parameters. The three places where it
is used need that a strand cannot move right by far crossings up to a second strand with its
label; this follows from the two conditions `not_sameBlack` and `not_braidAdjacent` on the far
class of `Y`.

**Split into Lean files** (all three are in the build since 2026-12-23, with the names
`KLRW.KLRWObject.pullLeft` for `W'`, `KLRW.pushRightMorph` for `ρ` and
`KLRW.KLRWObject.IsRightFree` for a free position; the result is
`KLRW.mul_pushRightMorph_mem_standardIdeal`, in `KLRW/Standard/MoveStrandIdeal.lean`. Step I
holds for every free position and needs neither standardness nor the colors of the last
block; step II is stated for any standard state whose far class contains `W'`):

1. `KLRW/Standard/CycleSlide.lean`: exact identities for `ρ` (one more crossing; a crossing away
   from the path; a crossing of two passed strands, without and with correction; dots).
2. `KLRW/Standard/FarCycle.lean`: lemma R, the far words among the right-moving cycles, and the
   two consequences of standardness.
3. Step I and step II, then the linear map `∇_Y → ∇_{Y'}`.

**After the maps:** the complex, its squares and exactness; design in §10.10.

### 10.10 Lean, stage 3: the complex and its exactness (design, 2026-12-23)

Not in the build; on paper only. It refines steps 2 to 4 of §10.4 so that they need little
diagram calculus beyond §10.9.

**Setting.** `P` has two red strands and `P.weight = 0`. The states of the complex are the
states `Y` whose first strand is red and whose blocks are minuscule words (the hypotheses of
`isStandard_of_blockPairingBefore_eq_one`); this set is closed under far crossings. The degree
of `Y` is the number of black strands in its last block. A position `q` of the last block is
*free* if every strand to its right is far from the strand at `q`. A state has at most one free
position with a given label `i`, and whether it has one depends only on the far class.

**The component for a label.** For `Y` with the free position `q` of label `i`, the map of
§10.9 goes to `Y⁽ⁱ⁾ = Y.pullLeft a q`. Step I of §10.9 is proved for every free position, so the
far class of `Y⁽ⁱ⁾` depends only on the far class of `Y`. Choose one representative of each far
class. The component from the class of `Y` is right multiplication by

    ε · pushRightMorph θ Y a q
      · (far morphism from the representative of the class of Y⁽ⁱ⁾ to Y⁽ⁱ⁾),

with the sign `ε = (−1)^(number of black strands of the last block of Y with a label < i)`, for
a linear order on the labels. This is the sign of a cube: the strands of the last block are
the elements of the heap that are not yet moved.

**Squares.** Let the last block of `Y` have free positions with the labels `i` and `j`.
*If `i` and `j` are far:* the two composites differ by the far crossing of the two moved
strands at the end of the first block, which a far morphism absorbs; the signs differ by `−1`.
The identity needed is that two moving strands slide through each other, which follows from
`wordMorph_cross_mul_pushRightMorph_of_mem` applied along a path (no correction: the two moving
strands are far). *If `i` and `j` are adjacent,* only one order exists, say `i` then `j`, and
the composite `∇_Y → ∇_{Y''}` is zero for a reason without diagrams: the image of the generator
lies in `e_Y ∇_{Y''}`, and `Y` has no cut for `Y''`. Indeed the last strand of the last block of
a state of the class of `Y` has the label `i`, and the pairing of `α_i^∨` with the weight of the
last block of `Y''` is `0`, while a cut needs `−1` or `+1` (next paragraph).

**Cuts by the last strand.** Let the last strand of a state `Z` be black with the label `i`,
and take a cut of `Z` for `Y`, that is a shuffle `σ` of the blocks of a state `U` of the class
of `Y` onto `Z`. The last strand of `Z` is the last strand of one of the two blocks of `U`. A
black strand at the end of a block gives the pairing `−1` of `α_i^∨` with the weight of this
block (the pairing before it is `1`), and the weights of the two blocks add up to zero. So for
a given class, all cuts of `Z` put the last strand in the last block (pairing `−1` for the last
block: a *lower* class), or all put it in the first block (pairing `+1`: an *upper* class), or
there are no cuts. `Y ↦ Y⁽ⁱ⁾` is a bijection from the lower to the upper classes.

**Basis elements go to basis elements.** A normal word on `n` strands is the cycle of the last
strand followed by a normal word on `n − 1` strands (`KLRW.IsNormalWord.succ`). So for a cut
`(Z, σ)` of a lower class, with `U` its state, the shuffle `σ' = (cycle a ℓ) · σ` has the diagram
`shuffleMorph θ Z σ' = shuffleMorph θ Z σ · pushRightMorph θ U a ℓ`, exactly. With step I this
shows that the component of the differential sends the basis element of the cut `(Z, σ)` of
`∇_Y` to the basis element of the cut `(Z, σ')` of `∇_{Y⁽ⁱ⁾}`, up to the sign. Hence it is
bijective from `e_Z ∇_Y` to `e_Z ∇_{Y⁽ⁱ⁾}`; no count of ranks is needed.

**Exactness at `Z`.** If the last strand of `Z` is black with the label `i`: the part of the
complex at `Z` is `B_n ⊕ T_n` (lower and upper classes), the component `B_n → T_{n−1}` is
bijective, and no other component goes from a lower to an upper class (for `j ≠ i` the pairing
of the last block of `Y⁽ʲ⁾` with `α_i^∨` is `−1` or `−2`). Such a complex is exact; `B_0 = 0`.
The cup module is zero at `Z`. If the last strand of `Z` is red: only degree `0` has cuts, and
there `e_Z ∇_X → e_Z L` sends the far morphism to the far morphism, the basis of §8.5. An
`A`-linear complex that is exact at every `e_Z` is exact, because the `e_Z` add up to `1`.

**In the build (2026-12-23):** the weight of a block (`KLRW/Standard/BlockWeight.lean`:
`blockPairing`, `IsFarReachable.blockPairing_eq`, `not_black_black_of_weight_eq_zero`) and
the factorization of a shuffle through the last strand (`KLRW/Standard/ShuffleLast.lean`:
`shuffleMorph_cyclePerm_mul`, `cyclePerm_mul_mem_shuffleSet_redBlock`); the states whose
blocks are minuscule words (`KLRW/Standard/BlockMinuscule.lean`: `IsBlockMinuscule`) under
a move, with the pairings of the last block after one and two moves
(`KLRW/Standard/BlockMove.lean`: `IsRightFree.isBlockMinuscule_pullLeft_iff`,
`IsBlockMinuscule.pullLeft`); the position of the last strand of a cut, the
moving strand on a basis element and the converse (`KLRW/Standard/MoveBasis.lean`:
`standardMorph_mul_pushRightMorph`, `cyclePerm_inv_mul_mem_standardIndexSet`); two moving
strands (`KLRW/Standard/TwoStrands.lean`:
`pushRightMorph_mul_pushRightMorph_mul_farMorph_comm`); transport along a far morphism
(`KLRW/Standard/FarTransport.lean`). One statement of the design was wrong and is corrected
in the build: two moving strands with different labels commute only if the labels are not
adjacent or the first strand passes no strand with the label of the second; with adjacent
labels there is a correction term. The complex uses the statement only for two free
strands, which are far from each other.

Also in the build: the elements of the differential (`KLRW/Standard/MoveTerm.lean`:
`moveTerm`, `moveSign`, `moveElt`, natural for the far morphisms in both arguments,
`standardIdeal_le_comap_moveElt`; `IsLastRed` is in `KLRW/Standard/Basic.lean`); the square of
the differential (`KLRW/Standard/MoveSquare.lean`:
`sum_moveElt_mul_moveElt_mem_standardIdeal` for any set with one state of each far class; the
representatives `farRep` are in `KLRW/Minuscule/FarClass.lean`);
the lemma on `B_n ⊕ T_n` (`KLRW/ForMathlib/TriangularKernel.lean`:
`Module.Basis.exists_mem_span_apply_eq_of_bijOn`) and the bijection of cuts
(`KLRW/Standard/CutTypes.lean`: the statements (2a) to (2e) of §10.11 and the cuts at a state
with a red last strand); `standardIdeal θ X ≤ A f A` for a minuscule `X`
(`KLRW/Standard/ViolatedIdeal.lean`); the standard
module as a submodule of `A ⧸ N_Y`, maps given by elements, the total module of a family
with its basis, and the augmentation of one summand (`KLRW/Standard/StandardMap.lean`,
`TotalModule.lean`). The sign of a label counts the strands of the last block with a
smaller label, so that the rule after a move needs no case distinction.

**The assembly** is in the build as well (§10.12). If there are several far classes of
degree `0`, the complex resolves the sum of their cup modules; that there is only one (all
minuscule words with one content are far-equivalent) is not needed and not proved.

### 10.11 Lean, stage 3: how the complex is assembled (design, 2026-12-23)

In the build since the same day (§10.12). This fixes the Lean form of §10.10.

**One total module.** Let `𝒞` be the set of far classes of block-minuscule states (two red
strands, weight zero), with one chosen representative `Y_c` of each. The complex is the module
`C = ⊕_c A e_{Y_c} / N_{Y_c}` with one differential `D` and the augmentation `ε : C → L`, where
`L` is the sum of the modules `A e_X / A f A e_X` over the classes whose last strand is red. The
theorem to prove is

    D ∘ D = 0,   ε ∘ D = 0,   ε is surjective on ker D,   ker D ∩ ker ε = range D.

The degree of a class is the number of black strands of its last block, and `D` lowers it by
one; with this the four statements are the exactness of `… → C_1 → C_0 → L → 0`. The proof does
not use the degree.

**The differential.** For two states `Y`, `Y₂` put

    m(Y, Y₂) = Σ_{a, q}  ε(Y, q) · pushRightMorph θ Y a q · farMorph θ (Y.pullLeft a q) Y₂,

the sum over the position `a` of the last red strand and the free positions `q > a`. The far
morphism is zero unless `Y.pullLeft a q` is in the far class of `Y₂`, so no case distinction is
needed. `D` maps the summand of `c` to the summand of `c'` by right multiplication with
`m(Y_c, Y_{c'})`; this is well defined by `KLRW.mul_pushRightMorph_mem_standardIdeal` and the
transport of the ideal along a far morphism. The sign `ε(Y, q)` counts the black strands of the
last block with a label smaller than that of `q`, so the labels need a linear order.

**`D ∘ D = 0`.** `farMorph_mul_pushRightMorph` moves the far morphism in the middle to the
right, so the composite from `Y` to `Y₂` is a sum over ordered pairs: a free position of `Y`
with label `i`, then a free position of `Y⁽ⁱ⁾` with label `j`. If `i` and `j` are far, the pair
`(j, i)` also occurs, with the opposite sign and the same diagram (two moving strands with
different labels slide through each other without correction, and the far crossing of the two
at the end of the first block is absorbed by the far morphism). If they are not far, the term
is in `N_{Y₂}`: multiply on the left by the far morphism to the state `W` of the class of `Y`
whose last strand is `i`; the pairing of `α_i^∨` with the last block of `Y⁽ⁱ⁾⁽ʲ⁾` is `0` or `3`,
so `W` has no cut for `Y₂`, and the spanning theorem gives `e_W A e_{Y₂} ⊆ N_{Y₂}`.

**Exactness.** `D` and `ε` are `A`-linear and the idempotents `e_Z` add up to `1`, so it is
enough to treat an element `x = e_Z x`. The classes of the morphisms `standardMorph θ Y_c (Z, σ)`
are a basis of `e_Z C` over the ring of coefficients.

*`Z` ends with a black strand `i`.* A class is *lower* if the pairing of `α_i^∨` with its last
block is `−1`, and *upper* if it is `+1`. A cut of `Z` for a lower class has `σ ℓ = ℓ`, for an
upper class `σ ℓ = a − 1`, and other classes have no cut. Let `B` and `T` be the spans of the
basis elements of the lower and of the upper classes. Then `φ(c, Z, σ) = ±(c⁽ⁱ⁾, Z, (cycle) σ)`
is a bijection of the two bases, and `D b − φ(b) ∈ B` for `b ∈ B`: the component of the label
`i` is `φ` exactly, and for `j ≠ i` the class `c⁽ʲ⁾` is not upper (pairing `−1` or `−2`).
Linear algebra finishes: if `C = B ⊕ T`, `D ∘ D = 0`, and `φ : B → T` is bijective with
`D b − φ(b) ∈ B`, then `ker D = range D`. (For `x = b + t` with `D x = 0` take `b'` with
`φ(b') = t`; then `x − D b' ∈ B ∩ ker D`, and `B ∩ ker D = 0` because `φ` is injective.) The
cup module is zero at `Z`.

*`Z` ends with the red strand.* The only cut is `(Z, 1)`, for the class of `Z`, if `Z` is
block-minuscule. `D` is zero on this summand, and `ε` maps its basis element to the basis
element of `L` (§8.5), so `ε` is injective on `e_Z C`.

**The augmentation** `A e_X / N_X → A e_X / A f A e_X` exists because the generators of `N_X`
end at a violated state (`idemMorph_afterCross_mem_span_violatedIdem`); this needs the
parameters `r` to be units as well.

### 10.12 Result: the complex of standard modules is exact (Lean, 2026-12-23)

**Statement** (`KLRW.standardComplex_exact`, `KLRW/Standard/Exact.lean`). Let `Γ` be a simple
graph, `S` a commutative ring, `P` a structure with two red strands and `P.weight = 0`, and
let the parameters `r`, `t`, `u` be units. Let `C` be the sum of the standard modules
`A e_Y / N_Y` over one state `Y` of each far class of states whose blocks are minuscule words
(`KLRW.BlockRep P`), `D` the differential given by the elements `KLRW.moveElt`
(`KLRW.standardDifferential`), and `ε` the map to the sum `L` of the modules
`A e_Y / A f A e_Y` (`KLRW.totalAugmentation`). Then

    D ∘ D = 0,   ε ∘ D = 0,   ε is surjective,   ker D ⊓ ker ε = range D.

`D` maps the summand of `Y` to summands whose last block has one black strand less
(`KLRW.KLRWObject.IsLastRed.exists_isLastRed_of_moveElt_ne_zero`), so this is exactness in
every degree. The axioms are the three standard ones; no data, no compiled evaluation.

**Cases** (`KLRW/Standard/Cases.lean`). The theorem is stated for the structures of
`sl₄ ω₂` (the test of §9.4: the label `2` occurs twice), `E₆ ω₁` and `E₇ ω₇`. The only
computation is the weight of the structure, in the kernel. It holds as well for every other
structure with two red strands and weight zero, for instance those of `D₄ ω₁`, `sl₅ ω₂`,
`sl₆ ω₃`.

**What this is not.**

* Not a projective resolution: the summands are standard modules. §10.5 (from standard
  modules to projective modules) is not in Lean, and its differential is not explicit.
* `L` is the sum of the cup modules of all far classes of minuscule states of the structure.
  The cup state of `E₆` and of `E₇` gives one of them
  (`existsUnique_blockRep_cupObject`). That there is no other class was not proved at this
  point; it was proved later (`KLRW.KLRWObject.IsMinuscule.isFarReachable`,
  `KLRW/Minuscule/FarUnique.lean`), so `L` is one cup module.
* The cup module is `A e_X / A f A e_X`, not yet the team's `L_λ` (§8.6, waits for master).
* The parameters are units. The degree is not part of the data: `C` is one module with one
  endomorphism, not a `ChainComplex`.
* More than two red strands: the definitions (`standardIdeal`, the basis theorem,
  `IsBlockMinuscule`) allow any number, the differential and the exactness proof do not.

**Size.** `KLRW/Standard/` had 27 files and about 7 500 lines, with
`KLRW/Basis/RelativeBlock.lean` and `KLRW/ForMathlib/TriangularKernel.lean`. The estimate of
§10.6 was two to three times the pilot (4 400 lines); it is 1.7 times. After the tidy pass of
2026-12-23 the folder has 27 files and 6 950 lines: about 70 general lemmas moved to the files
of their definitions in `KLRW/Basis/`, `KLRW/Minuscule/` and `KLRW/ForMathlib/`, with no
change of a statement.

**Two statements of the design were wrong and are corrected in the build:** two moving
strands with adjacent labels do not commute in general (§10.10), and "blocks minuscule implies
minuscule" needs at most two red strands. Neither affects the theorem.

### 10.13 The step to projective modules: design, and what Tau Ceti has (2026-12-23)

After your "Start projective step" and "You are allowed to base your work on Tau Ceti too".
Nothing in this section is proved in Lean unless it says "in the build". The paper arguments
are mine and not refereed.

**Result (2026-12-23, later the same day): both steps are in the build.** For unit parameters
`r`, `t`, `u`, over every commutative ring:

* a standard module `Δ_Y` of a state whose blocks are minuscule words has projective dimension
  at most the number of black strands
  (`KLRW.KLRWObject.IsBlockMinuscule.hasProjectiveDimensionLT_standardModule`; any number of red
  strands);
* for two red strands and weight zero, the module `A e_X / A f A e_X` of such a state `X` has
  projective dimension less than twice the number of strands
  (`KLRW.KLRWObject.IsBlockMinuscule.hasProjectiveDimensionLT_span_mk_idemMorph`), with no
  hypothesis left;
* the cases: the cup state of `E₆ ω₁` (18 strands, bound 36) and of `E₇ ω₇` (29 strands, bound
  58), `KLRW/FreeStrand/Cases.lean`.

Full build, no `sorry`, the three standard axioms, no compiled evaluation. These are existence
statements with a bound that is not sharp. They give no differential and not the minimal
resolution.

**The statement aimed at.** For `P` with two red strands and weight zero and unit parameters,
each module `L_i = A e_Y / A f A e_Y` of §10.12 has finite projective dimension over `A`, with a
bound: Mathlib's `CategoryTheory.HasProjectiveDimensionLT (ModuleCat.of A L_i) N`. So `L_i` has
a resolution of length less than `N` by projective modules. This is an existence statement. It
gives no differential, and the resolution behind it is not the minimal one (§10.5).

**Step 1: from `L` to the standard modules.** If every standard module `Δ_Y` of the complex has
projective dimension less than `n`, then `L` has projective dimension less than
`n + (number of strands) + 1`. The complex of §10.12 is graded by the number of black strands of
the last block. Cut it into the short exact sequences of its cycles and apply Mathlib's lemma
for a short exact sequence (`ShortComplex.ShortExact.hasProjectiveDimensionLT_X₃`) once for
each degree. *In the build* (2026-12-23): `KLRW.hasProjectiveDimensionLT_span_mk_idemMorph` and
`KLRW.hasProjectiveDimensionLT_pi_span_mk_idemMorph` (`KLRW/Standard/ProjectiveDimension.lean`),
from general lemmas on modules with no KLRW content
(`KLRW/ForMathlib/ProjectiveDimension.lean`: short exact sequences of linear maps, finite
products, `ModuleCat.hasProjectiveDimensionLT_of_exact_pi` for a graded exact complex on a
finite product). Full build, no `sorry`, the three standard axioms. The bound is not sharp: the
same argument gives `n + (number of strands) - 2` (the top cycle module is zero, and the last
red strand is never the first strand; the general part is
`ModuleCat.hasProjectiveDimensionLT_of_exact_pi_add_one`, not applied to the complex of
standard modules in Lean), and the sharp count is the
largest value of "degree + projective dimension of the term". The theorem has a hypothesis,
the bound for the standard modules; step 2 proves it.

**Step 2: a standard module has finite projective dimension.** This is the large part.
Orientation as in Lean: a block is a red strand `R` and the black strands to its right, and a
strand of the block may not cross `R` to the left. (Design revised on 2026-12-23, after the
first Lean stage: the ideals are now defined by blocks, and the map back uses intertwiners. The
first version, with ideals generated by exits and a map back of plain crossings, is the one the
test table below was run with.)

*The modules.* A block function `blk` cuts the positions into intervals. A state `Z` is
*violated* for `blk` if a red strand of `Z` is not the first strand of its block. The
*cyclotomic ideal* `J(blk, Y)` is the left ideal generated by the diagrams inside the blocks
from `Y` to violated states, and `M(blk, Y) = A e_Y / J(blk, Y)`. (If `B` is the span of the
diagrams inside the blocks and `I` its two-sided ideal generated by the idempotents of the
violated states, then `J(blk, Y) = A · I e_Y`. For one block that starts with a red strand, `I`
is the cyclotomic relation.) A black strand that is alone in its block is *free*; a black
strand in a block that starts with a red strand is *bound*. If the blocks are the red blocks of
`Y`, the module is the standard module `Δ_Y` (item 5 below). If every block is one position,
`J = 0` and the module is `A e_Y`, which is projective.

*The sequence of Kang and Kashiwara in this language.* Let the block of `blk` at the positions
`ρ, …, q` of `Y` be `R a' i`: a red strand, bound strands `a'`, and the last bound strand `i`.
Let `blk_F` be `blk` with the position `q` split off (`i` is free), let `Ȳ` be the state in
which `i` stands at `ρ`, directly to the left of `R`, and `blk_B` be `blk` with `ρ` split off
(`i` is free in `Ȳ`). Let `m` be the diagram from `Y` to `Ȳ` in which `i` crosses `a'` and `R`.
Claim: right multiplication by `m` and the quotient map give an exact sequence

    0 → M(blk_B, Ȳ) → M(blk_F, Y) → M(blk, Y) → 0.

The two modules on the left have one bound strand less. By induction `M(blk, Y)` has projective
dimension at most the number of its bound strands, and `Δ_Y` at most the number of black
strands.

What has to be proved, and how.

1. *The map is well defined:* `J(blk_B, Ȳ) m ⊂ J(blk_F, Y)`. A generator times `m` is a diagram
   inside the blocks of `blk` from `Y` to a state that is violated for `blk_B`. Decompose it by
   the block form of the basis relative to the finer blocks `blk_F` (§10.8,
   `KLRW.blockHom_le_span_shuffleMorph_mul`): a shuffle, then a diagram inside the blocks of
   `blk_F`. By counting positions, the state between the two is violated for `blk_F`, or it has
   a red strand at `q`, and then the second factor is zero. No relation of the algebra is used.
2. *Exact in the middle:* `J(blk, Y) = J(blk_F, Y) + A m`. For `⊂`, decompose a generator at its
   source by the blocks `blk_B` (`KLRW.blockHom_le_span_mul_flip_shuffleMorph`): it is a sum of
   terms `v · (the strand at t moves to ρ)` for `ρ ≤ t ≤ q`. The term `t = q` is in `A m`; for
   `ρ < t < q` a bound strand crosses `R` to the left, which is a generator of `J(blk_F, Y)`;
   and `t = ρ` cannot reach a violated state. Again no relation is used.
3. *The dot of a free strand is not a zero divisor* on `M(blk, Y)`: P1 below, in the build.
4. *Injective,* by a map back. For two strands with the same label `i` let
   `φ = ψ (x_L - x_R) - r_i`, and for all other pairs let `φ = ψ` (the intertwiner of Kang and
   Kashiwara, up to normalization). Dots slide through `φ` with no correction term, and
   `ψ_k φ_{k+1} φ_k = φ_{k+1} φ_k ψ_{k+1}` when the first strand is the moving one (checked by
   hand in every case of labels; in the polynomial representation `φ` is a factor times the
   swap of two variables). Let `m″` be the diagram from `Ȳ` to `Y` in which `i` moves back to
   `q` through intertwiners.
   (a) Every dot and every crossing of the strands that `i` passes slides through `m″`
   exactly. Hence `J(blk_F, Y) m″ ⊂ J(blk_B, Ȳ)`, with no hypothesis on the states.
   (b) `m m″ ≡ c z^d` modulo `J(blk_B, Ȳ)`, where `z` is the dot of the free strand of `Ȳ`.
   By a recursion over the strands that `i` passes, from the last one: a far strand changes
   nothing; a strand with an adjacent label multiplies by `t z` (the double crossing is
   `t z + t' y`, and the dot `y` of a bound strand is in the ideal, item 5); the red strand
   multiplies by `u_i^n z^n`, `n = ⟨h_i, λ⟩`; a strand with the label `i` multiplies by `- r_i²`
   and divides by `z` (from `ψ φ = - r_i ψ`, the nil-Hecke relation, (a), and item 3 to cancel
   one `z`). So `c` is a product of parameters `t`, `u`, `- r²`, a unit if the parameters are
   units, and `d` is 1 plus the number of strands of `a'` with the label `i`.
   (c) If `x m ∈ J(blk_F, Y)` then `x m m″ ∈ J(blk_B, Ȳ)`, so `x c z^d ∈ J(blk_B, Ȳ)`, so
   `x ∈ J(blk_B, Ȳ)` by item 3.
5. *Vanishing inside a block.* The induction of §8 (`KLRW/Minuscule/Vanishing.lean`), for the
   family of left ideals `J(blk, N)` in place of one two-sided ideal and for one block in place
   of the whole state: if the bound strands before `p` are minuscule and the strand at `p` has
   pairing `1` with their weight, its dot is in `J`; if the pairing is at most `0`, the
   idempotent is in `J`. This gives "the dot of a bound strand is in the ideal" for item 4 (b),
   and that the generators of the standard ideal of §10.8 lie in `J(red blocks of Y, Y)`. The
   other inclusion is the spanning theorem of §10.8
   (`KLRW.blockHom_le_span_farMorph_sup_standardIdeal`), because a violated state is not in the
   far class. So `M(red blocks of Y, Y) = Δ_Y`.

Items 1, 2 and 4 (a) need no hypothesis on the parameters. Items 4 (b) and 5 need `r`, `t`, `u`
units and minuscule blocks.

**Test of the first version** (`scripts/study/free_strand_sequence.py`, over ℚ with a
different prime for each parameter; one red strand, one block, every step `a' → a' i` between
words of weights of `V(ω_k)`; exact at one end state and one degree at a time; ideals generated
by exits, map back `m'` of plain crossings). For each step: 1 (well defined), 2 (exact in the
middle), `m m' = c z` modulo the ideal with `c` printed as a product of parameters, and at end
states and degrees up to 3: injectivity of the map, injectivity of `z`, and
rank `F` = rank `F^Λ` + rank `F̄`.

| case | steps | tests | failures |
|---|---|---|---|
| `sl₃ ω₁` | 2 | all, at all end states | 0 |
| `sl₄ ω₂` | 6 | all, at all end states (60 for the longest word) | 0 |
| `sl₅ ω₂` | 12 | all, at 12 end states for each step | 0 |
| `D₄ ω₁` | 8 | all, at 12 end states for each step | 0 |
| `sl₆ ω₃` (a label three times) | 30 | 1, 2 and the composite | 0 |
| `D₅ ω₅` (a label three times) | 20 | 1, 2 and the composite | 0 |
| `E₆ ω₁` | 29 of 36 | 1, 2 and the composite | 0 |

In all these steps `c` is plus or minus a product of parameters, so a unit when the parameters
are units: one `t` or `u` if the label `i` does not occur in `a'`, `- r_i² t t' t''` or
`- r_i² u_i t t'` if it occurs once, and `r_i⁴` times five more parameters if it occurs twice.
The parameters `r` occur, so `r` has to be a unit as well. I stopped the run for `E₆ ω₁` after
77 CPU-minutes and 29 of its 36 steps, to free the machine for the Lean work; the 7 longest
steps were not tested.

**Test of the map back through intertwiners** (the same script, mode `inter`; same setting).
For each step: dots slide through `m″` exactly; `J_F m″ ⊂ J̄` on the generators (item 4 (a));
and `m m″ = c z^d` modulo `J̄` (item 4 (b)).

| case | steps | of these with a strand of the label `i` in `a'` | failures |
|---|---|---|---|
| `sl₃ ω₁` | 2 | 0 | 0 |
| `sl₄ ω₂` | 6 | 1 | 0 |
| `D₄ ω₁` | 8 | 2 | 0 |
| `sl₅ ω₂` | 12 | 3 | 0 |
| `sl₆ ω₃` | 28 of 30 | 9 | 0 |

In every step `d` is 1 plus the number of strands of `a'` with the label `i`, and `c` is the
product predicted by the recursion, for example `(-r₂² u₂ t₂₁ t₂₃) z²` for `R 2 1 3 | 2` in
`sl₄`. No tested step has two strands with the label `i` in `a'`: the two steps of `sl₆ ω₃`
that have them had not finished after 30 minutes, and I stopped the run when the Lean proof
was complete; `D₅ ω₅` and `E₆ ω₁` were not run in this mode. The Lean theorem below covers
these steps for every simple graph, so the tests are no longer the evidence for them.

**The Lean work for step 2** (new files in `KLRW/FreeStrand/`; "in the build" means: full
build, no `sorry`, the three standard axioms, read by me).

* *P1: a free dot is not a zero divisor* (general, in `KLRW/Basis/`). For a block function and
  a black position `p₀` alone in its block: a word inside the blocks without a dot at `p₀` has
  no dot at `p₀` in its normal form; hence, modulo a left ideal generated by such words, right
  multiplication by the dot of `p₀` is injective on `A e_Y`. The proof uses the block form of
  the basis (`KLRW.blockBasis`): right multiplication by the dot shifts the basis, and the ideal
  is compatible with the shift. **In the build** (`KLRW.mem_span_of_mul_dot_mem_span`,
  `KLRW/Basis/FreeDot.lean` and `DotSupport.lean`, 700 lines), for every commutative ring and
  all parameters.
* *Stage A: the cyclotomic ideal, items 1, 2, 3.* **In the build** (548 lines):
  `KLRW.cyclotomicIdeal`, `KLRW.KLRWObject.IsBlockViolated`,
  `KLRW.mem_cyclotomicIdeal_of_mul_dot_mem` (item 3) in `CyclotomicIdeal.lean`;
  `KLRW.mul_pullLeftMorph_mem_cyclotomicIdeal` (item 1) and
  `KLRW.cyclotomicIdeal_eq_sup_span_pullLeftMorph` (item 2) in `BindStrand.lean`. Every
  commutative ring, all parameters.
* *Stage B: item 5 for a family of left ideals.* **In the build** (541 lines):
  `KLRW.IsBlockIdealFamily`, `KLRW.idemMorph_mem_and_dot_mem_of_blockPairingBefore`
  (`BlockVanishing.lean`). Parameters `r`, `t`, `u` units.
* *Stage C: intertwiners.* **In the build** (842 lines): `KLRW.interMorph`, its dot slides
  (`KLRW.wordMorph_dot_mul_interMorph`) and the braid identity
  `KLRW.wordMorph_cross_mul_interMorph_mul_interMorph` (`Intertwiner.lean`; proved in the
  polynomial representation over the universal parameters, then by base change);
  `KLRW.interPushMorph` (the diagram `m″`) and item 4 (a) for words,
  `KLRW.exists_wordMorph_mul_interPushMorph_eq` (`IntertwinerPush.lean`). Every commutative
  ring, all parameters.
* *Stage D: the map back and injectivity.* **In the build** (658 lines): the dot of a bound
  strand lies in the ideal (`KLRW.wordMorph_dot_mem_cyclotomicIdeal_pullLeft`,
  `BoundDot.lean`); item 4 (a) for the ideals (`KLRW.mul_interPushMorph_mem_cyclotomicIdeal`),
  item 4 (b) (`KLRW.exists_pullLeftMorph_mul_interPushMorph_sub_mem`, by induction over the end
  of the path, with one lemma for each kind of strand that is passed), and item 4 (c),
  injectivity (`KLRW.mem_cyclotomicIdeal_of_mul_pullLeftMorph_mem`), all in
  `BindStrandInjective.lean`. Parameters `r`, `t`, `u` units.
* *Stage E: the induction.* **In the build** (1 070 lines).
  `KLRW.cyclotomicIdeal_redBlock_eq_standardIdeal` (`StandardIdeal.lean`): for a state whose
  blocks are minuscule words, the cyclotomic ideal of the red blocks is the standard ideal, so
  `M(red blocks, Y) = Δ_Y`. `KLRW/Basis/IdemQuotient.lean`: the map between two quotients of
  `A e_Y` by left ideals that right multiplication induces (`KLRW.idemQuotientMap`), and the
  short exact sequence. `BindStrandExact.lean`: the bound for the projective dimension along
  this sequence, `KLRW.hasProjectiveDimensionLT_idemQuotient_of_exact`. No KLRW relation is
  used in these two files. `GluedBlock.lean`: block functions given by a set `B` of glued crossings
  (`KLRW.gluedBlock`), and the last block of such a set with the two sets after cutting
  (`KLRW.KLRWObject.IsGluedMinuscule.exists_lastBlock`). `ProjectiveDimension.lean`: the
  induction on the number of glued crossings
  (`KLRW.KLRWObject.IsGluedMinuscule.hasProjectiveDimensionLT_idemQuotient`, bound
  `B.card + 1`), the bound for the standard modules, and with step 1 the bound for
  `A e_X / A f A e_X`. `Cases.lean`: `E₆ ω₁` and `E₇ ω₇`.

The modules of the induction are quotients `A e_Y / J` by left ideals, as in §10.8; no new type
of module was needed. The module of step 1 belongs to the chosen state of a far class; the far
morphisms in the two directions carry the bound to every state of the class
(`KLRW.hasProjectiveDimensionLT_idemQuotient_of_mul_eq`).

**The same in terms of algebras without red strands.** Add to the Dynkin diagram one vertex
`∞_m` for each red strand, joined to `i` by `⟨h_i, λ_m⟩` edges. The KLRW algebra with these red
strands is the part of the quiver Hecke algebra of the larger diagram with one strand for each
new vertex, divided by the dots on these strands (by comparing the relations: the double
crossing of a black and a red strand is `Q_{∞ i}` at dot zero, and the correction of the braid
relation `i R i` is the divided difference of `Q_{∞ i}`; this is Webster's description, which
I cite from memory). "A black strand may not cross `R_m` to the left" is the cyclotomic
relation for the fundamental weight of `∞_m`. Under this dictionary the sequence above is
Theorem 4.7 of Kang and Kashiwara for the larger diagram, including the states with a black
strand to the left of a red strand. This is my reason to believe the claim. The dictionary is
not in Lean.

**What Tau Ceti has** (github.com/TauCetiProject/TauCeti, read on 2026-12-23; I built and ran
nothing from it). The folder `TauCeti/RepresentationTheory/KLR` has 197 files and 46 700 lines
in the snapshot `main-2026-12-22`: the quiver Hecke algebra by generators and relations for
general polynomials `Q_ij`, its basis theorem, cyclotomic quotients, and in
`KLR/Cyclotomic/Resolution` (26 files) §4.3 of Kang and Kashiwara:

* the two modules `K₁`, `K₀` (cyclotomic relations on a block of `n` out of `n + 1` strands),
  the map `P : K₁ → K₀`, and that its image is the kernel of `K₀ → R^Λ_{n+1}`;
* the map back `Q` with intertwiners, and `Q ∘ P` = a central polynomial that is not a zero
  divisor (Theorem 4.15);
* `K₀` and `K₁` are free over polynomials in the extra dot.

Not there in that snapshot: that `P` is injective, the short exact sequence, and any statement
on projective dimension (I searched the folder for `Injective`, `ker … = ⊥`, `ShortExact`,
`Projective`; the module docstrings say "injectivity of the differential is a separate
assertion"). Nothing there has red strands.

*Versions.* This repository is on Lean 4.35.0 and Mathlib `v4.35.0`. Tau Ceti's tag for that
version (`v4.35.0+patch1`, the same Mathlib commit) has no KLR folder. The folder first appears
in the tag `v4.37.0` (2026-12-16, Lean 4.37.0, a commit of Mathlib `master`), with 11 of the 26
resolution files. The snapshot of 2026-12-22 is on Lean 4.38.0-rc2 and Mathlib `master`.
`AGENTS.md` pins a stable Mathlib release and `lakefile.toml` has no other dependency.

**Two routes for step 2.**

* *(N) In this repository,* in the language of §10.8 (left ideals of `A`), with Tau Ceti's
  files as the model for the order of the lemmas. No new dependency. Parts: P1 and the stages
  A to E above; my first estimate was about 5 200 lines, with step 1 about 5 600, somewhat less
  than `KLRW/Standard/` now (6 950). **Done this way:** P1 and the stages A to E are 4 330
  lines, with step 1 4 710.
* *(T) On top of Tau Ceti.* Needs (a) the toolchain and Mathlib of this repository moved to
  Tau Ceti's pin, which is not a stable release, and a `require` in `lakefile.toml`: your
  decision; (b) the last step upstream, which is not there yet; (c) in this repository: the
  dictionary as an isomorphism (two presentations, bijective on every space of morphisms),
  the standard modules and the modules with free strands as induced modules in Tau Ceti's
  sense, induction products of two blocks with different weights, and the induction. My
  estimate for (c) is 4 000 to 6 000 lines, in a library I do not know and that changes daily.

I recommend (N). (T) needs your decision on (a) and cannot be finished today because of (b). A
by-product of (T), the isomorphism between the team's KLRW algebra and a quiver Hecke algebra of
Tau Ceti, has a value of its own and can be done later without changing (N).

**What the result is.** For every `P` with two red strands and weight zero and every state `X`
whose blocks are minuscule words (every minuscule state is one), `A e_X / A f A e_X` has
projective dimension less than twice the number of strands; in particular for the cup states of
`E₆ ω₁` and `E₇ ω₇`. Not: the minimal resolution, a differential, or linearity. The bound is
not sharp (step 1 adds the number of strands plus one to the bound of the standard modules, and
I did not compare the result with the length of the minimal resolution). Whether
`A e_X / A f A e_X` is the team's `L_λ` is the open identification of §8 (it waits for
`L_lambda` in master).

## 11. Explicit resolutions as iterated cones (2026-12-24)

You asked to pursue the certificate for `E₆` at the scale of a cluster, to push the result of
§10.13 beyond an existence statement, whether there is a presentation that does not list
`2^16` terms for each standard module, and whether the cube is the cube of resolutions of
geometry (the stable envelopes of Aganagic, LePage and Rapčák, with their corrections of higher
order). This section answers these. Its status line is §11.7.

### 11.1 Outcome

* The exact sequences of §10.13 give more than a bound: unfolded, they say that a standard
  module has a projective resolution whose terms are **known in closed form** (§11.2), and
  that a complex with these terms is a resolution as soon as its differential squares to zero,
  is triangular for one explicit order, and has `2^n - 1` prescribed components, each a single
  diagram (§11.3). **No contracting homotopy and no other witness of exactness is needed.**
  The same holds for the cup modules, with the cubes of the 27 (for `E₆`) standard modules
  glued along the complex of standard modules of §10.12 (§11.4).
* **Yes, it is the cube of geometry.** The terms of the cube are, after a reflection of the
  diagrams, exactly the summands of the stable envelope of the reference construction
  (`stable_envelope` of `klrw_project`, ported in `scripts/klrw_brane.py`), and the prescribed
  components are components of its leading differential `δ₀`. In all cases I could run (§11.5)
  the corrected differential of the reference construction has the shape that the Lean
  theorem asks for. So the output of the reference construction *before cancellation* is, in
  these cases, a certificate of the new kind as it stands.
* The differential is **not** the leading differential with signs: corrections occur as soon
  as a label is repeated on one side of a red strand, they are components that are not edges
  of the cube, and their number grows quickly (§11.5). There is no closed formula for them.
  What Lean proves in general is that they exist; what a certificate supplies is their values.
* For `E₆ ω₁` this changes what has to be checked, not the size of the object: the complex has
  `27 · 2^16 = 1 769 472` summands, and I estimate `10^8` components. In Lean the resolution
  exists, with these summands and the leading components (§11.7). Of its other components:
  **one of the 27 cubes is a Lean term with all its components** (§11.9), the resolution of the
  standard module of a weight in the middle, with 65 536 summands and 598 016 components,
  accepted by compiled checks in 1.2 CPU-hours. The connecting maps between the cubes are not
  computed for `E₆`; in small cases they can be built one summand at a time (§11.10).
* **A smaller presentation exists for the cubes** (§11.8): the cube of a state with two blocks
  is the product of the cubes of its blocks, so `2^a + 2^b` vertices carry the data of
  `2^(a+b)`. Lean forms the product from the two small certificates and checks the result
  (`RawCertificate.cubeProduct`); the data of the cube of `E₆` above is two files of 250 KB.
* **The cubes of the blocks can be generated locally** (§11.9), one vertex at a time, as in the
  proof of existence: all blocks of `E₆ ω₁` with up to 13 strands in seconds to minutes.
* **A whole resolution of a cup module from data** (§11.11): a complex given with all its
  components, the cubes and the maps between them, is accepted by one Boolean check
  (`checkCone`) and is then a `ProjectiveResolution` of the cup module
  (`coneCertificateResolution`), again with no witness of exactness. For `sl₄ ω₂` (96
  summands, 451 components) and `D₄ ω₁` (512 summands, 4141 components) this is part of the
  build, with data written by `scripts/klrw_cone.py`.
* **The minimal complex, and its minimality, again with no witness of exactness** (§11.12).
  The cone of cubes is not the minimal resolution. Two matrices `f`, `g` between the minimal
  complex and the cone, checked by one Boolean function (`checkRetraction`), make the minimal
  complex a retract of the cone, hence a `ProjectiveResolution` of the cup module
  (`retractCertificateResolution`). Minimality (`Hom_A(P_•, L)` has zero differential, so
  `Ext^n(L, L)` is `Hom_A(P_n, L)`) follows from the far class of the cup state. In the build
  for `sl₄ ω₂` (100 summands) and `D₄ ω₁` (554 summands, 3770 components), written by
  `scripts/klrw_retract.py`. For `D₄ ω₁` the data is 1.6 MB and the scripts take 2.3 minutes,
  where the witnesses of exactness for the same complex are 12 MB and took 6 minutes; the Lean
  check takes 2.4 CPU-minutes, the same order as a check of the witnesses with today's code.

### 11.2 The cube of a standard module

Let `Y` be a state whose blocks are minuscule words: each block is a red strand followed by
black strands `b₁ … b_m`. For a subset `S` of the black strands let `Y_S` be the state in which
the strands of `S` have moved to the left of their red strand, **in reversed order**, and the
others stay: the block becomes `rev(S) · red · (b₁ … b_m without S)`. The resolution of the
standard module of `Y` has the term `A e_{Y_S}` in degree `|S|`, for every `S`: `2^n` terms for
`n` black strands, `binom(n, i)` in degree `i`. For `E₆ ω₁`, `n = 16`.

This is the short exact sequence of §10.13 used `n` times. The sequence binds one strand: for
the last strand `b` of the last block that is not yet split,

`0 → A e_{Y'} / J' → A e_Y / J_free → A e_Y / J → 0`,

where in `J_free` the strand `b` is free, `Y'` is `Y` with `b` moved to the left of its red
strand, and the first map is right multiplication by the diagram `m` that moves `b` back
(`pullLeftMorph`). A resolution of the right module is the cone of a lift of `m` to resolutions
of the other two. So the resolution is an iterated cone, the strands are bound in the order
"last block first, in a block the last strand first", and the vertices of the cube come in the
order of the binary numbers whose most significant digit belongs to the strand bound first.

In Lean the list is a function, `KLRWObject.cubeStates Y B` (`KLRW/FreeStrand/Cube.lean`): the
states with their degrees, in this order, computed by the recursion; its length is `2^|B|` and
`binom(|B|, i)` entries have degree `i` (`length_cubeStates`, `countP_cubeStates`). So the
`2^16` terms are never part of a certificate, and never written down in a proof: they are the
value of a function, and the induction treats a cube as two cubes of half the size.

### 11.3 What Lean checks: the cone lemma

Let a complex of summands `A e_X` be given (an `IdempotentSumComplex`) with a rank function on
its summands. Call it *triangular* if every nonzero component lowers the rank. An interval of
ranks is then a subquotient complex. `IsResolutionOn T rank lo hi k N` says: the summands with
rank in `[lo, hi)` have degree at least `k`, the subquotient is exact above degree `k`, and its
boundaries of degree `k` are the tuples in `N`.

**Cone lemma.** If `[lo, mid)` is a resolution with lowest degree `k`, `[mid, hi)` is a
resolution with lowest degree `k + 1`, and the components from the lowest degree of the upper
interval to the lowest degree of the lower one are injective on homology, then `[lo, hi)` is a
resolution, and its boundaries of degree `k` are those of `[lo, mid)` plus the image of these
components.

The hypothesis about injectivity is a statement about modules, not about the complex: for the
cube it is the injectivity of the short exact sequence
(`mem_cyclotomicIdeal_of_mul_pullLeftMorph_mem`), which is proved once for all states. So for a
complex with the summands of `cubeStates` (`IsCubeShape`) Lean needs:

1. `d ∘ d = 0`: it is part of the structure, a certificate proves it by computation;
2. triangular for the order of the cube;
3. the lowest component of each of the `2^n - 1` cones is the diagram `m` of its sequence
   (`HasCubeMaps`): from the vertex whose least significant digit `1` is at the strand `b`, to
   the same vertex with that digit `0`.

Every other component is free. They are the lifts, and the corrections of the lifts.

**Existence.** The same lemma, with the lift constructed by exactness (degree by degree, by
choice), shows that such a differential exists on the summands of `cubeStates`, for every state
whose blocks are minuscule words and all unit parameters. This is the explicit form of the
resolution that can be proved without computing: terms and leading components are explicit, the
rest exists.

### 11.4 The cup modules

For two red strands and weight zero the complex of standard modules
`… → Δ^(2) → Δ^(1) → Δ^(0) → L → 0` is exact (§10.12). Its degree is the number of black
strands to the right of the last red strand, and the component from the class of `Y` to the
class of `Y₂` is right multiplication by `moveElt θ Y Y₂`. The resolution of the cup modules is
the iterated cone of the cubes along this complex, from the top: the cubes of the classes of
degree `≥ n` form a resolution `G_n` of `Δ^(n)` modulo the image of `Δ^(n+1)`, and `G_n` is the
cone of a map from `G_(n+1)` to the sum of the cubes of degree `n`, whose lowest components are
the `moveElt`. The injectivity that the cone lemma needs is the exactness of the complex of
standard modules. So the summand of the vertex `S` of the cube of the class of `Y` sits in
degree `degree(Y) + |S|`, the lowest components between cubes are the `moveElt`, components
between cubes of the same degree are zero, and everything else is free. The length is at most
twice the number of black strands (`32` for `E₆ ω₁`, `54` for `E₇ ω₇`).

For `E₆ ω₁`: 27 classes, `27 · 2^16 = 1 769 472` summands.

In Lean (`KLRW/FreeStrand/StandardCone.lean`, `KLRW/FreeStrand/CupResolution.lean`): a complex
of this shape is an `IsStandardCone`; soundness is `IsStandardCone.projectiveResolution` (and
`IsStandardDecomposition.isStandardCone_of_hasCubeMaps`, which takes the cubes by their leading
maps); the list of the summands is `cupStates P`, with `card_deg_blankComplex_cupStates` for
their number in each degree; existence is `exists_projectiveResolution_cupModules`. The module
that is resolved is the product of the cup modules `A e_i / A f A e_i` over all classes `i`.
Only the classes of degree zero have a cup module that is not zero; when there is one such
class, `IsStandardCone.projectiveResolutionOfUnique` is the resolution of its cup module.

### 11.5 The comparison with the reference construction

`scripts/study/cube_envelope.py` builds the stable envelopes and the cones of
`scripts/klrw_brane.py` (the port of `standard_ebranes` of `klrw_project`) and tests them
against §11.3 and §11.4.

*The terms.* The stable envelope of a weight with the sequences `left`, `right` has the vertex
`rev(left|₀) · L · left|₁ · right|₀ · R · rev(right|₁)` for `ind ∈ {0,1}^n`, in degree `|ind|`.
Reflect the diagrams (the first strand becomes the last, the two red strands change places):
this is `Y_S` of §11.2 for the state `R · rev(right) · L · left` and `S = {ind = 1}`. So the
cube of the standard module of the class with `|left|` strands to the right of the last red
strand is the mirror image of the stable envelope of that weight, vertex by vertex, and the
shift by `|left|` in the iterated cone of the reference construction is the degree in the
complex of standard modules. The reflection is an isomorphism onto the algebra with the red
labels exchanged and the parameter `r` replaced by `-r`: a diagram gets the sign `(-1)^n` for
its `n` crossings of two black strands of equal colour. Checked: with this sign the reflected
complex of `sl₃ ω₁`, `sl₄ ω₂` and `D₄ ω₁` squares to zero in the reflected algebra, and without
it it does not (229 of the entries of `d²` for `sl₄`); and Lean accepts the six reflected cubes
of `sl₄ ω₂` (`RawCertificate.check`), whose summands are `cubeStates` of their base states, in
order (§11.7). The Lean case `E₆ ω₁` corresponds to the reference case `E₆ ω₆`.

*The differential.* For each case, all stable envelopes with their corrections, and all cones:

| case | black strands | envelopes | edges of a cube | components that are not edges, per envelope | correction rounds | components of a connecting map |
| --- | --- | --- | --- | --- | --- | --- |
| `sl₃ ω₁` | 2 | 3 | 4 | 0 | 0 | 5, 7 |
| `sl₄ ω₂` | 4 | 6 | 32 | 0 (4 envelopes), 4 (2) | 0–2 | 33–75 |
| `sl₅ ω₂` | 6 | 10 | 192 | 0 (4), 16 (4), 36 (2) | 0–6 | 178–624 |
| `D₄ ω₁` | 6 | 8 | 192 | 0 (4), 16 (2), 32 (2) | 0–3 | 211–503 |
| `sl₆ ω₃`, envelopes only | 9 | 20 | 2304 | 128 (8), 288 (8), 472 (2), 928 (2) | 2–13 | not computed |

In every envelope and every cone of the table:

* the corrected differential is triangular for the order of §11.2;
* no edge of the cube is corrected; in particular the `2^n - 1` lowest components of the cones
  are single diagrams with a sign, as §11.3 asks (the signs are the Koszul signs of the
  reference construction; they can be moved into the basis, because these components form a
  spanning tree of the cube);
* all corrections are components between vertices that are not joined by an edge;
* a connecting map has no component into an envelope of the same height, and its components
  from the lowest vertex of the new envelope into the envelopes one step lower go to their
  lowest vertices and are single diagrams with a sign, as §11.4 asks.

So in these cases the reference construction, before it cancels anything, produces exactly a
complex that the cone lemma accepts, and the Lean theorem explains why it is a resolution: it
is the iterated cone of the sequences that bind one strand. Two cautions. The reference
construction builds the cones over the weights from the bottom, one weight at a time, and Lean
from the top, one degree at a time; the result has the same shape, the intermediate complexes
do not. And nothing forces a solver to produce a triangular differential with uncorrected
edges; it happened in every case above. A generator should impose it (the existence theorem
says that a solution of this shape exists).

*How many corrections.* An envelope whose two sides have distinct labels has none. With a label
twice on one side there are 16 for 6 strands; `sl₆ ω₃`, where `3` occurs three times, has up to
928 on 2304 edges, after 13 rounds (all 20 envelopes computed, 11 minutes). The connecting maps
have about twice as many components as a cube has edges. For `E₆ ω₁` (labels up to four times,
16 strands) I have no measurement: a cube has `16 · 2^15 = 524 288` edges, so the 27 cubes have
`1.4 · 10^7` edges, and with corrections and connecting maps of the proportions above I expect
`5 · 10^7` to `2 · 10^8` components.

### 11.6 What this means for `E₆ ω₁`, and for a smaller presentation

*The certificate.* A certificate of `E₆ ω₁` is now: the differential of a complex on the
summands of §11.4, nothing else. Lean computes the summands, checks the shape (cheap: zero
tests and comparisons of single diagrams) and `d ∘ d = 0` (the cost). The witness-based plan of
§5.1 needed, in addition, a contracting homotopy for each of the `4.6 · 10^11` states or
families of states; that part, which made §5.1 "not a realistic plan", is gone. The complex is
not minimal. For the minimal complex one adds a chain map to it and one back whose composite is
the identity (then the minimal complex is a resolution too); this is again a check of
equalities only. I have not formalized this last step.

*Cost.* `d ∘ d = 0` on `10^8` components is `10^9` to `10^10` products of elements with 18
strands. Measured with the reference normalizer in Python (not Lean's checker), on rows of
cubes of `E₆ ω₁`: a product of two components takes 0.1 to 0.4 ms, and a row of `d ∘ d` of a
cube 0.02 to 0.1 s (§11.8). At this rate `10^9` to `10^10` products are `10^2` to `10^3`
CPU-hours, a cluster job of moderate size; my earlier guess of `10^3` to `10^5` CPU-hours was
too high for the products. It is an extrapolation in one respect: the components between the
cubes are longer words than those inside a cube, and I have not measured them at 18 strands.
The size of the data (`10^8` components, 10 to 20 GB in the present format) is now the
larger obstacle for Lean than the arithmetic.

*Producing it.* This is the open part. The reference construction has never been run for `E₆`
(§3). The cone structure suggests a different generator, with local linear algebra only: the
proof of existence is an algorithm. To add the components of a cone one solves, for one summand
at a time and one degree at a time, a linear system `∂ F = r` in the complex below, which has a
solution because that complex is exact; all summands of one degree are independent, so the work
is parallel, and it is integral for parameters `±1` because the Lean theorem holds over `ℤ`. It
needs a compiled implementation of the algebra at 18 strands. Nothing of this is written.

*A smaller presentation.* What is achieved: the terms are a function, not data; and of the
differential only the part that is not the leading differential needs to be data, if the
leading differential is generated from its formula (minimal diagram with its sign on each edge
of the cube; not done, the certificate format of today stores every component). An envelope
with distinct labels on each side has no corrections in the cases I ran, so its differential
would be a formula; I have not proved this. The cube of a state with two blocks is the product
of the cubes of its blocks: §11.8. The connecting maps between the cubes are the larger part of
the data in the small cases, and I see no formula for them.

### 11.7 Status

In the build (all verified by me: read, full build, `#print axioms`). The statements of the
first table use no axioms beyond the three standard ones, and hold for every simply-laced
type, every commutative ring and all unit parameters:

| statement | declaration | file |
| --- | --- | --- |
| the list of the states of a cube; `2^n` entries, `binom(n, i)` of degree `i` | `KLRWObject.cubeStates`, `length_cubeStates`, `countP_cubeStates` | `KLRW/FreeStrand/Cube.lean` |
| the cone lemma, direct sums, the resolution of `A e_X / I` | `IsResolutionOn.cone`, `IsResolutionOn.directSum`, `isResolutionOn_iInf_comap_rankProj`, `idemQuotientResolution` | `KLRW/Exactness/ConeResolution.lean`, `DirectSumResolution.lean` |
| the components of a cone exist (lifting) | `exists_isResolutionOn_cone` | `KLRW/Exactness/ConeExtension.lean` |
| **cube, soundness**: triangular, shape and leading maps of the cube ⟹ resolution of the standard module | `HasCubeMaps.isResolutionOn`, `standardModuleResolution` | `KLRW/FreeStrand/CubeResolution.lean` |
| **cube, existence**: the cube of every state whose blocks are minuscule words carries such a differential | `exists_projectiveResolution_standardModule` | `KLRW/FreeStrand/CubeExistence.lean` |
| the complex of standard modules, degree by degree: exact in every positive degree, and in degree zero with the augmentation | `map_standardDifferential_standardDegreePart_add_two`, `map_standardDifferential_standardDegreePart_one` | `KLRW/Standard/GradedExact.lean` |
| **cup modules, soundness**: cubes glued along the complex of standard modules ⟹ resolution of the cup modules | `IsStandardCone.projectiveResolution`, `IsStandardDecomposition.isStandardCone_of_hasCubeMaps` | `KLRW/FreeStrand/StandardCone.lean`, `CupResolution.lean` |
| **cup modules, existence**: the summands `cupStates P` carry such a differential | `exists_projectiveResolution_cupModules`, `card_deg_blankComplex_cupStates` | `KLRW/FreeStrand/CupResolution.lean` |
| two minuscule states of one structure are equivalent by far crossings; so the cone of cubes resolves **the** cup module of every minuscule state | `KLRWObject.IsMinuscule.isFarReachable`, `KLRWObject.IsMinuscule.exists_projectiveResolution_cupModule` | `KLRW/Minuscule/FarUnique.lean`, `KLRW/FreeStrand/CupResolution.lean` |
| `E₆ ω₁`, `E₇ ω₇`: the cup module of the cup state | `E6Omega1Presentation.exists_projectiveResolution_cupModule_cupObject`, `E7Omega7.exists_projectiveResolution_cupModule_cupObject` | `KLRW/FreeStrand/Cases.lean` |
| `E₆ ω₁`, `E₇ ω₇`: the standard module of the cup state (`2^16`, `2^27` summands), and the cup modules | `exists_projectiveResolution_standardModule_cupObject`, `exists_projectiveResolution_cupModules_structureE6`, `…_structureE7` | `KLRW/FreeStrand/Cases.lean` |

"Explicit" means here: the summands are the value of a function (computable for a cube; for
the cup modules it runs over the far classes, whose representatives are chosen), and the
leading components are named diagrams. The other components exist by the lifting lemma, that
is, by choice. For a concrete case they come from a certificate:

| statement | declaration | file |
| --- | --- | --- |
| the check that a certificate is a cube, and its soundness | `checkCube`, `cubeCertificateResolution` | `KLRW/Certificate/Cube.lean`, `CubeSoundness.lean` |
| `sl₄ ω₂`, parameters `1` over `ℤ`: the six standard modules, each a term `ProjectiveResolution (standardModule θ Y)` whose differential is all data (16 summands; 36, 32, 32, 32, 32, 36 components) | `Sl4Omega2Cubes.CubeN.resolution`, `N = 0, …, 5` | `KLRW/Certificate/Cases/Sl4Omega2Cubes.lean` |

| the product of two cube certificates (a construction; the checks above are applied to the result) | `RawCertificate.cubeProduct` | `KLRW/Certificate/CubeProduct.lean` |
| `sl₄ ω₂` again: the four states with two blocks, each resolution from the cubes of the two blocks (2 to 8 summands each) | `Sl4Omega2CubeProducts.WeightN.resolution`, `resolution_complex` | `KLRW/Certificate/Cases/Sl4Omega2CubeProducts.lean` |
| **`E₆ ω₁`, the standard module of the state `W1 V1 V3 V4 V5 V6 V2 V4 V5 W6 V6 V5 V4 V2 V3 V1 V4 V3`** (weight 13 of 27): a term `ProjectiveResolution (standardModule θ Y)` with 65 536 summands and 598 016 components, from two cubes of 256 summands; not in the default build | `E6Omega1Cube13.resolution`, `resolution_complex` | archive `data/e6_omega1_cube13.tar.xz` (§11.9) |
| the check that a certificate is a cone of cubes over named states, and its soundness (§11.11) | `checkCone`, `isNamedCone_of_checkCone`, `coneCertificateResolution` | `KLRW/Certificate/Cone.lean`, `ConeSoundness.lean` |
| **`sl₄ ω₂`, the cup module**: a term `ProjectiveResolution` whose complex is the cone of the six cubes, 96 summands and 451 components, all data, no witness of exactness | `Sl4Omega2Cone.resolution`, `resolution_complex` | `KLRW/Certificate/Cases/Sl4Omega2Cone.lean` |
| **`D₄ ω₁`, the cup module**: the same with eight cubes, 512 summands and 4141 components; module and data written by `scripts/klrw_cone.py --case` | `D4Omega1Cone.resolution`, `resolution_complex` | `KLRW/Certificate/Cases/D4Omega1Cone.lean` |
| a retract of a projective resolution, compatible with the augmentation, is a projective resolution (any category with a zero object; no KLRW content) | `ProjectiveResolution.ofRetract` | `KLRW/ForMathlib/ProjectiveResolutionRetract.lean` |
| chain maps of complexes of projective left modules from matrices; the retract of a resolution (§11.12) | `IsLeftChainMap`, `leftChainMap`, `leftRetractResolution` | `KLRW/Exactness/LeftChainMap.lean` |
| the check that the complex of a certificate is a retract of the complex of another one, its soundness, and the reader of the two matrices | `checkRetraction`, `isLeftChainMap_of_checkChainMap`, `retractCertificateResolution`, `klrw_retraction` | `KLRW/Certificate/Retract.lean`, `RetractSoundness.lean`, `RetractCommand.lean` |
| minimality at a minuscule state from its far class, with no witness of exactness: `Hom_A(P_•, L)` has zero differential, `Ext^n(L, L)` is `Hom_A(P_n, L)` | `KLRWObject.IsMinuscule.leftChainComplex_d_comp_eq_zero`, `RawCertificate.d_comp_eq_zero_of_isMinuscule`, `RawCertificate.extMk_bijective_of_isMinuscule` | `KLRW/Minuscule/Minimal.lean`, `KLRW/Certificate/MinimalFarClass.lean` |
| **`sl₄ ω₂`, the minimal complex** (100 summands, 435 components): a projective resolution of the cup module, as a retract of the cone of cubes; minimal | `Sl4Omega2Retract.resolution`, `resolution_complex`, `resolution_d_comp_eq_zero`, `resolution_extMk_bijective` | `KLRW/Certificate/Cases/Sl4Omega2Retract.lean` |
| **`D₄ ω₁`, the minimal complex** (554 summands, 3770 components): the same; module and data written by `scripts/klrw_retract.py --case` | `D4Omega1Retract.resolution`, `resolution_complex`, `resolution_d_comp_eq_zero`, `resolution_extMk_bijective` | `KLRW/Certificate/Cases/D4Omega1Retract.lean` |

The checks of these cases are compiled evaluations (`native_decide`); the soundness theorems are
not. The data is written by `scripts/klrw_cube.py`: the reflected stable envelope with its
corrections, in the order of the cone, with leading coefficients `1`; with `--blocks` or
`--case`, the cubes of the two blocks. Signs and directions of the words matched Lean's
`pullLeftMorph` without a change.

Open, in the order in which I would do them:

1. **The cubes of the other 26 weights of `E₆`**. For 20 of them both blocks have at most 13
   strands: generate (§11.9) and check, 1 to 3 CPU-hours each by my estimate; this is a matter
   of running what exists. The other 6 have a block of 14 to 16 strands, where the corrections
   have dots and coefficients `±2` and the generator in its present form is too slow (§11.9):
   these need a faster solver first (now there: §11.14).
2. **Representatives** (done, §11.11). A certificate for the cup modules names its states;
   the soundness theorem holds for every system of named representatives that passes a
   completeness test, and a cone of cubes given as data is accepted as a resolution of the
   cup module (`coneCertificateResolution`; `sl₄ ω₂` and `D₄ ω₁` in the build).
3. **The connecting maps for `E₆`**: the components between the cubes. The local method (one
   small linear system for each summand) works in the cases up to 8 strands (§11.10), with a
   choice of the solution that keeps the coefficients small. I know no special form of these
   components, so the generator has to solve; at 18 strands it is not written, and by a rough
   extrapolation both it and the Lean check are of the order of 10^3 CPU-hours.
4. **The minimal complex** (done for the cases up to 8 strands, §11.12): a chain map to the
   cone complex and one back with composite the identity; the minimal complex is then a
   resolution, and it is minimal by the far class of the cup state. For `E₆` it needs the cone
   first (items 1 and 3).
5. **The product as a theorem**: that the product of two cubes is a complex follows from the
   two factors (diagrams on disjoint strands commute, and a relation stays a relation when
   strands are added at the side). With it Lean would check `2 · 256` rows for the cube of
   `E₆` above in place of `65 536`. It needs the map of KLRW algebras that adds idle strands;
   not started, and not needed for correctness.

### 11.8 The cube of two blocks is a product

A vertex of the stable envelope of the sequences `left`, `right` is
`rev(left|0) L (left|1) (right|0) R rev(right|1)`: the strands of `left` stay to the left of
those of `right`. So the corrections can be computed for `left` alone (with `L`) and for
`right` alone (with `R`), on `2^|left|` and `2^|right|` vertices, and

    d(S_L, S_R) = (-1)^|S_R| · d_L(S_L) ⊗ 1 + 1 ⊗ d_R(S_R)

is a differential on the `2^(|left| + |right|)` vertices: diagrams on disjoint strands commute,
and a relation between diagrams stays a relation when strands are added at the side. It is
triangular for the order of the cone and has the leading maps of the cube, so by the theorem
of §11.3 it is a resolution of the standard module. `scripts/study/cube_product.py` builds it
and checks `d ∘ d = 0` with the reference normalizer:

| Case | weights | all rows of `d ∘ d` zero | components equal to the envelope corrected as a whole |
| --- | --- | --- | --- |
| `sl₄ ω₂` | 6 | yes | yes (32 or 36) |
| `sl₅ ω₂` | 10 | yes | yes (192, 208 or 228) |
| `D₄ ω₁` | 8 | yes | yes (192, 208 or 224) |
| `sl₆ ω₃` | 20 | yes | yes (2432, 2592, 2776, 3232; compared with §11.5) |
| `E₆ ω₁`, weight 13 of 27 (blocks `13456245`, `31423456`) | 1 | 400 rows of 65 536, sampled | not computed as a whole |

For `sl₆ ω₃` all 20 products take 3 minutes, of which 160 s are the two cubes with one block of
9 strands; the envelopes corrected as a whole took 11 minutes.

**The first cube of `E₆`.** For the weight in the middle the two blocks have 8 strands. Their
cubes have 256 vertices and 1168 components each (1024 edges and 144 corrections), computed in
5 s. The product has 65 536 vertices and 598 016 components, of which 524 288 are edges. It is
the differential of a projective resolution of that standard module of `E₆` (by the argument
above and the Lean theorem of §11.3; Lean has not read this data).

What this gives for `E₆`: the 27 cubes need the cubes of the blocks of 27 pairs of words, of
lengths `h` and `16 - h` for the weights of depth `h`; together `279 006` vertices instead of
`1 769 472`. It does not make the two largest cubes smaller (one block of 16 strands), and it
says nothing about the connecting maps.

What limits the reference construction as a generator: its correction step solves one linear
system over all pairs of vertices. One block took 0.7 s with 7 strands, 8 s with 8 and 80 s
with 9 (`sl₆ ω₃`); the blocks of `E₆` with 8 strands took 2.7 s each. At this growth a block of
12 strands is out of reach, and 20 of the 27 weights of `E₆` have a block of more than 9
strands. The generator of §11.9 replaces the global system by one small system for each vertex.

**In Lean** the product is a construction, not a theorem: `RawCertificate.cubeProduct hi lo
states` (`KLRW/Certificate/CubeProduct.lean`) lists the summands `(i, j)` in the order of
`cubeStates` and the components `(-1)^(deg j) · d_hi ⊗ 1` and `1 ⊗ d_lo`, with the generators of
the factors unchanged and the words starting at the states of the product. The checks of §11.7
(`RawCertificate.check`, `checkCube`) are then applied to the product itself, so nothing is
assumed about the factors and no new proof of soundness is needed. The price is that Lean
checks all rows of the product; the gain is the size of the data. A theorem that the product
of two complexes is a complex would remove that price (item 5 of §11.7).

### 11.9 The cubes of the blocks, one vertex at a time; the first cube of `E₆` in Lean

*The generator* (`scripts/klrw_block_cube.py`). The cube of one block is built by the recursion
of the cone, as in the Lean proof of existence (`KLRW.exists_hasCubeMaps`): the cube of a word
is the cone of a map `F` between two copies of the cube of the word with one strand less, and
`F` is found one vertex at a time, in the order of the degree, from `d F + F d = 0`. For a
vertex this is a linear system over `ℤ` with a few unknowns. A component only depends on the
strands that are not idle, so the table of `F` for a word serves every longer word that ends
(or, for the other block, begins) with it; the tables are the whole differential.

*The form of the corrections.* In every block cube I looked at, each component that is not an
edge of the cube is `+1` or `-1` times **one diagram without dots**: the reduced diagram of a
matching of the strands in which strands of one colour change places, up to 13 strands. The
script tries forms of increasing width, and stops with an error if all fail:

1. *swaps*: pairs of strands of one colour, one bound at the source and the other at the
   target, change places. Enough for all blocks of `E₆ ω₁` with up to 13 strands. For the
   blocks of `sl₄ ω₂` and `sl₅ ω₂` and the blocks of `E₆` with 8 strands the result has as
   many components as the reference construction gives. From 10 strands on, the two strands
   of a swap need not be consecutive among those of their colour;
2. *all matchings* of the strands of the colours that change. Found by the third stage at the
   first block of 14 strands (`42543165423456`, four strands of colour 4): three strands of
   one colour change places cyclically, one bound at the source only, one bound at both ends,
   one unbound at both ends;
3. *basis elements without dots* of the right degree, to the vertices near the defect;
4. *basis elements with exactly one dot*, added to those of the stages before;
5. all basis elements of the right degree: at 14 strands more than 73 000 unknowns for one
   vertex, which the integer solver of the scripts (a full echelon form in Python) does not
   finish.

The stages 1 to 4 are tried for each of four sets of target vertices of increasing size,
then stage 5.

**At 14 strands the simple form fails.** In the block `42543165423456` the first 8250 or so
of the 16 384 vertices are solved by swaps (137 s). The next vertex (`1100000100000`, the new
strand not bound) has no solution by swaps, by matchings or by diagrams without dots, on
any of the four sets of targets. With one dot it has one, on the smallest set of targets: 17
components, with the coefficients `±1` and `±2`, one of them a diagram with a dot. This one
vertex took 11 minutes; the run then reached its limit of 25 minutes before the next 250
vertices were done, so I do not know how many vertices of this kind the block has. So the
corrections have a local description up to 13 strands, as an observation and not as a formula
with a proof, and at 14 strands dots and coefficients other than `±1` enter. Nothing depends
on the form: Lean checks the result. But the generator in its present form (Python, one dense
integer system for each vertex) is too slow for the blocks of 14 to 16 strands; these need a
sparse solver in a compiled language, or the full construction of the reference code at that
size. (Done since: the compiled generator of §11.13 with the triangular lifting of §11.14
computes all blocks up to 16 strands in minutes.)

*Results for `E₆ ω₁`* (one core; the time is for the new vertices of a block, since the tables
are shared; 300 random rows of `d ∘ d` were tested for each block and are zero; no vertex
of a block with up to 13 strands needed a stage after the first):

| strands | blocks | vertices | components | of which not edges | time for one block |
| --- | --- | --- | --- | --- | --- |
| 1 to 5 | 14 | 2 to 32 | 1 to 80 | 0 | under 0.1 s |
| 6 | 4 | 64 | 192 or 208 | 0 or 16 | under 0.1 s |
| 7 | 4 | 128 | 480 or 512 | 32 or 64 | 0.1 s |
| 8 | 6 | 256 | 1152 to 1216 | 128 to 192 | 0.2 s |
| 9 | 4 | 512 | 2688 or 2736 | 384 or 432 | 0.3 to 0.5 s |
| 10 | 4 | 1024 | 6240 or 6992 | 1120 or 1872 | 1.5 to 3.1 s |
| 11 | 4 | 2048 | 15 664 or 16 048 | 4400 or 4784 | 6 to 10 s |
| 12 | 4 | 4096 | 35 488 or 38 288 | 10 912 or 13 712 | 19 to 41 s |
| 13 | 2 | 8192 | 86 376 | 33 128 | 80 to 126 s |
| 14 | 2 | 16 384 | not finished | | (more than 8250 vertices of one block in 137 s, all by swaps; then a vertex that needs a dot, 11 minutes; see above) |

The blocks of 15 and 16 strands (one for each side and length; the cup state itself has a
block of 16) are not computed by this script; §11.14 has them. With blocks of up to 13 strands,
the cubes of 21 of the 27 weights can be written.

*The first cube of `E₆` in Lean.* For the weight 13 of 27 (in the middle; both blocks have 8
strands) `scripts/klrw_cube.py --case E6Omega1Cube13` writes the two block cubes (256 summands
and 1168 components each, 250 KB each) and a tree of Lean modules: the case file with the two
certificates, the state and the product; 16 modules that check 4096 rows of `d ∘ d = 0` each;
and a module `Resolution` with the checks of the summands, of the components and of the cube
(`checkCube`) and the conclusion

    E6Omega1Cube13.resolution :
      ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ structureE6) (standardModule θ₁ base))

where `base` is the state `W1 V1 V3 V4 V5 V6 V2 V4 V5 W6 V6 V5 V4 V2 V3 V1 V4 V3` and `θ₁` are
the parameters `1` over `ℤ`, with `resolution.complex` equal to the complex of the product by
`rfl`. Built on 2026-12-24 with `lakefile.compiled.toml` (three row modules at a time, 3.4 GB
resident each), no `sorry`:

| part | time |
| --- | --- |
| the two block certificates (`klrw_certificate`), 256 summands at 18 strands | under 1 s each |
| forming the product, 65 536 summands and 598 016 components | 15 s when interpreted |
| 16 modules of 4096 rows of `d ∘ d = 0` | 170 to 383 s each, 66 CPU-minutes in all |
| `Resolution`: summands, components, shape and leading maps of the cube | 305 s |
| all | 31 minutes on 4 cores, 74 CPU-minutes (with the rebuild of the compiled library) |

The axioms of `resolution` are `propext`, `Classical.choice`, `Quot.sound` and 20 axioms of
`native_decide` (16 for the rows, and `length_summands`, `check_summands`, `check_components`,
`check_cube`). A row costs 40 to 90 ms; about 10 ms of that is reading the list of components,
the rest is the normal forms of the products at 18 strands. The case is the archive
`data/e6_omega1_cube13.tar.xz` (24 KB), which `scripts/klrw_check_archive.py` accepts; it is
not part of the default build, where the checks would be interpreted.

*What this is and is not.* It is the complete, explicit projective resolution of **one standard
module** of `E₆ ω₁`, of length 16, as a Lean term: every one of its 598 016 components is data
that Lean has checked. It is one of the 27 cubes of the cone of §11.4. It is not the resolution
of the cup module: for that the other 26 cubes (the same procedure; I estimate 1 to 3
CPU-hours each, more for the cubes with a long block, which have 11 to 12 components for each
summand in place of 9) and the connecting maps between the cubes are needed, and the soundness
theorem for named representatives (§11.7, items 1 to 3). And it is not minimal.

### 11.10 The maps between the cubes, one summand at a time (tested up to 8 strands)

The cone of cubes needs, besides the cubes, the components from each cube to the cubes below
it. The reference construction finds them for one cube at a time as the generator of an `Ext`
group, by one linear system over all pairs of summands; that is what limits it (a minute for
`sl₅ ω₂`, out of reach at 18 strands). `scripts/study/local_cone.py` builds them locally
instead, in the convention of the reference construction (the mirror image of Lean's). The
cone of a map `f` from a cube to the complex built so far is a complex when, for every summand
`a` of the cube,

    f(a) ; d = Σ d(a, a') ; f(a')        (over the components a → a' of the cube).

With `f` known on the summands below `a`, this is one linear system for `f(a)`, and its right
side is a cycle of a complex that is exact in positive degrees, so it has a solution. The
unknowns are the basis elements from `a` to those summands that have a component into the
support of the right side. Results (every cone was checked to square to zero; the seed, `f` on
the one summand of the lowest degree of each cube, was taken from the global solution):

| case | summands | components between cubes: local | global | time: local | global | coefficients, local |
| --- | --- | --- | --- | --- | --- | --- |
| `sl₃ ω₁` | 12 | 12 | 12 | 0 s | 0 s | all 1 |
| `sl₄ ω₂` | 96 | 252 | 259 | 0 s | 0.2 s | all 1 |
| `sl₅ ω₂` | 640 | 4145 | 4164 | 2.5 s | 58 s | 1 (5202 times), 2 (96 times) |
| `D₄ ω₁` | 512 | 3059 | 3286 | 1.9 s | 43 s | 1 (3576), 2 (94), 3 (5) |

(The "global" numbers are for the maps into the complex built locally, so that the two columns
answer the same question.) What I learned:

* **The systems are local.** In all cases but 28 of about 1100 the first set of unknowns was
  enough, and the largest system had 203 unknowns.
* **The choice of the solution matters.** The solution is not unique (it can be changed by a
  homotopy), and later summands inherit the choice. With the solution as the solver returns
  it, `sl₅ ω₂` gets coefficients up to 14 and a fifth more components. The table is for a
  solution made small with the kernel of the system; then the local maps are as small as the
  global maps into the same complex (3059 against 3286 for `D₄ ω₁`). The complex that the
  global maps alone build is smaller still: 2809 components for `D₄ ω₁`.
* **No special form.** Unlike the components inside a cube (§11.9), these have dots and sums
  of several diagrams, and they reach cubes two and more steps below (in `D₄ ω₁`, for the
  complex that `scripts/klrw_brane.py` builds with the global maps alone: 1360 components one
  step below, 868 two, 499 three, 67 four, 15 five, in all 2809; no script prints this split).
  These are the higher corrections of the iterated cone.

Not done, and what a generator for `E₆` needs: the seed from the explicit leading maps in place
of the global solution; the unknowns of a pair of summands without a pass over all matchings
of the strands (6912 for `E₆`), or tables shared between summands as for the block cubes, if
the components allow it; compiled code. A rough extrapolation, not a measurement: the density
grows with the case (2.6, 6.0, 6.5 components between cubes for each summand in the three
larger cases), so for `E₆` I expect of the order of `10^8` components, a generation of the
order of `10^3` CPU-hours in Python, and a Lean check of the same order, since a row of
`d ∘ d = 0` costs in proportion to the square of the number of components of a summand (45 to
90 ms with 9 components, in the cube of §11.9).

### 11.11 A cone of cubes given as data is a resolution (2026-12-24; `sl₄ ω₂`, `D₄ ω₁` in the build)

One Boolean check accepts a complex with **all** its components (the cubes and the maps between
them) and gives a term whose complex is the complex of the data, with no witness of exactness:

    KLRW.Certificate.coneCertificateResolution hw hr ht hu hcert h k₀ hk₀ :
      ProjectiveResolution (the submodule of A / A f A generated by the class of e_{Ys[k₀]})
    coneCertificateResolution_complex :
      (…).complex = leftChainComplex (cert.toIdempotentSumComplexOfCheck θ P hcert)      -- rfl

Here `P` has two red strands and weight zero (`hw`), the parameters are units, the certificate
passes `RawCertificate.check` (`hcert`: the idempotents, and `d ∘ d = 0`) and `checkCone θ P
cert Ys` (`h`) for a list `Ys` of named states, and `Ys[k₀]` ends with a red strand (`hk₀`).
The theorem behind it was there (`KLRW.IsStandardCone.projectiveResolutionOfUnique`), but for
the states that Lean chooses in each far class (`KLRW.BlockRep`, by `Quotient.out`); data must
name its states.

*The layout of a certificate.* The summands are the cubes of the named states, one after the
other in the order of the list: the block of `Ys[k]` starts at `coneOffset Ys k`, has the
`2^b` states of `Ys[k].cubeStates Ys[k].blackCrossings`, and its degrees are those of the cube
raised by the number of black strands after the last red strand of `Ys[k]`.

*The six tests of `checkCone`* (`KLRW/Certificate/Cone.lean`). Each has its own soundness
statement in `KLRW/Certificate/ConeSoundness.lean`, and `isNamedCone_of_checks` takes the six
results as separate hypotheses, so that a large case can evaluate them in separate modules:

| test | what is computed | what it gives |
| --- | --- | --- |
| `checkNamedStates Ys` | the blocks of every named state are minuscule words; the contents of their last blocks are pairwise different; the empty content is named; a named content with one more label of pairing `1` is a named content | every far class of states whose blocks are minuscule words contains exactly one named state |
| `checkConeShape` | the states and degrees of the summands are `coneStates Ys`; the idempotents straighten to identities | `IsCubeShape` for every block |
| `checkTriangular` | every component goes to a summand with a smaller index | `IsTriangular` |
| `checkConeMaps` | `checkCubeMaps` for every block: the leading entries straighten to the diagrams `pushRightWord` | `HasCubeMaps` for every block, so every block resolves its standard module |
| `checkConeOrder` | the degrees of the named states increase weakly; no component joins two different blocks of the same degree | the blocks of one degree are a direct sum |
| `checkConeMoves` | for named states of consecutive degrees, the entry between the first summands of their blocks straightens to the reflection of `moveRawElt` | these components are the elements `moveElt` of the complex of standard modules |

*The pieces of the proof*, about 2500 lines of Lean in eight files:

1. *Change of objects* (`KLRW/Exactness/ChangeOfObjects.lean`: `KLRW.withObjects`,
   `KLRW.isResolutionOn_withObjects_iff`, `KLRW.exists_leftD_eq_of_withObjects`): replacing the
   object of every summand by an isomorphic one gives an isomorphic complex of left modules,
   and `IsResolutionOn` and the exactness transfer.
2. *Far classes by contents* (`KLRW/Standard/BlockFarClass.lean`): two states whose blocks are
   minuscule words are in one far class if and only if they have the same number of strands
   of each label in each block (`KLRW.KLRWObject.blockCount`,
   `…IsBlockMinuscule.isFarReachable_iff_blockCount_eq`), the version for blocks of
   `KLRW.KLRWObject.IsMinuscule.isFarReachable`; with two red strands the last block decides.
3. *Named states* (`KLRW/Standard/NamedStates.lean`): the pairing of a strand with the weight
   to its left is a function of the content of the block so far
   (`blockPairingBefore_eq_contentPairing`), so a state whose blocks are minuscule words has
   a named content after each of its strands, by induction
   (`exists_isFarReachable_of_checkNamedStates`).
4. *Cones over named states* (`KLRW/FreeStrand/NamedCone.lean`): `KLRW.IsNamedCone` is
   `IsStandardCone` with named states. With the far morphisms as the change of objects
   (`withFarReps`), such a cone is a cone over the chosen states (`IsNamedCone.isStandardCone`);
   the elements `moveElt` and the standard ideals are natural for far morphisms. Hence
   `IsNamedCone.projectiveResolution`, with the augmentation "class of the component at the
   first summand of the block of `k₀`" (`coe_namedAugmentation`).
5. *The leading maps as raw elements* (`KLRW/Certificate/MoveElt.lean`, with the search for
   far words in `FarWord.lean` and the reflection in `ReflectElt.lean`): `moveRawElt S Y Y₂`
   computes `moveElt θ Y Y₂` as a signed sum of raw words, a strand moving over the last red
   strand followed by a word of far crossings (`interp_moveRawElt`). The word of far
   crossings is found by a search (`farWordTo`) and then tested (`checkFarWord`); that the
   search finds a word whenever one exists is not proved, and if it finds none the test
   fails. The maps of left modules are the reflections of the entries, so the entry is
   compared with the reflected element (`reflectElt`, `interp_reflectElt`).
6. *The assembly* (`KLRW/Certificate/Cone.lean`, `ConeSoundness.lean`), and the case.

*The data* (`scripts/klrw_cone.py`). The script takes the cubes of the standard modules from
`scripts/klrw_cube.py` and glues them as in §11.10, one summand at a time, in Lean's
conventions and with two conditions that the reference construction does not impose: the
components between the first summands are **prescribed**, as the elements `moveElt` (a strand
of the last block that is free to the right is pulled over the red strand, then far crossings;
sign by the number of strands of the last block with a smaller label), and cubes of the same
degree are attached to the cubes of lower degree only. The systems stayed solvable under both
conditions in every case I ran, and every result squares to zero and lowers the position:

| case | cubes | summands | components | of them between cubes | coefficients between cubes | largest system | time |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `sl₃ ω₁` | 3 | 12 | 24 | 12 | all 1 | 2 | 0.1 s |
| `sl₄ ω₂` | 6 | 96 | 451 | 251 | all 1 | 24 | 0.3 s |
| `sl₅ ω₂` | 10 | 640 | 5430 | 3374 | all 1 | 202 | 26 s |
| `D₄ ω₁` | 8 | 512 | 4141 | 2509 | 1 (2836 terms), 2 (18 terms) | 140 | 17 s |

*In Lean* (`KLRW/Certificate/Cases/Sl4Omega2Cone.lean`, part of the default build). The complex of
`sl₄ ω₂` above (96 summands, 451 components, `Sl4Omega2Cone/cone.json`, 70 KB) with the six
named states `R 2 3 1 2 R`, `R 2 3 1 R 2`, `R 2 1 R 2 3`, `R 2 3 R 2 1`, `R 2 R 2 1 3`,
`R R 2 1 3 2`:

    Sl4Omega2Cone.check_cone : checkCone θ₁ structureA3 cert states = true      -- native_decide
    Sl4Omega2Cone.resolution : ProjectiveResolution (the cup module of R 2 3 1 2 R)
    Sl4Omega2Cone.resolution_complex : resolution.complex = leftChainComplex (…cert…)   -- rfl

The two compiled evaluations take 0.7 s (`check_cert`) and 0.3 s (`check_cone`); the axioms of
`resolution` are the three standard ones and these two. The script's output passed at the
first evaluation, with no change of signs or directions. The same for **`D₄ ω₁`**
(`KLRW/Certificate/Cases/D4Omega1Cone.lean`, also in the default build, 41 s): eight cubes, 512
summands and 4141 components, 18 of them with the coefficient 2;
`D4Omega1Cone.resolution` is a projective resolution of the cup module of
`W1 V1 V2 V3 V4 V2 V1 W1`. This module and its data are written by the script
(`scripts/klrw_cone.py … --case D4Omega1Cone …`), so from the type, the weight and the cup
state to the Lean term is one call of the script and one build. The complex of `sl₅ ω₂` (ten
cubes, 640 summands, 5430 components) passes the same checks in a scratch file; it is not in
the repository. Controls: with the sign of the
component from the first summand of the second cube to the first summand of the first cube
changed, `check_cert` fails (my run); with that component removed, `checkConeMoves` fails;
with a leading component inside a cube removed, `checkConeMaps` fails; with the list of states
reversed or shortened, the shape and the other tests fail (runs of the agent that wrote the
checker, in a scratch file).

*What this is and is not.* For `sl₄ ω₂` it is a complete projective resolution of the cup
module in which every component is data and exactness is a theorem, not a computation: no
homotopy and no rank count is checked. It is not the minimal resolution (96 summands; §11.12
gets the minimal complex from it). For the
cases up to 10 strands the existing commands already give the minimal complex with witnesses;
the use of this checker is `E₆`, where no witnesses of exactness of that size can be produced.
There it applies as it stands (two red strands, weight zero). What is missing for `E₆` is the
data: the cubes with a block of 14 or more strands (§11.9), and the components between the
cubes at 18 strands (§11.10; the generator above is the reference arithmetic in Python and is
not meant for that size).

### 11.12 The minimal complex as a retract of the cone, and minimality (2026-12-24; `sl₄ ω₂`, `D₄ ω₁` in the build)

The cone of cubes is a projective resolution of the cup module, but not the minimal one: its
summands `A e_Y` are not indecomposable, and it has contractible parts. This section gets the
minimal complex from it (the linear strand of `scripts/klrw_complex.py` at the cup state, with
summands `A g` for idempotents `g`), again with no witness of exactness.

**The statement.** Let `T` be a complex of summands whose complex of projective left modules is
a projective resolution `R` of a module `Z`. Let `M` be a second complex, and let `f` and `g`
be matrices over `A`: `f` from the summands of `M` to those of `T`, and `g` back. Suppose

1. `f` and `g` are chain maps: their entries go between summands of the same homological
   degree, absorb the idempotents of their targets, and the matrices commute with the
   differentials;
2. `f ; g` is the matrix of the idempotents of `M`, that is, the identity of `M`;
3. `g ; f` is the identity on the summands of `T` of degree `0`.

Then the complex of `M`, with the augmentation `f` followed by that of `R`, is a projective
resolution of `Z`. Proof: by 2 the complex of `M` is a retract of that of `T`; by 3 the
retraction is compatible with the augmentation, which only sees degree `0`; and a retract of
a quasi-isomorphism is a quasi-isomorphism (Mathlib, `quasiIso_of_retractArrow`). No homology
is computed and no state other than those of the two complexes is named.

In Lean:

| what | declaration | file |
| --- | --- | --- |
| a retract `K` of the complex of a projective resolution `P` of `Z`, with `r ≫ i ≫ π = π`, is a projective resolution of `Z` | `ProjectiveResolution.ofRetract` | `KLRW/ForMathlib/ProjectiveResolutionRetract.lean` |
| a matrix defines a chain map of the complexes of left modules; the composites; the resolution of a retract | `IsLeftChainMap`, `leftChainMap`, `leftChainMap_comp_leftChainMap_eq_id`, `leftRetractResolution` | `KLRW/Exactness/LeftChainMap.lean` |
| the Boolean tests of 1, 2 and 3 on two certificates and two raw matrices | `checkChainMap`, `checkCompEqIdemRows`, `checkCompEqIdemDegreeZero`, `checkRetraction` | `KLRW/Certificate/Retract.lean` |
| soundness | `isLeftChainMap_of_checkChainMap`, `retractCertificateResolution`, `retractCertificateResolution_complex` (by `rfl`) | `KLRW/Certificate/RetractSoundness.lean` |
| the reader `klrw_retraction "maps.json" from certM to certT`, which defines `f` and `g` | `rawMatrixOfExport` | `KLRW/Certificate/RetractCommand.lean` |

The tests are by rows, as for `d² = 0`;
`checkChainMapRows_append` and `checkCompEqIdemRows_append` join ranges of rows, so a large
case can evaluate them in separate modules.

**Where the maps come from.** Both complexes resolve the same module, so the identity of the
module lifts to chain maps in both directions. `scripts/klrw_retract.py` computes the lifts one
summand at a time, in the order of the homological degree: the components of `f` out of a
summand `a` solve `f_a ; d = (d ; f)_a`, a linear system over the integers in the coefficients
of the basis diagrams of the right degree (the solver of §11.10), and the same for `g`. The
first summand of both complexes is at the cup state, and `f` and `g` start with the identity
there, which is condition 3. Condition 2 is not imposed. In all four cases below the composite
`f ; g` is the identity of `M` exactly. I expect this for every choice of the lifts, because
`M` is minimal and linear (`f ; g` is homotopic to the identity, and a homotopy would have to
be made of morphisms of degree `-1` between indecomposable summands), but I did not prove it;
Lean checks the equality as data.

| case | strands | cone `T`: summands, components | minimal complex `M`: summands (idempotent not `1`), components | components of `f`, `g` | largest system | script | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `sl₃ ω₁` | 4 | 12 | 12 (0) | 12, 12 | 1 | 0.0 s | not run |
| `sl₄ ω₂` | 6 | 96, 451 | 100 (40), 435 | 132, 126 | 30 | 0.8 s | 6 s, in the build |
| `D₄ ω₁` | 8 | 512, 4141 | 554 (372), 3770 | 1056, 957 | 595 | 138 s | 102 s, in the build |
| `sl₅ ω₂` | 8 | 640, 5430 | 692 (464), 4754 | 1316, 1197 | 689 | 205 s | 177 s, scratch file |

The coefficients of `f` and `g` are `±1`, except two entries `±2` for `D₄ ω₁`. For `sl₃ ω₁` `f`
and `g` are inverse isomorphisms (`g ; f` is the identity of the cone too); in the other cases `g
; f` is not the identity. The time of the script includes the cone. The time of Lean is that of
the module of the retract: the check of the minimal complex (`d² = 0`), `checkRetraction` and the
check of minimality below; the cone is a module of its own (41 s for `D₄ ω₁`, §11.11). For `sl₅
ω₂` the 177 s also contain `d² = 0` of the cone.

**The cases.** `Sl4Omega2Retract.lean` and `D4Omega1Retract.lean` in `KLRW/Certificate/Cases/`
are in the default build. Both files and their data (`minimal.json`, `maps.json`) are written by

    python3 scripts/klrw_retract.py D 4 1 "W1 V1 V2 V4 V3 V2 V1 W1" --case D4Omega1Retract \
        --package KLRW.Certificate.Cases --cone D4Omega1Cone --structure structureD4 \
        --params "KLRWParams.one ℤ (dynkinD 4)" --graph "dynkinD 4" \
        --imports KLRW.Certificate.Cases.D4Omega1,KLRW.Certificate.TypeD

which stops if its cone differs from the stored cone of the case `D4Omega1Cone`. So for `D₄ ω₁`
the two scripts and one build go from the type, the weight and the cup state to

    D4Omega1Retract.resolution : ProjectiveResolution (the cup module of W1 V1 V2 V3 V4 V2 V1 W1)
    D4Omega1Retract.resolution_complex : resolution.complex = leftChainComplex (…cert…)   -- rfl

where `cert` is the minimal complex: 554 summands, 372 of them with an idempotent that is not
an identity, and 3770 components. It is the complex of `D4Omega1Computed`. Axioms: the three
standard ones and one `native_decide` axiom for each of the checks (two for the cone, three
here). Controls for `sl₄ ω₂`, in scratch files: with one entry of `f` removed, with the sign
of one entry of `g` changed, or with `f` and `g` exchanged, `checkRetraction` is `false`
(reported by the agent that wrote the checker); with all of `f` negated, both tests of chain
maps pass and both tests of the composites fail; with `f` and `g` both negated,
`checkRetraction` passes, as it should (my runs).

**Against witnesses of exactness.** The same theorem for the same complex was proved before
from homotopies at families of states (`docs/plan-ten-strands.md`, §6.2):

| | data | generator | Lean check |
| --- | --- | --- | --- |
| `D₄ ω₁`, family witnesses | 12 MB | 6 min | 42 CPU-minutes on 2026-12-19, before the two speed-ups of the checks; not measured again |
| `D₄ ω₁`, cone and retraction | 0.67 + 0.61 + 0.28 MB | 2.3 min | 41 s + 102 s, default build |
| `sl₅ ω₂`, family witnesses | 23 MB | 20 min | 93 CPU-minutes on 2026-12-19; 5.7 CPU-minutes with the final code, compiled build |
| `sl₅ ω₂`, cone and retraction (scratch file, not in the repository) | 0.86 + 0.77 + 0.35 MB | 3.4 min | 177 s, default build, without `checkCone` |

So the data is 8 to 12 times smaller and the generator 3 to 6 times faster. The time of the
Lean check is of the same order as that of the witnesses with the final code (the two were
not measured in the same build). The difference that matters for larger cases is another one:
the witnesses are one homotopy for every family of states of the algebra, and the retraction
names no state outside the two complexes.
The witnesses prove more (exactness of the complex of morphisms from every state); the
resolution and its minimality do not need it.

**Minimality.** Let `X` be a minuscule state with cup module `L`, and let the parameters be
units. A morphism to `X` from a state outside the far class of `X` lies in `A f A` (§8,
`IsMinuscule.mem_span_violatedIdem_of_not_isFarReachable`). So for a complex `P_•` of summands,
the composite of a component `d_ab` with a morphism to `X` lies in `A f A` unless the states of
`a` and `b` are both in the far class, and `Hom_A(P_•, L)` has zero differential as soon as
the components between two summands in the far class lie in `A f A`
(`KLRWObject.IsMinuscule.leftChainComplex_d_comp_eq_zero`, `KLRW/Minuscule/Minimal.lean`; no
exactness is used). For a certificate this is the existing test `checkMinimal` at the list
`RawState.farClass` of the cup state, and for every projective resolution `R` of `L` with this
complex, `Ext^n_A(L, L)` is `Hom_A(P_n, L)` by the class map
(`RawCertificate.d_comp_eq_zero_of_isMinuscule`, `RawCertificate.extMk_bijective_of_isMinuscule`,
`KLRW/Certificate/MinimalFarClass.lean`; three standard axioms). Both cases state it:
`resolution_d_comp_eq_zero`, `resolution_extMk_bijective`. In both the far class has two
states, and the summands at these states sit in the homological degrees `0, 2, 4, 4, 6, 8`
(`sl₄ ω₂`) and `0, 2, 4, 6, 6, 8, 10, 12` (`D₄ ω₁`): the degrees of the cohomology of the
Grassmannian `Gr(2, 4)` and of the quadric of dimension 6. All are even, so there is no
component between two of them and the test has nothing to check.

*What this is and is not.* For `sl₄ ω₂` and `D₄ ω₁` the minimal resolution of the cup module is a
Lean term with every component given, exact and minimal by theorems, from data of 0.2 and 1.6 MB.
Not stated for these cases: the theorems for all unit parameters and the graded statement for the
augmentation, which `klrw_resolution` gives for the cases with witnesses. The graded statements
about the complex (`KLRW/Certificate/GradedResolution.lean`) need only `check_cert` and apply as
they are; the one about the augmentation would need a test of the degrees of the entries of `f`.
At 10 strands the cone script is the limit: for `sl₆ ω₂` it had glued 9 of the 15 cubes (2304 of
3840 summands) when its limit of 40 minutes stopped it; the script is a reference
implementation in Python and was not written for speed.

*What `E₆` still needs for the minimal complex.* The checks of this section are by rows and name
no state outside the two complexes, so they scale as the check of `d² = 0` does. Three things are
missing, in this order. (1) The cone at 18 strands (§11.9 to §11.11): the missing data. (2) The
minimal complex itself. The linear strand of `scripts/klrw_complex.py` refuses a colour that
occurs three times (§3.1), and the reference project has not constructed the summands for `E₆`
either. The complex would have to be computed from the cone, by splitting the modules `A e_Y` into
indecomposable summands and cancelling; no script here does that. The cone has `dim V · 2^16` = 1
769 472 summands, and the minimal resolution is estimated at 2.6 to 3.2 million finer ones (§2.2),
so the cone has fewer summands, each of them larger. (3) The condition in degree `0`. For `E₆ ω₁`
the module `A e_X` is not indecomposable (§3.1): the minimal resolution starts with a proper
summand `A g` of `A e_X`, and `g ; f` in degree `0` is then `g`, not the identity.
`ProjectiveResolution.ofRetract` only asks for `r ≫ i ≫ π = π`, which holds as soon as `g ; f - 1`
in degree `0` is `h ; d` for a matrix `h` from degree `0` to degree `1`. `leftRetractResolution`
and the test `checkCompEqIdemDegreeZero` ask for the identity and would have to be relaxed in this
way. Not done: the smallest cases of this kind are `D₆ ω₆`, `E₆ ω₁` and `sl₈ ω₄`, so there is no
case to test it on. Without the change, a complex that keeps `A e_X` in degree `0` passes; it can
still be minimal in the sense above (the extra summand of `A e_X` lies in `A f A e_X` and has no
maps to `L`), but it is not the minimal resolution. The sizes of `f` and `g` at 18 strands are not
known; in the cases above they have about two components per summand.

### 11.13 A compiled generator; the cones of `sl₅ ω₂` and `sl₆ ω₂` in Lean (2026-12-24)

*Why.* A profile of `scripts/klrw_cone.py` on `D₄ ω₁` shows 91 % of the time in the normal forms
of `scripts/klrw_reference_check.py` (about 10 ms each at 18 strands). The data of the cone is a
sequence of small linear systems whose entries are such normal forms, so the generator is as fast
as its arithmetic.

*What.* `scripts/klrw_gen` is a Rust crate (no `unsafe`, about 5800 lines) with the arithmetic of
the KLRW algebra at the parameters 1, the multigrading, the bases of the graded pieces, a sparse
integer solver, and on top of them the cubes of the blocks (§11.9), their mirror images and
products (§11.8) and the cone of cubes (§11.10, §11.11):

    cargo build --release --manifest-path scripts/klrw_gen/Cargo.toml
    klrw_gen blocks E 6 1 --max 13 --check          # the tables of the blocks, with d ∘ d = 0
    klrw_gen cone A 5 2 "W2 V2 V1 V3 V2 V4 V3 V5 V4 W4" --out cone.json

The normal form is not a port of the rewriting of the Python script: a normal word is stored as
the exponents of its dots and the Lehmer code of its crossings, letters are applied one at a time
on the right, and the corrections of a relation are merged after each step. Coefficients are
checked 64-bit integers; the solver falls back to 128 bits and stops if that overflows. Nothing
in the crate is trusted: Lean checks what it writes.

*How it was validated.* By equality with the Python scripts, which stay the reference. To make
that possible the Python cone was made deterministic (the multiples of a kernel vector were tried
in the order of a Python set) and got three options: `klrw_cone.py --product` builds each cube as
the product of its block cubes, as the Lean check of large cubes does; `klrw_cone.py --data FILE
--case NAME` writes the Lean case for cone data of another generator; `klrw_block_cube.py --dump`
writes the tables of the blocks. With `--product` the cones of `sl₄ ω₂` and `D₄ ω₁` are still
the ones stored in the build. Then:

* the arithmetic: 190 000 comparisons on recorded inputs for ten cases from `sl₄ ω₂` to `E₇ ω₇`
  (normal forms, products, degrees, bases, linear systems), and 276 305 normal forms and 8 150
  bases recorded from complete runs of the Python cone for `sl₅ ω₂` and `D₄ ω₁` and from rows of
  `d ∘ d` of the cube of the weight 13 of `E₆` (18 strands): no difference;
* the tables of the blocks of `sl₄ ω₂`, `D₄ ω₁` and of all blocks of `E₆ ω₁` up to 11 strands
  (8430 vertices): equal;
* the cones of `sl₃ ω₁`, `sl₄ ω₂`, `D₄ ω₁`, `sl₅ ω₂`: equal in every field but the name of the
  generator, with one and with two threads.

I ran these comparisons with a script of my own, not only with the one of the crate.

*Times* (one thread unless said; the Python times are those of `klrw_cone.py --product`):

| | Python | `klrw_gen` |
| --- | --- | --- |
| one normal form at 18 strands | about 10 ms | 7 to 8 µs |
| cone of `sl₄ ω₂` (96 summands) | 0.24 s | 0.01 s |
| cone of `D₄ ω₁` (512 summands) | 22 s | 0.14 s |
| cone of `sl₅ ω₂` (640 summands) | 37 s | 0.2 s |
| cone of `sl₆ ω₂` (3840 summands, 60 136 components) | not run | 16 s; 11 s with two threads |
| all blocks of `E₆ ω₁` up to 13 strands (46 blocks, 25 838 vertices) | about 6 minutes (§11.9) | 2 s |

*Two more cup modules in Lean.* The cones of `sl₅ ω₂` (10 cubes, 640 summands, 5430 components)
and `sl₆ ω₂` (15 cubes, 3840 summands, 60 136 components, 43 360 of them between cubes; 311
terms have the coefficient `±2` and 9 have `±3`; 12 618 terms have one dot, 729 two, 4 three)
were written by `klrw_gen cone`, turned into cases by `klrw_cone.py --data … --case`, and
accepted by Lean with `lakefile.compiled.toml`:

    Sl6Omega2Cone.resolution : ProjectiveResolution (the cup module of the first named state)

in 15 s and 392 s, each with the two `native_decide` checks `check_cert` and `check_cone` and no
witness of exactness. They are the archives `data/sl5_omega2_cone.tar.xz` and
`data/sl6_omega2_cone.tar.xz`, not part of the build. For comparison: the earlier proof for
`sl₆ ω₂` (the minimal complex, with family witnesses; `data/sl6_omega2_families.tar.xz`) needed
1.1 GB of witnesses and 16.6 CPU-hours. The cone is a different, non-minimal resolution of the
same module up to the mirror image of the state.

*More cubes of `E₆ ω₁`.* The cubes of the weights whose blocks have at most 13 strands are 21
of the 27. The weight 13 is in §11.9. Of the other 20, eight were built and checked by Lean in
the same way, about 1.5 CPU-hours each: the weights 8, 9, 10, 11, 12, 14, 15 and 16
(`data/e6_omega1_cubeNN.tar.xz`, listed in `data/README.md`). After the change of §11.16, which
makes a cube six times cheaper, the other twelve followed: the weights 3 to 7 and 17 to 23, 14
to 47 CPU-minutes each. The 20 cubes took 15.0 CPU-hours together. So 21 of the 27 standard
modules of `E₆ ω₁` have a resolution that Lean accepted, all those whose blocks have at most 13
strands.

*What still blocks the cone of `E₆ ω₁`: the blocks of 14 to 16 strands.* The first cubes of the
cone (the weights 0, 1, 2 and 26, 25, 24) need them. With the compiled generator the block of 14
strands of §11.9 gets through its first 9000 vertices, among them every vertex at the top level
with at most four bound strands. Of these, 4451 need no system, 4514 are solved by swaps (0.2 ms
each), 16 by all matchings (0.1 s), 3 by basis elements without dots (0.6 s) and 16 by basis
elements with one dot: 33 s each on average, up to 163 s, in systems with up to 103 556
unknowns, 95 % of the time in the solver (the columns fill up to about 10 000 entries). The
first of these hard vertices agrees with the Python result (17 targets, 23 terms; the Python
script took 15 minutes for it). At five bound strands the systems have 36 637 unknowns and
233 962 rows already without dots, and the solver runs out of the 3 GB that I allowed. So the
method of §11.9, one system over a growing set of target vertices, does not reach 14 strands,
however fast the arithmetic. §11.14 replaces it by a method that does, and §11.15 uses the same
method for the components between the cubes.

### 11.14 The blocks of 14 to 16 strands by triangular lifting (2026-12-24)

*The method.* Fix a level `j` of a block cube and a vertex `a` in which the strand `j` is bound;
the strands before `j` are idle. Its uncorrected component `lead` unbinds the strand `j`. The
other components `x` of `a` go to the *lower cube* (strand `j` unbound, the later strands as
they are) and have to solve

    x ; d = y,        y = -(lead ; d + d ; F)     (the defect, a cycle of the lower cube).

§11.9 solves this as one linear system over a growing set of target vertices. But the lower cube
is itself an iterated cone: a component of a level `i` unbinds the strand `i` and changes only
later strands. So the equation can be solved **one target at a time**. Order the targets by
their digits (1 = bound), the first strand most significant, and take the largest target `c`
with a nonzero remainder. Let `q` be its last bound strand. The only vertices that have a
component to `c` and none to a larger target are the `c + eᵢ` with `i > q`, and their component
to `c` is an uncorrected one, a single diagram `leadᵢ`. So the unknowns at `c` are components
`xᵢ : a → c + eᵢ`, `i > q`, and the equation is the one row

    Σᵢ xᵢ ; leadᵢ = remainder at c.

After solving it, the other components of the `c + eᵢ` (all to smaller targets) are subtracted
from the remainder there, and the next target is taken. Each vertex `c + eᵢ` belongs to exactly
one target, and at the end all remainders are zero. I call a target with its unknowns a *leaf*.

*Why a leaf has a solution* (a sketch, not formalized; nothing depends on it, since the result
is tested and then checked by Lean). The vertices with the digits of `c` up to `q` form a
smaller cube with `c` at its bottom. It is a resolution of a module of the same kind (a
standard module with some strands bound), and the remainder at `c` is its part in degree 0. The
whole remainder is a cycle of the part of the lower cube that is left, which is this small cube
glued to the vertices after it; since the parts of a cube that are cut off in this order are
again resolutions, the class of the remainder in the module of the small cube is zero. So the
row at `c` has a solution, whatever was chosen at the leaves before.

*The candidates of a leaf* are basis elements of the right degree, taken in four steps: without
dots, with one dot, with two dots, all. Words that touch an idle strand are left out, because
the table of a level is used for the states without the idle strands. The systems of a leaf
are large in the number of unknowns but have the rows of one target only, and are sparse.

*Two corrections that the tests forced.*

* The word `lead` itself has to be allowed as an unknown at its target: without it one leaf of a
  block of 11 strands has no solution. Then the component to that target can come out as
  `lead` plus other terms, and the reflection of §11.6 needs a single diagram there. So after
  the lifting the components of the vertex are changed by a boundary `z ; d` that makes the
  leading component the single diagram again (6 of the 5329 lifted vertices of `E₆ ω₁`).
* In a right block the idle strands follow the first red strand, so the first position that a
  candidate may use is `j + 1`, not `j`. With the wrong bound one cube (the weight 1 of the cup
  state of `ω₆`) stored a component with a dot on an idle strand and stopped in a later
  product. A component that touches an idle strand is now an error at the vertex that
  produces it.

*What the generator does now* (`klrw_gen blocks`, `klrw_gen cube`, `klrw_gen cone`): swaps over
the first set of targets, as in §11.9; every vertex that this does not solve is lifted. Up to 13
strands the swaps solve everything, so the tables there, and the cones of `sl₃` to `sl₆` and
`D₄`, are the ones of the Python scripts, bit for bit. The other stages of §11.9 are behind
`--frontier`; all matchings before the lifting are behind `--matchings` (they solve a few
hundred vertices of a block of 14 strands, but cost minutes where the lifting costs seconds).

*All blocks of `E₆ ω₁`.* `klrw_gen blocks E 6 1 --max 16 --check` computes the 52 block cubes
(both sides, 1 to 16 strands) in 5 minutes with two threads and tests `d ∘ d = 0` on every
vertex of every block: no nonzero entry. Of the 140 526 vertices of the tables, 68 254 need no
system, 66 943 are solved by swaps and 5329 are lifted.

The cubes and the cone use the cup state `W6 … W1` (`E 6 6`), whose blocks are the mirror images.
`klrw_gen blocks E 6 6 --max 16 --check` computes these 52 block cubes in 6 minutes on one
thread, and every one squares to zero (67 849 vertices without a system, 66 441 by swaps, 5228
by lifting).

| block | vertices | components | terms | lifted (new level) | time, one thread |
| --- | --- | --- | --- | --- | --- |
| 14 strands, right `42543165423456` | 16 384 | 234 267 | 238 132 | 689 | 14 s |
| 14 strands, left `13425431654234` | 16 384 | 236 524 | 242 311 | 814 | 14 s |
| 15 strands, right `342543165423456` | 32 768 | 574 486 | 594 849 | 1299 | 92 s |
| 15 strands, left `134254316542345` | 32 768 | 579 892 | 602 592 | 1245 | 73 s |
| 16 strands, right `1342543165423456` | 65 536 | 1 247 357 | 1 292 419 | 630 | 71 s |
| 16 strands, left `1342543165423456` | 65 536 | 1 258 612 | 1 307 914 | 652 | 76 s |

(The time is for the new levels of a block, since the tables are shared; the test of
`d ∘ d = 0` takes 3 to 15 s more.) The lifted vertices by the number `k` of bound strands after
that of the level:

| `k` | vertices | leaves | solved without dots / one dot / two dots | largest leaf (unknowns × rows) | targets | terms | largest coefficient |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 3 | 16 | 158 | 141 / 17 / 0 | 6307 × 7565 | 246 | 355 | 2 |
| 4 | 141 | 2115 | 1906 / 206 / 3 | 22 940 × 26 515 | 2743 | 4226 | 3 |
| 5 | 515 | 9807 | 9003 / 782 / 22 | 28 133 × 30 719 | 11 755 | 17 504 | 3 |
| 6 | 1083 | 23 189 | 21 597 / 1565 / 27 | 53 788 × 61 959 | 26 467 | 36 584 | 3 |
| 7 | 1449 | 32 036 | 30 139 / 1885 / 12 | 53 480 × 64 506 | 35 408 | 46 816 | 3 |
| 8 | 1249 | 26 577 | 25 192 / 1380 / 5 | 38 715 × 37 386 | 28 761 | 37 073 | 3 |
| 9 | 658 | 12 769 | 12 178 / 590 / 1 | 20 028 × 20 028 | 13 648 | 17 236 | 3 |
| 10 | 192 | 3322 | 3190 / 132 / 0 | 13 250 × 13 250 | 3529 | 4339 | 2 |
| 11 | 25 | 357 | 346 / 11 / 0 | 4402 × 4402 | 382 | 455 | 2 |
| 12 | 1 | 8 | 8 / 0 / 0 | 243 × 243 | 9 | 9 | 1 |

No leaf needed the full basis; no term has more than two dots; the coefficients are at most
`3` in absolute value. A lifted vertex takes 58 ms on average (products 62 %, candidates 19 %,
solver 20 %), the slowest 1.7 s. So the corrections of the long blocks are not much larger than
those of the short ones: about 20 components for a vertex, where the edges of the cube alone
are 7 or 8.

### 11.15 The maps between the cubes by triangular lifting; the second cube of `E₆` (2026-12-25)

*Summary.* The lifting of §11.14 also finds the components between the cubes of the cone, and
with two changes to how the unknowns are chosen it reaches 18 strands: the second of the 27
cubes of `E₆ ω₁` is attached to the first in 18 minutes on one thread (65 536 summands,
2 452 815 components between the two cubes). `klrw_gen cone … --lift` does this; without the
option the generator still reproduces the Python cones.

*The method.* Every component of the cone lowers the position (§11.11), so the equation
`x ; d = r` for the components `x` of a summand `a` of a new cube can be solved one target at a
time, from the last position to the first. At a target `c` the unknowns are the components of
`a` to the summands whose *last* target is `c`; inside a cube these are the vertices `c + e_i`
for the strands `i` after the last bound strand of `c`, as in §11.14. The system has the rows of
`c` only. The other components of these summands go to earlier targets, where their products
with the solution are subtracted from the right side. The summands to which `a` has a prescribed
component (for the bottom of the new cube: the bottoms of the cubes one level down) are not
unknowns. That every target has a solution is not proved; it is what the runs below test, and
the generator stops with an error at a target that has none.

*The unknowns come from the right side.* With all basis words of the right degree as unknowns,
as in §11.14, a target of the second cube of `E₆` has up to 143 948 unknowns at degree 2 of the
cube, and at degree 3 the run exceeded the 5 GB that I allowed. Now the unknowns of a target are
found by division: for a word `w` of the right side and a term `t` of the component `b → c`, the
basis word `a → b` whose strands go where those of `w` go, followed backwards along `t`. Its
number of dots is fixed by the degree; the dots are those of `w`, or some of them, or at most
two more. If this has no solution, the same is done for the words of the columns that are not in
the right side, up to four rounds; only then all basis words are tried, by their number of dots.

*Small solutions.* Among the solutions of a target the generator takes a size-reduced one
(`solve` of `scripts/klrw_lift.py`): a solution with more terms leaves a larger right
side to all later targets. At degree 6 of the second cube of `E₆` the first solution that the
elimination finds gives 489 482 components with 8 645 781 terms in 333 s, the size-reduced one
282 876 components with 2 078 328 terms in 88 s (both measured while other work was running).

*Small cases.* Every cone below is complete and passes the test of the generator (`d ∘ d = 0`
on every summand, every component lowers the position). "By division" counts the targets that
were solved in the rounds 1 / 2 / 3 / 4; the last column those that needed all basis words.
"Python method" is `klrw_gen cone` without `--lift`, which gives the cone of `klrw_cone.py`.

| case | summands | components between the cubes: Python method / lifting | time, one thread: Python method / lifting | targets | by division | all words |
| --- | --- | --- | --- | --- | --- | --- |
| `sl₃ ω₁` | 12 | 12 / 12 | | 8 | 8 / 0 / 0 / 0 | 0 |
| `sl₄ ω₂` | 96 | 251 / 250 | | 199 | 187 / 12 / 0 / 0 | 0 |
| `D₄ ω₁` | 512 | 2509 / 2506 | 0.2 s / 0.1 s | 2074 | 1979 / 87 / 8 / 0 | 0 |
| `sl₅ ω₂` | 640 | 3374 / 3423 | 0.2 s / 0.1 s | 2847 | 2640 / 204 / 2 / 0 | 1 |
| `D₅ ω₁` | 2560 | 24 792 / 20 299 | 5.3 s / 0.6 s | 17 222 | 16 586 / 563 / 65 / 8 | 0 |
| `sl₆ ω₂` | 3840 | 43 360 / 37 804 | 15.3 s / 1.1 s | 31 909 | 29 503 / 2342 / 42 / 2 | 20 |

The lifted cone of `D₄ ω₁` (4138 components) was turned into a case by
`klrw_cone.py --data … --case` in a scratch folder and accepted by Lean in 59 s:
`resolution : ProjectiveResolution (the cup module)`, with the two checks `check_cert` and
`check_cone` by `native_decide`. It is not in the build and not archived; the cone of `D₄ ω₁` in
the build is the one of the Python method.

*The second cube of `E₆ ω₁`.* `klrw_gen cone E 6 6 "W6 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4 V2 V6 V5
V4 V3 V1 W1" --max-level 1 --lift` builds the cubes of the weights 0 and 1 (blocks of 16 + 0 and
15 + 1 strands, 4 minutes for the tables) and the components from the second cube to the first.
By the degree of the summand in its cube:

| degree | summands | seconds | components | terms | targets | by division, rounds 1 / 2 / 3 / 4 | unknowns of a summand, at most |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 16 | 0.01 | 31 | 57 | 16 | 15 / 0 / 0 / 1 | 275 |
| 2 | 120 | 0.21 | 408 | 1 034 | 263 | 237 / 9 / 14 / 3 | 7 001 |
| 3 | 560 | 2.31 | 3 745 | 13 067 | 2 468 | 2 131 / 256 / 68 / 13 | 81 088 |
| 4 | 1 820 | 9.69 | 23 863 | 112 863 | 16 611 | 14 384 / 1 995 / 197 / 35 | 88 802 |
| 5 | 4 368 | 33.18 | 101 304 | 619 594 | 74 938 | 66 046 / 8 376 / 462 / 54 | 106 831 |
| 6 | 8 008 | 103.02 | 282 876 | 2 078 328 | 221 499 | 198 639 / 21 921 / 878 / 61 | 160 388 |
| 7 | 11 440 | 226.00 | 520 308 | 4 213 145 | 430 248 | 393 203 / 35 888 / 1 104 / 53 | 202 904 |
| 8 | 12 870 | 289.57 | 629 758 | 5 190 067 | 547 736 | 509 838 / 37 061 / 803 / 34 | 144 861 |
| 9 | 11 440 | 223.66 | 501 981 | 3 908 220 | 456 450 | 432 198 / 23 908 / 329 / 15 | 88 394 |
| 10 | 8 008 | 132.61 | 265 635 | 1 811 099 | 250 467 | 241 102 / 9 287 / 75 / 3 | 29 381 |
| 11 | 4 368 | 38.53 | 94 861 | 526 197 | 91 750 | 89 583 / 2 158 / 9 / 0 | 7 808 |
| 12 | 1 820 | 7.42 | 23 479 | 100 019 | 23 044 | 22 717 / 326 / 1 / 0 | 2 267 |
| 13 | 560 | 0.96 | 4 060 | 13 041 | 4 018 | 3 983 / 35 / 0 / 0 | 393 |
| 14 | 120 | 0.08 | 470 | 1 105 | 468 | 466 / 2 / 0 / 0 | 50 |
| 15 | 16 | 0.00 | 34 | 56 | 34 | 34 / 0 / 0 / 0 | 10 |
| 16 | 1 | 0.00 | 1 | 1 | 1 | 1 / 0 / 0 / 0 | 1 |
| all | 65 536 | 1 067 | 2 452 815 | 18 587 893 | 2 120 011 | 1 974 577 / 141 222 / 3 940 / 272 | 202 904 |

All 2 120 011 targets were solved by the division, 93 % of them in the first round; none needed all
basis words. The last column is the sum of the unknowns over all targets of one summand: with
`--lift` the program printed this sum under the name "largest system" (found in the review of
2026-12-26 and corrected; the largest single system of this run was not recorded). The coefficients
are at most 14 in absolute value (92 % are ±1, 7 % ±2). A summand has 37 components to the first
cube on average, with 284 terms; inside its own cube it has about 19 components with about 20 terms.
So the maps between the cubes are the larger part of the data, by the number of terms by a factor of
14.

A second run of the same command with two threads gave the same numbers and then ran the test
of the generator on the result: the differential of the two cubes together (131 072 summands,
4 902 181 components) squares to zero on every summand, and every component lowers the position
(5.5 minutes for the test). This is a test by the untrusted generator, not by Lean, and the
complex is not written to a file: as JSON it would be several gigabytes.

*What this says about the whole cone of `E₆ ω₁`, as an estimate.* The cone has 27 cubes. If
each of the other 25 attachments were like this one, the generator would need about 8 CPU-hours
and produce about 64 million components with 480 million terms between the cubes. A cube
further up has components to more than one earlier cube, so the true numbers are larger; I have
not measured a third cube. The generator keeps the whole cone in memory, which is tens of
gigabytes at this size, more than the 16 GB of this machine. So generating the cone is no longer
the cluster-scale part. The check by Lean is: `checkCone` reads the certificate from one JSON
file and looks up the components of a summand by a pass over the whole list of components,
which is quadratic; for 1.77 million summands and of the order of 10⁸ components it needs a
checker with indexed access, a certificate split into files, and a split of the check into
modules, as for the cubes (§11.9). §11.16 gives indexed access to the checks that the cubes
use. The rest is not started.

### 11.16 The checks of a cube with tables: a cube of `E₆` in a sixth of the time (2026-12-25)

*Summary.*

* The checks of a certificate found the summands and the components by passes over lists. For
  the products of `E₆ ω₁` (65 536 summands, 6·10⁵ to 10⁶ components) this was most of the time
  of a check. Compiled code now runs the check of the components, the check of the rows of
  `d ∘ d = 0` and the cube check with an array of the summands and a table of the components
  by their source. Three theorems say that these are the same functions, so no statement
  changes, and the archives of `data/` are checked as before.
* A cube of `E₆ ω₁` with blocks of 10 and 6 strands now takes about 0.24 CPU-hours, not 1.5.
  With this, all 21 cubes whose blocks have at most 13 strands are accepted by Lean (§11.13).
* The cube of the weight 2 (a block of 14 strands, from the triangular lifting of §11.14) is
  not complete in Lean: Lean accepted the certificates of its two blocks and the first 8192 of
  the 65 536 rows. With the new checks I estimated 4 to 5 CPU-hours for it. The estimate was
  three times too high: the cube is accepted, in 1.5 CPU-hours (§11.17).

*Where the time went.* The cube of the weight 2 has 1 003 604 components. Its row modules took
12 and 18 minutes, the third one more than 33, against 3 to 12 for the other cubes. A row `a`
needs the paths of two steps from `a`, and `RawCertificate.twoStepPaths` finds them with
`cert.outgoing`, a pass over all components, once for `a` and once for every component of `a`.
On 16 rows at six places of this cube, the lookups alone and the whole check of the rows took:

| first row | paths of two steps | targets | lookups, ms | whole check, ms |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 48 | 24 | 545 | 582 |
| 4096 | 112 | 56 | 715 | 754 |
| 8192 | 128 | 60 | 724 | 843 |
| 12 288 | 440 | 184 | 1805 | 2159 |
| 30 000 | 3330 | 1372 | 4305 | 9712 |
| 60 000 | 2902 | 1155 | 3858 | 7280 |

So the lookups are 85 to 95 % of the time in the first quarter of the rows and about half of
it later, where the rows have many paths. The last module of a cube had the same defect twice:
at the weight 17 the check of the summands takes 3 s, the check of the components 123 s
(`cert.summands[a]?` on a list takes `a` steps) and the cube check 312 s (`checkCubeMaps` reads
65 535 entries `cert.dElt a b`, each by a pass over all components).

*The change* (`KLRW/Certificate/Basic.lean`, `KLRW/Certificate/Cube.lean`).
`RawCertificate.outgoingTable` sorts the components by their source in one pass, and
`cert.outgoingFrom table a` reads the entry `a`; `outgoingFrom_outgoingTable` says that this is
`cert.outgoing a`. The functions `checkRowsImpl`, `checkComponentsImpl` and `checkCubeImpl` are
the three checks with these lookups, and the theorems `checkRows_eq_checkRowsImpl`,
`checkComponents_eq_checkComponentsImpl` and `checkCube_eq_checkCubeImpl` say that they are equal
to `checkRows`, `checkComponents` and `checkCube`. The theorems carry the attribute `csimp`: the
compiler then puts the second function in place of the first in compiled code, and the theorem
is the proof that this changes nothing. A statement such as
`checkRows θ₁ structureE6 cert 0 4096 = true` is the same statement as before, with the same
soundness theorems; only its evaluation by `native_decide` is faster. For the check of the
components, `checkComponent` is now written with `checkComponentBetween` (the test for two given
summands), which the array version shares; for the cube check, `checkCubeMapsWith` is
`checkCubeMaps` with the entries of the differential as a parameter.

*Measurement.* Three cubes of `E₆ ω₁` with blocks of 10 and 6 strands or 9 and 7, built with
`lakefile.compiled.toml`, three modules at a time. The times of the modules are those that
Lake prints (wall time), the last line is the CPU time of the whole build.

| | weight 16, lists | weight 17, table for the rows | weight 18, all three |
| --- | ---: | ---: | ---: |
| components of the product | 606 208 | 644 096 | 612 352 |
| the 16 row modules, each | 183 to 510 s | 14 to 85 s | 24 to 77 s |
| the 16 row modules, sum | 5181 s | 574 s | 779 s |
| last module (`Resolution`) | 325 s | 438 s | 30 s |
| whole build, CPU | 4871 s | 1298 s | 866 s |

The builds of the weights 17 and 18 include the compilation of the changed library modules, and
the one of the weight 18 ran next to a full build of the repository, which is why its row
modules are slower than those of the weight 17. Both cubes were accepted, with 20 checks by
`native_decide` each, as before.

*The rest of the batch.* The twelve cubes that §11.13 had left were then built in 4.6
CPU-hours: 14 or 15 CPU-minutes for blocks of at most 11 strands, 18 to 26 for a block of 12
strands, 45 and 47 for a block of 13 strands (the weights 3 and 23). For the large blocks the
first module, which checks the certificate of the block of 8192 summands, takes 7 minutes, and
the Python script that writes the block takes another 7.

*The cube of the weight 2.* Its blocks have 14 and 2 strands; the block of 14 strands is the
first one from the triangular lifting (640 of its 16 384 vertices), with dots and coefficients
`±2`. Lean accepted the certificates of both blocks (`First.check_cert` for 16 384 summands and
234 517 components, in a module that took 38 minutes) and the rows 0 to 8191 of the product.
This was with the lists; I stopped the build in the third row module. The profile above says
what the rest costs with the table: the straightening alone takes 210 to 340 ms per row at the
two places measured in the later three quarters, against 10 ms in a cube of the batch, because
a row has 200 paths with long elements. That is 4 to 5 CPU-hours for the 65 536 rows, an
estimate from 32 rows. The six cubes with a block of 14 to 16 strands (the weights 0, 1, 2 and
24, 25, 26) are the expensive ones; none of them was checked at this point. (The complete build
of §11.17 took 1.5 CPU-hours: the 32 rows were in two of the most expensive quarters.)

*What is still read from lists.* `checkCone` (the entries between the cubes, `checkMoveElt`,
and one `checkCubeMaps` per cube), the homotopy checks of the family witnesses
(`KLRW/Certificate/Homotopy.lean`), and `RawCertificate.cubeProduct`, which builds the product
as a list. None of them is in the way of a cube. The cone of `E₆ ω₁` needs the first one;
it has its table since §11.17.

### 11.17 A cone of cubes in chunks; the cubes with a block of 14 strands (2026-12-25)

*Summary.*

* `checkCone` also runs with a table in compiled code (`checkConeImpl`, with the `csimp` theorem
  `checkCone_eq_checkConeImpl`).
* A cone of cubes can now be given to Lean **in chunks**: files with a part of the components
  each. Every evaluation reads a few of them, and the two facts that
  `coneCertificateResolution` needs, `RawCertificate.check` and `checkCone` for the whole
  certificate, follow by lemmas. No evaluation and no process holds the whole cone. The cone of
  `sl₄ ω₂` is in the build in this form, with the same theorem as the case of §11.11.
* The cubes of the weights 2 and 24 of `E₆ ω₁`, the two with a block of 14 strands, are
  accepted by Lean: 1.54 and 1.73 CPU-hours, a third of my estimate. The cube of the weight
  1 and that of the weight 25, each with a block of 15 strands, are accepted too: 4.69 and
  4.72 CPU-hours. The cube of the weight 0, one block of 16 strands, is accepted in 3.8
  CPU-hours, without the checks of the single blocks, which no theorem uses (below), and
  its mirror case, the weight 26, in the same way (2.85 CPU-hours recorded, at most 3.6
  with a first run that a restart of the machine cut off). With them **all 27 cubes are
  accepted**: every standard module of `E₆ ω₁` has its resolution as a Lean term with all
  components. This is not the resolution of the cup module: the maps between the cubes
  (the cone) are checked for the first two cubes in parts only (next item).
* The first two cubes of `E₆ ω₁` were written as a cone in 768 chunks, and single parts of it
  were given to Lean (below): a part of 256 rows of the second cube takes 5 s to 69 s in six
  parts, and the largest part tried was stopped without a result after 56 CPU-minutes. From
  the counts, the rows of the second cube alone would take tens of CPU-hours with this row
  test. With the row test by insertion (below) the largest part is accepted in 6 minutes,
  and the estimate for the rows of the second cube is about 7 CPU-hours. These are
  measurements of cost; they prove nothing.

*The chunks* (`KLRW/Certificate/Chunks.lean`). The components of a certificate are a function
`comps : κ → List (RawComponent S V numRed)` on a type of keys, and the certificate is
`RawCertificate.ofChunks s keys comps`, with the summands `s` and the components of the chunks of
the list `keys`. Two functions say where a component may live: `srcKeys a` lists the keys of the
chunks that may contain a component with source `a`, and `pairKeys a b` those that may contain
a component from `a` to `b`. The test `checkChunkKeys` of a chunk says that its components obey
this. Then a part of the certificate, `ofChunks s (keys.filter p) comps`, has the same components
with source `a` as the whole certificate as soon as it has the chunks of `srcKeys a`
(`RawCertificate.outgoing_ofChunks_filter`), the same entry of the differential from `a` to `b`
as soon as it has the chunks of `pairKeys a b` (`RawCertificate.dElt_ofChunks_filter`), and the
same row `a` of `d ∘ d = 0` as soon as it has the chunks of `srcKeys` for `a` and for the targets
of the components of `a` (`checkRow_ofChunks_filter`). The test `checkPartRows` of a part checks
its rows and that the part has these chunks, so it is a statement about the part only. The
theorem `check_ofChunks` puts the tests together:

```
theorem check_ofChunks {parts : List (ChunkPart κ)}
    (hs : checkSummands θ P ⟨s, []⟩ = true)
    (hc : ∀ k ∈ keys, checkChunk θ P s comps srcKeys pairKeys k = true)
    (hr : ∀ r ∈ parts, checkPartRows θ P s keys comps srcKeys r = true)
    (hp : ∀ a < s.length, ∃ r ∈ parts, a ∈ r.rows) :
    (RawCertificate.ofChunks s keys comps).check θ P = true
```

*The chunks of a cone* (`KLRW/Certificate/ConeChunks.lean`). Every summand has a label `deg a`:
any function of the summand, in the cases its homological degree or its number divided by a
power of two. The keys are pairs `ℕ × (ℕ ⊕ ℕ)`: the chunk `(k, .inl l)` has the components from
the summands of the cube `k` with the label `l` that stay inside the cube, and `(k, .inr l)`
their components to other cubes. So the components that start at a summand are in two chunks,
which its cube and its label determine. (The first version, of the morning of this day, had one
chunk `(k, none)` for all components inside a cube; that is too coarse for `E₆`, see below.)
The work is a list of parts (`ConePart`). A part names the chunks that it loads and the tests
that run with them: the tests of single chunks (`checkChunk` and the order of the cubes), the
leading maps of a cube (`checkConeMapsAt`, with the chunks inside the cube), the maps of the
complex of standard modules that start at a cube (`checkConeMovesAt`, with one chunk), and the
rows of a range with given labels. `checkConePart`
runs the tests of one part and loads each of its chunks once; `checkConeSummands` runs what needs
no component, and tests that the parts cover every chunk, every cube and every row. The
conclusions are

```
theorem check_ofChunks_of_checkConePart
    (h₀ : checkConeSummands θ P s keys Ys deg parts = true)
    (h : ∀ r ∈ parts, checkConePart θ P s keys comps Ys deg r = true) :
    (RawCertificate.ofChunks s keys comps).check θ P = true

theorem checkCone_ofChunks_of_checkConePart (h₀ : …) (h : …) :
    checkCone θ P (.ofChunks s keys comps) Ys = true
```

and `coneCertificateResolution` applies to them as to a certificate in one file. How the work is
divided into parts is not trusted and does not enter the theorems: a wrong division fails
`checkConeSummands` or the test `checkClosedAt` inside `checkPartRows`.

*One evaluation per module.* A compiled module computes its closed constants when it is
loaded, in every process that imports it, used or not. I measured this in a small Lake project
with `precompileModules`: a constant `def c := f (include_str "x.json")` of an imported module
is computed by an importer that never mentions it, and a function
`set_option compiler.extract_closed false in def c (_ : Unit) := …` only when it is called. So
a chunk is a function of `Unit` in a module of its own (or one module for the chunks of a cube),
and the module of a part imports only the chunks that it loads: its statement is
`checkConePart … (chunkOf [((3, .inl 6), chunk03In0006), …]) … r = true` with a local table of these
chunks. The last module has the table of all chunks (`coneChunks`, a table for every cube) and
gets the statement for it by `checkConePart_of_load check_part_NNN rfl`: `checkConePart` depends
only on the chunks that the part loads (`checkConePart_congr`), and the two tables agree there
by reduction of the lookup, with no chunk evaluated. The reader of a chunk file is
`componentsOfExport` (`KLRW/Certificate/ExportChunks.lean`); it takes the state of the source of
a component from its first term, so it needs no summands.

*The script* `scripts/klrw_cone_chunks.py` writes such a case from a cone file of
`scripts/klrw_cone.py` or `klrw_gen cone`: the files of the summands and of the chunks, the
modules `Setup` (summands, named states, keys, parts), `Summands` (`checkConeSummands`), one data
module for a chunk or for a cube (`--block-data`), one module `PartNNN` for a part, and the last
module, which evaluates nothing. The labels are the homological degrees, or with
`--chunk-bits T` the numbers of the summands without their last `T` binary digits. By default
there is a part for the leading maps of each cube and a part for the rows of each cube and
label, which also tests the two chunks of the label, split further by `--rows N`;
`--block-parts` makes one part for each cube, for small cases.

*The generator.* `klrw_gen cone --chunks DIR [--chunk-bits T]` writes the cone in this form
itself: `summands.json`, a file for every chunk, and `index.json` with the labels of the
summands and for every chunk its size and the cubes and labels of its targets. The script takes
the folder in the place of the cone file. It then reads the index only, and a part loads the
chunks of all cubes and labels that its two chunks reach, which can be more than its rows
need. `klrw_gen cone --out` is unchanged, byte for byte, on `D₄`, `sl₅ ω₂` and `sl₆ ω₂`.

*Checks.*

* `KLRW/Certificate/Cases/Sl4Omega2ConeChunks.lean` is in the build: 96 summands, 451 components, 22
  chunks with labels for 8 summands each (`--chunk-bits 3`), 6 parts (one for each cube). Its
  `resolution` has the type of
  `Sl4Omega2Cone.resolution` and depends on 7 axioms of `native_decide` (six parts and
  `check_summands`). The library theorems depend on `propext`, `Classical.choice` and
  `Quot.sound` only.
* The cone of `D₄ ω₁` (512 summands, 4141 components) from the folders of the generator, built
  in the default build: with the homological degrees as labels and `--rows 16`, 97 chunks and
  72 parts; with `--chunk-bits 3`, 120 chunks and 72 parts. Each resolution has the type of
  `D4Omega1Cone.resolution`, with the same named states, and depends on 73 such axioms (72
  parts and `check_summands`). Not kept in the repository.
* The two folders of chunks of `D₄` are partitions of the differential of the cone file, with
  the labels, the sizes and the targets that the index states (a script of mine compares them).
* Ten controls on the `sl₄` case, each a statement `… = false` proved by `native_decide`: a
  part whose load lacks a chunk that its rows need; a part that tests the leading maps of a
  cube without one of the chunks inside it; two chunks exchanged in the table; the two chunks
  of a label exchanged; a chunk replaced by the empty list; a component dropped from a chunk
  inside a cube; a coefficient doubled in a chunk between cubes; a part removed from the list
  (`checkConeSummands`); a label removed from every part (`checkConeSummands`); and the degrees
  as labels with the chunks of the index ranges. All are rejected, and the honest part is
  accepted in the same file.

*The first two cubes of `E₆ ω₁` in chunks (2026-12-26).* A measurement of what a part costs.
It is not a certificate of anything: two cubes of 27 are not a cone for the cup module
(`checkConeSummands` fails for them), and only single parts were given to Lean.

*The data.* `klrw_gen cone E 6 6 "W6 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4 V2 V6 V5 V4 V3 V1 W1"
--max-level 1 --lift --no-check --jobs 1 --chunks DIR --chunk-bits 8` attaches the second cube
in 21 minutes on one thread, with less than 1 GB of memory, and writes 131 072 summands and
4 902 181 components (2 452 815 of them between the cubes) in 768 chunks of 256 summands each:
3.8 GB of JSON, and 31 MB for the summands.

*Where the targets of a row lie.* A summand of a cube is a number of 16 binary digits. The
components between the two cubes change this number in 0 to 16 digits (4 or 6 for two thirds
of them: 65 536 components change none, 261 672 two, 790 887 four, 832 132 six, 402 444 eight,
90 496 ten, 9285 twelve, 361 fourteen, 2 all sixteen), and the components inside the second
cube in 1 to 13 digits. So no division of a cube into ranges of summands keeps the targets of
a range of rows together, and a part must load many chunks. With the chunks that the index of
the generator names, a part of 256 rows of the second cube loads 3 to 343 chunks (median 41):
144 000 terms in the median, 830 000 on average, 2.6 million at the ninth decile and
12.8 million at most (2.4 GB of JSON). The rows need less than that. A summand of the second
cube has on average 19 components inside the cube and 37 to the first cube (284 terms), and
its row needs the components that start at these 56 targets, about 6000 terms; the heavy
parts are heavy because a whole chunk is loaded for a few of its summands.

*What the row test multiplies* (a count over all chunk files): for the rows of the first
cube 19.1 million two-step paths and 20.5 million products of two terms, for the rows of the
second cube 87.7 million paths and 475.5 million products of two terms. For a part of the
second cube the number of products is 6952 at least, 326 000 in the median, 1.86 million on
average, 6.5 million at the ninth decile and 19.2 million at most.

*Lean.* The case was written from the folder by `scripts/klrw_cone_chunks.py` (768 data
modules, 514 parts) and single parts were built with `lakefile.compiled.toml`. The first six
parts below are accepted; the seventh was stopped. The time is that of the module of the
part, on one core, next to two other jobs.

| part (cube, label) | components | terms | paths | products of terms | module |
|---|---|---|---|---|---|
| 1, 256 | 1 424 | 1 424 | 6 952 | 6 952 | 5.4 s |
| 1, 329 | 2 704 | 2 704 | 24 696 | 24 696 | 8.2 s |
| 0, 100 | 2 848 | 2 848 | 25 216 | 25 216 | 11 s |
| 1, 279 | 4 164 | 4 164 | 52 390 | 52 390 | 13 s |
| 1, 377 | 8 881 | 9 456 | 164 454 | 177 775 | 69 s |
| 1, 388 | 7 410 | 17 944 | 88 456 | 216 706 | 68 s |
| 1, 422 | 23 850 | 453 274 | 425 312 | 7 008 648 | stopped at 56 min of CPU |

* A module with the same imports that loads its chunks and tests no rows takes 7.5 s, so the
  time is the row test: 0.1 to 0.35 ms for a product of two terms in the first six parts. The
  seventh, with 7.0 million products, had no result after 3374 s of CPU, which is more than
  0.48 ms for a product; I stopped it.
  The test read the components from a table (at that time), so this is the arithmetic:
  the elements between the cubes are long words. A row of a cube with a block of 14 strands
  costs about as much for each path (the cubes of the weights 2 and 24 below), a row of a cube
  with small blocks about 0.05 ms.
* Memory: the process of a part has 3.5 to 5.3 GB resident at its peak, of which 0.8 GB
  (2.4 GB in the seventh part) are its own; the rest are the mapped files of the libraries,
  which processes share.
* Around the parts: the module `Setup` (the keys and the 514 parts, 410 KB) takes 64 to 72 s,
  once; a data module takes 4 s; and Lake leaves a file of 5 MB for every module in the build
  folder. For the whole cone, with 27 × 512 chunks, a data module should hold the chunks of
  many labels: a chunk is a function and is read only when a part calls it.
* *The limit of the elaborator.* The part of the label 377 failed at first, after its
  evaluation, with "maximum number of heartbeats (200000) has been reached" at `isDefEq`. Lean
  counts a compiled evaluation against this limit (the profiler shows 73.5 s of evaluation
  and 15 ms of elaboration), and the next unification of a long term then stops. The statement
  had the table of 75 chunks and the part inline. The script now writes them as definitions
  (`chunksNNN` in the module of the part, `partNNN` in `Setup`), and the same part passes with
  the default limit. The cube cases have short statements and never met this.

*What this says about the cone of `E₆ ω₁`, as an estimate.* At 0.1 to 0.35 ms for a product
of two terms the rows of the second cube take 13 to 46 CPU-hours, against 0.3 to 1.7
CPU-hours for a cube alone. The cone has 27 cubes, and a later cube has components
to several earlier ones, so the whole check is at least several hundred CPU-hours and may be
thousands. I cannot narrow this here: it needs the components of the later cubes.

*Open for `E₆ ω₁`.*

1. *The generator* writes the chunks itself but still attaches the cubes one after the other
   and keeps the cone in memory (under 1 GB for two cubes; the whole cone has of the order of
   10⁸ components). §11.15 has the estimate for its run.
2. *What a part loads.* The script should name for a part the chunks that its rows need, from
   the chunk files, and not all that its two chunks reach; and the labels may have to be finer
   than 256 summands. Both make more and smaller modules.
3. *The arithmetic* of long words is where the time goes. I have not profiled it.

*What a part loads, measured (2026-12-26; point 2 above).* `scripts/study/chunk_loads.py` reads
the chunk files of the two cubes once (135 s, 1 GB) and divides the components again for labels
of `2^T` summands. For the parts of the second cube, in terms: "loads" is what the chunks of a
part hold, "needs" is what starts at the targets of its rows.

| `T` | chunks, parts (both cubes) | chunks of a part: median, max | loads: median, mean, max | needs: median, mean, max | loads, sum |
|---|---|---|---|---|---|
| 8 | 768, 512 | 41, 343 | 144 000, 831 000, 12.8 M | 101 000, 476 000, 3.97 M | 213 M |
| 7 | 1 536, 1 024 | 53, 467 | 92 000, 554 000, 8.49 M | 57 000, 284 000, 2.87 M | 284 M |
| 6 | 3 072, 2 048 | 61, 593 | 52 000, 298 000, 4.16 M | 36 000, 170 000, 2.12 M | 305 M |
| 4 | 12 288, 8 192 | 77, 1085 | 17 000, 95 000, 1.65 M | 11 000, 53 000, 970 000 | 387 M |
| 3 | 24 576, 16 384 | 72, 1328 | 8 300, 45 000, 1.07 M | 6 000, 30 000, 788 000 | 372 M |

So a part loads 1.4 times what it needs in the median and 1.7 times on average: naming the
chunks by rows would gain little. Finer labels lower the largest part and raise the sum, and
they make the last module slower, because a part finds a chunk in the table of all chunks by a
search along the list. Labels of 256 summands stay.

*The layout of the modules.* For 27 cubes the layout above would have 13 568 data modules and
6 939 modules of parts, and two modules with a definition or a proof for every part. The script
now has three options, all off by default (the example in the build is written byte for byte as
before): `--data-group G` puts the chunks of `G` labels of a cube into one module (each chunk is
still a function of its own), `--parts-per-module M` puts `M` parts into one module, with one
theorem for each, and `--block-setup` divides `Setup` and the last module by cube (`SetupKK`,
`Parts`, `Comps`, `ChecksKK`). With `G = M = 8` the whole cone has 864 data modules and 868
modules of parts. Tested: `D₄ ω₁` from its folder with `G = 3`, `M = 5` and `--block-setup`
builds in the default build (24 data modules, 15 modules of parts, 72 parts), its `states` are
those of `D4Omega1Cone` by `rfl`, its `resolution` has the type of `D4Omega1Cone.resolution`,
and its axioms are the standard three, `check_summands` and the 72 `check_part_NNN`. At the size
of two cubes of `E₆` only the elaboration was tried, with empty data files and no evaluation:
`Setup` takes 49 s undivided and 13 s and 27 s for the two cubes divided, and the proofs by `rfl`
that a part loads the chunks it names need `maxRecDepth 4000` and no heartbeat limit from about
60 chunks on, which `ChecksKK` sets. Without `--block-setup` the last module sets neither and
would probably fail at this size; that was not built.

*The row test by insertion (2026-12-26).* A profile of the row test on these parts showed
that 88% of its time is the library normalizer on words that are not in its table: it plans
every rewriting step from the whole word. The parts are now tested by another algorithm
(`KLRW/Straightening/Insertion.lean`): the word of a first component is straightened once,
and the generators of each second component are inserted into it one at a time from the left;
a generator moves to its place by local swaps, and the correction terms of the relations are
inserted in the same way. The entries of a row are added up in a search tree by the hashes of
the words (`KLRW/Certificate/RowInsertion.lean`). `checkPartRows` uses this test; the statement
of `check_ofChunks` is unchanged. The same seven modules, from the build logs (other jobs were
running; a module that tests no rows takes 7.5 s):

| part (cube, label) | products of terms | library row test | by insertion |
|---|---|---|---|
| 1, 256 | 6 952 | 5.4 s | 5.2 s |
| 1, 329 | 24 696 | 8.2 s | 6.8 s |
| 0, 100 | 25 216 | 11 s | 6.0 s |
| 1, 279 | 52 390 | 13 s | 6.1 s |
| 1, 377 | 177 775 | 69 s | 9.3 s |
| 1, 388 | 216 706 | 68 s | 8.5 s |
| 1, 422 | 7 008 648 | stopped at 56 min of CPU | 368 s |

* The heavy part is accepted, at 0.05 ms for a product of two terms; in the two parts before
  it the time of the test falls from about 60 s to 1 or 2 s. From the count above, the 475.5
  million products of the rows of the second cube are about 7 CPU-hours at this rate, where
  the library test would need tens. This is an estimate from one part.
* What is proved: the test is sound (`KLRW.Straightening.value_insertWord`: inserting a word
  multiplies the value in the algebra by its generators;
  `KLRW.Certificate.checkRow_of_checkRowByInsertion`: a row that passes passes `checkRow`, by
  the completeness of the library zero test). What is not proved: that the test accepts
  every valid row (that the results are normal forms).
* Termination is proved. The first version had a bound on the depth of the recursion
  (`insertDepth`, one million). It is gone: `insertGen` is defined by well-founded recursion
  on `KLRW.Straightening.insertMeasure` (the number of crossings; then a crossing is smaller
  than a dot; then the position of the crossing, or the length of the word for a dot), which
  needs that no result has more crossings than the word that it straightens. The heavy part
  took 380.6 s with this version and 374.2 s before it, one run each on a shared machine.
* The heavy part had 4.9 GB resident at its peak.

*What limits the whole cone, beyond the row test.* Every part reads all summands (10 s and
270 MB for two cubes, so the summands need chunks too); a data module leaves its JSON four more
times in the build folder (hundreds of GB for the whole cone); and the search for a chunk
should not be linear. None of the three is done.

*The cube of the weight 2.* The state is `W1 V1 V3 V4 V5 V6 V2 V4 V5 V3 V4 V1 V3 V2 V4 W6 V6 V5`,
with blocks of 14 and 2 strands. `klrw_gen cube` writes the cubes of the two blocks in 9 s (the
block of 14 strands has 16 384 summands and 234 517 components; 640 of its vertices come from
the triangular lifting of §11.14, with dots and coefficients `±2`), and
`scripts/klrw_cube.py --parts` writes the Lean case from them. The product has 4 × 16 384
summands and 1 003 604 components. Built with `lakefile.compiled.toml` and the table-based
checks, three modules at a time:

| module | time (wall) |
| --- | ---: |
| the two blocks and the product (`E6Omega1Cube02`) | 1902 s |
| the 16 row modules, each | 68 to 593 s |
| the 16 row modules, sum | 4003 s |
| whole build, CPU | 5481 s |

With the generation and the check of the archive this is 1.54 CPU-hours, and a Lean process
used about 3.6 GB. The four row modules with the rows 12 288 to 16 383 of each quarter took 499
to 593 s, the others 68 to 241 s. My estimate of 4 to 5 CPU-hours (§11.16) came from 32 rows in
two of the expensive ranges. The archive `data/e6_omega1_cube02.tar.xz` was accepted by
`scripts/klrw_check_archive.py` (2 theorems, 20 checks by `native_decide`); it is 2.3 MB, most
of it the file of the block of 14 strands.

*The cube of the weight 24* is the mirror case: the state is
`W1 V1 V3 W6 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4 V2 V6 V5 V4`, with blocks of 2 and 14 strands, and
the product has 16 384 × 4 summands and 1 007 632 components. The same build: the module of
the two blocks and the product 2013 s, the 16 row modules 43 to 1239 s (sum 4096 s; here the
rows of the product follow the order of the large block, and the last four modules, with its
last quarter, took 226 to 1239 s), whole build 6178 s of CPU, with generation and archive
check 1.73 CPU-hours. The archive `data/e6_omega1_cube24.tar.xz` (2.3 MB) was accepted
by `scripts/klrw_check_archive.py` in the same way.

*The cube of the weight 1* (2026-12-26) is the first with a block of 15 strands: the state is
`W1 V1 V3 V4 V5 V6 V2 V4 V5 V3 V4 V1 V3 V2 V4 V5 W6 V6`, with blocks of 15 strands and of 1
strand. The generator writes the cube of the large block in 79 s (32 768 summands, 579 488
components); the product has 32 768 × 2 summands and 1 191 744 components. The build ran
with two jobs while other builds used the same four cores, so the times of single modules
are upper bounds: the module of the two blocks and the product 9571 s, the 16 row modules 115
to 1597 s (sum 7528 s), whole build 16 698 s of CPU in 14 841 s. With generation and archive
check this is 4.69 CPU-hours, 2.7 times the weight 24. The archive
`data/e6_omega1_cube01.tar.xz` (5.8 MB) was accepted by `scripts/klrw_check_archive.py`
(2 theorems, 20 checks by `native_decide`). Most of the time is the one module that checks
the cube of the 15-strand block inside one evaluation; it is the part that will grow again
for the blocks of 16 strands.

*The cube of the weight 25* (2026-12-26) is the mirror case: the state is
`W1 V1 W6 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4 V2 V6 V5 V4 V3`, with blocks of 1 strand and of 15
strands. The cube of the large block has 32 768 summands and 576 686 components (62 s); the
product has 2 × 32 768 summands and 1 186 140 components. The build ran with two jobs beside
other builds: the module of the two blocks and the product 10 697 s, the 16 row modules 102
to 2036 s (sum 8997 s), whole build 16 823 s of CPU in 16 296 s. With generation and archive
check this is 4.72 CPU-hours, the same as the weight 1. The archive
`data/e6_omega1_cube25.tar.xz` (5.7 MB) was accepted by `scripts/klrw_check_archive.py`
(2 theorems, 20 checks by `native_decide`).

*The checks of the single blocks are not used.* A case of `scripts/klrw_cube.py` checked
the cube of each block on its own (`klrw_certificate`) in its first module, before the
product. The two theorems of a case rest on the 20 checks of the product only, so these
checks of the blocks prove nothing that is used. For the four cubes above the first module
took 1902, 2013, 9571 and 10 697 s; that is where the block of 15 strands cost most. With
the option `--no-block-checks` the script declares the two cubes as data only.

*The cube of the weight 0* (2026-12-26) has one block: the state is
`W1 V1 V3 V4 V5 V6 V2 V4 V5 V3 V4 V1 V3 V2 V4 V5 V6 W6`, all 16 black strands between the
two red ones, and the last block is empty. The generator writes the cube of the block of
16 strands in 134 s (65 536 summands, 1 257 622 components; 2599 of its vertices come from
the triangular lifting); the product with the cube of the empty block, one summand, has the
same summands and components. The case was written with `--no-block-checks`. The build ran
with two jobs beside other builds: the first module 17 s, the 16 row modules 366 to 3153 s
(sum 18 526 s of wall time on a machine with more runnable processes than cores), the
module of the theorems 318 s, whole build 13 525 s of CPU in 11 734 s; one Lean process
used 6.8 GB. With generation and archive check this is 3.8 CPU-hours, less than the cubes
with a block of 15 strands, because of the option. The archive
`data/e6_omega1_cube00.tar.xz` (12.7 MB) was accepted by `scripts/klrw_check_archive.py`
(2 theorems, 20 checks by `native_decide`).

*The cube of the weight 26* (2026-12-27) is the mirror case: the state is
`W1 W6 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4 V2 V6 V5 V4 V3 V1`, the first block is empty and the
last block has all 16 black strands. The generator writes its cube in 99 s (65 536
summands, 1 252 144 components; 2629 vertices come from the triangular lifting). The case
was written with `--no-block-checks` and built with two jobs beside other builds. The
machine restarted about 22 minutes into the build; the first module and the row modules
0, 1, 2 and 4 were finished by then, and the second run did not build them again (the
generator is deterministic, and a module records the hash of its data). The second run
built the other twelve row modules in 318 to 2297 s each (sum 10 369 s) and the module of
the theorems in 256 s: 9998 s of CPU in 7658 s; one Lean process used 7.1 GB. With
generation and archive check the second run is 2.85 CPU-hours. The first run is not
recorded; with two jobs for 22 minutes it is at most 0.75 CPU-hours, so the cube cost
between 2.85 and 3.6 CPU-hours. The archive `data/e6_omega1_cube26.tar.xz` (12.5 MB) was
accepted by `scripts/klrw_check_archive.py` (2 theorems, 20 checks by `native_decide`).

*All 27 cubes.* The six cubes with a block of 14 to 16 strands took 19.3 CPU-hours
together (1.54, 1.73, 4.69, 4.72, 3.84 and 2.85, the last without its first run); the 20
cubes with blocks of at most 13 strands other than the weight 13 of §11.9 took 15.0
CPU-hours. Every archive was checked against the library as it was when the cube was
built. None has been checked again against the library as the review of §13 of
`docs/plan-structure-theorem.md` has changed it since. (Added on 2026-12-29: the weight 6
was checked again on 2026-12-27 and 2026-12-28, see `data/README.md`, and is in the list
of the workflow on GitHub; the other 26 were not checked again.)

### 11.18 Preparing the run on a cluster (2026-12-28)

You asked to prepare the cone of cubes of `E₆ ω₁` for a cluster ("Run 1 and 2", item 1). An agent
wrote the scripts and measured; the numbers below are its measurements unless marked "re-run".

*Summary.*

* `scripts/cluster/` divides the cone of cubes into jobs, from the generator to the axioms of the
  theorem. The case `D₄ ω₁` ran through all stages this way (91 jobs), and Lean accepts its
  `resolution` (re-run by me: 91 of 91 jobs, 0.17 CPU-hours).
* `klrw_gen slices` computes the cone in slices, one for a cube and a homological degree, each in
  a process of its own. The files are the same, byte for byte, as from one run (re-run: twelve
  comparisons on `sl₄ ω₂`, `D₄ ω₁`, `sl₅ ω₂`).
* Nothing of the cone of `E₆ ω₁` was run on a cluster, and no cluster was available for a test:
  `slurm.sh` was only parsed. A first measurement up to the degree 5 of the cone says that **the
  whole run is not feasible with the present generator**: the third cube costs far more than the
  second one, and one of its slices needs more than 12 GB.
* The first thing to run is the third cube alone, on one node with much memory.

*What the theorem needs.* `coneCertificateResolution` for `structureE6` and `KLRWParams.one ℤ
(dynkinE 6)`, applied to 27 named states and a certificate in chunks, gives the resolution of the
cyclic module of the first state. Its two hypotheses follow from one global check,
`checkConeSummands`, and one check `checkConePart` for each part. With 256 summands in a chunk there
are 27 · 257 = 6939 parts. This statement elaborates for `E₆` with the checks as hypotheses, and
depends on the three standard axioms (a scratch file of the agent, compiled again by me in 17 s; it
is not in the repository). The first state is not the `cupObject` of the library, but in its far
class, so the library's equivalence of cup modules applies; the scratch file proves this, and the
composite is not in the library. The 27 cubes that Lean accepted (§11.17) are not used: the parts
test the cubes again.

*The slices.* A component lowers the homological degree by one. So the components from the summands
of degree `d` depend only on those from degree `d - 1`, and the slices of one degree of the cone do
not wait for each other. A job reads one degree of the cone and not all of it.

*The third cube of `E₆ ω₁`.* One thread, `--lift`. The table has the terms of the components to the
cubes before, and the ratio to the second cube (the cube 1) in the same inner degree. The columns
for `D₅ ω₅` have the same ratio in the complete case that comes closest.

| cube | level | inner degree | terms | ratio | `D₅ ω₅` | products `d ; d`, ratio | `D₅ ω₅` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 2 | 1 | 327 | 5.7 | 3.5 | 11.9 | 7.6 |
| 2 | 2 | 2 | 10 243 | 9.9 | 3.5 | 13.2 | 5.1 |
| 2 | 2 | 3 | 280 405 | 21.5 | 3.0 | 24.2 | 4.2 |
| 3 | 3 | 1 | 2 513 | 44 | 14 | 152 | 51 |
| 3 | 3 | 2 | 110 691 | 107 | 12 | 198 | 28 |
| 4 | 4 | 1 | 24 105 | 423 | 41 | 2 238 | 235 |
| 6 | 5 | 0 | 3 073 | 3 073 | 77 | | |

In `D₅ ω₅` the ratio of the third cube falls with the inner degree. In `E₆` it rises, as far as it
was measured. The slice of the third cube in inner degree 3 took 102 s against 2.0 s for the second
cube, and one of its linear systems has 293 370 unknowns; the agent reports that it aborted under a
limit of 5 GB for its addresses. The slice in inner degree 4 was killed at 12.2 GB, without a
result. The middle degree is 8. Which target needs the memory was not found out; the likely place
is the linear system of one target. I compared the table with the recorded statistics of the
slices; I did not run the measurement again (22 CPU-minutes, more than 12 GB).

*Costs.* "Measured" is a number of §11.13 to §11.17 or of this section. The column for 27 cubes is
an extrapolation, and its lower ends assume that `E₆` grows like `D₅ ω₅`, whose 15 cubes after the
first cost 70 times (terms), 189 times (time) and 200 times (products) the first of them. The
table above says that this is too low, by a factor between 1.6 and 40 where a comparison is
possible. No upper end is known.

| stage | jobs | measured | all 27 cubes, a guess |
| --- | ---: | --- | --- |
| blocks and cubes | 1 | 444 s, below 1 GB | the same |
| slices | 442 | cube 1: 1067 s, 0.5 GB in degree 5 | above 50 CPU-hours, likely above 1000 |
| chunks | 27 | 2 cubes: 3.8 GB of JSON | above 200 GB, likely above 1 TB |
| data modules | 27 | 4 s for a module | hundreds of CPU-hours or more |
| `checkConeSummands`, set-up | 2 | 10 s, 270 MB for 131 072 summands | minutes, 4 GB |
| the summands in every part | | 10 s for 131 072 summands | 260 CPU-hours |
| rows of the parts | 6939 | cube 1: about 7 CPU-hours | above 1400, likely above 10⁴ CPU-hours |
| last modules | 30 | `D₄`: 209 s | not known |

The extrapolation is weak: it rests on five degrees of 32, and on cases with at most 10
black strands, against 16 for `E₆ ω₁`.

*What is missing for `E₆`.* No theorem is missing. Missing are

1. a generator that solves large systems in bounded memory, or avoids them. This comes first;
2. the summands in chunks: today every part evaluates all 1 769 472 of them;
3. a lookup of chunks and keys that is not a linear search;
4. a more compact format of the data, and data that is not stored again in the compiled files;
5. the case files, which the scripts write from the chunks.

*The first stage.* `local --until attach-02-16` computes the third cube, 34 slices with those of
the second cube. It tests `d ∘ d = 0` for the cone of the first three cubes and counts its
components, terms and products exactly. This is a result about an explicit complex, computed by the
generator and not proved in Lean. It replaces the guess for the third cube by a measurement, and
decides whether the format and the checks can carry the rest. If its ratio to the second cube
exceeds about 20 in products, the rows of that cube alone cost more than 100 CPU-hours in Lean.
Set `KLRW_GEN_MEMORY` (megabytes) for this run: the generator does not stop by itself, and during
the measurement here it used up the memory of the machine once.

*Tests on `D₄ ω₁`* (8 cubes, 512 summands, 72 parts), by the agent.

* All 91 jobs ran, 783 CPU-seconds, and `collect` accepts. `resolution` depends on 76 axioms: the
  three standard ones, 72 parts and `checkConeSummands`.
* After one compiled file of the parts was removed, that job and the four jobs after it ran again,
  and no others.
* With a generator that changes the sign of one coefficient, the job of the parts fails, since
  `checkConePart` evaluates to `false`, and `collect` refuses. A data file changed after its module
  was built is found by its hash, and `collect` refuses.

*Re-run by me.* The 41 tests of the generator pass (`cargo test --release --locked --offline`).
The old generator and the new one write the same files (`cone --out`, `cone --chunks`, and the
folder from `slices`) for `sl₄ ω₂`, `D₄ ω₁` and `sl₅ ω₂`, with and without `--lift` and
`--chunk-bits`. With the generator stages alone (61 jobs) a removed slice made exactly the 29 jobs
that depend on it run again. The complete case ran once more, one job at a time: 91 of 91 jobs,
618 CPU-seconds, at most 3.3 GB in a Lean job and 6.6 GB in the job that reads the axioms;
`collect` accepts, and `resolution` depends on 76 axioms. I did not repeat the two controls with a
wrong generator and a changed data file.

The files of the test case are not in the repository. `slurm.sh` has not run on a cluster.

### 11.19 The generator: what is missing, and a plan (2026-12-28)

(The stages G0 to G4 of this plan are done, and their results are in §11.20.)

You asked what exactly is missing in the generator, and for a plan. The numbers of this section
are my own measurements, with a copy of the crate that prints a line for each large linear system
(the copy is not in the repository; the generator of the repository is unchanged). One thread,
`--lift`, the first three cubes of `E₆ ω₁`. "Slice `(k, h)`" is the cube `k` in the inner degree
`h`.

*What the generator does for one summand.* Let `a` be a summand of the new cube. The components
from `a` to the cubes before are found one target `c` at a time, from the last target to the
first. At `c` the condition `d ∘ d = 0` is a linear system: the unknowns are the coefficients of
basis words `w` in the components `a → b`, for the summands `b` whose last component goes to `c`;
the column of `(b, w)` is the product of `w` with the component `b → c`; the right side is what
the components found so far leave at `c`. The space of all words is far too large, so the unknowns
are proposed by *division*: for a word of the right side, the words `w` whose product can have it
as a leading term. A round of division proposes unknowns for the words of the right side; the next
round for all new words in the columns of the round before; after four rounds all basis words are
tried by their number of dots. After each round the system is solved, and a solution is
*size-reduced* (made short with the kernel of the system), because what a long solution leaves at
the later targets is long as well.

*The measurements.*

| slice | variant | time | most memory | terms |
| --- | --- | ---: | ---: | ---: |
| (2, 3) | the generator as it is | 94 s | 4.1 GB | 280 405 |
| (2, 3) | solvability tested first | 58 s | 0.53 GB | 280 405, the same file |
| (2, 3) | no size reduction | 63 s | 0.48 GB | 388 068 |
| (2, 4) | solvability tested first, 7 GB allowed | stopped after 716 s | above 7 GB | no result |
| (2, 4) | solvability tested first, no size reduction above 150 000 unknowns | 1396 s | 3.5 GB | 6 676 334 |

The slices before these (the second cube up to the inner degree 3, the third up to the inner
degree 2) take about 2 s each or less, and `(1, 4)` takes 9 s.

* *Slice (2, 3) as it is.* Of the 94 s, 51 s are the solver, 12 s the division, 8 s the products
  for the columns and 3 s the products for the later targets; about 19 s are not attributed. Of the
  solver's time on the systems with more than 20 000 unknowns (47 s), 40 s go to attempts that end
  with "no solution". The largest system has 281 261 unknowns, 64 378 rows and 495 340 entries. It
  is the third round of a target and has no solution. Finding that out takes 28 s, and the
  4.1 GB of the slice are reached in attempts of this kind, because the solver first brings the
  whole system to echelon form together with the matrix of the column operations (15.4 million
  entries, up to 4 367 in one column). That matrix is only needed for the size reduction of a
  solution.
* *Solvability tested first.* The crate has a second elimination that keeps no such matrix. If it
  runs first and the size reduction only for systems that have a solution, the slice is written
  byte for byte as before, in 58 s and with 0.53 GB.
* *No size reduction.* The solutions have 38 % more terms, and the slice takes longer than with
  it (63 s), since the division and the products grow with the solutions. So the size reduction
  cannot simply be left out.
* *Slice (2, 4).* With the solvability test the run passes the place where the present generator
  fails, and stops later, at a target whose first round (176 884 unknowns) has no solution and
  whose second round has 616 083 unknowns, 136 446 rows and 974 233 entries. Up to there the 30
  systems above 100 000 unknowns that were solved have 18 unknowns for each term of their
  solution.
* *Slice (2, 4) without size reduction for the large systems.* The slice finishes, for the first
  time: 1396 s, 3.5 GB, 202 211 components and 6 676 334 terms, in a file of 357 MB. The same
  degree of the second cube has 23 863 components and 112 863 terms, in 9 s. The systems have up to
  2 671 960 unknowns and the solutions up to 449 056 terms. So the ratio of the terms to the
  second cube is at most 59 in the inner degree 4; it is an upper bound, because a part of the
  solutions is not reduced, which on `(2, 3)` alone gave 38 % more.

*What is missing, exactly.*

1. *Attempts that fail cost as much as attempts that succeed*, in time and in memory. Measured
   above; the remedy is tested on one slice.
2. *Nothing is kept from one round to the next.* Every round builds the system and its echelon
   form again from the first column.
3. *The size reduction needs the whole kernel.* It is computed from the matrix of the column
   operations, which has 5 to 55 entries for each unknown. A reduction is needed that looks only
   at the unknowns near the solution.
4. *The unknowns grow faster than the solutions.* A round proposes unknowns for every new word of
   every column of the round before, whether a solution needs that word or not: 176 884 unknowns
   become 616 083. The division has to ask only for the words that the system cannot reach yet,
   which are the words of the right side after it is reduced by the columns.
5. *A slice is all or nothing.* No bound on the memory of one system other than the limit of the
   process, no result for the summands that are done when the process stops, and no record of
   where the time and the memory go (the lines printed for this section are not in the crate).
6. *The size of the answer is not known.* Of the third cube, 5 of 17 inner degrees are computed
   (the fifth only without the size reduction), and nothing of the 24 cubes after it. The terms
   of the third cube are 5.7, 9.9 and 21.5 times those of the second in the inner degrees 1, 2
   and 3 (§11.18), and at most 59 times in the inner degree 4. The second cube has 18.6 million
   terms in all (§11.15), and its rows cost
   about 7 CPU-hours in Lean (§11.17). If the ratio stays near 50 up to the middle degree 8, the
   third cube alone has about 10⁹ terms and costs hundreds of CPU-hours in Lean; this is a
   guess from four degrees. A better solver makes the computation possible; it does not make
   the answer smaller. Whether the cone of cubes of `E₆ ω₁` can be written down and checked at
   all is decided by this number, and no change of the generator can promise it.

After the generator come the points 2 to 5 of §11.18 (the summands in chunks, the lookup, the
format, the case files); they are on the side of Lean and of the scripts and are not part of this
plan.

*The plan.* Each stage ends with a test that anyone can repeat, and the stages G1 to G4 keep the
rule that the complete small cases (`sl₄ ω₂`, `D₄ ω₁`, `sl₅ ω₂`, `D₅ ω₅`) still square to zero and
are accepted by the checks of the crate. Where a stage must not change the output, the files are
compared byte for byte.

| stage | what | test and goal |
| --- | --- | --- |
| G0 | The measurement in the crate: with a variable `KLRW_TRACE` a line for each system (unknowns, rows, entries, rounds, time, memory, terms of the solution) and for each slice (time by part, most memory). A script that runs a fixed list of slices: `(1, 5)`, `(2, 3)`, `(2, 4)`, `(3, 2)` of `E₆ ω₁` and the small cases. A profile of the 19 s that are not attributed. | The table of this section is produced by one command. |
| G1 | The solvability test before every size reduction (remedy for 1). | Same bytes on the twelve comparisons of §11.18 and on the slices up to `(2, 3)`; `(2, 3)` below 60 s and 0.6 GB. |
| G2 | One elimination for a target that takes new columns round after round, without the matrix of the column operations, with entries of 32 bits and a second pass with large numbers when one overflows (remedy for 2). | No system is built twice; the solver's part of `(2, 3)` below 5 s; the system of 616 083 unknowns below 2 GB. |
| G3 | Size reduction near the solution (remedy for 3): the columns are taken in the order of the rounds, so that the first solution uses the simplest words, and it is then reduced inside the small system of the unknowns that share a row with it. | On every slice that the present generator finishes, at most 5 % more terms than today; no echelon form with column operations for more than 50 000 unknowns. |
| G4 | Division by need (remedy for 4): after a round without solution, only the words of the reduced right side ask for new unknowns. The number of rounds is then not fixed. | On `(2, 4)` no system above 150 000 unknowns (today 616 083); all 17 slices of the third cube with at most 4 GB each. |
| G5 | The third cube, complete: its 17 slices, the test `d ∘ d = 0` of the cone of three cubes, and the exact counts of components, terms and products. This is a computation of tens of CPU-hours at least and waits for your word. | Decides the route: if the third cube has more than about 20 times the products of the second, its rows alone cost more than 100 CPU-hours in Lean (§11.18), and the cone of 27 cubes is out of reach of a check on one machine. |
| G6 | For the cluster (remedy for 5): the rows of a slice are written summand by summand, and a slice that was stopped goes on where it stopped; a bound on the memory of one system, after which the target is solved without size reduction and the slice records that; the chunks are written in a binary format directly from the slices. | A slice that is stopped and started again gives the same file as one run. |

G0 and G1 are a few hours of work, G2 to G4 a few days, with most of the time in the experiments of
G3 and G4; none of them needs more than minutes of computing for its tests. G5 is the first step
that costs real computing time.

*What could go wrong.* G3 and G4 are designs, not measured remedies: the reduction near the solution
may give longer solutions than the reduction with the whole kernel, and the division by need may
need many rounds. Both are tested against the present output on the slices that finish today. If
the third cube turns out too large (G5), the remaining options are the ones of §11.6 and §11.12:
the existence theorem with explicit summands and leading terms, which is proved for `E₆ ω₁`, or
the minimal complex, whose differential is smaller and for which no generator of this size
exists.

### 11.20 The generator after the remedies 1 to 4, and how the cone grows (2026-12-29)

You asked to run the remedies 1 to 4, to test them, to have them reviewed, and then to see how
much better one can do. In short:

* **The remedies are in the generator** (`scripts/klrw_gen`, new option `--by-need`; stages G0 to
  G4 of §11.19) and do what a solver can do. The slice `(2, 3)` takes 11 s and 223 MB instead of
  59 s and 453 MB. The slice `(2, 4)`, which did not finish with a size reduction, takes 124 s
  and 543 MB and has 1.97 million terms (6.7 million without size reduction, §11.19).
* **The obstacle that is left is the size of the answer.** Computed one degree of the cone after
  the other, the components between the cubes have 15 times as many terms in the degree 6 as in
  the degree 5, and 12 times as many in the degree 7 as in the degree 6. The cone has 33 degrees.
  This is measured for the degrees 1 to 7 only; what it means for the whole cone is an estimate,
  at the end of this section.

"Slice `(k, h)`" is the cube `k` in the inner degree `h`, as before; the cubes are numbered from
0. The *level* of a cube is the degree of its standard module in the complex of standard modules
(0, 1, 2, 3, 4, 4, 5, 5, 6, 6, … for the cubes 0, 1, 2, …, up to 16), and the slice `(k, h)` lies
in the degree `level(k) + h` of the cone. All numbers are my own runs on this machine, one thread
unless said, with the generator of this commit.

**What is in the crate.**

| stage | what | where |
| --- | --- | --- |
| G0 | With the variable `KLRW_TRACE=N`: a line for each system with at least `N` unknowns and one for each slice (time by part, most memory). A script with a fixed list of cones and slices. | `src/trace.rs`, `benchmark.py` |
| G1 | The old methods test first whether a system has a solution, without the record of the column operations; only then the size reduction. Their output is the same byte for byte. | `solver::solvable`, `System::solve` |
| G2 | One elimination for a target that takes new columns round after round, with numbers of 32 bits and a second pass with 128 bits. | `src/growing.rs` |
| G3 | Size reduction near the solution: at most 200 unknowns of the solution that share rows, with at most 2000 unknowns near them, all others fixed; up to three passes. | `need::shorten_near` |
| G4 | Division by need: after a round without solution only the words that are left of the right side ask for new unknowns; when division gives none, the words near them, then basis words in batches of 2000. | `src/cone/need.rs` |

`--by-need` (for `cone` and `slices start`) turns G2 to G4 on. It finds other components than
`--lift`, so the method is kept in `case.json` and in the hash of the binary files, and the files
of the two methods do not mix. The driver of `scripts/cluster` has the key `by_need`.

**The slices, old and new method.** One thread; `largest` is the most unknowns of one system.

| slice | summands | `--lift`: components | terms | seconds | MB | largest | `--by-need`: components | terms | seconds | MB | largest |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `(1, 3)` | 560 | 3745 | 13 067 | 2.1 | 212 | 77 199 | 4115 | 12 410 | 0.4 | 109 | 2005 |
| `(1, 4)` | 1820 | 23 863 | 112 863 | 8.6 | 221 | 80 774 | 24 633 | 91 167 | 2.6 | 115 | 4234 |
| `(1, 5)` | 4368 | 101 304 | 619 594 | 28.8 | 248 | 76 310 | 101 197 | 463 532 | 14.1 | 137 | 4975 |
| `(2, 2)` | 120 | 2688 | 10 243 | 1.6 | 125 | 14 923 | 2707 | 8395 | 0.8 | 117 | 9520 |
| `(2, 3)` | 560 | 28 736 | 280 405 | 58.7 | 453 | 293 370 | 25 831 | 150 185 | 11.2 | 223 | 94 376 |
| `(2, 4)` | 1820 | does not finish in 12 GB | | | | | 156 117 | 1 966 673 | 124.0 | 543 | 197 130 |

Of the 124 s of `(2, 4)`: 20 s division, 0.4 s the search for near words, 15 s the products for
the columns, 4 s the elimination, 24 s the size reduction, 30 s the products for the later
targets, 31 s the rest (right sides, rows, files). No part dominates any more.

**The goals of §11.19 against the results.**

| stage | goal | result |
| --- | --- | --- |
| G1 | same bytes; `(2, 3)` below 60 s and 0.6 GB | met: 16 cone files and 13 files of `E₆ ω₁` equal; 51 to 59 s, 453 MB |
| G2 | no system built twice; the solver's part of `(2, 3)` below 5 s | met with `--by-need`: 0.4 s |
| G3 | at most 5 % more terms than today on every slice that finishes today | **missed** on five slices of the second cube: 13 to 20 % more terms on `(1, 9)` to `(1, 12)`, 8 % on `(1, 2)`; 4 to 46 % fewer on `(1, 3)` to `(1, 7)` and on `(2, 1)` to `(2, 3)`; the second cube as a whole the same (below) |
| G4 | on `(2, 4)` no system above 150 000 unknowns; the 17 slices of the third cube with at most 4 GB each | **missed** on the first count (197 130, against 616 083 before); the second is not tested beyond `(2, 5)` (below) |

**The complete second cube** (all 17 slices, two threads): with `--by-need` 2 538 163 components
and 18 572 586 terms in at most 910 thread-seconds; with `--lift` (§11.15) 2 452 815 components
and 18 587 893 terms in 1069 s. By the inner degree, the terms with `--by-need` against those
with `--lift`: 5 to 25 % fewer in the degrees 3 to 7 (at 6: 1 629 419 against 2 078 328), 2 %
more at 8, and 13 to 20 % more in the degrees 9 to 12 (at 10: 2 179 784 against 1 811 099).
There the systems of the old method are small, and its size reduction, which sees the whole
system, does better than the reduction near the solution in a system with fewer unknowns. A
simple gain is open here (the whole-system reduction for small systems); it would not change
what follows. So on the second cube the new method gives the same size and little speed; its
gain is on the large systems of the later cubes.

**The complete small cones** (components and terms of the whole differential):

| case | `--lift` | `--by-need` |
| --- | --- | --- |
| `sl₃ ω₁` | 24, 24 | 24, 24 |
| `sl₄ ω₂` | 450, 460 | 450, 460 |
| `D₄ ω₁` | 4138, 4387 | 4143, 4365 |
| `sl₅ ω₂` | 5479, 5879 | 5421, 5786 |
| `D₅ ω₁` | 31 307, 34 623 | 30 814, 33 359 |
| `sl₆ ω₂` | 54 580, 63 139 | 52 456, 59 137 |

**The constants do not matter much.** On `(2, 3)` (150 185 terms): ten passes instead of three, the
same; ten passes on parts of 1000 with 10 000 neighbours, 149 005; 4 or 128 parts of the words that
are left instead of 32, 151 011 and 150 969. Without any size reduction: 198 057. So the size
reduction gives a quarter, and tuning it less than 1 %.

**Tests.** (1) The 54 tests of the crate, 13 of them new. (2) Old methods: 16 cone files (`sl₃
ω₁`, `sl₄ ω₂`, `D₄ ω₁`, `sl₅ ω₂`; with and without `--lift`; `--out` and `--chunks`) and 13
files of `E₆ ω₁` (the nine slices `(1, 0)` to `(2, 3)`, three cubes, `case.json`) are the same
bytes as those of the generator before the change. (3) `--by-need`: the slices `(2, 3)` and
`(2, 4)` pass the generator's test of `d ∘ d = 0` (`--check`), and they are the same bytes with
one and with two threads.
(4) Lean: the cone of `D₄ ω₁` made with `--by-need` (4143 components), written as a case by
`scripts/klrw_cone.py`, is accepted (`lake env lean`, 42 s; axioms: the three standard ones and
the two `native_decide` checks of a cone case). It is not in the build.

**Review.** Two reviewers (linear algebra; lifting, options, tests and documents) read the patch
and ran their own tests. Their findings and what was done:

* A solution with entries beyond 64 bits made the new solvability test of the *old* method stop
  with an error where the old code had an answer (seen on a constructed chain of 70 columns, not
  on our data): the test no longer computes a solution; the growing elimination computes such a
  solution again with all columns; the size reduction keeps the solution when its numbers exceed
  128 bits.
* No solution was tested against its system unless `--check` was given: now every solution of
  `--by-need` is (the times of the table include this test).
* The lists of chunks of a folder that was started again with the other method were accepted by
  `slices index`: they now carry the hash of the case.
* Missing tests: the option, the search for near words, the basis words. Added; in the runs of
  the reviewer a binary without the search, without the basis words or with other constants
  fails them.
* Wording ("fewer terms" was too strong), the meaning of `largest`, the variable in the usage.

Both looked at the repairs again: nothing blocking. **Left open:** the later steps of the basis
words (with dots) and the return from them to division are used on `E₆` but covered by no test of
the crate; beyond 128 bits the generator stops with an error, as before; the type `Leaf` serves
both methods and should be split when the old method is removed.

**The cone, one degree after the other.** A slice needs all slices one degree lower in the cone. So
I computed the cone by its degrees, for all cubes: the degrees 1 to 6 (27 slices, 6.6 CPU-minutes)
and, on 2026-12-29, the degree 7 (11 slices, 2.5 CPU-hours, three or four runs at a time; the
largest run used 2.3 GB). The table has the summands of the cubes 1 and later (the cube 0 has no
components to earlier cubes), their components to earlier cubes and the terms of these.

| degree of the cone | summands | components to earlier cubes | terms | seconds | terms / component | of all pairs |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 1 | 1 | 1 | 0 | 1.0 | |
| 2 | 17 | 36 | 63 | 0 | 1.8 | 13 % |
| 3 | 137 | 654 | 1469 | 0.2 | 2.2 | 3.9 % |
| 4 | 698 | 8191 | 23 546 | 1 | 2.9 | 2.0 % |
| 5 | 2534 | 78 374 | 360 890 | 21 | 4.6 | 1.6 % |
| 6 | 7022 | 592 740 | 5 654 058 | 375 | 9.5 | 1.6 % |
| 7 | 15 590 | 3 400 243 | 67 723 154 | 9121 | 19.9 | 2.1 % |
| 8 | 28 851 | 14 115 319 | 516 936 841 | 86394 | 36.6 | 2.7 % |

"Of all pairs": the components as a share of all pairs (a summand, a summand of a cube of lower
level one degree below). The whole cone has 1.0 · 10¹¹ such pairs.

*The degree 8 (2026-12-28 to 2026-12-30).* All 14 slices are done; the times of the runs add up to
24 hours, most of them with two threads. The degree has 4.2 times the components and 7.6 times the
terms of the degree 7. The largest slices are `(3, 5)` with 108, `(5, 4)` with 101 and `(4, 4)`
with 89 million terms. A run of the degree 8 holds all of the degree 7 in memory, 4.3 GB, and
needs 0.35 to 0.4 GB more for each million terms that it finds, so the six slices from `(6, 3)` on
do not fit into the 16 GB in one piece. They were computed in 15 to 33 pieces each (a scratch
change of the crate, not committed: a run takes a range of the summands of a slice; two slices
computed in pieces and joined are, byte for byte, the files of the run in one piece). Every
solution was tested against its system; the test of `d ∘ d = 0` (`--check`) was run on five small
parts only, the slices `(12, 0)`, `(13, 0)`, `(14, 0)` and two of the 32 pieces of `(5, 4)`, and
they pass.

**This is the limit of this machine.** A run of the degree 9 would hold all of the degree 8 in
memory, about 33 GB by the ratio of the terms, before it finds a single term. The data of the
degree 8 are on the scratch disk of the session only; they are not archived, because the cone of
all cubes is not the route any more (below, and §11.21 to §11.29).

*Where the components go.* The slices of the degree 6, with the components to the cube 0 alone.
The cube 0 has `C(16, 5)` = 4368 summands in the degree 5.

| slice | summands | components | to the cube 0 | per summand | of the 4368 |
| --- | --- | --- | --- | --- | --- |
| `(1, 5)` | 4368 | 101 197 | 101 197 | 23 | 0.5 % |
| `(2, 4)` | 1820 | 156 117 | 133 846 | 74 | 1.7 % |
| `(3, 3)` | 560 | 129 894 | 104 633 | 187 | 4.3 % |
| `(4, 2)` | 120 | 76 850 | 58 686 | 489 | 11 % |
| `(5, 2)` | 120 | 82 254 | 63 806 | 532 | 12 % |
| `(6, 1)` | 16 | 22 088 | 16 389 | 1024 | 23 % |
| `(7, 1)` | 16 | 20 280 | 14 957 | 935 | 21 % |
| `(8, 0)` | 1 | 1808 | 1334 | 1334 | 31 % |
| `(9, 0)` | 1 | 2252 | 1598 | 1598 | 37 % |

So 84 % of the components of this degree go to the cube that is farthest away, and the first
summand of a cube of level 6 maps to a third of all summands of the cube 0 in its degree. In the
language of the iterated cone: the component from a cube of level `L` to a cube of level `L - r` is
the correction of order `r`, and the corrections of the highest order are the most numerous: for
`(4, 2)` there are 344, 2534, 15 286, 58 686 of the orders 1, 2, 3, 4, which is 2.4 %, 3.8 %, 7.0 %
and 11 % of the pairs of summands in question. In the small cones this is not visible, because
their cubes are small: by the order `r` = 1, 2, … the components are 1181, 760, 474, 79, 17 for `D₄
ω₁` and 12 266, 11 925, 7468, 3280, 725, 15, 1 for `sl₆ ω₂`.

**What this means for `E₆ ω₁` (an estimate, not a measurement).** The time grows a little faster
than the terms (about 60 µs for a term in the degrees 5 and 6, 135 µs in the degree 7 and 167 µs
in the degree 8, where several threads or runs shared the machine). If the share of all pairs
stays between 2 and 3 %, the cone has 2 to 3 · 10⁹ components between the cubes. The terms of a
component have doubled from the degree 5 to the degree 6 and again to the degree 7, and grew by a
factor of 1.8 to the degree 8; I see no reason why they should stop soon, so 10¹¹ terms is a low
guess for the whole cone: at least some thousand CPU-hours for the generator, a certificate of the
order of a terabyte, and a check in Lean whose cost grows faster than the terms (it multiplies two
components for every path of two steps; the rows of the second cube, with 18.6 million terms, are
estimated at 7 CPU-hours, §11.17). The estimate of §11.6, 10⁸ components for the whole cone, was
too low by a factor of ten or more. **I do not think the cone of all 27 cubes with these lifts is
a certificate that can be checked, on a cluster or not**, and I would not run G5 (the third cube
alone is within reach, an estimated 1 to 2 · 10⁹ terms, but it decides nothing any more).

**What could be tried instead.** None of this is started.

1. *Lifts with fewer far corrections.* (Tested on 2026-12-29: §11.22. Another choice saves a
   constant factor and does not change the growth.) The lifts are not unique: any two differ by a
   change of basis that is triangular for the order of the cubes. The generator takes each solution
   as short as it can, but does not look at what its choice costs the later targets. The data says
   where the size is: in the corrections of high order to the first cubes. Whether a better choice
   makes them few is not known. The degrees 1 to 6 of `E₆ ω₁` are the place to test it, since the
   small cones do not show the effect, and a run of them takes minutes.
2. *Cancel after each cube.* (Tested on 2026-12-29: §11.21, which also corrects this paragraph.)
   The far corrections exist because the cone keeps every summand of every cube. One can instead
   attach one cube, cancel the contractible parts (pairs of summands joined by an isomorphism), and
   attach the next cube to the smaller complex that is left. Lean has both steps (the cone lemma of
   §11.3 and the retract of §11.12), so a certificate would be a chain of small steps, and the last
   complex is the minimal one: an estimated 2.6 to 3.2 million indecomposable summands and about
   10⁸ components of one or two terms (§2.2, extrapolated), at least a thousand times fewer terms
   than the cone. Not known: whether the complexes in between stay sparse (they are not resolutions
   of simple modules, so nothing forces their differentials to be linear), and what the maps of the
   retracts cost. Missing in the generator: the cancellation, and the summands for a label that
   occurs three times (§11.12). A test on `D₅ ω₁` and `sl₆ ω₂`, and on the degrees 1 to 6 of `E₆
   ω₁`, needs development but little computing.
3. *What is proved stays.* For `E₆ ω₁`: the resolution exists, with explicit summands and
   leading terms (`exists_projectiveResolution_cupModule`); the 27 cubes are verified one by one
   (§11.16, §11.17); the presentation and the rank of the cup module (§8). Explicit resolutions
   with their proofs exist up to 10 strands.

### 11.21 Test: cancelling after each cube (2026-12-29)

This is the test of the option 2 of §11.20. The result in short:

* **It works where it can be run completely.** On the eight cases that are small enough, the
  cancellation gives a complex with the summands of the known minimal resolution, and its
  components are small: at most 5 terms, where the cone has up to 319.
* **It is simpler than the option said.** Nothing cancels between two different cubes. It is
  enough to make each cube minimal on its own.
* **For `E₆ ω₁` it was not finished**, in any degree of the cone: the summands of `E₆` could not be
  split fast enough by the method of the test.
* **`E₆ ω₁` needs the number 2 inverted.** Over `ℤ` the first term of the cone does not split;
  where 2 is invertible it splits into two. None of the smaller cases shows this. Decision of
  2026-12-29: the minimal resolution is stated in characteristic 0, with coefficients in `ℚ`, or
  in `ℤ[1/N]` for a number `N` that the computation finds; there is no separate case for the
  characteristic 2. For `E₆ ω₁` the computation of §11.26 finds `N = 2`.

Nothing of this section is in the repository: the test is a changed copy of the crate in a
scratch folder, written by a subagent. I re-ran its eight complete cases myself and read the
parts of the program that count and test; the statement about the number 2 I computed with two
other programs. No statement of this section is proved in Lean. A second subagent refereed the
section on 2026-12-29; its corrections are worked in, and its findings are in the paragraph
"The referee" below.

**What cancels.** I first looked for the easy case, two summands `A e_Y` of the cone joined by
an isomorphism. There are none: in the cones of `sl₃ ω₁`, `sl₄ ω₂`, `D₄ ω₁`, `sl₅ ω₂`, `D₅ ω₁`
and `sl₆ ω₂` no component between two cubes joins two summands with the same state, and none
is a diagram of far crossings alone with a coefficient `± 1`. (So the sentence of §11.20 about
"pairs of summands joined by an isomorphism" was too simple.) What cancels are *pieces* of the
summands. A summand `A e_Y` in which a label occurs twice is a direct sum of smaller projective
modules, with shifts of the degree. The two rules that give most pieces are

```
i i   = i⁽²⁾⟨-1⟩ ⊕ i⁽²⁾⟨1⟩          i j i = i⁽²⁾ j ⊕ j i⁽²⁾      (i and j joined in the diagram)
```

where `i⁽²⁾` is two strands of the label `i` with the idempotent of the divided power. With a
label three times there are pieces that are not of this kind (the test finds them by solving for
idempotents in the endomorphisms of degree 0).

**Why the cancellation itself is cheap (an argument on paper; read by the referee, who found
the conclusion right and corrected the sign and two justifications).** A *piece* is an
indecomposable projective module `P` with the shift of the degree in which it is equal to its
own dual (for a divided power `i⁽²⁾` this is the shift of the rules above). Write a piece that
sits in the degree `h` of the cone as `P⟨h - D⟩`: the number `D` says how far its shift is from
the shift of a linear complex. Over a field of characteristic 0, between two pieces there are no
elements of negative degree, and in degree 0 only the multiples of the identity of one piece.
This positivity is a theorem about these algebras: Webster, *Weighted Khovanov–Lauda–Rouquier
algebras*, arXiv:1209.2463, the corollary on positive gradings (4.7 in the referee's count), and
*Canonical bases and higher representation theory*, arXiv:1209.0051, the proposition that
identifies the algebra with free strands with an algebra of extensions of perverse sheaves (8.6)
and what follows it. Both need a field of characteristic 0 and a symmetric Cartan matrix; they
are stated for one choice of the parameters, and for a diagram without cycles all unit
parameters give isomorphic algebras (in Lean, §9.9 of `docs/plan-structure-theorem.md`). I
checked that the two statements are in the sources and say this; I did not read their proofs.
So a component of the differential lowers `D` by at most 1, and the part that lowers it by
exactly 1 is a matrix of numbers. The minimal complex is the homology of this matrix of numbers,
with the differential that the other components induce on it. *If the minimal resolution is
linear*, it sits at `D = 0`. Then only the pieces with `D = -1, 0, 1` are needed, the
elimination is one of numbers, and the corrections of higher order of the usual formula vanish
(they would end in `D ≥ 1`, where there is no homology). Linearity is known for the eight cases
below from their complexes; for `E₆ ω₁` it is an assumption (it is what the geometry predicts, and
nothing here proves it). The program does this: it splits the summands, keeps the pieces with
`D = -1, 0, 1`, and eliminates the entries that are numbers, with pivots inside one cube only.
The pieces with `|D| = 2` that the program drops matter for one line of its log: in six of the
eight cases some pieces with `D = ±1` are left over at the end. They are not homology: they
cancel against the dropped pieces with `|D| = 2` (computed by the referee with all pieces kept:
the homology of the numbers at every `D ≠ 0` is zero in all eight cases; I re-ran `D₄ ω₁` and
`sl₅ ω₂`).

**The eight cases (computed; re-run by me).** "Cone" is the cone of cubes made with
`--by-need`, "minimal" is the result. A component is one nonzero entry of the differential, a
term one diagram with its coefficient.

| case | summands, cone | summands, minimal | components, cone → minimal | terms, cone → minimal | largest component | seconds |
| --- | --- | --- | --- | --- | --- | --- |
| `sl₃ ω₁` | 12 | 12 | 24 → 24 | 24 → 24 | 1 → 1 | 0 |
| `sl₄ ω₂` | 96 | 100 | 450 → 426 | 460 → 426 | 3 → 1 | 0 |
| `D₄ ω₁` | 512 | 554 | 4143 → 3683 | 4365 → 3683 | 8 → 1 | 0 |
| `sl₅ ω₂` | 640 | 692 | 5421 → 4706 | 5786 → 4706 | 8 → 1 | 0.1 |
| `D₅ ω₁` | 2560 | 2854 | 30 814 → 26 017 | 33 359 → 26 017 | 8 → 1 | 0.5 |
| `sl₆ ω₂` | 3840 | 4273 | 52 456 → 40 311 | 59 137 → 40 311 | 12 → 1 | 0.9 |
| `sl₆ ω₃` | 10 240 | 12 366 | 239 195 → 151 626 | 332 103 → 160 059 | 81 → 5 | 14 |
| `D₅ ω₅` | 16 384 | 20 108 | 619 419 → 282 380 | 1 144 242 → 303 285 | 319 → 5 | 85 |

* The summands of the result are the numbers of the minimal resolution that were known before:
  100, 554 and 692 from §11.12, 2854 and 4273 from the cases that Lean has checked
  (`docs/plan-ten-strands.md`), 12 366 and 20 108 from the complexes stored in the reference
  project (§5.2). The program does not contain these numbers.
* The number of components depends on the bases chosen for the pieces. The complexes known
  before have a few more: 26 816 (`D₅ ω₁`), 42 373 (`sl₆ ω₂`), 170 887 (`sl₆ ω₃`) and 318 706
  (`D₅ ω₅`).
* In every case: the square of the differential of the result is zero (4.5 million products for
  `D₅ ω₅`), every component of the cone has degree 1, and no entry that is a number is left
  between pieces of the same cube or of different cubes.
* **Exactness (computed by the referee on 2026-12-29; `D₄ ω₁` and `sl₅ ω₂` re-run by me on
  cones that I generated with the other lift).** Given that the cone is a resolution, which Lean
  proves, the result is exact over `ℚ` in all eight cases: the homology of the matrix of numbers
  is zero at every `D ≠ 0`, the rows of the result are independent, and for six cases a direct
  test of the ranks at all classes of states passes with no failure (for `sl₆ ω₃` and `D₅ ω₅` at
  a sample of the classes). This is a computation, not a proof in Lean; §11.23 has the Lean
  statement that turns such a complex into a verified resolution.
* The minimal complex has more summands than the cone (up to 23 % more), because the pieces are
  smaller than the summands `A e_Y`; it has fewer components and terms. The factor grows with
  the case: for the terms 1.08, 1.19, 1.23, 1.28, 1.47, 2.07, 3.77 in the order of the table.
  The last two cases are the ones with a label three times, as in `E₆`.
* **Every component of the result is one diagram.** In the basis of the diagrams with thick
  strands, each component has one term; the space of maps of degree 1 between its two pieces
  has rank 1 in every case. The coefficients are `± 1`, except 6 times 2 (`D₄ ω₁`), 142 times
  (`D₅ ω₁`), once (`sl₆ ω₂`), 225 times 2 and 3 times 3 (`sl₆ ω₃`), 1987 times 2 and 25 times 3
  (`D₅ ω₅`). The up to 5 terms of the table are these same components written in the basis of
  the repository.

**Cube by cube.** The program also prints the sizes for the first `k` cubes alone. Since its
pivots stay inside one cube and no number is left at the end, the minimal complex of the first
`k` cubes is a subcomplex of the final one: the cone of the cubes, each made minimal. Examples
(components, cone / minimal): `sl₆ ω₃`, first cube 3232 / 2890, all 20 cubes 239 195 / 151 626;
`D₅ ω₅`, first cube 7512 / 6509, all 16 cubes 619 419 / 282 380. The gain is largest in the
last cubes, where the cone has its corrections of high order: the last cube of `D₅ ω₅` has
109 450 components with 316 458 terms in the cone, and 16 572 components with 17 480 terms in
the minimal complex; for `sl₆ ω₃` 40 284 with 78 043 against 7466 with 7675. This answers the
open question of §11.20: the complexes in between stay sparse.

**`E₆ ω₁`: the number 2 (computed by me with two programs).** Let `Y` be the cup state of
`E₆ ω₁`; the algebra `A` has two red strands, with the labels `ω₁` and `ω₆` (the dual weight).
By the basis theorem the part of degree 0 of `e_Y A e_Y` has rank 2: of the 6912
permutations of the black strands that keep the labels, the identity and exactly one other have
degree 0, and none has negative degree. The other one exchanges the two strands with the label
5, the two with the label 3, and two pairs of strands with the label 4. Let `b` be its diagram.
Then

```
b · b = 2 b
```

(Python normalizer of the repository at parameters 1, and the Rust crate.) Consequences, by
hand:

* The idempotents of `ℤ ⊕ ℤ b` are 0 and 1. So `A e_Y` does not split over `ℤ`. Over a field of
  characteristic 2, `b² = 0`, and it does not split either.
* Where 2 is invertible, `b / 2` is an idempotent, and `A e_Y = A (1 - b/2) ⊕ A (b/2)`.
* `b` acts by 0 on the cup module, because it contains crossings of degree 1 and the cup module
  lives in one degree. So where 2 is invertible the projective cover of the cup module is
  `A (1 - b/2)`, a proper summand of `A e_Y`.
* So **the minimal resolution of the cup module of `E₆ ω₁` needs coefficients in which 2 is
  invertible**, and a complex over `ℤ` cannot be minimal. By the decision of 2026-12-29 the
  minimal resolution is stated in characteristic 0: over `ℚ`, or over `ℤ[1/N]` with a number `N`
  that the computation finds, and the characteristic 2 is not treated. The number 2 is the one
  prime that was seen, at the first summand; whether other primes occur at other summands is the
  subject of a separate examination (not finished when this was written). The theorems that are
  in Lean (existence, the cone of cubes) hold over every commutative ring and are not touched.
* In `D₄ ω₁` no permutation other than the identity has degree 0 on the cup state, and the eight
  cases above ran over `ℤ` without meeting a number that is not `± 1` where a unit was needed.

**`E₆ ω₁`: sizes.** No size of the minimal complex of `E₆ ω₁` was computed, in any degree. The test
splits a summand by solving for idempotents in its endomorphisms of degree 0. For words of 18
strands this took 20 to 157 seconds for single words, and the summands of the degrees up to 9 of
the cone have 106 989 classes of words. The runs for the degrees up to 1, 2 and 3 were stopped
after 10 to 15 minutes each. A count of the summands from the simple rules alone gave 1.87 million
for the whole complex, but it is not reliable (it is 4 and 7 % too low on `sl₆ ω₃` and `D₅ ω₅`, and
for `E₆` more than half of its pieces are of the kind the simple rules do not cover). As orders of
magnitude (guesses): about 2 million summands, and 55 to 80 million components if a summand has 30
to 40 of them (the complete cases have 12 to 14, the reference project counts 22.6 for `sl₇ ω₃`),
almost all of one term. The cone has an estimated 2 · 10⁹ components and more than 10¹¹ terms
(§11.20). (Since then the summands are counted: 2 744 870, §11.24. The guess for the components
stays a guess.)

**What follows for a generator.** The minimal complex is the object to compute, and it can be
computed cube by cube. Three things are missing, none started:

1. The pieces of the summands of `E₆ ω₁` without a search in the endomorphisms of 18-strand
   words: their list and multiplicities from the combinatorics of the canonical basis, as the
   reference project does it (its notes count 50 604 kinds of pieces for `E₆ ω₁`). Done since
   this was written: §11.24 (50 604 kinds, 2 744 870 pieces).
2. Coefficients in which 2 is invertible, in the generator and in the statement. For the
   statement this exists now: §11.23.
3. The components as unknown numbers: one number for each pair of pieces with a map of degree 1,
   and the equations `d² = 0`. In the complete cases every such space has rank 1.

On the Lean side the cone lemma of §11.3 is used with the minimal cubes in the place of the
cubes: each minimal cube is a retract of its cube (the 27 cubes of `E₆ ω₁` are verified, §11.17),
and the certificate is the 27 retracts and the components between the minimal cubes. This was a
design when the test was written; it is built and tested on `sl₄ ω₂` in §11.23.

**The referee (2026-12-29).** A subagent read this section against the programs, the logs and
the literature. The main result stands. Its corrections are worked into the text above: the sign
in `P⟨h - D⟩`, what a piece is, the references for the positivity and their hypotheses,
linearity of `E₆ ω₁` as an assumption, "subcomplex", the left-over pieces in the log, and the
two red strands. Two findings go beyond this section.

* *Form M3 does not test minimality of a linear complex.* Form M3 (§9.9 of
  `docs/plan-structure-theorem.md`) says that the differential induces the zero map on the
  homomorphisms to the cup module `L`. In a complex whose components all have positive degree
  this holds for the plain reason that `L` lives in one degree, and the cone of cubes is such a
  complex although it is not minimal: its summands `A e_Y` are not indecomposable. So M3 gives
  the groups `Ext^n(L, L)` from any such resolution, and minimality is the statement that the
  summands are indecomposable and no component is an isomorphism, which M3 does not see.
* *A consequence (paper and count by the referee, not in Lean).* From the cone of cubes,
  `Ext^n(L, L)` is free on the summands of degree `n` whose state is in the far class of the cup
  state, and each cube has exactly one such summand, in the degree twice the degree of its named
  state. For `E₆ ω₁` this gives total rank 27, in even degrees. Done since this was written: it
  is a theorem of the library, for every graph (§11.25).

### 11.22 Test: other lifts (2026-12-29)

This is the test of the option 1 of §11.20: can another choice of the lifts make the corrections to
the far cubes few? The result in short:

* **Another choice saves a constant factor and no more.** The best method found gives 27 % fewer
  components and 35 % fewer terms in the degree 5 of the cone of `E₆ ω₁`, and an estimated 24 %
  and 34 % in the degree 6.
* **The growth stays.** From one degree to the next the components grow by a factor of 8 to 9 and
  the terms by a factor of 13 to 16, with the best method as with the present one.
* **The corrections of high order shrink least**: by nothing if only the lower degrees are
  improved, and by an estimated 15 % with the best method.
* **For one summand most components cannot be removed** while the lower degrees are kept: in the
  degree 4 at most 13 to 14 % of them can go, by a bound that holds for every solution.
* **Not proved:** that no choice does better in the degrees from 6 on. The bounds are weak there,
  and there is no bound over all choices of the lower degrees at once.

So the size of the cone is not a matter of how the lifts are chosen, as far as this test reaches.
With §11.21 this leaves one route to an explicit resolution of `E₆ ω₁`: the minimal complex.

Nothing of this section is in the repository: the test is a changed copy of the crate in a scratch
folder, written by a subagent. What I checked myself is listed at the end.

**The freedom.** *Order* means the difference of the levels of the two cubes that a component
joins; the far corrections are the components of high order. The row of a summand `s` of the cone
degree `n` is determined up to this: two rows with the same leading terms differ by `w ∘ d`, where
`w` is any map from `s` to the summands of the cone degree `n` in the cubes of lower level. (The
difference of two rows is a cycle, the cone is exact, and `s` is projective.) A change of the row
of `s` changes what the later summands have to solve, so a choice is paid for or pays off later.

**The methods.** All of them use the same test of `d ∘ d = 0`.

* *Present*: the method of §11.20. Each target is solved in turn and each solution is made short.
* *Old*: the method before the remedies of §11.20.
* *No shortening*: the present method without the step that makes a solution short.
* *Look-ahead*: the shortening counts the terms that a solution causes in the right sides of the
  targets that come after it in the same row (second version: these and its own terms).
* *Joint*: when the row of a summand is found, the whole row is made shorter at once, by adding
  `w ∘ d` for the maps `w` that the program finds, as long as the row shrinks.
* *Smallest support*, for one summand: all maps `w` up to a bound are written into one linear
  system modulo a prime, a solution with few components is searched, and the row is then solved
  over `ℤ` with these components only. One summand of the degree 6 takes 15 to 20 minutes, so
  this measures what is possible and is not a method for whole slices.

**Whole degrees.** Components / terms between the cubes, cone of `E₆ ω₁`. The degree 6 is
computed with the present method on top of the lower degrees of each row, except in the last row.
"est." is an estimate: some or all of the slices are computed for a sample of their summands.

| method in the degrees 1 to 5 | degree 4 | degree 5 | degree 6 |
|---|---|---|---|
| present | 8191 / 23 546 | 78 374 / 360 890 | 592 740 / 5 654 058 |
| old | 7927 / 26 525 | 83 079 / 561 635 | est. 713 000 / 9.44 M |
| no shortening | 8774 / 27 138 | 88 044 / 497 663 | est. 655 000 / 6.98 M |
| look-ahead | 8256 / 23 572 | 78 789 / 354 959 | not run |
| look-ahead, second version | 8242 / 23 472 | 78 677 / 352 216 | est. 609 000 / 5.80 M |
| joint | 6409 / 17 539 | 57 271 / 235 118 | 526 224 / 4 770 491 |
| joint, and joint in the degree 6 | | | est. 449 000 / 3.71 M |

* The look-ahead changes nothing (under 3 %), so the cost is not that a solution ignores the
  later targets of its own row.
* The joint method is the only one that helps: factors 0.78 / 0.74 in the degree 4, 0.73 / 0.65 in
  the degree 5, and in the degree 6 0.89 / 0.84 if only the lower degrees are joint and an
  estimated 0.76 / 0.66 if the degree 6 is joint too. It takes 142 s for the degree 5, where the
  present method takes 21 s.
* Growth of the joint method: 8.9 / 13.4 from the degree 4 to 5 and an estimated 7.8 / 15.8 from 5
  to 6. The present method has 9.6 / 15.3 and 7.6 / 15.7.
* Components of the degree 6 by order 1 to 6. Present: 127 597, 161 132, 137 257, 131 514, 32 308,
  2932. Joint in the lower degrees only: 120 307, 125 668, 112 325, 132 570, 32 428, 2926. Joint
  in the degree 6 too (est.): 108 000, 101 000, 97 000, 112 000, 28 000, 2400. The orders 4 to 6
  hold 28 % of the components before and 32 % after.
* On the two small complete cones that were run with the joint method, `D₄ ω₁` and `sl₆ ω₃`, it
  does not help at all (2562 components against 2511, and 188 917 against 186 987).

**Single summands, lower degrees kept.** Components to the earlier cubes of the one summand of
the degree 0 of a cube, without the leading ones. *Forced*: the component is non-zero in every
solution. *Lower bound*: forced, plus one for each of a family of disjoint sets of components that
cannot all vanish. Both are computed modulo the prime 2 147 483 647, which is enough: a row over
`ℤ` gives a row modulo the prime with at most as many components.

| summand | cone degree | now | forced | lower bound | fewest found | over `ℤ` |
|---|---|---|---|---|---|---|
| (4, 0) | 4 | 171 | 104 | 149 | 153 | 153 |
| (5, 0) | 4 | 228 | 136 | 196 | 197 | 198 |
| (6, 0) | 5 | 810 | 103 | 425 | 595 | 595 |
| (8, 0) | 6 | 1807 | 23 | 134 | 1193 | 1193 |
| (9, 0) | 6 | 2250 | 136 | 767 | 1538 | not tried |

* For (8, 0) and (9, 0) only the maps `w` with at most 4 dots and 150 terms on the way are in the
  system, so "fewest found" is what this restricted search finds. Their forced components and
  lower bounds come from a coarser computation (modulo the dots at the source), which is valid
  but weak. For the other three summands all maps `w` are in the system.
* Fewer components are paid with longer ones: the row of (6, 0) goes from 3230 terms to 3946, the
  row of (8, 0) from 9200 to 13 323.
* For (4, 0) and (5, 0) the lower bounds on top of the lower degrees of the joint method are
  almost the same (142 and 188 modulo the dots, against 144 and 190), so the joint method does
  not open room in the next degree.

**What I checked.** I built the committed generator with one added mode that reads a stored slice
and tests `d ∘ d = 0` on each of its rows, so the data of the subagent are tested by a program it
did not write. A control (a slice of the joint method on top of the lower degrees of the present
method) is rejected.

* The present-method slices of the subagent, degrees 1 to 6, are the files of the run of §11.20,
  byte for byte.
* All slices of the degrees 1 to 5 of the methods old, no shortening, look-ahead (both) and joint
  pass, on every row, and so do the nine slices of the degree 6 on top of the joint method. The
  counts of the table for the joint method are those that my program reads from the stored rows.
* The rows over `ℤ` of (6, 0) and (8, 0) with 595 and 1193 components, written again into a
  folder of mine, pass.
* The forced components and the lower bounds of (4, 0) and (5, 0) come out the same when I run
  the program of the subagent again.
* Not checked by me: that this program computes the forced components and the lower bounds
  correctly (I read how they are defined, I did not recompute them with a second program); the
  estimates of the degree 6, which I only recomputed from the logs of the samples; the two small
  cones, which passed the test inside the changed program.

### 11.23 The minimal route in Lean: a cone over retracts of cubes (2026-12-29)

This is the Lean side of §11.21: a certificate for the minimal resolution that never names the
cone of cubes. It was written by a subagent and verified by me (the list of my checks is at the
end). The marks are: **[Lean]** proved in the library, **[computed]** a run of a program,
**[guess]** an estimate.

* **[Lean] The theorem.** Let `T` be a complex of summands `A g` (`g` an idempotent) whose
  summands are divided into blocks, one for each named state `Y k`, with the differential
  triangular for the blocks. If each block is a *retract* of the cube of `Y k` and the leading
  components between the blocks induce the maps between the standard modules, then `T` is a
  projective resolution of the cup module. The cone of the cubes is never built.
* **[Lean] The certificate.** A Boolean test `checkRetractCone` for data of this form, and its
  soundness: data that pass give a `ProjectiveResolution` of the cup module over every commutative
  ring to which the coefficients of the data map and in which the parameters are units.
* **[Lean] One case in the build:** `sl₄ ω₂`, a complex with 100 summands and 426 components, a
  projective resolution of the cup module over every commutative `ℚ`-algebra (parameters 1).
* **Not done.** The data for `E₆ ω₁` (the generator, items 1 and 3 of §11.21). The statement over
  `ℤ[1/N]` exists since the follow-on at the end of this section. That the complex of the case is
  minimal and linear is computed (§11.21), not stated in Lean. The theorem itself does not say that
  `T` is minimal: `T` is minimal if no component between two blocks is an isomorphism of summands,
  which held in the eight cases of §11.21 [computed] and is not known for `E₆ ω₁`. The program that
  wrote the data of the case is a scratch program and not in the repository yet.

**Words.** `A` is the KLRW algebra, `e_Y` the idempotent of a state `Y`, `L` the cup module. The
*named states* `Y k` are the representatives of the far classes of the states whose blocks are
minuscule words (27 for `E₆ ω₁`, 6 for `sl₄ ω₂`); the *degree* of `Y k` is the length of its last
block. The *standard module* of `Y k` is `A e_{Y k} / N_k`, and its *cube* `C_k` is the resolution
of §11.2, which starts with the summand `A e_{Y k}` (§10, §11.2). A matrix `f` of elements of
`A` between two complexes is a *chain map* if it commutes with the differentials.

**The statement** (`KLRW.IsRetractCone`, `KLRW.IsRetractCone.projectiveResolution` in
`KLRW/FreeStrand/RetractCone.lean`). The data are a complex `T`, an interval `[lo k, hi k)` of
its summands for each `k` (the *block* of `k`), and for each `k` four matrices over `A`. The
conditions are all equations:

1. *Order.* Every summand is in one block; the blocks are ordered by the degrees of the states;
   the differential goes from a summand to earlier summands only; there are no components
   between two different blocks of the same degree.
2. *Retract* (`KLRW.IsBlockRetract`, `KLRW/Exactness/BlockRetract.lean`). Two chain maps: the
   *inclusion* `f k` from the block to the cube `C_k` and the *retraction* `g k` from the cube to
   the block, with `f k` followed by `g k` the identity of the block. The degrees of the block
   are those of the cube raised by the degree of `Y k`.
3. *Degree zero* (witness `h₀ k`). At the first summand `A e_{Y k}` of the cube, `g k` followed
   by `f k` is the identity up to a boundary of the cube:
   `∑ a, g(v, a) f(a, v) + ∑ c, h₀(c) d_C(c, v) = e_{Y k}`.
4. *Leading components* (witness `h₁`). For two states `Y k`, `Y l` whose degrees differ by one,
   the components of `T` from the lowest degree of the block of `k` to the block of `l`, followed
   by `f l`, are `f k` followed by the map `moveElt (Y k) (Y l)` between the standard modules
   (§10.9), up to a boundary of the cube of `l`.

Why this is enough: a retract of an exact complex is exact, so by 2 each block resolves a module;
by 3 this module is the standard module, with the column of `f k` at `A e_{Y k}` as augmentation;
by 4 the blocks are glued along the complex of standard modules, which is exact (§10.12). The
proof goes through a version of the cone lemma of §11.3 in which a block may start with several
summands, or with a proper summand of `A e_Y` (`KLRW.IsAugmentedCone`,
`KLRW/FreeStrand/AugmentedCone.lean` and `NamedAugmentedCone.lean`). The conditions are equations,
so they survive a change of the ring of coefficients (`KLRW.IsRetractCone.map_baseChange`); that
the cubes are resolutions is a separate hypothesis (`KLRW.IsStandardResolution`), which the
library proves for every ring in which the parameters are units.

**The certificate** (`KLRW/Certificate/RetractCone.lean`, `RetractConeSoundness.lean`). Two rings
occur: `S₀` for the cubes (in practice `ℤ`) and `S` for the complex and the matrices (in practice
`ℚ`), with a homomorphism `φ : S₀ → S`. The reason is the number 2 of §11.21: the summands of a
minimal complex are `A g` with idempotents such as `b / 2`. The data:

* the complex `cert` over `S`, in the format of all certificates (§2 of the other plan), with the
  idempotent of each summand as an element;
* for each named state a `RetractBlock`: the state, its cube (a certificate over `S₀` that passes
  the tests of §11.11), the interval of the block, and four lists of entries: `inclusion`,
  `retraction`, `homotopy` (the row of `h₀` at the first summand of the cube) and `leading`
  (`h₁`).

`checkRetractCone` is the conjunction of: the test of the named states of §11.11; triangularity;
the order of the blocks; for each block the tests of its entries, of the two chain maps row by
row, and of the degree zero; and for each pair of blocks the test of the leading components. The
tests of rows have table versions for compiled code (`csimp`), as in §11.16. The theorem is
`KLRW.Certificate.retractConeResolution`: if the cubes pass their tests over `S₀` and `cert`
passes `RawCertificate.check` and `checkRetractCone` over `S`, then for every homomorphism
`ψ : S → R` to a commutative ring in which the images of the parameters are units, and for weight
zero, the base change of `cert` to `R` is a projective resolution of the cup module over `R`.
The general theorems use the three standard axioms only.

**The case** (`KLRW/Certificate/Cases/Sl4Omega2MinimalCone.lean`). `sl₄ ω₂`, the cup state
`R 2 3 1 2 R`, all parameters 1. The cone of the six cubes has 96 summands; the complex of the
case has 100 summands (20 of them with an idempotent of two terms) and 426 components, in six
blocks of 16, 17, 17, 17, 17 and 16 summands. Each block comes with about 20 entries of the
inclusion and 20 of the retraction; one block needs one entry of `h₀`, and no block needs `h₁`.
(The complex of §11.12 for this case also has 100 summands, and 435 components: the two
programs make different choices when they cancel.)
`resolution R` is the projective resolution over a commutative `ℚ`-algebra `R`, and
`resolution_complex` says that its complex is the complex of the data. The checks are compiled
evaluations (`native_decide`): one for the complex, one for `checkRetractCone`, and those of the
six cubes. The data could be chosen with integer coefficients in this case; one summand of each
block is rescaled by 2 on purpose, so that the coefficients `1/2` and `-1/2` occur and the
treatment of denominators is tested.

**What this means for `E₆ ω₁`** [guess for the sizes]. The 27 cubes are verified and archived
(§11.17). What is missing is the minimal complex with its 27 retracts, that is the generator. The
Lean cost is then the rows of the 27 inclusions and retractions (each row of a cube once, as in
the check of a cube) and the rows of the minimal complex; the cone of cubes with its hundreds of
millions of terms (§11.20) does not occur. The size of one retract of `E₆` was measured
afterwards: in this format it is too large (§11.27).

**The checks** (mine, 2026-12-29).

* Read in full: `BlockRetract.lean`, `FreeStrand/RetractCone.lean`, the case; all definitions of
  `Certificate/RetractCone.lean`; the last part of `RetractConeSoundness.lean` with the main
  theorem. Not read line by line: `AugmentedCone.lean`, `NamedAugmentedCone.lean`, the two
  base-change files, the exporter of blocks, and the first 500 lines of the soundness file (their
  statements are fixed by the theorems that use them, and Lean checks the proofs).
* Full build of the library with the ten new modules: no error, no new warning.
* `#print axioms` on twelve declarations: the nine general ones depend on `propext`,
  `Classical.choice` and `Quot.sound` only; `check_retractCone` on one compiled evaluation;
  `resolution` and `resolution_complex` on 14 (the complex, the cone test, and two for each of
  the six cubes).
* Controls of the case, on copies outside the repository, each compiled against the library:
  the unchanged copy is accepted; five corrupted copies are rejected. One coefficient of an
  inclusion changed from 1 to 2, the one homotopy witness removed, one entry of a retraction
  removed, and the interval of one block shortened by one are each rejected by
  `check_retractCone`; the sign of one component of the differential flipped is rejected by
  the test of `d ≫ d = 0` and by `check_retractCone`.
* The witness `leading` is empty in every block of the case in the build, so the case does not
  exercise `checkLeading` with a witness. For that there is test data of the subagent (the same
  100 summands with a changed differential of 430 components; block 0 has one `leading`
  entry). Evaluated by me against the library: `checkRetractCone` is true with the witness and
  false without it, false without the homotopy witness, false when one inclusion entry or one
  retraction entry is dropped (for each of the six blocks), false with a block missing, and
  false with a component of the differential dropped or emptied. The complex of this test data
  is not a certificate: it fails the basic check, because some components are not homogeneous
  (the component from summand 16 to summand 0 has a term without a dot and a term with one).
  So this tests the function `checkRetractCone` alone; it is not a second case.
* The 42 `\lean` tags of the new blueprint subsection resolve (`#check` on each, no error).
* **Independent review** of the ten files by a second subagent (27 findings; its report was read
  by me, its three test files not compiled again by me). No wrong theorem and no hole in the
  checker: every field of `KLRW.IsRetractCone` is covered by a test, and a failed lookup rejects.
  The findings were **open** in that commit; the follow-on below says which of them are done:
  * *Speed* [timed by the reviewer]: `RawMatrix.rows` builds its table again at every lookup,
    so the two table-based tests are quadratic (30 s for 4000 rows instead of 0.02 s). It does
    not affect soundness, and `sl₄ ω₂` is too small to show it.
  * *Scale*: the soundness theorem takes one Boolean for all blocks. For `E₆ ω₁` it needs a
    form with one test per block and ranges of rows, as the cone of cubes has (§11.17).
  * *Docstrings that say more than is proved*: `KLRW.IsStandardResolution` does not contain the
    conditions `deg_eq` and `leftIdem_eq` (they are fields of `KLRW.IsRetractCone`, so the
    theorems are right); the files and the case say "minimal" where nothing states minimality;
    the case's summary omits "all parameters 1".
  * *Structure*: `unop_flip_baseChange` exists twice; `KLRW.IsNamedCone` implies
    `KLRW.IsAugmentedCone` (proved by the reviewer in a test file), so the older cone files
    could be derived from the new ones; some lemmas are in the wrong file; one proof of 35 lines.


**The follow-on (2026-12-29, later the same day).** The same subagent continued on these files
after the review; the result is in the library since the commit of this paragraph.

* **[Lean] Coefficients.** `ℤ[1/N]` is the subring `KLRW.Certificate.intAway N` of `ℚ` (the
  fractions whose denominators divide a power of `N`; `KLRW/Certificate/IntAway.lean`). The
  same checker runs over it, with the arithmetic of `ℚ`, and it maps to every ring in which `N`
  is a unit (`intAwayLift`). So no second soundness proof was needed.
* **[Lean] All unit parameters.** The data are checked with the parameters 1. On a graph
  without cycles the resolution follows for all parameters that are units, by the rescaling of
  §9.9 of the other plan (`KLRW.KLRWRescaling.exists_projectiveResolution_map_rescale`,
  `KLRW/Exactness/RescaleResolution.lean`). The three theorems are in
  `KLRW/Certificate/RetractConeParams.lean`:
  `exists_projectiveResolution_of_checkRetractCone` (any `ψ : S → R`),
  `exists_projectiveResolution_of_isUnit_natCast` (data over `ℤ[1/N]`, every commutative ring
  in which `N` and the parameters are units) and
  `exists_projectiveResolution_of_checkRetractCone_int` (data over `ℤ`, every commutative ring
  in which the parameters are units).
* **[Lean] Data by integers.** A certificate over `ℤ[1/N]` can be given by integers with one
  divisor for each row (`RawCertificate.divRows`, `RetractBlock.divRows`,
  `KLRW/Certificate/RetractConeScaled.lean`); it is turned into an ordinary certificate over
  `ℤ[1/N]`, and the ordinary tests run on that.
* **[Lean] Three more cases for `sl₄ ω₂`**, next to the one over `ℚ`:
  `Sl4Omega2MinimalConeAway` (the same data over `ℤ[1/2]`: every commutative ring in which 2
  and the parameters are units, in particular every `ℚ`-algebra), `Sl4Omega2MinimalConeInt`
  (data without the artificial factor 2, over `ℤ`: every commutative ring in which the
  parameters are units) and `Sl4Omega2MinimalConeScaled` (integers with divisors; `cert_eq`
  and `mapCoeff_cert` say that it is the complex of the other two files). `E₆ ω₁` will need
  `N = 2` (§11.26).
* **The review findings.** Done: the table of rows is built once (`RawMatrix.rowTable`; the
  subagent measured 4000 rows in 22 ms instead of 6.4 s); the test of the entries of a block
  has a table version and tests more (entries of `homotopy` and `leading` must have the right
  source and target degrees); the soundness theorem has a form with one hypothesis for each
  block and each pair of blocks (`isRetractCone_of_checks`), and the tests of the rows of a
  block take ranges (`checkBlockRows_of_rows`); `KLRW.IsStandardResolution` is a structure
  that contains the conditions on degree and idempotent; the docstrings no longer say
  "minimal" where nothing proves it; the duplicate `unop_flip_baseChange` is gone;
  `KLRW.IsNamedCone` implies `KLRW.IsAugmentedCone` (`IsNamedCone.isAugmentedCone`).
  **Not done:** the older cone files are not derived from the new ones, and three structural
  findings on older files are untouched (they wait for a decision); every test still takes
  the whole complex `cert`, so for `E₆ ω₁` the complex cannot yet be split over modules;
  `checkLeading` has no ranges of rows.
* **A test of the leading witness with valid data** exists outside the library: the cone of the
  six unsplit cubes with one changed basis (96 summands, homogeneous, one `leading` entry).
  It is not a case of the build.

*Changes to declarations that were already in the library.* Removed: `RawMatrix.rows` with
its two lemmas, `checkBlockRowsImpl` with its `csimp` lemma, `checkCube_and` (now
`checkCube_iff`), and the fields `deg_eq` and `leftIdem_eq` of `KLRW.IsRetractCone` (now in
`KLRW.IsStandardResolution`). Renamed: `unop_flip_baseChange` to
`KLRWAlg.unop_flip_baseChange`; `IsAugmentedCone.cupAugmentation` and its three lemmas to
`namedCupAugmentation`. Restated: `isNamedFamily_of_checkNamedStates` (for a list of states),
`checkRetractCone_iff` (one condition for each pair of blocks), `checkBlockEntries` (tests
more). Some lemmas moved to the files of their definitions.

*My checks of the follow-on.*

* The patch (16 changed and 7 new Lean files) was read in full before it was applied.
* Full build of the library: 9532 jobs, no error, and no warning other than the 14 known
  `sorry` warnings of older files.
* `#print axioms` on 36 declarations. The 27 general ones depend on `propext`,
  `Classical.choice` and `Quot.sound` only. Of the cases: each `check_retractCone` and each of
  `cert_eq`, `mapCoeff_cert` depends on one compiled evaluation; the resolutions of
  `Sl4Omega2MinimalConeAway` and `Sl4Omega2MinimalConeInt` on 14 (the complex, the cone test,
  two for each of the six cubes), the one of `Sl4Omega2MinimalConeScaled` on 15 (also
  `cert_eq`). This is what their docstrings say.
* All declarations of the library before and after (9123 and 9251): 142 are new, 14 are gone
  (the removed and renamed ones above, with their generated companions), 16 have another type
  (the restated ones, the structure `KLRW.IsRetractCone` without its two fields, and lemmas
  on `mapCoeff` and `leftInterp` that were generalized when they moved), 11 have another body
  and the same type. Nothing else changed.
* Controls, compiled by me against the built library. The data with divisors: the unchanged
  data are accepted; rejected are the data with the divisors of the summands dropped, with one
  divisor changed from 1 to 4, with the divisors of the cubes dropped, with one entry of an
  inclusion dropped, with one entry of the differential dropped, and with one block dropped.
  With `N = 3` the reader refuses the coefficient `1/2` with a message; with `N = 6` it reads
  the data. The test data for the leading witness (96 summands, 454 components): the basic
  check and the cone test are true, and the cone test is false with the witness dropped, with
  the other sign, with a wrong source, with a homotopy entry at a wrong source, and with an
  extra entry from a wrong degree.
* Time, five runs each on this machine while two other cores were busy: the basic check of the
  complex 7.3 s over `ℤ`, 7.6 s over `ℚ`, 7.6 s over `ℤ[1/2]`; the cone test 2.5 s, 2.5 s,
  2.6 s. So at this size the arithmetic of `ℤ[1/2]` costs the same as that of `ℤ` and `ℚ`.
* The `\lean` tags of the blueprint resolve against the list of declarations (1255 tags; two
  wrong names in the new text were found by this and corrected).
* Not checked by me: the subagent's own timings of the table of rows, and its list of which
  review findings are done beyond what the declarations show.

### 11.24 The size of the minimal resolution of `E₆ ω₁`, from the canonical basis (2026-12-29)

This is item 1 of the list "What follows for a generator" in §11.21: the pieces of the summands
without a search for idempotents. The result in short:

* **The number of summands is known.** A projective resolution of the cup module `L` of `E₆ ω₁`
  by graded modules has at least **2 744 870** indecomposable summands, and the minimal one has
  exactly this number if the minimal resolutions of the 27 standard modules are linear (which
  is expected and holds in every case that was computed completely). The numbers per degree are
  in the table below.
* **The same program gives the right numbers in all eight complete cases**: degree by degree
  they are the numbers of summands of the minimal complexes that the cancellation of §11.21
  produced (12, 100, 554, 692, 2854, 4273, 12 366 and 20 108 summands).
* **It is a count.** No idempotent, no map and no differential is computed; nothing of this
  section is in Lean, and nothing here is proved about `E₆`.

Everything in this section is **[computed]** unless marked otherwise: by a program of a
subagent (Rust, standard library only; it is in the scratch folder of the session and not in the
repository), which I read in its counting parts, built again from its source and ran again as
said under "What I checked".

**Words used.** A *piece* is an indecomposable graded projective module that is a direct summand
of some `A e_Y`, with its shift of the degree. A *kind* is a piece up to shift and isomorphism.
`q` stands for the shift of the degree by one. The algebra is the one of the cone: black strands
of the 16 labels of the cup state, and two red strands (of the labels 1 and 6 for `E₆ ω₁`).

**Method.**

1. *The pairing* [paper argument of the subagent, tested by its program against the basis
   theorem: 20 000 pairs of states in each of four cases and 300 pairs for `E₆`, up to degree
   24; not re-run by me]. Let `M = U⁻ ⊗ V' ⊗ V` be the tensor product of the negative half of the
   quantum group with the two minuscule representations of the red strands. A word `Y` gives a
   vector of `M` (a black strand of label `i` acts by `F_i`, a red strand tensors with the
   highest weight vector), and for a suitable bilinear form on `M` the pairing of the vectors of
   `Y` and `Y'` is the graded rank of `e_Y A e_Y'`.
2. *The canonical basis.* `M` has a basis that is invariant under the bar involution and almost
   orthonormal for the form. The program computes it exactly: 50 604 elements up to the weight
   of the cup state for `E₆ ω₁`.
3. *Kinds are canonical basis elements* **[literature]**. Over a field of characteristic 0 the
   classes of the kinds are the elements of this basis. The subagent took this from the notes of
   the reference project (its Theorem 30.1, statement read only); the published statements are
   the ones cited in `docs/theory-cup-modules.md`, 4.1. Whether they cover exactly this algebra
   was not checked by anyone in this session. For 40 051 of the kinds no theorem is needed (see
   "whole" below).
4. *The class of `L`.* By the complex of standard modules (§10; exact in Lean) the class of `L`
   is the alternating sum of the classes of the 27 standard modules, with the shifts of their
   degrees. The program expands this sum in the canonical basis. The coefficient of a kind `b`
   is a polynomial `Σ_j c(b, j) q^j`.

**What the coefficients say** [paper, by me; it is the usual Euler characteristic argument]. In
any resolution of `L` by finitely many graded projective modules, the alternating sum over the
homological degrees of the number of copies of `b⟨j⟩` is `c(b, j)`. So the resolution has at
least `Σ |c(b, j)|` pieces. For `E₆ ω₁` this sum is 2 744 870. A *linear* resolution (the pieces
of homological degree `h` all have the shift `h`) has exactly `|c(b, h)|` copies of `b` in
degree `h`, and the sign of `c(b, h)` is then `(-1)^h`. The program finds this sign for every
coefficient, in `E₆ ω₁` and in the eight complete cases; this is necessary for linearity and
does not prove it. Linearity of the minimal resolution is a theorem only where a complete
complex was computed; for `E₆ ω₁` it is an assumption (`docs/theory-cup-modules.md`, 4.3, gives
an argument from the positivity and a duality that is only sketched there).

**The numbers for `E₆ ω₁`.**

| degree `h` | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| pieces | 1 | 180 | 1060 | 3200 | 7069 | 13 998 | 24 696 | 40 640 | 60 282 |

| degree `h` | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| pieces | 85 707 | 113 236 | 142 298 | 167 815 | 192 123 | 203 970 | 210 807 | 210 706 |

The degrees 17 to 32 repeat these numbers backwards (the number in degree `32 - h` is the
number in degree `h`), and the total is 2 744 870. More from the same run:

* All 50 604 kinds occur. A kind occurs at most 126 times in one degree.
* The cover of `L` occurs once in the degrees 0, 2, 4, 6, twice in 8, 10, 12, 14, three times
  in 16, and symmetrically above: 27 times in all. These are the ranks of the groups
  `Ext^n(L, L)` that §11.21 ("The referee") gets from the cone of cubes, as they must be.
* *Cube by cube.* The same expansion for each standard module alone gives between 72 624 and
  112 959 pieces, again with the sign `(-1)^h` everywhere, and the 27 numbers add up to
  2 744 870. So if the minimal resolution of each standard module has only as many pieces as
  its own count demands, then the cone of these 27 minimal resolutions is already the minimal
  resolution of `L`: nothing cancels between two cubes. This is what §11.21 found in the
  complete cases, and it is what the certificate of §11.23 needs. Inside one cube a kind occurs
  at most 28 times in one degree.
* *The first term.* For the cup state `Y`, the module `A e_Y` is the sum of two pieces without
  shift: the cover of `L`, and the piece of the divided-power word
  `5 R 1 3⁽²⁾ 2 4⁽⁴⁾ 5 6⁽²⁾ 5 1 3 2 R'` (`R`, `R'` the red strands). This agrees with §11.21,
  where the first term splits into two exactly when 2 is invertible.
* *Whole kinds.* 40 051 kinds are the whole module of a word of divided powers: their
  idempotent is the known one, and they are indecomposable over every field (the endomorphisms
  of degree 0 have rank 1 and there are none of negative degree, by the pairing). They
  make up 2 354 996 of the pieces. The other 10 553 kinds (389 874 pieces, the cover of `L`
  among them) are a summand of such a module and not all of it; the program gives a word that
  contains the kind once and the list of the other pieces, and not the idempotent. Which primes
  must be inverted for these idempotents is not known; only the 2 of the first term is.
* *The differential, an upper bound.* Between two kinds the maps of degree 1 form a space of
  rank at most 1 (564 039 pairs of kinds have rank 1). In a linear complex of these pieces a
  component is therefore one number, and there are at most 600 402 476 components. In the eight
  complete cases the minimal complexes of §11.21 have 100, 77, 72, 60, 66, 47, 34 and 40 % of
  the corresponding bound (in the order of the list above), so the share falls as the cases
  grow. I have no reliable estimate for `E₆ ω₁`; the guess of §11.21 (55 to 80 million) is
  neither supported nor excluded.
* *The cone, for comparison* [run of the subagent, 2.5 hours; not re-run by me]. The 1 769 472
  summands of the cone of cubes have 338 782 002 pieces, 123 times the minimal number.

**What I checked.**

* I built the program again from its source and ran the eight complete cases. The numbers per
  degree are equal, in every degree of every case, to the numbers of summands of the minimal
  complexes in my logs of §11.21 (comparison by a script of my own). The numbers of components
  of those complexes are below the bound of the program in all eight cases.
* For `E₆ ω₁` I ran the program again myself, without the list of whole words that the
  subagent's final run read from a file (so the canonical basis is found along another path):
  it finds the same canonical basis (437 831 736 terms in both runs), the same 50 604 kinds
  and the total 2 744 870, and its file of the multiplicities per kind and degree is byte for
  byte the file of the subagent's run. The 564 039 pairs of kinds and the bound 600 402 476 are
  the same too. I stopped my run before it split the summands of the cone.
* I read the output files of the subagent's `E₆` run with a script of my own: 50 604 kinds,
  total 2 744 870, the table above, its symmetry, the 27 copies of the cover, 40 051 whole
  kinds with 2 354 996 pieces, and the 27 cube counts with their sum. The search for the
  whole words was not repeated by me.
* The run cube by cube I repeated afterwards (57 minutes): the 27 counts are the same line by
  line, with the sum 2 744 870, no coefficient of the wrong sign, and at most 28 copies of a
  kind in one degree of one cube.
* Not re-run by me: the pairing against the basis theorem, the case `D₆ ω₆` (1 666 274 pieces,
  which the subagent compared with a table in the notes of the reference project), the split of
  all summands of the cone, and the subagent's comparison on 100 states of `E₆` of its pieces
  with the splittings that the test program of §11.21 finds (95 agree, 5 ran out of time).

**What it means for the generator.** The list of pieces, with multiplicities per degree and per
cube, is the frame of the minimal complex: 2.7 million pieces in place of the 339 million
pieces of the cone. Still missing are the idempotents of the 10 553 kinds that are not whole,
the maps of degree 1 as elements of the algebra, and the numbers on them with `d² = 0`. This is
with the subagent that builds the generator (design in a scratch folder; nothing merged).

### 11.25 The extensions of the cup module by itself, in Lean (2026-12-29)

Marks as in §11.21: **[Lean]** is a theorem of the library, **[computed]** a number from a
program outside Lean, **[literature]** a statement that I take from papers and did not check.

**What is proved [Lean].** Let the structure have two red strands and weight zero, let the
parameters `r`, `t`, `u` be units of a commutative ring `S`, let `X` be a minuscule state and
`L = A e_X / A f A e_X` its cup module. Then, for every `n`:

* `Ext^n_A(L, L)` is a free `S`-module of finite rank;
* it is zero if `n` is odd;
* for `n = 2 j` it has a basis with one vector for each far class of states whose blocks are
  minuscule words and whose last block has `j` black strands. These classes are the cubes of
  the cone of cubes, so every cube gives one basis vector, in the degree twice the degree of
  its named state.

The names are `KLRW.KLRWObject.IsMinuscule.cupExtBasis` (the basis in one degree),
`cupExtTotalBasis` (the basis of the direct sum over all `n`), `free_ext`, `finite_ext`,
`subsingleton_ext_of_odd`, `finrank_ext` and `finrank_directSum_ext`, in
`KLRW/FreeStrand/ConeExt.lean`. This is the consequence that the referee of §11.21 stated
on paper; it is now a theorem, for every simply-laced graph and not case by case.

**The ranks in four cases [Lean].** From a complete list of named states, the rank of
`Ext^{2j}(L, L)` is the number of states of the list with `j` black strands in the last block
(`finrank_ext_two_mul_of_checkNamedStates`). The lists were computed by a program outside
Lean; that a list is complete is proved in Lean by evaluation in the kernel
(`decide +kernel`, no compiled evaluation). Over every commutative ring that is not zero, for
all unit parameters (`KLRW/FreeStrand/ExtCases.lean`):

| case | ranks of `Ext^0, Ext^2, Ext^4, …` | total |
| --- | --- | --- |
| `sl₄`, `ω₂` (every minuscule state) | 1, 1, 2, 1, 1 | 6 |
| `D₄`, `ω₁` (every minuscule state) | 1, 1, 1, 2, 1, 1, 1 | 8 |
| `E₆`, `ω₁` (cup state) | 1, 1, 1, 1, 2, 2, 2, 2, 3, 2, 2, 2, 2, 1, 1, 1, 1 | 27 |
| `E₇`, `ω₇` (cup state) | 1 (5 times), 2 (4 times), 3 (10 times), 2 (4 times), 1 (5 times) | 56 |

Two comparisons, neither of them in Lean. The row of `E₆` is the list of the numbers of copies
of the cover of `L` in the even degrees of the count of §11.24 [computed]: the two agree, as
they must if that count is the minimal resolution. And all four rows are the Betti numbers of
the flag varieties `Gr(2, 4)`, the quadric of dimension 6, `E₆/P₁` and `E₇/P₇` [literature].

**The argument.** Four steps, all [Lean].

1. *One summand per cube.* Let `Y` be a state whose blocks are minuscule words, with `j` black
   strands in the last block and `m` crossings with a black right strand. Exactly one of the
   `2^m` states of the cube of `Y` is in the far class of `X`: the entry `2^m − 2^(m−j)` of
   the list, of degree `j` in the cube
   (`KLRW.KLRWObject.IsBlockMinuscule.isFarReachable_getElem_cubeStates_iff`,
   `KLRW/FreeStrand/CubeFarClass.lean`). The reason: a state of the far class is minuscule, so
   its first and last strands are red, and in the recursion of the cube this forces every
   choice.
2. *The cup module at a state.* `e_Y L` is zero if `Y` is outside the far class of `X`, and
   free of rank one, spanned by the class of the far morphism, if `Y` is inside
   (`KLRW/Minuscule/Ext.lean`; the second half uses weight zero). So `Hom_A(P_n, L)` is free
   on the summands of degree `n` at states of the far class (`homBasis`).
3. *No differential.* The cube of `Y` starts in the degree `j`, so its summand of step 1 has
   the degree `2 j`. All these degrees are even and the differential has degree one, so the
   differential followed by any homomorphism to `L` is zero
   (`KLRW.IsCubeDecomposition.d_comp_eq_zero`).
4. *From homomorphisms to extensions.* For a projective resolution with this property the
   class map from `Hom_A(P_n, L)` to `Ext^n_A(L, L)` is a bijection, and it is `S`-linear
   (`CategoryTheory.ProjectiveResolution.homLinearEquivExt`,
   `KLRW/ForMathlib/ProjectiveResolutionExtLinear.lean`). The `S`-module structure on `Ext`
   is the one of the `S`-linear category of left modules over the `S`-algebra `A`.

**What the theorem needs.** Only that the summands of a projective resolution of `L` are
divided into cubes that start in the right degrees (`KLRW.IsCubeDecomposition`); nothing is
asked of the differential. The cone of cubes of §11.6 is such a resolution
(`isCubeDecomposition_cupStates`), and so is every complex that passes the check of a cone
certificate (`KLRW.Certificate.isCubeDecomposition_of_checkCone`). The definition
`KLRW.IsNamedCone` of §11.11 alone is not enough: it does not say that the blocks have the
shape of cubes. For the two cone certificates of the build, `sl₄ ω₂` and `D₄ ω₁`, the file
`KLRW/Certificate/Cases/ConeExt.lean` states that their resolutions have zero differential
after any homomorphism to `L`; these four statements depend on the compiled checks of the
certificates (`native_decide`), as the resolutions do.

**What is not done.**

* The product of `Ext^*(L, L)` (the Yoneda product) is computed in Lean for `sl_{N+1}` with
  `ω₁` only (§11.28, added later on the same day). For the other minuscule weights nothing is
  proved about the ring.
* The internal grading of `Ext` is not in Lean. On paper the basis vector in the homological
  degree `2 j` has the internal degree `2 j`.
* The basis is given abstractly, as the image of the basis of `Hom_A(P_n, L)`; there is no
  formula for a cocycle on another resolution.
* The comparison with the cohomology of `G/P` is a remark.

**Checks by me.** I read the files of the two main arguments and of the statements in full
(`ConeExt.lean`, `Minuscule/Ext.lean`, `ProjectiveResolutionExtLinear.lean`,
`Certificate/ConeExt.lean`) and the statements of the other four. The full build passes
(9517 jobs; the only warnings are the 14 known `sorry` warnings of the team's files).
`#print axioms` on the 54 declarations that the new blueprint subsection names: 50 depend on
the three standard axioms only, among them all rank statements of the four cases; the other
4 are the statements for the two cone certificates and depend in addition on the two
`native_decide` axioms of their certificate. So every `\lean` tag of the subsection names a
declaration of the built library.

### 11.26 Other primes like the 2 (2026-12-29)

§11.21 found that the first term of the cone of `E₆ ω₁` splits into two pieces only where 2 is
invertible. This section asks which other primes behave like this, for every summand of the
cone. The result in short:

* **For `E₆ ω₁` the prime 2 is the only one.** Over `ℤ[1/2]` every summand `A e_Y` of the cone
  splits into as many pieces as over `ℚ`. So the minimal resolution of `E₆ ω₁` can be looked for
  with coefficients in `ℤ[1/2]`; the number `N` of §11.21 is 2.
* **The eight complete cases have no such prime.** All their summands split completely over
  `ℤ`. The coefficients 2 and 3 in their minimal complexes are harmless: modulo 2 or 3 these
  components become 0 and the summands stay the same.
* **The 2 is not special to `E₆` or to the red strands.** It already occurs in the algebra of
  `D₄` without red strands, for the word `2 3 4 2 1⁽²⁾ 2 3 4 2` (2 is the centre of the diagram,
  the label 1 twice with the idempotent of the divided power).

Decision of 2026-12-29, unchanged: the project works in characteristic 0. Nothing here is a case
for the characteristic 2, and nothing of this section is in Lean. Everything is **[computed]**
by a program of a subagent (a changed copy of the crate and Python scripts in the scratch
folder of the session; not in the repository) unless marked otherwise; what I checked myself is
said at the end.

**The question.** `Λ_Y` is the ring of the endomorphisms of degree 0 of `A e_Y`, over `ℤ`; it is
free of finite rank. Over a field `F`, the number of pieces of `A e_Y` is the number of
primitive idempotents in a decomposition of the unit of `Λ_Y ⊗ F`. A prime `p` is *bad* for `Y`
if this number is smaller over `𝔽_p` than over `ℚ`. [paper, the subagent's argument, read by
me] It can never be larger, because idempotents lift from `𝔽_p` to the `p`-adic integers. If
no prime outside a number `N` is bad, the idempotents exist over `ℤ[1/N]`. A bad prime lowers
the rank of the trace form of `Λ_Y`, so all candidates for `Y` divide one nonzero minor of that
form; each candidate, and always 2, 3, 5 and 7, was then tested directly over `𝔽_p`.

**The eight complete cases.** All far classes of states of the cones were examined.

| case | classes in the cone | pieces of one summand | bad primes |
| --- | --- | --- | --- |
| `sl₃ ω₁` | 7 | 1 | none |
| `sl₄ ω₂` | 44 | 1 to 2 | none |
| `D₄ ω₁` | 206 | 1 to 4 | none |
| `sl₅ ω₂` | 240 | 1 to 4 | none |
| `D₅ ω₁` | 942 | 1 to 8 | none |
| `sl₆ ω₂` | 1244 | 1 to 8 | none |
| `sl₆ ω₃` | 3264 | 1 to 24 | none |
| `D₅ ω₅` | 5794 | 1 to 48 | none |

**`E₆ ω₁`.** The cone has 1 769 472 summands in 603 855 far classes; all classes were examined,
none was sampled.

| | number |
| --- | --- |
| classes with no bad prime | 590 479 |
| classes for which 2 is bad, and no other prime | 13 310 (58 968 summands) |
| classes not decided at 2 (they are decided at the odd primes) | 66 |
| pieces of the decided summands over `ℚ`, `𝔽₃`, `𝔽₅`, `𝔽₇` | 338 759 137 |
| the same over `𝔽₂` | 338 608 432 |

The class of the cup state (degree 0 of the cone) is bad at 2: two pieces over `ℚ`, one over
`𝔽₂`. In the degrees 1, 2, 3 of the cone 4 of 17, 4 of 136 and 17 of 680 classes are bad at 2.
The trace forms also gave the candidates 11, 13, 17, 19, 23, 31, 41, 43 and 71 for some
classes; none of them is bad. Of the 50 604 kinds of pieces of §11.24, at least 711 are not
summands over the 2-adic integers (the cover of `L` among them), and 131 are not decided.

**Where the 2 comes from.** For the word of `D₄` above, with weight (2, 4, 2, 2) and height 10,
`Λ = ℤ ⊕ ℤ b` with `b · b = 2 b`: the same relation as for the cup state of `E₆ ω₁` (§11.21).
The cup state of `E₆ ω₁` has all its black strands between the two red ones, so its `Λ` is that
of the algebra without red strands. [guess of the subagent] Every bad class of `E₆ ω₁` comes
from this weight of `D₄`, on the nodes 2, 3, 5 around the node 4; `E₆ ω₁` has the label 4 four
times, and no complete case has a label more than three times.

**The literature.** [paper; I read the four passages marked "read"] Kleshchev and Ram
conjectured that the characters of the irreducible graded modules of these algebras in finite
type do not depend on the characteristic (arXiv:0909.1984, Conjecture 7.3; read). Williamson
gave a counterexample in type `A₅` at `p = 2`, of height 16 (arXiv:1212.0794; I only located
the section), and Brundan, Kleshchev and McNamara checked it by algebra (arXiv:1210.6900,
Example 2.16: dimension 2 in characteristic 2 and 3 otherwise; read). Webster has the relation
"an element with square 2 times itself" for affine `sl₂` (arXiv:1209.0051, Example 7.9; read).
The word of `D₄` above is, if its table is right, a counterexample of height 10. The subagent
did not find it stated in the papers it read and does not claim that it is new; neither do I.

**What I checked.**

* I ran the subagent's script for the word of `D₄` myself. It uses the Python normalizer of the
  repository and not the crate: 6 nonzero elements of degree 0, all in `ℤ g + ℤ b`, and
  `b · b = 2 b` for a single diagram `b` with coefficient 1.
* I counted the result file for `E₆ ω₁` again with my own lines: the numbers of the table
  above, and no class with fewer pieces over `𝔽₃`, `𝔽₅` or `𝔽₇` than over `ℚ`.
* I wrote a second program for the number of pieces over `𝔽_p`, by brute force: it lists all
  elements of `Λ ⊗ 𝔽_p`, finds the idempotents and splits the unit as far as possible. On the
  subagent's multiplication tables of small rank (at most 11 for `p = 2`, 7 for `p = 3`, 5 for
  `p = 5`, 4 for `p = 7`) it gives the subagent's numbers in all 58 169 comparisons. They
  cover 16 680 tables at `p = 2`, and 950 of these have fewer pieces over `𝔽₂` than over `ℚ`.

Not checked by me: the multiplication tables themselves (they come from the normal form of the
crate), the steps that reduce a summand to smaller words, the tables of larger rank, the list
of candidates, and the numbers over `ℚ` (the subagent compared them with §11.24: no
difference on 10 553 words). Not computed: the 66 classes at 2, explicit idempotents over
`ℤ[1/2]`, and anything for `E₇`.

### 11.27 Two tests for a generator of the minimal complex (2026-12-29)

§11.21 to §11.24 left one thing missing for `E₆ ω₁`: a program that writes the minimal complex
and the data of the certificate of §11.23. Before building it, a subagent ran two tests. The
result in short:

* **Test 1 passed: the minimal complex can be built directly, without the cone of cubes.** For
  `E₆ ω₁` the degrees 0 to 3 were built: 1, 180, 1060 and 3200 summands with 180, 4017 and
  21 646 components. Kind by kind these are the numbers of the count of §11.24, and
  `d · d = 0` holds exactly on the rows that were tested. What is built is the linear part
  of the minimal resolution; that there is nothing else is the assumption (L) below, and the
  test found nothing against it.
* **Test 2 failed: the certificate of §11.23 is too expensive for `E₆ ω₁`.** In that format
  each block of the minimal complex is compared with the cube of its state by two matrices
  `f` and `g`. The number of products that Lean would have to straighten grows by a factor of
  2 to 4 with each strand. For the 27 blocks of `E₆ ω₁` the estimate is 10⁴ to 10⁵ CPU-hours
  [guess], ten to a hundred times what was planned.
* **No stage of the generator was started**, as agreed for this outcome. What to do next is a
  decision (end of this section).

Everything here is **[computed]** by programs of the subagent (a changed copy of the crate and
a Python script in the scratch folder of the session; not in the repository) unless marked
otherwise. Nothing is in Lean, and nothing is proved about `E₆ ω₁`.

**Words.** A *kind* is an indecomposable projective module up to shift and isomorphism
(§11.24); `E₆ ω₁` has 50 604. An *arrow* is a map of degree 1 between two kinds. The
assumption (L) says that the minimal resolution is linear: its summands of degree `h` are
kinds with the shift `h`.

**Test 1: rows as kernels.** If (L) holds, a summand of degree `h` of the minimal complex is a
kernel vector of a small matrix of numbers, built from the rows of degree `h - 1` and the
products of two arrows. The program finds these kernels modulo the prime 2 147 483 647 and
compares their dimensions with the list of §11.24.

| degree | summands found | §11.24 | kinds tried | of these not in the list | different |
| --- | --- | --- | --- | --- | --- |
| 0 | 1 | 1 | | | |
| 1 | 180 | 180 | 448 (all candidates) | 268 | 0 |
| 2 | 1060 | 1060 | 2818 (all candidates) | 1761 | 0 |
| 3 | 3200 | 3200 | 3160 | 360 (a sample, 1 in 20) | 0 |

A candidate is a kind with an arrow to a summand of the degree before; for the other kinds the
kernel is 0. That the 448 and the 2818 are all candidates is the subagent's account.

* What the comparison says about (L) [paper, my argument; the subagent's note claims more, see
  below]. Write `b(i, j)` for the number of summands of one kind with the degree `i` and the
  shift `j` in the minimal resolution; `b(i, j) = 0` for `j < i`, and (L) says that
  `b(i, j) = 0` for `j > i` as well. The kernel of the program is `b(h, h)`, whether (L) holds
  or not: a summand of degree `h - 1` with a larger shift cannot contribute to the kernel in
  the shift `h`, because there are no maps of negative degree between kinds and none of
  degree 0 between different kinds. The list of §11.24 is the alternating sum of the `b(i, h)`
  over `i`. So:
  * agreement at `h = 2` for every kind proves `b(1, 2) = 0`: no summand of degree 1 has the
    shift 2;
  * agreement at `h = 3` proves `b(1, 3) = b(2, 3)` for the kinds that were tried. (L) says
    that both are 0; the test does not prove that.

  So the test found no failure of (L), and a failure in one degree alone would have been
  seen. (L) is still an assumption for `E₆ ω₁`. The subagent's note says that agreement up
  to `h` proves (L) up to `h` by induction; that step is wrong from `h = 3` on, for the
  reason above.
* The coefficients of the components are 1 in most places. The denominators 2 and 4 occur in
  the degree 2, and 2, 3 and 4 in the degree 3 (130 components with the denominator 3). So
  with this choice of the arrows the data would need the number 6 inverted and not only 2
  (§11.26). Whether another choice avoids the 3 was not tested.
* The cover of `L` occurs once in the degree 0 and once in the degree 2, and not in the degrees
  1 and 3, as §11.24 says.
* Cost: with the idempotents of the kinds stored, the degree 3 took about 5 minutes. Before
  that, the time goes into the idempotents of the kinds that are not whole words (up to two
  minutes for one kind).

**Test 2: the retract.** For the block of the first cube, the matrices `f` (block to cube) and
`g` (cube to block) were computed and the products counted that the tests of §11.23 need. A
*pair of terms* is one product of two diagrams.

| case | black strands | pieces of the block | products per piece | pairs of terms per piece |
| --- | --- | --- | --- | --- |
| `sl₄ ω₂` | 4 | 16 | 13 | 13 |
| `D₄ ω₁` | 6 | 64 | 25 | 26 |
| `sl₅ ω₂` | 6 | 64 | 27 | 28 |
| `D₅ ω₁` | 8 | 256 | 46 | 52 |
| `sl₆ ω₂` | 8 | 256 | 53 | 62 |
| `sl₆ ω₃` | 9 | 520 | 127 | 258 |
| `D₅ ω₅` | 10 | 1040 | 241 | 996 |
| `sl₇ ω₃` | 12 | 4248 | 1042 | 20 900 |
| `E₆ ω₁`, inner degree 2 only | 16 | 923 | 185 | 1422 |

For `E₆ ω₁` only the inner degrees 0 to 2 of the first cube were reached (the matrix `g` for
the 120 summands of the cube in the inner degree 2 took 15 minutes). At the same inner degree
`D₅ ω₅` has 30 and 35 and `sl₇ ω₃` has 44 and 82, and the cost of the complete cases is
largest in the middle degrees. [guess, the subagent's extrapolation] The 27 blocks of `E₆ ω₁`
together (2 744 870 pieces, §11.24) would cost 10⁴ to 10⁵ CPU-hours in Lean. Most of it is the
test that `f` followed by `g` is the identity. The earlier guess of 50 to 500 CPU-hours for
all retracts is withdrawn.

**A second cost.** The basic check of a certificate tests `d · d = 0` for the whole complex.
The minimal complex of `E₆ ω₁` has up to 600 million components (§11.24), so this is 10¹⁰ to
10¹¹ products [guess]. It would need a table of the products of two arrows that is checked
once, and arithmetic with numbers after that.

**A proposal of the subagent** [measured afterwards, §11.29]. Compare one strand at a time: the cube of
a block with the strands `i₁ … i_N` is the cone of a map between two copies of the cube without
the last strand, with that strand put to the left and to the right. So the minimal block of
`N` strands would be compared with a cone of two copies of the minimal block of `N - 1`
strands, and never with the cube. The matrices should then have few entries. Lean would need
two new theorems (putting a strand next to a complex keeps it exact; that cone resolves the
next standard module) and a new format of the certificate. The measurement on `D₅ ω₅` and
`sl₇ ω₃` is in §11.29: the matrices are small, and a further comparison is needed for the states
with two blocks.

**What I checked.**

* The two tables: I computed the numbers of the second table again from the totals in the
  subagent's logs, and read the lines of the first in its logs. In the file of rows I counted
  the summands per degree (1, 180, 1060, 3200), the denominators, and the places of the cover
  of `L`.
* `d · d = 0` over `ℚ`: the subagent's test uses the Python normalizer of the repository and
  not the crate. It tested 60 rows of the degree 2 and 6 of the degree 3. I read the script
  and ran it with another seed: 12 rows of the degree 2 (48 idempotents) and 3 rows of the
  degree 3 (57 idempotents). In both runs no row fails, and every idempotent used squares to
  itself.
* The measurement for `sl₆ ω₃` run again by me: the same output as the subagent's log, line
  for line, apart from the times.
* Not checked by me: the kernels themselves (they are computed modulo a prime; outside the
  tested rows `d · d = 0` is known modulo that prime only), that the list of §11.24 is
  complete, the matrices `f` and `g` of the other cases, and the estimates.

**The decision** (the proposal was measured on the same day; what is open now is at the end of
§11.29). Either measure the proposal (a changed format in Lean, about two new
theorems), or keep the present format and give up the minimal certificate for `E₆ ω₁`, or stop
at what exists: the cone of cubes as far as it can be generated (§11.20), the 27 verified
cubes, the count of §11.24 and the groups `Ext` of §11.25.

### 11.28 The ring `Ext^*(L, L)` for `sl_{n+2}` and `ω₁`, in Lean (2026-12-29)

Marks as in §11.25.

**What is proved [Lean].** Let `S` be a commutative ring, `t` and `u` parameters that are units,
`A` the KLRW algebra of §9.1 for `sl_{n+2}` with `ω₁`, and `L` its cup module. With the Yoneda
product,

    Ext^*_A(L, L)  ≅  S[x] / (x^(n+2))      as S-algebras, x of degree 2

(`KLRW.SlOmega1.extAlgEquiv`, in `KLRW/SlOmega1/ExtRing.lean`). For `sl_{N+1}` this is
`S[x]/(x^(N+1))`, the cohomology ring of `P^N` with coefficients in `S`; the comparison with
the projective space is a remark and not in Lean. The proof uses the three standard axioms only,
no certificate and no compiled evaluation.

The generator is explicit. The resolution has the summands `(R, j)` of §9.1, and `x` is the
class of the map `ε_1 : P_2 → L` that sends the generator of `(∅, 1)` to the class of `e_X` and
the other generators to zero. More generally `x^j` is the class of the same map `ε_j` for the
summand `(∅, j)`, and it is a basis of `Ext^{2j}` over `S` (`extGenerator_pow`,
`smul_cupExt_bijective`).

**The argument.** It is the one of the theory note (`docs/theory-cup-modules.md`, 2.1). The shift
`(R, j) ↦ (R, j - 1)` of the summands commutes with the differential (`leftD_cupShift`), because the
differential depends on the numbers `j` through their differences only. It lifts `ε_1`, and followed
by `ε_j` it is `ε_{j+1}`. So `x · [ε_j] = [ε_{j+1}]`.

**The general part.** Mathlib has the Yoneda product and the class of a cocycle on a projective
resolution, but not the product of two such classes. The file
`KLRW/ForMathlib/ProjectiveResolutionExtMul.lean` supplies it for every abelian category: if the
maps `σ_j : R_{j+k} → R_j` commute with the differentials and lift the cocycle `f` of degree `k`,
then `[f] · [g] = (-1)^(k m) [σ_m followed by g]` for a cocycle `g` of degree `m`
(`extMk_comp_extMk`). Here `k = 2`, so there is no sign. The product is in the order "first `f`,
then `g`"; the ring is commutative, so the order does not matter for the result.

**What comes from Tau Ceti.** Before the proof was started the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, commit `871ed0a`, Apache 2.0) was searched. It has
the graded ring on the groups `Ext^n(X, X)` and the criterion for a graded ring with one generator
of degree 1 to be a truncated polynomial ring. Both were adapted, the second one to a generator of
any positive degree (`KLRW/ForMathlib/ExtRing.lean`, `KLRW/ForMathlib/TruncatedPolynomial.lean`).
The two files keep the copyright notice of Tau Ceti and list what was taken and what was changed.
A formula for the product of two classes given by cocycles was not found there, nor the structure of
an algebra over `S` on this ring. Tau Ceti is not a dependency of this repository.

**What is not done.** The ring for the other minuscule weights: the resolution of §11.6 has no
explicit maps that lift the classes. The internal grading of `Ext`.

**Checks by me.** I read the four new files and the change of `KLRW/SlOmega1/Ext.lean` in full. The
full build passes (9536 jobs; the only warnings are the 14 known `sorry` warnings of the team's
files). `#print axioms` on 21 of the declarations, among them all statements named here, gives the
three standard axioms. The declarations of the library before and after were compared: 60 new
ones, none removed, no type changed. I wrote the main statement out by hand, without the notation of
the file, and the library proves it; and I derived from it that `x^(n+1) ≠ 0` if `S` is not the
zero ring, so there is no smaller relation (a test outside the library).

### 11.29 One strand at a time, measured (2026-12-29)

This is the measurement of the proposal at the end of §11.27. Marks as in §11.25, and
**[paper]** for an argument that is written down in the subagent's note and not in Lean.

**The result in short.**

* **The comparison one strand at a time is much cheaper than the comparison with the cube**: for
  `sl₇ ω₃` 257 pairs of terms per piece in place of 20 900, for `D₅ ω₅` 131 in place of 996
  [computed]. The cost still grows, by about 1.5 with each strand, where the comparison with
  the cube grew by 2 to 4.
* **For `E₆ ω₁` all retracts together would cost about 50 to 200 CPU-hours in Lean** [guess].
  §11.27 had 10⁴ to 10⁵. The weak point of the guess is named below. *Since then:* the number of
  products is confirmed, but the time for a product in Lean was wrong by a factor of about 500;
  §11.31 has the corrected estimate.
* **This is not the cost of the whole certificate.** The test `d · d = 0` for the whole minimal
  complex (10¹⁰ to 10¹¹ products [guess], §11.27) is not in this number, nor is the time to
  generate the data. At 0.05 ms for a product that test alone would be 140 to 1400 CPU-hours; the
  table of products of arrows of §11.27, which would make it cheap, does not exist.
* Nothing is in Lean, and nothing is proved about `E₆ ω₁`.

**The construction** [paper]. Take a block of black strands `i_1 … i_N` to the right of a red
strand. Let `M` be the minimal complex of the first `n - 1` strands and `i = i_n`. Write `M i` for
`M` with a strand of colour `i` at the right end, and `i M` for `M` with this strand at the left
end. The next step compares the minimal complex `M'` of the first `n` strands with

    K = cone of φ : i M → M i,      f : M' → K,   g : K → M',   f followed by g = 1.

In degree 0 the map `φ` is the strand that moves from the left end to the right end. In the other
degrees it is found by lifting. Lean would test that `φ`, `f` and `g` are maps of complexes, that
`f` followed by `g` is the identity, and that `g` followed by `f` is homotopic to the identity
in degree 0. That `d · d = 0` for `M'` follows from these.

**The cost of one block** [computed]. For the block of the first cube, all levels `n` added, per
piece of the last level, as products of entries / pairs of terms:

| case | strands | pieces | one strand at a time | last level alone | against the cube (§11.27) |
| --- | --- | --- | --- | --- | --- |
| `D₅ ω₅` | 10 | 1040 | 120 / 131 | 68 / 75 | 241 / 996 |
| `sl₇ ω₃` | 12 | 4248 | 196 / 257 | 136 / 187 | 1042 / 20 900 |
| `E₆ ω₁`, first 13 strands | 13 | 8496 | 189 / 236 | 102 / 126 | – |

The levels 11 to 14 of `E₆ ω₁` cost 76, 151, 126 and 496 pairs per piece of the level. The
levels 15 and 16 were reached in low degrees only; in the inner degree 2 the level 16 costs 30 / 45,
where the comparison with the cube costs 185 / 1422.

**States with two blocks need one more comparison.** The state of most cubes has two blocks `a` and
`b`. There the minimal complex is compared with the product of the two complexes `M_a` and
`M_b`. This step is the larger part [computed]:

* all 16 cubes of `D₅ ω₅` (20 108 pieces): 286 392 pairs for the 30 different levels and 1 750 443
  for the last step, together 101 pairs per piece;
* four cubes of `sl₇ ω₃`, the last step only: 167, 174, 231 and 303 pairs per piece;
* one middle cube of `E₆ ω₁` (8 and 8 strands), the inner degrees 0 to 3 only: 4, 39, 127 and 404
  pairs per piece.

**The estimate for `E₆ ω₁`** [guess]. The levels are about 10⁸ pairs, a few CPU-hours. The last
steps are 2.6 million pieces with 1400 to 5000 pairs each, at 0.05 ms for a pair (§11.17, one
measured part) 50 to 200 CPU-hours. The number 1400 is 404 times 3.5, the ratio of the average to
the degree 3 in a middle cube of `sl₇ ω₃`; the upper end allows for the longer range of degrees in
`E₆`. *The weak point:* only the degrees up to 3 of 16 of one middle cube were reached, and the
cost per piece still grew by a factor of 3 from one degree to the next.

**What Lean would need.**

| statement | state |
| --- | --- |
| The exact sequence for one more strand (`IsGluedMinuscule.cyclotomicIdeal_eq_sup_span`, …), the cone lemma (`IsResolutionOn.cone`), a retract of a resolution is one (`IsBlockRetract.isResolutionOn`) | in the library |
| Putting a diagram next to further strands, as a homomorphism of algebras | new, looks routine |
| The cone lemma with an augmentation in the place of one lowest summand | new, looks routine |
| The induction over the strands, for all sets of free strands left and right | new, looks routine |
| The product of `M_a` and `M_b` resolves the module of the state with two blocks | new; proved on paper since, §11.30 |
| A version of `RetractCone` that does not read its leading maps from the cube | new; proved on paper since, §11.30 |

"Looks routine" is the subagent's judgement and mine from reading; none of the five was started in
Lean. All five are written out on paper in [`strand-variant.md`](strand-variant.md) (§11.30).

**Two variants are not better** [computed]. Two strands at a time cost 232 (`D₅ ω₅`) and 429 (`sl₇
ω₃`) pairs in place of 131 and 257; another order of the strands of `sl₇ ω₃` costs 263.

**What I checked.**

* I ran `D₄ ω₁`, `D₅ ω₅` and `sl₇ ω₃` again; the logs (apart from times) and the data files are
  the same. With a script of my own I counted products and pairs again from the data files,
  identity by identity: equal at every level of the three cases.
* Exactly over `ℚ`, with the Python normalizer of the repository, which shares no code with the
  generator: all identities of `D₄ ω₁`; a part (3 of 8) of the levels 9 and 10 of `D₅ ω₅`; and a
  part (7 of 30) of the levels 1 to 11 of `sl₇ ω₃`, which the subagent had not tested over `ℚ`. No
  failure. Data with one changed coefficient, and runs with a wrong label of the red strand, are
  rejected.
* A middle cube of `D₅ ω₅` with two blocks (5 and 5 strands), which the subagent had tested modulo
  a prime only: all identities hold exactly over `ℚ` (the subagent's script, 11 minutes). With a
  script of my own, 205 sampled rows (one in 12) of the four main identities hold as well, and data
  with changed coefficients are rejected.
* I added up the totals for the 16 cubes of `D₅ ω₅` from the log, and read the lines for `E₆ ω₁`.
  The factor 3.5 comes out of a run of mine (66 pairs in the degree 3, 231 on average).
* Not checked by me: the data of `E₆ ω₁` (known modulo the prime 2 147 483 647 only), the paper
  arguments beyond reading them, and the estimate.

**What is open now.** Three steps, in this order; none was started. (1) Measure one middle cube of
`E₆ ω₁` through its middle degrees, several CPU-hours: this decides between the two ends of the
estimate. (2) Write out the statement for two blocks and the new version of `RetractCone`. (3)
Design the table of products of arrows, without which `d · d = 0` is the largest cost. *Since then:*
step (2) is done on paper (§11.30), and it shows that step (3) is needed only if the certificate is
to contain the components between different cubes. Steps (1) and (3) are done as measurements
(§11.31).

### 11.30 The two missing statements, on paper (2026-12-30)

§11.29 listed two statements that a certificate "one strand at a time" needs and that were open.
Both are now stated in Lean and proved on paper, with no known gap. The note is
[`strand-variant.md`](strand-variant.md): definitions, proofs, tests, and the Lean statements.
Nothing new is proved about `E₆ ω₁`. Marks as in §11.29.

*Since then:* statement 2 is proved in Lean, together with the two general lemmas
(`KLRW.IsBlockCone.exists_projectiveResolution`, `KLRW.IsResolutionOn.cone_of_augmentation`,
`KLRW.AugmentedBlock.IsResolution.of_retract`; section 10 of the note). **Statement 1 is proved in
Lean as well** (2027-01-01): `KLRW.AugmentedBlock.IsStrandTower.isMinusculeResolution` for one
block, `KLRW.AugmentedBlock.IsMinusculeResolution.prod` for the product with a further block.
Statement 3 is not proved in Lean, and there is no program in Lean that tests such data.

In this section a *block* is a red strand with the black strands behind it, `M_a` and `M_b` are the
small complexes that a program finds for the blocks `a` and `b`, and a *summand* is a module `A e`
for an idempotent `e` of the KLRW algebra `A`.

**The statements** [paper]. The parameters of the algebra are units.

1. *Two blocks.* Let `M_a` and `M_b` be built one strand at a time, and let them pass the tests of
   §11.29. Then the product complex of `M_a` and `M_b` is a resolution of the module of the state
   with both blocks. Further strands that take no part in it may stand to the left, between and to
   the right.
2. *The whole complex.* The whole complex has one *part* `D_k` for every state `k` in the list of
   the cubes (27 for `E₆ ω₁`). Let each part be a resolution of the module of its state, with a map
   `u_k` onto this module and a section `v_k`. Suppose that the components of the lowest degree from
   a part `k` to the part `l` one step below it are `u_k · m · v_l`, where `m` is the known map
   between the two modules (`KLRW.moveElt`), and that `d · d = 0`. Then the whole complex is a
   projective resolution of the cup module.
3. *Existence of the components.* If each part is a resolution, then components between the parts
   with all these properties exist.

**What this changes for the cost.**

* **By statement 3, `d · d = 0` has no cost at all if the certificate claims only that a resolution
  of the cup module with exactly the given summands exists.** The parts are then the whole
  certificate. Inside a part `d · d = 0` follows from the other tests. What is lost: the components
  between the parts are not computed, and the proof does not show that they are homogeneous.
* If the components between the parts are in the claim, `d · d = 0` must be tested between different
  parts. This is the test that needs the table of products of arrows.
* The test "`g` followed by `f` is homotopic to the identity in degree 0" of §11.29 is replaced by
  one equation for one row, `v g f + h d = v`.
* The lowest components must be tested as rows, as above. The weaker looking form that applies `u_l`
  on both sides can fail for a correct certificate; `D₄` has an example [computed].

**What is in the library already.** The exact sequence for one more strand, the cone lemma, the
lemma on retracts, and the last part of statement 2: `KLRW.IsAugmentedCone` allows any augmentation.
New are the map that puts a diagram next to further strands, the product complex, the induction, and
the soundness of a checker.

**Size of the Lean work** [guess]: about 2300 lines, and 600 to 900 for a checker. Two parts,
guessed at 420 lines, do not depend on the rest: the two general lemmas (the cone with an
augmentation, the retract) and the step from statement 2 to `IsAugmentedCone`. They are done now and
took 968 lines. *Since then:* statement 1 is done too, in about 4000 lines where 1720 were guessed.
Open are statement 3 (guess: 200) and the checker (guess: 600 to 900). By this experience the
guesses are too low by a factor of about two.

**What I checked.** I compiled the Lean statements again (50 declarations without proof, no other
message). I followed the proofs of statements 1 and 2 line by line next to the library lemmas that
they use, and compared the proof of statement 3 with `KLRW/FreeStrand/StandardConeExistence.lean`,
which it copies. I ran all tests again: 192 pieces for statement 1 with further black and red
strands, and one complete case of statement 2 for `sl₃`, with no failure. Four more cases of my own
for statement 1 (85 pieces) have no failure either. The controls with wrong data fail as they
should; one of them, leaving out the last summand, is not visible in 4 of 13 runs, because the tests
reach low degrees only.

### 11.31 What an `E₆ ω₁` certificate would cost, corrected (2026-12-30)

A subagent measured the two costs that §11.29 left open, and I checked its report. Marks as in
§11.29. A *pair* is a product of two diagrams, one term of the first factor times one term of the
second; `f` and `g` are the maps between the cone and the small complex, as in §11.29. "Version
(a)" is the certificate that claims a resolution with the given summands (§11.30, statement 3);
"version (b)" contains also the components between the parts.

**The result in short.**

* **`E₆ ω₁` is not affordable with the present row test in Lean**: about 40 000 CPU-hours [guess].
* **It would be with a faster one: about 200 CPU-hours** [guess], between 130 and 440, against the
  limit of 1000. For this measurement the faster test was only a scratch program without a proof.
  *Since then* the library has a proved test that is as fast (§11.32).
* Version (b) costs only about 25 CPU-hours more [guess], but 1.1·10⁸ more numbers in the data.
* The differential of the whole small complex is now computed: 2 744 870 summands and 144 308 297
  components, modulo a prime, in 9 minutes [computed]. Nothing is proved in Lean about `E₆ ω₁`.

**The number of products** [computed].

* *The last step of the middle cube* (8 + 8 strands, 106 562 pieces), all 16 degrees: 2119 pairs per
  piece, at most 3030 in one degree. All rows of `f` are computed; the count for `g` comes from the
  symmetry of the cube under reflection [paper], and a sample of `g` in the degrees 13 to 16 agrees
  with it within 9 %.
* *All last steps together:* 5.5·10⁹ pairs, if this cube is an average one [guess]. In `sl₇ ω₃` the
  cubes differ from each other by factors between 0.7 and 1.8.
* *The table of products for `d · d = 0`:* 32 778 282 products of arrows between the 50 604 kinds of
  summands, 72 919 651 pairs. With the table, `d · d = 0` is a statement about numbers, with
  9.7·10⁹ terms between different cubes. Without it, 1.6·10¹⁰ pairs.

**The time for a pair in Lean** [computed]. §11.29 used 0.05 ms, from a part of the cone of cubes
whose diagrams have few dots. The diagrams here have thick strands, that is, several equal strands
side by side with dots and crossings that make them an idempotent. A product runs through sums
with up to thousands of terms, and one pair takes 600 to 1000 elementary steps (one generator
applied to one term). Rows of `f · d = d · f` of the middle cube, degrees 2 to 7 (the
library's test: 2 to 5, without the rows that it did not finish):

| program | for a pair | for a step |
| --- | --- | --- |
| row test of the library (`checkRowByInsertion`) | 8 to 33 ms | 10 to 70 µs |
| generator (Rust) | 0.03 to 0.08 ms | 0.06 µs |
| scratch Lean program, terms as in the generator, packed into machine words | 0.09 to 0.14 ms | 0.14 µs |
| the same with arrays of numbers in the place of machine words | 0.15 to 0.31 ms | 0.3 µs |

The library and the generator make the same steps. The difference is the form of a term. The library
keeps the whole word of generators as a list and walks through it again for every relation. The
generator keeps, for each strand, the number of dots and the number of strands that it crosses.

**The estimate** [guess].

| | present test | packed terms | arrays |
| --- | --- | --- | --- |
| last steps of all cubes, versions (a) and (b) | 38 000 | 190 to 240 | 410 |
| the same, if the other cubes differ as in `sl₇ ω₃` | | 130 to 440 | 280 to 730 |
| table of products, version (b) only | | 7 | 17 |
| `d · d = 0` with numbers, version (b) only | | 15 | 15 |

All numbers are CPU-hours. *The weak points:* one cube is measured; the time for a pair is measured
up to degree 7 and not for the products `f · g`, which are the largest part (*since then* they are
measured too, in the degrees 8 to 16, §11.33: 160 in place of 190 to 240); the line on numbers
rests on a test with made-up rows. Not included: the comparison one strand at a time inside the
blocks (a few CPU-hours), reading the data, and the generator (2.5 CPU-hours for `f` of the middle
cube, and about the same for `g` [guess]).

*The data* [guess]. `f` has 10 entries with 15 words per piece in the middle cube, so `f` and `g`
for all cubes have about 8·10⁷ words. As plain text this is about 15 GB, in the form of the terms
above perhaps 3.

**What Lean would need in addition to §11.30.** A row test on the terms of the generator, with a
proof that every step is a relation of the algebra. The present test has the same structure and is
proved (1450 lines); new is the form of the terms. Arrays would be easier to prove than machine
words, and cost about twice the time. *Since then* this is done, with trees (§11.32).

**A smaller saving** [computed]. A map between two summands `A e` and `A e'` can be stored as a
short diagram `y` with `e y e'` in the place of the map, and `e'` applied once at the end of a row.
This saves 37 to 45 % of the steps in the rows of the degrees 2 to 6. It is not in the estimate.

**What I checked.**

* I computed the whole differential again and counted it with a program of my own: pieces,
  components, paths inside and between the cubes. All numbers agree. So do my counts of the table
  and of the pairs for `f` in the degrees 2 to 7 of the middle cube. I ran the program for the
  symmetry again.
* *Over `ℚ`, which the subagent had not done for `E₆`.* For these tests the numbers modulo the
  prime are taken back to fractions. The library's proved row test accepts 118 random products of
  the table, 120 random rows of `d · d = 0`, each at up to six ends, in the degrees 3 to 30, and 124
  rows of `f · d = d · f` in the degrees 2 to 5. The scratch program accepts these and more: 2000
  products of the table, 360 rows of `d · d = 0`, and 1140 rows of `f · d = d · f`.
* *Controls.* I doubled one factor in each of 200 relations of the table. This changes 99 of them.
  The library's test and the scratch program reject these 99 and accept the others. With a doubled
  entry of `d` the scratch program rejects 106 of 120 rows.
* *Not checked:* summands outside the list of 50 604 kinds, exactness, and `d · d = 0` for all rows
  over `ℚ`. The rows were tested at the parameters `1`.

### 11.32 The faster row test, in Lean (2026-12-30)

The row test that §11.31 asks for is now in the library, with a proof that it is sound. Marks as
in §11.29. A subagent wrote it; I read all of it and checked it.

**The statement** [Lean]. `KLRW.Certificate.checkRowByStrands` has the arguments of the present
test `checkRowByInsertion`. A row that it accepts passes `checkRow`, if the summands and the
components of the certificate pass their tests
(`KLRW.Certificate.checkRow_of_checkRowByStrands`). The hypotheses are those of the present test:
every graph, every commutative ring with decidable equality, all parameters, any red strands. Only
the three standard axioms are used. As for the present test, it is not proved that every valid row
is accepted.

**How it works.** A diagram is stored by two numbers for each strand: its dots, and the place to
which it runs. A sum of diagrams is a tree: first the numbers of the last strand, then a tree for
the other strands. Diagrams that agree on the last strands share the work on them, and equal
diagrams meet at the same coefficient. All recursion is on the number of strands, so there is no
fuel and no measure for termination. The numbers are `ℕ`, so nothing can overflow. The machine
words of §11.31 are not needed: the tree is as fast.

**Times** [computed], compiled, on one core, for the rows of `E₆ ω₁` of §11.31. "Scratch" is the
unproved program of §11.31. A star marks times from the subagent's runs, which I did not repeat.

| rows | pairs | new test, for a pair | present test, for a pair | scratch |
| --- | --- | --- | --- | --- |
| `f · d = d · f`, degree 2 | 319 | 0.10 ms | 8 ms | 0.07 ms |
| degree 3 | 1034 | 0.11 ms | 23 ms | 0.10 ms |
| degree 4 | 2115 | 0.11 ms | 33 ms* (24 of 40 rows) | 0.11 ms* |
| degree 5 | 5171 | 0.08 ms | 25 ms* (20 of 40 rows) | 0.08 ms* |
| degree 6 | 17 882 | 0.08 ms | not run | 0.10 ms |
| degree 7 | 20 885 | 0.12 ms | not run | 0.14 ms |
| `d · d = 0`, three samples | 9508 | 0.13 to 0.18 ms | 41 ms* (first sample) | 0.14* to 0.22 ms |
| products of the table | 6709 | 0.26 ms | not run | 0.29 ms |

On the same rows the new test is between 80 and 700 times faster than the present one. The longest
row takes 0.4 s.

**What this means for `E₆ ω₁`.** The column "packed terms" of the estimate in §11.31 now belongs to
a proved test: about 200 CPU-hours [guess]. The other weak point stays: one cube is measured. The
products `f · g` are timed in §11.33. Nothing is proved about `E₆ ω₁`.

**Where it does not help** [computed]. On short words the two tests are close: equal on `sl₄ ω₂`,
the new one 1.9 times faster on `D₄ ω₁`, and up to 2.7 times slower on tiny random rows, since the
constants of the relations are tabulated for every row. In the chunked case `Sl4Omega2ConeChunks`
it would change 14 ms into 16 ms. The certificates in the repository keep the present test. To
switch the chunked check, two names and one import in `KLRW/Certificate/Chunks.lean` change; a
scratch copy of the check and its soundness theorem compiles.

**What I checked.**

* Full build; the axioms of all 523 constants of the six files; the times of the new test on all
  twelve files of rows.
* *Against the present test, rows of `E₆ ω₁`:* 365 rows, 210 of them rejected by both, no
  difference. In 125 of the rows I had made one mistake of a new kind: a sign changed, a dot moved
  to a neighbouring strand, or a component left out.
* *Against the present test, other rows:* all rows of `Sl4Omega2` and `D4Omega1Computed`, over `ℤ`
  and over `ℚ` with random parameters, with and without a mistake, and 5000 random rows on five
  graphs over five rings. No difference.
* *Against the scratch program, only by the number of rejected rows:* six files with my mistakes,
  2285 rows, the same numbers.

### 11.33 The products `f · g`, timed (2027-01-01)

The estimate of §11.31 had no time for the products `f · g`, which are almost half of the pairs.
They are now timed with the proved row test of §11.32. Marks as in §11.29. `K` is the product of the
two small block complexes, which the strand variant gives as a resolution, `M` is the small complex
of the whole cube, `f` goes from `M` to `K` and `g` from `K` to `M`, and the tests are `f · g = 1`,
`f · d = d · f` and `g · d = d · g`. The cube is the middle cube of `E₆ ω₁` (8 + 8 strands, 106 562
pieces, 16 degrees).

**The result in short.**

* **The products `f · g` are cheaper than assumed: 0.06 ms for a pair.** All 1412 random rows of the
  three tests were accepted, with exact fractions and not modulo a prime [computed].
* The last step of this cube takes about 6.5 CPU-hours, 1.8 of them for `f · g` [computed on
  samples; for the degrees without data by the symmetry of the cube]. **All of `E₆ ω₁`: about 160
  CPU-hours** [guess], between 110 and 280 if the cubes differ as in `sl₇ ω₃`.
* **Almost all of the test `f · g = 1` seems to test something that is zero by its degree**
  [computed on samples]. By this only 2.4 % of the pairs matter. If it were proved in Lean, the 160
  would become about 115 [guess].

**Times** [computed], compiled, on one core, without reading the data. The rows are random; the
error is the standard error of the sample.

| test | degrees | pairs in all rows | rows in the sample | for a pair | all rows |
| --- | --- | --- | --- | --- | --- |
| `f · g = 1` | 8 | 22 557 910 | 120 | 0.063 ± 0.009 ms | 0.39 h |
| `f · g = 1` | 9 to 16 | 39 830 716 | 529 | 0.063 ± 0.005 ms | 0.69 h |
| `f · d = d · f` | 8 to 16 | 49 097 143 | 579 | 0.096 ± 0.007 ms | 1.31 h |
| `g · d = d · g` | 9 to 16 | 25 016 086 | 184 | 0.169 ± 0.026 ms | 1.18 h |

The longest row of the samples takes 4.8 s. The other degrees are mirror images of these: `f · g` in
degree `h` of `f · g` in degree `16 - h`, and `f · d` in degree `h` of `g · d` in degree `17 - h`.
This gives 2.3·10⁸ pairs for the cube, and §11.31 had 2.26·10⁸ from `f` alone. The step from this
cube to all 27 uses the 5.5·10⁹ pairs of §11.31 and is the weakest point of the estimate.

**What the controls showed.** In each of 24 rows of `f · g` in degree 10 I made one mistake at a
random place. 23 of these rows were still accepted. The test is not at fault: the present test of
the library, which is proved separately, accepts the ten shortest of them as well. The reason: every
piece of `M` is an indecomposable summand `A e_s` of one of 50 604 kinds. Maps of degree 0 between
pieces of different kinds are zero in all samples below, and most entries of `f · g` are such maps,
whatever `f` and `g` are.

* *Tested directly:* for 734 random pairs of a term of `f` and a term of `g` with ends of different
  kinds, the product between the idempotents `e_s` and `e_t` is zero. Between ends of the same kind
  it is not zero in 129 of 229 cases.
* *Share of the pairs:* in the degrees 8 to 16, 1 497 645 of 62 388 626 pairs end at the kind at
  which they start, 2.4 %.
* *Controls that mean something:* with the mistake in an entry that ends at the same kind, 112 of
  168 rows are rejected; the other mistakes do not change the sum. At another kind it is 1 of 168;
  there the changed entry no longer absorbs the idempotent `e_t`. In the rows of `g · d = d · g` in
  degree 9, 51 of 60 mistakes are rejected.

**What could be saved.** If Lean knew that maps of degree 0 between different kinds are zero, the
test of `f · g = 1` could leave out the entries between different kinds. That would lower the estimate
once, from about 160 to about 115 CPU-hours [guess]. No result depends on it: the tests can be run
without it. What is proved about this, and what is not, is in §11.36.

**What is not done.** `g` is not computed in the degrees 0 to 7. `g` was first known only up to one
factor for the whole cube, which is `-1` here. The programs are not in the repository. Nothing is
proved about `E₆ ω₁`.

### 11.34 The strand variant is complete in Lean; the blocks are enough (2027-01-01)

The two rows of `docs/strand-variant.md`, §10, that were open are done. The tables of statements,
names and files are there. Marks as in §11.29.

* **The checker** [Lean]. A file with blocks that are built one strand at a time is read by Lean. If
  its tests pass, the complex of the file is the complex of a projective resolution of the cup module
  (`KLRW.Certificate.RawBlockCone.exists_projectiveResolution`). No exactness is tested, and there is
  no cube. The rows are tested by the faster test of §11.32; this is its first use in a certificate.
* **The blocks are enough** [Lean]. The matrices between different blocks need not be given, and
  `d · d = 0` need not be tested between them: matrices that work exist
  (`KLRW.exists_projectiveResolution_of_blocks`, and for data
  `KLRW.Certificate.RawBlockCone.exists_projectiveResolution_of_blocks`). The theorem names the
  summands, their degrees and their idempotents, and it gives a formula for the components of lowest
  degree. It does not give the others.
* **Cases.** `sl₄ ω₂` is in the build with both theorems. `D₄ ω₁` (430 summands) was proved in a
  scratch file from its eight blocks alone, in 10 seconds [computed].

**What this means for `E₆ ω₁`.** Version (a) of §11.31, the certificate that claims a resolution
with the given summands, is now a theorem, with all its hypotheses tested on data. It saves the last
two rows of the estimate in §11.31, about 22 CPU-hours [guess], and, what matters more, 1.1·10⁸
numbers in the data and the computation of the matrices between the blocks. What remains for this
version:

1. *The data.* For all 27 cubes the maps `f` and `g` and the towers of the single blocks. The
   program in the repository, `scripts/klrw_strand_blocks.py`, is too slow already at 10 strands.
   The programs of §11.31 and §11.33 computed `f` and a half of `g` for one cube; they are not in
   the repository.
2. *The checker at this size.* It looks up summands in lists, from the front, and it reads one file.
   For 10⁵ summands in a block it needs tables, and the rows in parts.
3. *The run.* About 160 CPU-hours [guess], between 110 and 280 (§11.33).

Nothing is proved about `E₆ ω₁` by this route.

### 11.35 A faster generator for the blocks (2027-01-01)

`klrw_gen strands` computes blocks that are built one strand at a time, in the compiled generator
(`scripts/klrw_gen/src/strands/`, commit `ca05b4c`). It writes only the blocks, because Lean proves
that the matrices between them exist (§11.34). Marks as in §11.29. For example, for `D₅ ω₁`:

    klrw_gen strands D 5 1 "W1 V1 V2 V3 V4 V5 V3 V2 V1 W1" --check --out FILE

* **The two cases that were out of reach are done** [computed]. The blocks of `D₅ ω₁` take 0.17 s
  and those of `sl₆ ω₂` 0.23 s. The program in Python had not finished either case after 25 minutes.
* **A case with 12 strands is done as well:** `D₅ ω₅`, 8873 summands, 109 s in the generator and
  41 minutes in Lean. No certificate for a resolution of a cup module had reached 12 strands before
  [computed].
* **Lean accepts all three** [computed, in scratch files]: it concludes the existence of a projective
  resolution of the cup module with the summands of the file, in 66 s and 71 s on one core for the
  first two. The complete families of witnesses for these two took 5.5 and 16.6 CPU-hours
  (`data/README.md`). That check gives a completely explicit complex; this one proves that the
  matrices between the blocks exist.

*Method.* A step adds one strand: the chain map from `i M` to `M i` by lifting, its cone, and the
retract that is left after cancelling. Coefficients are residues modulo `2³¹ - 1`. At the end they
are read back as fractions with small numerator and denominator; in all cases below they are
integers, at most 3 in the blocks of `D₅ ω₅`. Which idempotent parts cancel is found by testing
whether products are nilpotent, not from a list of known summands. With `--check` the program tests
all identities modulo the prime. Lean does not trust any of this; it tests the identities of the file
over `ℤ`.

| case | strands | blocks | summands | generator | size of the file | Lean |
| --- | --- | --- | --- | --- | --- | --- |
| `sl₃ ω₁` | 4 | 3 | 12 | 0.00 s | 3 kB | |
| `sl₄ ω₂` | 6 | 6 | 88 | 0.00 s | 19 kB | |
| `sl₅ ω₂` | 8 | 10 | 525 | 0.04 s | 0.2 MB | |
| `D₄ ω₁` | 8 | 8 | 418 | 0.03 s | 0.1 MB | accepted, 27 s |
| `D₅ ω₁` | 10 | 10 | 1842 | 0.17 s | 1.0 MB | accepted, 66 s |
| `sl₆ ω₂` | 10 | 15 | 2775 | 0.23 s | 1.4 MB | accepted, 71 s |
| `sl₆ ω₃` | 11 | 20 | 6608 | 11 s | not written | |
| `D₅ ω₅` | 12 | 16 | 8873 | 109 s | 19 MB | accepted, 41 min |

The strands include the two red ones. The times of the generator are with its own test, on two
cores; the times of Lean are on one core, without compiling the library, and include loading it and
reading the file.

*Controls.* 15 files for `D₅ ω₁` and 15 for `sl₆ ω₂`, each with one mistake in a random place: a sign,
a coefficient doubled, or an entry missing, in every kind of matrix; a block missing; a block twice; a
wrong degree. Lean rejects all 30. The Rust tests reject wrong retracts as well, and compare the
numbers of summands of the small cases.

**Where it stops** [computed]. The time is spent where a third strand of the same label enters. Then
idempotents appear that are sums of several diagrams, and the test whether a part cancels multiplies
them many times.

* `sl₇ ω₃` (14 strands): the first 11 steps of the towers take seconds. The last step, the twelfth,
  had not finished after 36 minutes on two cores, and I stopped it.
* `E₆ ω₁` (18 strands): the eleven towers up to 8 strands take under a second, up to 10 strands 51 s.
  The longest have 16.
* *The size.* A summand is kept as a whole state with divided powers, also when it is a sum of
  smaller pieces. For the blocks of `D₅ ω₅` this gives about 8.5 million pairs of terms, where a
  representation by pieces had 2.0 million (§11.29).

So the generator is not ready for `E₆ ω₁`. The next step would be to split the summands into pieces
during the construction. That makes the idempotents smaller, the cancellation simpler and the file
about four times smaller [guess, from `D₅ ω₅`]. *Since then:* this is done, §11.37.

### 11.36 Maps of degree 0 between different kinds (2027-01-01)

The statement that §11.33 asked for. Let `A e_s` and `A e_t` be two indecomposable summands, each
shifted so that its graded dimensions are symmetric. **Claim:** if they are not isomorphic, all maps
of degree `≤ 0` between them are zero. Marks as in §11.29.

A state `s` with divided powers is a list of runs of `m` neighbouring strands of the same label. It
has the idempotent `e_s` and the number `δ_s`, the sum of `m (m - 1) / 2` over its runs. The diagrams
from `s` to `t` without dots belong to the bijections that carry the strands of `s` to those of `t`.
The degree of a diagram is the sum of the degrees of its crossings: `-2` for equal labels, `1` for
neighbours in the graph, `0` for the other labels.

**What the degrees prove** [Lean], for every graph, ring and all parameters:

* *Criterion.* Let `m` be the least degree of a diagram from `s` to `t`. Every map of degree
  `d < m + δ_s + δ_t` from `A e_s` to `A e_t` is zero (`KLRWAlg.eq_zero_of_mem_grading_of_lt` and
  `KLRWAlg.mul_mul_mul_mul_eq_zero_of_lt`, `KLRW/Grading/LeastDegree.lean`; the second in the form
  for idempotents that factor through homogeneous elements). For states without divided powers the
  bound is proved to be sharp (`KLRWAlg.forall_klrwHom_inf_grading_eq_bot_iff`).
* *A computable test* that is equivalent to the hypothesis of the criterion
  (`KLRW.Certificate.degreesExceed_toList_iff`, `KLRW/Certificate/LeastDegree.lean`). It lists all
  diagrams. For three pairs of states of `E₆ ω₁`, with 6912 diagrams each, it finds the least degree
  that my program finds [computed].
* *The whole claim if no label is repeated*, as for `slₙ ω₁`: then there are no crossings of
  negative degree, and those of degree 0 are isomorphisms
  (`KLRWAlg.nonempty_iso_of_mem_grading_of_nonpos`, `KLRW/MultiplicityFree/DegreeZero.lean`).

**What is proved on paper, with citations** [paper]. The claim holds over every field for two states
`s` and `t` for which exactly one bijection of `s` to itself, and one of `t` to itself, has the least
degree, and this least degree is `-2 δ_s`, or `-2 δ_t`. This says that the maps from `A e_s` to
itself of degree 0 are the scalars and that there are none of negative degree. Proof:

1. A red strand is a strand with a new label that occurs once, for a graph with one more vertex. The
   order of the red strands is fixed, so this changes the graded dimensions only by the dots on the
   red strands. So we may work in the algebras of Khovanov and Lauda for the larger graph.
2. The class of `A e_s` in the Grothendieck group is a product `θ_s` of divided powers in the half
   quantum group, and the graded dimension of `Hom(A e_s, A e_t)` is the inner product
   `(θ_s, θ_t)` (arXiv 0803.4121, Proposition 3.4).
3. By the hypothesis `(θ_s, θ_s)` is in `1 + q ℤ[[q]]`. So `θ_s` is an element of Lusztig's
   canonical basis, a *tight monomial* (loc. cit., §3.3, which refers to Lusztig and Reineke).
4. Two different elements of this basis have an inner product in `q ℤ[[q]]` (Lusztig,
   *Introduction to Quantum Groups*, Theorem 14.2.3). So if `θ_s ≠ θ_t`, there are no maps of degree
   `≤ 0`. If `θ_s = θ_t`, the two modules have the same class, and they are isomorphic (loc. cit.,
   Proposition 3.4).

I read the steps 2 and 3 in the paper of Khovanov and Lauda. The theorem in step 4 is quoted from
memory. A proof in Lean needs this theorem, and with it a good part of the theory of canonical or
crystal bases. I know no short proof.

**What is not proved.** The claim for summands that are only a part of some `A e_s`. In
characteristic 0 it is known in general, from memory: Varagnolo and Vasserot, and Rouquier, for the
algebras without red strands, and Webster with red strands, with geometric proofs. In characteristic 2
it is false for a weight inside `E₆ ω₁` [paper]: there a state with `b · b = 2b` (§11.21) splits into
two summands in characteristic 0 and does not split in characteristic 2. The classes of the
indecomposable summands are a basis of the Grothendieck group, so another summand must contain one
of the two parts, and then it has a nonzero map of degree `≤ 0` to this state. So the degrees alone,
which do not see the characteristic, cannot prove the claim for all summands.

**How much of `E₆ ω₁` this covers** [computed].

* Of the 50 604 kinds, 40 051 are given by a state with divided powers, and all of these satisfy the
  hypothesis of the paper argument. The other 10 553 are parts of a larger state.
* In random rows of `f · g` for the middle cube, the criterion of Lean excludes most of the pairs of
  terms. A program of mine evaluated it for each pair of kinds, and for a part of a larger state with
  the degrees of that state. 200 rows each in degrees 9, 12 and 14, 250 each in degrees 8 and 10:

| degree | pairs of terms | same kind | excluded | not excluded | entries between different kinds | of these not excluded |
| --- | --- | --- | --- | --- | --- | --- |
| 8 | 268 782 | 6660 | 241 899 | 20 223 | 32 713 | 477 |
| 9 | 197 916 | 3512 | 181 546 | 12 858 | 25 683 | 446 |
| 10 | 287 923 | 7322 | 251 572 | 29 029 | 32 076 | 540 |
| 12 | 58 105 | 1651 | 53 863 | 2591 | 12 470 | 161 |
| 14 | 10 341 | 298 | 9602 | 441 | 6708 | 86 |

* In degrees 8 and 10 I also counted the entries between two kinds that are both given by a state:
  43 222, all excluded, as the paper argument says. So every entry that is not excluded has an end
  that is a part of a larger state.

**What it saves.** Not much as it stands. The test takes about 0.11 ms for an entry in a compiled
program outside Lean, and multiplying out an entry takes about 0.5 ms in Lean (eight pairs, §11.33).
The test in Lean lists all diagrams and is slower than that. To save time the test would have to run
once for each pair of kinds that occurs, in a faster form. No certificate uses it. A simpler saving
needs no theorem on kinds [idea, not implemented]: order the summands; if the entries of `f · g - 1`
on the diagonal and on one side of it are zero, `f · g` is invertible, and that is enough for a
retract after a change of `g`. This leaves out up to half of the entries.

### 11.37 The generator with indecomposable pieces (2027-01-02)

`klrw_gen strands` now splits every summand into indecomposable pieces while it builds the blocks, as
proposed at the end of §11.35. The command and the format of the file are the same, and nothing
changed in Lean. Marks as in §11.29.

* **A case with 14 strands is done:** `sl₇ ω₃`, 35 blocks with 191 770 summands, in 7 minutes on
  two cores [computed]. Before, its towers had not finished after 36 minutes.
* **The numbers of summands are the expected ones in all nine cases** [computed]. They are equal to
  the numbers of §11.24, which come from graded dimensions and not from a complex.
* **Lean has less to multiply:** 2.1 million pairs of terms for `D₅ ω₅` in place of 10.1 million
  [computed].
* **`D₅ ω₅` is checked by Lean in 12 minutes instead of 41** [Lean, in a scratch file, with
  `native_decide`]: the blocks give a projective resolution of the cup module. `D₅ ω₁` takes 44
  seconds instead of 66. `sl₆ ω₂` takes as long as before.
* **`E₆ ω₁` is not done: 14 of its 16 black strands.** The case has 18 strands, 16 black ones and two
  red ones. The two long towers add one black strand at a time. They were built up to 14 black
  strands, each with 17 716 summands of 6531 kinds; these are the expected numbers [computed]. This
  took 26 minutes on four cores, and up to 13 strands it takes less than one. §11.38 is faster.

| case | strands | blocks | summands | before (§11.35) | generator | size of the file | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `sl₃ ω₁` | 4 | 3 | 12 | 12 | 0.00 s | 3 kB | |
| `sl₄ ω₂` | 6 | 6 | 100 | 88 | 0.01 s | 21 kB | accepted, 6 s |
| `D₄ ω₁` | 8 | 8 | 554 | 418 | 0.06 s | 0.2 MB | |
| `sl₅ ω₂` | 8 | 10 | 692 | 525 | 0.07 s | 0.2 MB | |
| `D₅ ω₁` | 10 | 10 | 2854 | 1842 | 0.5 s | 1.2 MB | accepted, 44 s |
| `sl₆ ω₂` | 10 | 15 | 4273 | 2775 | 0.7 s | 1.6 MB | accepted, 70 s |
| `sl₆ ω₃` | 11 | 20 | 12 366 | 6608 | 5.5 s | 6.7 MB | |
| `D₅ ω₅` | 12 | 16 | 20 108 | 8873 | 17 s | 14 MB | accepted, 12 min |
| `sl₇ ω₃` | 14 | 35 | 191 770 | – | 15 CPU-min | 233 MB | not tried |

The times of the generator are on one core and include its own test of all identities modulo the
prime. All coefficients are integers, at most 3.

**Method.** A *kind* is an indecomposable summand up to isomorphisms and shifts (§11.24).

1. *Most kinds are states with divided powers.* For two such states the program finds the least
   degree of a diagram between them from the double cosets of the runs of equal strands, without
   listing all diagrams. A state is a kind if the identity is its only diagram of normalized degree
   `≤ 0`. Candidates arise when a strand moves to another run of its label.
2. *Splitting off a kind.* By §11.36 there are no maps of negative degree between two kinds, and in
   degree 0 only the multiples of the identity of a kind. So the products of the maps from a kind
   to a summand with the maps back are numbers, and the rank of this matrix is the number of copies
   of the kind in the summand.
3. *What is left* after all known kinds are split off is a new kind if it has only one endomorphism
   of degree `≤ 0`, up to multiples. The number is found without computing with diagrams: what is left
   is a formal sum of states with integer coefficients, the numbers for two states come from the
   double cosets, and the number for two sums is bilinear. If several unknown kinds are left, the
   program splits other states, the smallest first, until one of them contains only one unknown
   kind. This was needed for `E₆`. If no state helps, the program stops with an error; this did not
   happen.
4. *Cancelling.* Between equal pieces with the same shift the differential is a number. If it is not
   0, both pieces go. This replaces the test for nilpotent products of §11.35. At first the program
   did this for one pair after the other; now it solves small systems of equations (§11.38).

The statement of §11.36 is proved only in part. The program does not rely on it: where it uses it, it
tests the consequence, and a failure stops it. Lean tests the identities of the file and needs no
statement about kinds. So neither says that the summands are indecomposable, or that the
resolution is minimal.

**Denominators.** For `E₆ ω₁` the number 2 has to be inverted (§11.21). A coefficient that is not an
integer is now written as a pair, and Lean can read such a file over `ℤ[1/2]` (`intAway 2`). I tested
this with a file for `sl₄ ω₂` in which one summand is rescaled by `1/2`: Lean accepts it over `ℤ[1/2]`,
cannot read it over `ℤ`, and rejects a copy with a wrong fraction [computed].

*Controls.* Lean accepts the files of the present program for `D₅ ω₁`, `sl₆ ω₂` and `D₅ ω₅`. It rejects
30 files with one mistake each, 15 for `D₅ ω₁` and 15 for `sl₆ ω₂`, made as in §11.35. The Rust tests
compare the numbers of summands of five cases.

**What stopped `E₆ ω₁` with this version.** At 14 strands between a quarter and a third of the time
goes into splitting off the kinds. Most of the rest goes into multiplying the differential with the
maps to and from the pieces, and into the cancelling, which runs on one core for each tower. In
between, the differential has about 1.9 million terms; after the cancelling it has 210 000. The
whole case needs 27 blocks with 18 strands and 2 744 870 summands (§11.24).

**A way around it** [measured; built since then, §11.38]. After the cancelling, a component of the
differential is a number times one fixed map. I wrote the components in the basis of the maps
between two kinds that the program uses, for `sl₆ ω₃`, `D₅ ω₅` and the towers of `E₆ ω₁` up to 14
strands. In all 293 093 components of the sample there was only one basis element, and nearly always
the basis has no second one in this degree. So it should be possible to find the differential by
solving linear equations between numbers, as test 1 of §11.27 did in the degrees 0 to 3.

### 11.38 The minimal retract from numbers (2027-01-02)

The question at the end of §11.37 was whether the differential of a block can be found by solving
linear equations between numbers. **Yes: it works in the nine cases tried, and `klrw_gen strands`
now does it.** The command and the format of the file are the same, and nothing changed in Lean.
Marks as in §11.29.

* **The test.** In the nine cases of the table in §11.37 the numbers of summands are the expected
  ones, and all identities of the file hold modulo the prime [computed].
* **Lean accepts the files** of the new program for `D₅ ω₁`, `sl₆ ω₂` and `D₅ ω₅` [Lean, in scratch
  files, with `native_decide`].
* **The gain grows with the number of strands** [computed]:

| run | before (§11.37) | now |
| --- | --- | --- |
| `sl₆ ω₂`, one core, with the test | 0.9 s | 0.9 s |
| `sl₆ ω₃`, one core, with the test | 6.9 s | 6.2 s |
| `D₅ ω₅`, one core, with the test | 19 s | 15 s |
| `sl₇ ω₃`, with the test | 15 CPU-min | 10.6 CPU-min (2.7 min on four cores) |
| `E₆ ω₁`, towers up to 14 black strands, four cores | 26 min | 3.7 min |

* **The two long towers of `E₆ ω₁` now reach 15 of the 16 black strands**, in about half an hour,
  while another program was running. Each has 36 312 summands of 10 958 kinds [computed; for 15
  strands not compared with another count]. The step to 16 was not tried.
* **`E₆ ω₁` is still not done.** I tried one of its 27 blocks with all 18 strands and stopped it after
  1.5 hours; see the end of this section.

**How it works.** Take a block: a complex whose summands are split into pieces, as in §11.37.

1. *Two parts of the differential.* A component between two pieces has a degree `≥ 0`. If the degree is
   0, then the two pieces are equal with equal shifts, and the component is a number (§11.36). So the
   differential is `d + e`: `d` is a matrix of numbers, and all components of `e` have a positive
   degree. The part of degree 0 of `(d + e)² = 0` says `d² = 0`.
2. *Small matrices.* `d` connects only pieces of the same kind with the same shift. So it falls apart
   into small matrices, one for each kind and shift. Gauss elimination in each of them gives the
   pieces that stay, and matrices of numbers `i` (from the pieces that stay to all pieces), `p` (back)
   and `h` (from all pieces to all pieces) with `i ; p = 1` and `1 - p ; i = d ; h + h ; d`.
3. *The maps for Lean.* The chain maps between the new block and the given one are the solutions of

   `f = i - f ; e ; h` and `g = p - h ; e ; g`,

   and the new differential is `f ; e ; p` [literature: the perturbation lemma for contractions; the
   program tests the identities with `--check`, and Lean tests them in any case].
4. *The equations can be solved one after the other.* Give every piece a level: the degree of its maps
   to the state of the block, minus its homological degree. `h` lowers the level by one, and `e` does
   not raise it. So `f` and `g` are found level by level, and only a part of `e` is needed.
5. *If the new block is linear*, which means that all pieces that stay have the level 0, then the new
   differential is `i ; e₁ ; p`, with `e₁` the part of `e` of degree 1. This was so in every case.

Before, the program cancelled one pair of pieces after the other, and every cancellation changed
many other components. Now the long maps are multiplied once.

**Splitting off the kinds** is faster too. The degrees now come in increasing order. Then the number of
maps of degree `d` from what is left of an object to a kind is a bound for the number of its copies.
The program stops as soon as it has that many pairs of maps, and it computes only the maps and
products that it needs for them.

**What `E₆ ω₁` would cost.** The block that I tried has 8 black strands on each side.

* It starts with 48 400 summands that have to be split into pieces. The first pass over them took
  4.1 CPU-hours and found 944 000 pieces; the program used at most 2.7 GB of memory [computed].
* 19 947 of the summands also contain pieces of 2227 kinds that were not known before. They need a
  second pass. In it the program did 2424 summands in 1.3 CPU-hours, and then I stopped it. At this
  speed the second pass takes 11 CPU-hours [guess].
* So this block needs about 15 CPU-hours for the splitting alone. The steps after it were not
  reached. If the other blocks are not larger, then all 27 need up to 400 CPU-hours [guess]. Another
  block that I looked at starts with 45 312 summands. The blocks do not depend on each other, so a
  cluster can do them at the same time.
* The file would have about 4 GB or more: 2 744 870 summands, with 1.3 kB for each as in `sl₇ ω₃`
  [guess]. For the check in Lean the guess is still the 160 CPU-hours of §11.33.

In the second pass most of the time goes into changing the maps of a new piece such that the products
with the pieces found before are 0. Only 72 624 to 112 959 pieces stay in a block (§11.24), so about
nine of ten pieces are split off and then cancelled. A faster program should avoid this work [idea,
not worked out].

## Appendix: the scripts of this study

* `count.py`: root systems of types `A`, `D`, `E`; weights of a minuscule representation;
  the cup state (the chain that always takes the smallest colour); states, words, cup class
  (breadth-first by crossings of degree 0); `N(ω)` by a table of Kostant's partition function;
  the covering of `scripts/klrw_families.py` (`leaves`, which calls `leaf_blocks` of that
  script). `python3 -I count.py E7w7` takes 4 s.
* `twoblock.py`: the covering with two blocks, its rows per summand.
* `verify_cover.py`: lists all states of a case and tests both coverings (`sl₆ ω₃`, 831 600
  states: 2 minutes).
* `framing.py` (§9.2): for each cup state, the number of strands of each label as a vector
  for the diagram with one more vertex for each red strand, its norm, and the signature of
  the Cartan matrix of that diagram. Reads no files; under a second.
* `ext_shape.py` (§9.3): for a stored minimal complex, the summands of each degree, and those
  at the states of the far class of the cup state, next to the weights of the minuscule
  representation by depth. `python3 -I ext_shape.py ../../data/kosz26_A3_w2.json`; under a
  second.
* `shuffle_character.py` (§10.3, §10.6): the alternating sum of the numbers of cuts of a
  state, for all states of a small case or a sample of a large one
  (`python3 -I shuffle_character.py E6_w1 200000`: 4.5 minutes); with `heads`, whether the
  class of the generator state of each standard module has a forbidden pattern. Reads no
  files.
* `permutation_degrees.py` (§10.8): for the cup word of a case, the number of permutations
  that keep the labels, by degree; with `zero`, those of degree 0 other than the identity
  (`python3 -I permutation_degrees.py E6_w1 zero`: under a second). Reads no files.
* `free_strand_sequence.py` (§10.13): for one red strand and every step between words of
  weights, the sequence that binds one strand: the map is well defined, exact in the middle,
  injective, and the composite with the map back is a unit times the dot
  (`python3 -I free_strand_sequence.py A3_w2`: 2 s; `... A5_w3 3 0`, without the tests at end
  states: 11 minutes). With a fourth argument `inter` it tests the map back through
  intertwiners instead: dots slide exactly, the ideal is mapped into the ideal, and the
  composite is a unit times a power of the dot (`... A3_w2 0 0 inter`: under a second;
  `... A4_w2 0 0 inter`: minutes). Uses `scripts/klrw_reference_check.py`. Reads no data files.
* `standard_modules.py` (§10.7): the standard modules as modules over the algebra, the
  relations, the maps, `d² = 0` and the homology, over ℚ
  (`python3 -I standard_modules.py A3_w2 generic`: 2 s; `... A5_w3 generic support`: 4 min).
  Uses `scripts/klrw_reference_check.py` for the arithmetic. Reads no data files.
* `cube_envelope.py` (§11.5): for a case, the stable envelopes and cones of
  `scripts/klrw_brane.py` against the shape of an iterated cone: triangular for the order of
  the cube, uncorrected edges, lowest components of the connecting maps
  (`python3 scripts/study/cube_envelope.py A 4 2 "W2 V2 V1 V3 V2 V4 V3 W3"`: 40 s; with
  `--no-cones` only the envelopes). Uses `scripts/klrw_brane.py`. Reads no data files.
* `cube_product.py` (§11.8): the product of the cubes of the two blocks of every weight, the
  check of `d ∘ d = 0` on all rows or a sample, and the comparison with the envelope corrected
  as a whole. `python3 scripts/study/cube_product.py A 3 2 "W2 V2 V1 V3 V2 W2"`; `sl₆ ω₃` with
  `--no-direct` takes 3 minutes, `E 6 1 --weights 13 --sample 400 --no-direct` one minute.
* `local_cone.py` (§11.10): the maps between the stable envelopes of the cup brane built one
  summand at a time, compared with the global solution of `scripts/klrw_brane.py`; every cone
  is checked to square to zero (`python3 scripts/study/local_cone.py A 4 2 "W2 V2 V1 V3 V2
  V4 V3 W3"`: one minute, nearly all of it the global solution; a last argument `plain`
  leaves the solutions as the solver returns them). Uses `scripts/klrw_brane.py`. Reads no
  data files.
* The inspection of the stored complexes of `klrw_project` (§5.2) was an inline script that read
  the JSON files with `python3 -I`; nothing of that project was imported or run.
