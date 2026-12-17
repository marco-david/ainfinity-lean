# Plan: the cases with 10 strands (`sl₆ ω₂`, `D₅ ω₁`), and what lies beyond

Written on 2026-12-17, at your request, after the cases with at most 8 strands
(`docs/plan-structure-theorem.md`, §9.3 item 5). Everything marked *measured* was run on that
day on the machine of the session (4 cores, 15 GB of memory); everything else is an estimate
and is marked as one.

## 1. Summary

* **The two cases with 10 strands are within reach of the present method.** They need no new
  mathematics in Lean. They need four changes to the scripts and commands (§5), and a machine
  with more cores than this one: my estimate is 500 to 700 CPU-hours for `sl₆ ω₂` and half
  of that for `D₅ ω₁`, for the solver and the Lean check together, and 50 GB of data per
  case, 2.5 GB compressed (§4). The Lean time of a witness at 10 strands is extrapolated:
  its measurement was still running when this was written (§4).
* **Measured today.** The generator of this repository computes the complex of `sl₆ ω₂`:
  4273 summands, 42 373 components, 20 minutes, 2.9 GB. It also computes the complexes of
  `D₅ ω₁` (2854 summands, 15 minutes) and `sl₈ ω₁` (1024 summands, 30 seconds), and Lean
  has accepted all three as complexes of projective modules (`klrw_certificate`: 24 minutes
  for `sl₆ ω₂`). The solver finds a witness at one state of `sl₆ ω₂` in 31 minutes and
  4.1 GB: 60 to 90 times a witness at 8 strands. The number of base states
  (the states that need a witness) is predicted by a count in representation theory that
  equals the solver's number in ten of the eleven cases run so far: 561 for `sl₆ ω₂`, 449
  for `D₅ ω₁`.
* **First step I recommend: `sl₈ ω₁`** (9 strands). It has almost as many states (181 440)
  as the cases with 10 strands, so it tests everything that depends on the number of states,
  with a complex of about 1000 summands and 255 base states. It can run on a machine like
  this one in about a day (estimate).
* **A different kind of witness** (one witness for a family of states, §6) has 6 to 21 times
  fewer rows to check for `sl₆ ω₂` and 15 to 44 times fewer for `D₅ ω₁`. What a row costs
  is not known, so the gain is between nothing and these factors; a prototype in Python can
  measure it. In Lean it needs a new basis statement (the Mackey decomposition, size M to
  L). I would not start it before the prototype says that the gain is large.
* **`E₆` is not on this path.** Its count of base states is 50 604, on a complex of about
  2 million summands with 18 strands (§7). No method that proves exactness state by state,
  or family by family, reaches it.

## 2. The cases

The cup state of a minuscule weight `ω` is the red strand `ω`, the black strands along the
lowest-weight path of `V(ω)`, and the red strand `ω*` (`klrw_cup_case?` computes it). "States"
is the number of arrangements of these strands. "Base states" is the count of §3. "Summands"
is the number of summands of the complex.

| Case | Strands | States | Base states | Summands | Status |
| --- | --- | --- | --- | --- | --- |
| `sl₅ ω₂` | 8 | 5 040 | 143 (found: 143) | 692 | checked |
| `so₈ ω₁` | 8 | 5 040 | 124 (found: 124) | 554 | checked |
| `sl₈ ω₁` | 9 | 181 440 | 255 | 1024 (measured) | complex computed |
| `sl₆ ω₂` | 10 | 226 800 | 561 | 4273 (measured) | complex computed |
| `D₅ ω₁` | 10 | 226 800 | 449 | 2854 (measured) | complex computed |
| `sl₆ ω₃` | 11 | 831 600 | 1 120 | about 11 000 | a colour three times |
| `D₅ ω₅` | 12 | 4 989 600 | 1 630 | about 18 000 | a colour three times |
| `D₆ ω₁` | 12 | 14 968 800 | 1 624 | about 14 000 | not tried |
| `sl₇ ω₂` | 12 | 14 968 800 | 2 122 | about 24 000 | not tried |
| `E₆ ω₁` | 18 | 4.6 × 10¹¹ | 50 604 | about 2 million | out of reach |

* The cup states: `sl₈ ω₁` is `W1 V1 V2 V3 V4 V5 V6 V7 W7`, `sl₆ ω₂` is
  `W2 V2 V1 V3 V2 V4 V3 V5 V4 W4`, `D₅ ω₁` is `W1 V1 V2 V3 V4 V5 V3 V2 V1 W1`.
* The expected numbers of summands are `dim V(ω) · 2^(black strands)`, times 1.1 when a
  colour is repeated. For `sl_n ω₁` the product is exact in the seven cases computed (`sl₂`
  to `sl₈`: 80 for `sl₅`, 1024 for `sl₈`); with repeated colours the ratio was 1.04
  (`sl₄ ω₂`), 1.08 (`sl₅ ω₂`, `so₈ ω₁`) and 1.11 (`sl₆ ω₂`, `D₅ ω₁`).
* `sl₆ ω₃` and `D₅ ω₅` (`W5 V5 V3 V2 V1 V4 V3 V2 V5 V3 V4 W4`) have a colour three times,
  which the generator does not treat (`docs/plan-structure-theorem.md`, §9.3 item 6).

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
| Lean: check of the complex (`klrw_certificate`) | accepted: 1430 s, 3.3 GB, compiled (23 s for `sl₅ ω₂`) |
| Lean: one witness, compiled | not measured yet: running for more than 18 minutes when this was written |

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

The choice of the base states (the first step of the solver, from the algebra alone) was tried
for `sl₈ ω₁`, with 181 440 states, and stopped after 15 minutes, as planned. By then it had 15
base states (of 255 expected) and had settled 6393 states, 3.5% of them: 17 states per second in
the first minutes, fewer than 5 at the end. In its present form this step would take a day or
more for `sl₈ ω₁` in one process. It took 10 minutes at 5040 states (`so₈ ω₄`) and less than 28
minutes at 20 160 states (`sl₇ ω₁`).

The estimates for the three cases, from these numbers:

| | `sl₆ ω₂` | `D₅ ω₁` | `sl₈ ω₁` |
| --- | --- | --- | --- |
| Base states (§3) | 561 | 449 | 255 |
| Basis at one state | 34 184 | 22 832 | 1 024 |
| Solver, one witness | 31 min (measured) | about 20 min | under 1 min |
| Solver, all witnesses | 290 CPU-hours | 150 CPU-hours | a few CPU-hours |
| Lean, one witness | 20 to 40 min (extrapolated) | 12 to 25 min | under 1 min |
| Lean, all witnesses | 190 to 370 CPU-hours | 90 to 190 CPU-hours | a few CPU-hours |
| Choice of base states, reductions | not possible as it is (§5, item 2) | the same | the same |
| Lean, reductions and final theorem | about 1 hour | about 1 hour | about 1 hour |
| Data | 49 GB, 2.4 GB compressed | about 25 GB | under 1 GB |
| **Total** | **500 to 700 CPU-hours** | **250 to 350 CPU-hours** | **mostly item 2** |

How the columns were obtained. The basis at a state is the number of summands times the number
of words between two states (8 for the two cases with three colours twice, 1 for `sl₈ ω₁`). `sl₆
ω₂`: the measured witness times the number of base states; the Lean time per witness is the time
for `so₈ ω₄` (28.5 s) times the growth of the number of composites with the differential (22:
from 15 512 to 338 984) and of their length (2 to 4), and it should be replaced by the
measurement of the table above when that exists. `D₅ ω₁`: the same with a basis and a complex of
two thirds of the size. `sl₈ ω₁`: no colour is repeated, so a witness is smaller than at 8
strands with repeated colours (7168 composites per state against 15 512); its cost is the number
of states. The data: 87 MB per witness as measured, and the ratio of compression measured on
that file.

## 5. Stage A: the present method on a larger machine

Nothing here changes a statement or a proof in Lean. The items, in the order in which they
block:

1. **The table of permutations.** `scripts/klrw_homotopy.py` builds a table of all `n!`
   permutations of the strands with their normal words (`FastWords`), in every process, and the
   generator uses the same class. At 10 strands this is 3.6 million entries: about 2.8 GB of
   memory per process, before any work (0.26 GB at 9 strands, 30 GB at 11). The Lean side met
   the same problem at 8 strands and replaced the filter by a search
   (`KLRW.Straightening.normalWordsTo`); the solver needs the same change. Size S.
2. **The choice of the base states at 200 000 states.** It runs in one process, and after
   every new base state it looks again at the states that are not settled. At 5040 states
   this takes 10 minutes; at 181 440 states it settled 3.5% of them in 15 minutes and was
   slowing down (§4). It has to look only at the states near the ones that changed, and the
   search for the reduction of one state can run in parallel with the others. Size M. Not
   measured at 10 strands: it needs item 1 first.
3. **The reductions in several modules.** The final module checks all reductions, and that
   every state is covered, in two evaluations: 4916 reductions in 23 s at 8 strands, so
   226 000 reductions are of the order of an hour in one process (estimate). It works as it
   is, but it should be split into modules like the witnesses, so that Lake runs them in
   parallel and a failure names its part. Size S.
4. **The limit of the generator.** `klrw_complex` and `klrw_cup_case` refuse a state with more
   than 50 000 arrangements. The limit needs an option in the command; the generator itself
   works with `--max-states 300000`. Size S.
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

Order: `sl₈ ω₁` first (it needs items 1 to 4 and little computing), then `D₅ ω₁`, which has
the smaller complex and fewer base states, then `sl₆ ω₂`.

## 6. Stage B: one witness for a family of states

*The idea.* Fix an ending `σ`, a sequence of strands, and consider all states `Y = Y′σ` that
end in `σ`. The diagrams that leave the strands of `σ` straight form the algebra `A′` of the
other strands, and `B = A′ ⊗ ℤ[y_σ]`, with a dot for each black strand of `σ`, acts on
`⊕ e_{Y′σ} P_n` for every `n`, compatibly with the differential. By the Mackey decomposition
of KLR algebras, for a summand `A e_X` this module is free over `B`, with one generator for
each way to choose the strands of `X` that go to the places of `σ`: the diagram that takes
them to the right end. That is `∏ m_c! / (m_c − k_c)!` generators, if the colour `c` occurs
`m_c` times in `X` and `k_c` times in `σ`. A red strand of `σ` has one place to come from,
since red strands do not cross each other, and it has no dot. So the complexes at all states
that end in `σ` together form one complex of projective `B`-modules. If it is exact, it is
contractible over `B` (it is bounded on the right), and a `B`-linear homotopy is determined
by its values on the generators. One such homotopy is a witness for every state of the
family.

*Which families.* The complex at a state is exact where the cup module is zero. The cup
module is not zero at the cup state and at the states that differ from it by crossings of
degree zero (the *cup class*). I assume that it is zero at every other state. The solver
assumes the same, it holds in the cases checked, and a wrong assumption cannot give a wrong
proof: there would be no homotopy for Lean to check. Start with the family of all states.
Where a family meets the cup class, it is split by one more strand, until every family
either avoids the cup class or is one of its states. The states of the cup class are treated
as now (a comparison at the cup state, reductions for the others) and are not counted below.

I counted the families of three such coverings, and the rows of their witnesses in *units*
of the number of summands of the complex. (A witness at one state of `sl₆ ω₂` has 8 units:
there are 8 words from each summand to the state.) The coverings: by endings; by endings up
to crossings of degree zero, which give isomorphic families, so that one witness per class
should do; and by beginnings and endings together, splitting at each step on the cheaper
side. Each entry is "families, units".

| Case | Now (witnesses, units) | Endings | Endings up to free crossings | Both sides |
| --- | --- | --- | --- | --- |
| `sl₄ ω₂` | 28, 56 | 14, 23 | 13, 21 | 10, 14 |
| `sl₅ ω₂` | 143, 572 | 39, 123 | 27, 75 | 20, 46 |
| `so₈ ω₁` | 124, 496 | 27, 79 | 24, 67 | 18, 36 |
| `sl₈ ω₁` | 255, 255 | 35, 35 | 35, 35 | 35, 35 |
| `sl₆ ω₂` | 561, 4 488 | 115, 747 | 49, 243 | 44, 216 |
| `D₅ ω₁` | 449, 3 592 | 44, 239 | 38, 191 | 28, 82 |
| `D₅ ω₅` | 1 630, 78 240 | 155, 5 679 | 60, 1 407 | 56, 1 214 |
| `E₆ ω₁` | 50 604, 3.5 × 10⁸ | 1 436, 8.0 × 10⁶ | 131, 2.9 × 10⁵ | 262, 1.0 × 10⁶ |

So there are 6 to 21 times fewer rows to check for `sl₆ ω₂`, 15 to 44 times fewer for
`D₅ ω₁`, and 7 times fewer for `sl₈ ω₁`. Most families fix a strand of every repeated
colour, and such a family has as many rows as a witness at one state; the gain is in their
number.

*What a row costs* is not known. Each entry of a family witness is an element of `A′` and not
a polynomial in the dots, and every composite with the differential has to be brought into
the form `Σ b · (generator)`. If a row costs the same as now, `sl₆ ω₂` costs 6 to 21 times
less; if it costs ten times more, stage B gains nothing at 10 strands. This decides whether
stage B is worth its Lean work, and it can be measured without Lean:

*The prototype.* A Python script that builds the complexes of `B`-modules for the families
of `sl₄ ω₂` and `sl₅ ω₂`, solves for the homotopies, and reports their sizes and the time
against the present witnesses of the same cases. The solver's present method (linear algebra
modulo the dots, then a lift) does not carry over as it is. About two to three days of work.
I would do this before any Lean work for stage B.

*What it needs in Lean.*

1. The algebra `B` inside `A` and its action on `HomFrom`. Size M.
2. The Mackey decomposition as a basis statement, for endings of any length. The words are
   there: the reflected basis of `KLRW/Basis/Conormal.lean` consists of the elements
   `ψ_{v′} c y^a e_X`, where `c` is the cycle of the last strand, and this is the shape that
   is needed. Only the dots stand at the source and not at the target. Moving them through
   the crossings is a triangular change of basis, because a dot passes a crossing of two
   strands of one colour only up to a shorter word. Size M to L; this is the uncertain part.
3. Soundness: a `B`-linear homotopy that is checked on the generators contracts the complex
   at every state of the family. Size M. The summands `A g` with an idempotent `g` need
   nothing new: the present checker does not use a basis of `e_Y A g` either, it works on
   the free modules `e_Y A e_X` and checks `D h + h D = G` with the idempotents
   (`docs/plan-structure-theorem.md`, §5.3).
4. The checker, the format of the witnesses, and a covering of the states by families instead
   of a list of all states (which also removes item 2 of stage A and the list of 226 800
   states in Lean). Size M.

*What it does not change.* The complex itself is still written down and checked summand by
summand, and a family witness is as large as the complex. Stage B moves the limit from 10
strands to perhaps 12; it does not reach `E₆`, where one unit is two million summands.

## 7. Beyond 10 strands

* **11 and 12 strands.** `sl₆ ω₃` and `D₅ ω₅` need the generator for a colour that occurs three
  times (open). `D₆ ω₁` and `sl₇ ω₂` have 15 million states, about 1600 and 2100 base states,
  and complexes of about 14 000 and 24 000 summands. The table of permutations would be 370 GB
  there, so item 1 of stage A comes first in any case. From 8 to 10 strands one witness became
  60 to 90 times more expensive and there are 4 times as many; the same step again gives tens of
  thousands of CPU-hours. These cases need stage B.
* **`E₆`.** 4.6 × 10¹¹ states, 50 604 base states by the count of §3, about 2 million
  summands, colours up to four times. Writing the complex down is already a project (the
  generator lists all states and treats a colour at most twice), and exactness would need
  tens of thousands of witnesses, or with stage B hundreds, on a complex 450 times larger
  than that of `sl₆ ω₂`. For `E₆` the proof of exactness has to be a theorem, not a
  certificate: the structure theorem of `docs/plan-structure-theorem.md`, §2 to §4, or an
  induction over the strands that uses the categorical action. A certificate can still check
  the complex itself (`d² = 0`), if someone produces it.

## 8. Decisions for you

1. **Is a case with 10 strands worth about 600 CPU-hours and a larger machine?** It adds
   `sl₆ ω₂` and `D₅ ω₁` to the list of checked cases; it does not bring `E₆` closer. If yes:
   which machine can the run use, and where should 2.5 GB of compressed data per case be
   stored?
2. **`sl₈ ω₁` first?** I would do items 1 to 4 of stage A and run this case; it fits on a
   machine like the present one.
3. **The prototype for stage B** (two to three days, Python only): do you want the number before
   deciding about the cases with 10 strands, or only if cases with 12 strands matter?
