# Plan: from a checked complex to "a projective resolution of the cup"

Draft for discussion, 2026-12-16. It answers the question "should the structure theorem be
formalized?" that came up when reviewing `LEAN_BRIDGE.md` (repository
`ivan-danilenko/klrw_project`, branch `claude/youthful-ride-a6dudi`, folder
`experiments/cup_brane/proofs/`; "upstream" below). Item numbers refer to §3 of that file.

## 1. Summary

*Status, 2026-12-17: the route of §5 is carried out for `sl₄ ω₂` in the build, and for
`sl₅ ω₂` and `so₈ ω₁` (type `D₄`) outside the build. For `sl_n ω₁`, `n ≤ 5`, and again for
`sl₄ ω₂`, it is carried out in the build without `klrw_project`: the complex is computed in
this repository (§9.6). So is `so₈ ω₁`, outside the build, and there this gives more than the
export: a resolution over `ℤ`.*
The theorem for a case is
`exists_projectiveResolution` (for example
`KLRW.Certificate.Sl4Omega2.exists_projectiveResolution`): the complex of projective left
modules of the checked certificate is the complex of a
`CategoryTheory.ProjectiveResolution` of the left module `A e_X / A f A e_X` over the KLRW
algebra, for the cup object `X`, with all parameters `1`, over `ℤ` (for `D₄`: over `ℚ` for
the exported complex, over `ℤ` for the complex computed here). A
second theorem, `exists_projectiveResolution_baseChange`, says the same over every commutative
ring with a homomorphism from that ring, so in all cases over every commutative ring
(§9.4). The general theorems behind them
(`KLRW.Certificate.RawCertificate.exists_projectiveResolution` and
`…exists_projectiveResolution_baseChange`) use only the three standard axioms; a case evaluates
its finite checks with `native_decide`, once. A case can be one Lean command (§9.1): for a
minuscule fundamental weight of type `A` or `D` with at most 9 strands, and for `sl₉ ω₁` with
10, `klrw_cup_case "A3_w2" in "Dir"` takes the type and the weight and does everything else
(run for `sl₂ ω₁` in the build, for `sl₃ ω₁` and `sl₄ ω₂` from an empty folder, and with
compiled modules at 8 strands, for `so₈ ω₃`, at 9, for `sl₈ ω₁`, and at 10, for `sl₉ ω₁`).
All three minuscule weights of `D₄` are checked (§5.5).
What is still open is in §5.5, §7 and §9.3; what was decided without
you during the night of 2026-12-17 is in §7.1; the review of the code is in §10.

* Lean can prove that an exported complex is a complex of projective modules, and now also that
  it is exact and resolves `A e_X / A f A e_X`, from data computed by untrusted code.
* Upstream gets exactness from the literature: the *structure theorem* (item 16) says that the
  minimal resolution of `L` is linear, and the *certificate theorem* (item 12) then identifies it
  with the exported complex by counting. So in the upstream plan the exported differential is
  never checked for exactness; exactness is inherited.
* The structure theorem rests on results whose proofs use quantum groups, canonical bases and
  geometry (perverse sheaves on quiver varieties, Koszul duality). None of this is in Mathlib.
  Formalizing it is not a project of weeks or months. I do not recommend starting it now.
* The second route needs no literature: check exactness directly, case by case, by a finite
  computation. It gives unconditional theorems for the small cases. As implemented it does not
  scale to the large cases (`sl₇ ω₃`), which would stay conditional on the structure theorem;
  §5.5 lists what would extend its reach.
* The foundations it needed are done: the grading, the polynomial representation and the basis
  theorem, left modules. The cup module is your team's (branch `L_lambda`). The resolution is
  also stated for the module in the form of its definition there, and in a test merge of the
  two branches the complex of `sl₄ ω₂` resolves `cupModuleCat` of a cup object (§9.5).

The decisions I need are in §7.

## 2. What the structure theorem says, and where it is used

Item 16, which is clauses 1–3 and 5 of upstream Theorem 40.1 (`40_main_theorem.md` §2.1). For a
simply-laced `g`, a minuscule weight `ω`, a field of characteristic 0 and non-zero parameters:

| part | statement | used for |
|---|---|---|
| (a) | The modules `P(T) = A g_T` are all the indecomposable graded projectives up to shift. They are self-dual and are indexed by Lusztig's canonical basis. | the counts (item 15); "the" minimal resolution |
| (b) | Between them there are no maps of negative degree, and in degree 0 only scalars on each one. | reduction to a non-negatively graded basic algebra (items 13, 14) |
| (c) | `L` is the simple quotient of `P(c)`. | the start of the resolution |
| (d) | The minimal resolution of `L` is linear, of length `2N`. | **exactness of the exported complex** |

The certificate theorem (item 12) says: a complex of the right shape, with degree 1 components,
`d² = 0`, a differential that is injective on generators, and the right number of summands, is
the minimal resolution. Its proof takes the linear resolution that exists by (d), shows it is a
Koszul complex (item 13), and matches it with the given complex. Without (d) the theorem says
nothing: (d) is where exactness comes from.

## 3. What it rests on

From upstream `40_main_theorem.md` §2.5, §2.6 and §5.1 (their own account; all refereeing there
is internal to that project).

| part | rests on | in Mathlib today |
|---|---|---|
| (a), indexing | Varagnolo–Vasserot Thm 4.5 (projectives of KLR algebras are the canonical basis; geometric); Webster, *Canonical bases and higher representation theory*, Cor. 8.10; Webster, *Knot invariants and higher representation theory* (KIHRT) §5 and Thm 4.38 (`K₀` of the cyclotomic quotient is the tensor product representation); Bao–Wang Thm 2.9; Lusztig's book | no quantum groups, no canonical bases, no categorification |
| (b) positivity | Webster's Cor. 8.10 again ("mixedness"), and Webster arXiv:1611.06541 (`cor:pos-grading`, stated over ℂ, geometric) | no perverse sheaves, no quiver varieties |
| (c) | KIHRT Lemma 7.3 (elementary once modules exist) | nothing specific, but only module theory is needed |
| (d) linearity | the Calabi–Yau property of `L` (KIHRT Prop. 6.21: the Serre functor is the full twist; Props 7.11, 8.3); a homological epimorphism `A → T⁺` (Webster 1611.06541; Brundan, *Graded triangular bases*); Koszulity of the cyclotomic quotients (Webster arXiv:1409.4461 Thm 5.5) | none of it |

Upstream also records gaps on its own side: Lusztig's book was read by nobody there, the
geometric input of Varagnolo–Vasserot was not checked, and one inclusion in KIHRT's
standard-filtration proposition is asserted in the source without argument.

## 4. Can the structure theorem be formalized?

Piece by piece:

* **(c)** Yes, once the cup module exists. Small.
* **The basis theorem** (item 2, the other literature input). Yes. Upstream has a self-contained
  proof (`01_foundations.md` Thm A.5: a faithful polynomial representation). It is the classical
  argument for KLR algebras. Needed on every route. Large but routine.
* **Items 12–15** (certificate theorem, Koszul complexes, graded Morita reduction, counts). Pure
  homological algebra of graded algebras. Feasible, large. Useless without (d).
* **(b)**, in general: no realistic route. Every known proof is geometric. *Per case* it is a
  finite check once the basis theorem is available (graded dimensions of the spaces `g_T A g_U`).
* **(a)**, in general: needs the categorification theorem and canonical bases. Out of reach for
  now. Per case, "these `P(T)` are all the indecomposable projectives" can be certified by
  explicit decompositions of the state idempotents, at a cost per state.
* **(d)**: out of reach for now. It needs the Serre functor of the cyclotomic quotient, graded
  triangular bases, and the Koszulity of the cyclotomic quotients, each a research paper of its
  own.

So "formalize item 16 as stated" means formalizing a good part of the theory of categorified
tensor products of quantum group representations. I would put it at many person-years for an
expert team, on top of infrastructure that Mathlib does not have. I am confident about the order
of magnitude, not about a number.

What is realistic is to make item 16 *unnecessary* for the statement you want downstream.

## 5. The route that needs no literature: exactness, checked per case

### 5.1 Target

A command that takes a simply-laced `g` and a minuscule weight `λ`, obtains certificates from
untrusted code (Python), checks them, and adds to the environment

* the complex `P_•` of projective left modules over `A = KLRWAlg θ P`, with `P_0 = A e`;
* the augmentation `P_0 → L_λ`, where `L_λ = A e / A f A e` as in
  `KLRW/ViolatedIdempotents.lean` (`e` the idempotent of the object `θ = (λ, w, λ*)` for a
  complete minuscule word `w`, `f` the sum of the idempotents of the violated objects);
* a proof that this is a projective resolution (`CategoryTheory.ProjectiveResolution`), that it
  is *linear* (every component of the differential has degree 1, for the normalized grading
  shifts of the summands) and *minimal* (no component of the differential is invertible).

Linearity and minimality are read off the checked certificate. They are already available as
statements about the complex (`toIdempotentSumComplex_d_mem_grading`). The work is exactness.

### 5.2 Why exactness needs the basis theorem

A complex of projectives can only be shown exact if one knows when an element of `A` is zero.
The rewriting procedure of `KLRW/Straightening/` is sound (what it rewrites to zero is zero), but
soundness gives spanning sets only. The missing half, linear independence, is the *basis theorem*
(Khovanov–Lauda, Rouquier, Webster): for objects `X`, `Y` the space `e_Y A e_X` is a free left
module over the polynomial ring `Pol_Y` of the dots at `Y`, with one basis diagram for each
bijection that matches the strands of `X` with those of `Y` (red strands keep their order). Its
proof is the polynomial representation. This was the one large prerequisite, and nothing shorter
replaces it: every exactness argument I know of uses it, including the structure theorem.

*Status: proved*, for every commutative ring `S` and all parameters, with no axioms beyond the
standard three. `KLRW.normalBasis θ X Y` is a basis of `e_Y A e_X = klrwHom θ X Y` over `S`,
indexed by `normalIndexSet X Y`: an exponent vector `a` of dots at `Y` (zero on the red strands)
and a normal word `v` of crossings from `X` to `Y`, one normal word for each permutation
(`IsNormalWord`). The basis element is `y^a ψ_v` (`normalMorph`). Left multiplication by a dot
at `Y` maps basis elements to basis elements, which is the statement over `Pol_Y` in the form
that §5.3 uses. The files are `KLRW/PolynomialRep/` and `KLRW/Basis/`; the blueprint chapter is
"The basis theorem for the KLRW algebra".

Since 2026-12-18 the theorem also holds for any other choice of reduced words, one for each
permutation (`KLRW.reducedBasis`, and `KLRW.coreducedBasis` with the dots at the source;
`KLRW/Basis/ReducedBasis.lean`): a reduced word is the normal word with the same permutation
up to diagrams with fewer crossings. From it follows the basis that witnesses for families of
states need (`docs/plan-ten-strands.md`, §6.2): for a decomposition of the positions of `Y`
into blocks, the diagrams with dots at `Y`, then a word inside the blocks, then a shuffle
(`KLRW.blockBasis`, `KLRW/Basis/BlockBasis.lean`), since every permutation is in exactly one
way a permutation of the blocks times a shuffle (`KLRW/Basis/BlockFactor.lean`). The witnesses
for families are built on it and are a second way to give the data of step 3 (§9.8).

Since 2026-12-19 the rewriting procedure is tied to the basis theorem
(`KLRW/Straightening/Progress.lean`, `KLRW/Straightening/Completeness.lean`). No step of a plan
fails on a word with a target (`applySteps_plan_ne_none`). The words that the planner leaves
alone are the raw words of the elements of one of these bases, `normalFormBasis θ X Y`: the
`coreducedBasis` for the reverses of the normal words of the inverse permutations
(`exists_normalFormGens_eq_of_plan_eq_none`, `interp_normalFormGens`). So `normalize` computes the
coordinates of a raw element from `X` to `Y` in this basis (`repr_interp_eq_sum_normalize`), and
such an element is zero if and only if it straightens to zero (`isZero_normalize_iff`). The checks
only use "straightens to zero, hence zero"; the other direction says that they reject no true
equation. Both directions also hold for the variant that reads one generator at a time with a
table, which the large checks use (`normalizeStepwise_spec`, `isZero_normalizeStepwise_iff`).

### 5.3 The criterion, state by state (as implemented)

Blueprint chapter "Certificates of projective resolutions" has the statements; the Lean files
are `KLRW/Exactness/` and `KLRW/Certificate/{Homotopy,HomotopySoundness,Koszul,KoszulSoundness,
Resolution,Json}.lean`.

The complex `P_•` of left modules is the direct sum over all objects ("states") `Y` of the
complexes `Q_Y` of morphisms from `Y` into the certificate (families `z_a : Y ⟶ X_a`, with the
differential `D` and the idempotent `G`). So `P_•` is exact where every `Q_Y` is
(`KLRW.leftProjectiveResolution`). By the basis theorem, reflected, `Q_Y` is free over the
polynomial ring `R_Y` in the dots at `Y`, with basis the pairs (summand `a`, normal word from `Y`
to `X_a`), and `D`, `G` are `R_Y`-linear.

1. *Contractible states.* The witness gives, for every basis element `b` without dots, a raw
   family `h(b)` and the expansion of `D b` in the basis. Lean checks, by straightening, the
   expansion and `D(h b) + h(D b) = G b` (`checkStateHomotopy`). Then `D h + h D = G` for the
   extension of `h` that commutes with the dots, and every cycle in the image of `G` is a
   boundary, in every degree, also degree 0. In `sl₄ ω₂` this covers 178 of the 180 states.
2. *The cup states* (`X` and the states obtained from it by commutation moves; 2 in `sl₄ ω₂`).
   Here `Q_Y` has homology `R_Y / (y)` in degree 0, so there is no contracting homotopy. The
   witness is a comparison with the Koszul complex `K` of the dots: chain maps `g : K → Q_Y` and
   `p : Q_Y → K` and `h` with `D h + h D + g p = G` (`checkKoszulComparison`). The Koszul complex
   is exact in positive degrees (`MvPolynomial.exists_koszulD_eq`, proved by an explicit
   contraction; no cones), so `Q_Y` is. This is accepted only at states that are not violated.
3. *Degree 0.* If the components from degree 1 to degree 0 lie in `A f A`, and `Q_Z` is exact in
   degree 0 for the violated `Z` (step 1), then the image of `P_1 → P_0 = A e_X` is `A f A e_X`
   and the cokernel is the left ideal generated by `e_X` in `A / A f A`
   (`KLRW.leftProjectiveResolutionOfViolated`). Nothing about the dimension of the module is
   needed. In `sl₄ ω₂`, five of the six summands of degree 1 sit at violated states. The sixth
   sits at `(λ, 1, 3, 2, 2, λ*)`, which is not violated; its component equals itself precomposed
   with the double crossing of the strand `1` over the red strand, a word through a violated
   state. `checkDegreeZero` checks such factorizations on raw words.

Idempotents that are not of the form `e_X` (divided powers) need no basis of `e_Y A g`: the
identity is checked in the form `D h + h D = G`.

### 5.4 What each side does

*Proved once in Lean, with no axioms beyond the standard three:* the complex of left modules of
a checked certificate and its projectivity; the reduction of exactness to states; the cokernel;
the Koszul complex; soundness of the two checks; the reduction of states to base states
(`KLRW/Certificate/StateReduction.lean`, see below); the resolution
`RawCertificate.projectiveResolution`.

*Checked per case in Lean:* `RawCertificate.check`, `checkDegreeZero`, `checkStateWitness` on
the witnesses at the base states, `checkStateReductionChain` on the reductions of all other
states, and the test that these are all the states (`coversAllStates`), evaluated by
`native_decide` (for `sl₄ ω₂`: two files of witnesses with 28 base states, 23 and 20 seconds
when each had a module of its own (now one module, `Sl4Omega2/Resolution.lean`), and 4 seconds
for the 152 reductions and the rest. Without the reductions, and before the changes of §5.5,
it was 180 witnesses and 22 CPU-minutes).

*Reduction of states.* If `e_Y = Σ c_i u_i v_i` with `v_i : Y → Z_i` and `u_i : Z_i → Y`, and
the complexes of morphisms from the `Z_i` are exact in a degree, then so is the complex of
morphisms from `Y` (`IdempotentSumComplex.IsExactInDegree.of_sum_comp_eq_id`): a cycle `z` at
`Y` is `Σ c_i (z u_i) v_i`, and `z u_i` is a cycle at `Z_i`. So witnesses are needed at a set of
base states only, and every other state needs a raw element that straightens to `e_Y`, each of
whose words passes through a state at which exactness is already known: a base state, or the
state of an earlier reduction. So the reductions form a chain, checked in order, and each one
is short. (The first version composed them into factorizations through base states alone.
For `sl₅ ω₂` these have up to 1116 terms and words of up to 125 generators; the steps have at
most 19 terms and words of at most 25 generators, and 4606 of the 4897 are a single word
(4551 of them one double crossing).) A violated state must be reduced to states at which the
complex is exact in every degree, because a Koszul comparison does not give exactness in
degree 0. The
simplest reductions cross two strands twice that pass through each other freely; the others
use the relations of the algebra (for example `e_{(i,j,i)}` is a difference of two triple
crossings, through `(j,i,i)` and `(i,i,j)`).

*Computed by untrusted code:* `scripts/klrw_homotopy.py` (new, in this repository; it reuses the
reference implementation of the algebra in `scripts/klrw_reference_check.py`). The complex at a
state is free over the polynomial ring of the dots at that state, and the script does all its
linear algebra modulo the dots, where the complex is a complex of free abelian groups of small
rank: it contracts that complex by integer solves (at a cup state, onto its homology) and lifts
the result by a perturbation series, which needs only products of sparse matrices of
polynomials. At a cup state this gives a comparison with a linear complex, which an integer
change of basis identifies with the Koszul complex. (The first version solved integer systems
on all elements of one degree, dots included; that works for 6 strands and not for 8, and is
still available as `--echelon`.) It also finds the factorizations through violated states
(a double crossing, or the identity of the state factored through violated states nearby).
With `--reduce` it chooses the base states (greedily over several orderings of the states,
then dropping base states that are not needed) and finds the reductions, by integer linear
algebra in degree 0 of `e_Y A e_Y`, and writes them in an order in which each one uses only
base states and earlier ones. It writes JSON (1.5 MB for `sl₄ ω₂`, stored next to the Lean
module and read with `include_str`; 9.6 MB without `--reduce`). For `sl₄ ω₂` it takes about 3
minutes, most of it for the choice of the base states. Two runs give the same files.

*Lean commands* (`KLRW/Certificate/Command.lean`, §9). For an export, the Lean side of a case
is two commands (for a complex computed here see §9.6, and for one command from the type and
the weight §9.1). `klrw_certificate "export.json" for P with θ` reads the complex from the
export of `klrw_project` and checks it. `klrw_resolve for check_cert at cupState in "Dir" from
"export.json"` runs the script if the folder `Dir` has no data yet, reads the data, runs the
checks above and declares `projectiveResolution`. So the example is reproduced by deleting the
four JSON files of `KLRW/Certificate/Cases/Sl4Omega2/` and building
`KLRW.Certificate.Cases.Sl4Omega2.Resolution`: the command runs the script (3 minutes) and checks
its output (1 minute); this was done once, and the script wrote the same four files. By hand:

```
python3 scripts/klrw_homotopy.py data/kosz26_A3_w2.json --all --reduce \
  --json-dir KLRW/Certificate/Cases/Sl4Omega2 --chunk 15
```

Lake does not track the JSON files. The module records the SHA-256 hashes of its data in its
docstring, so that regenerated data changes the module and Lake rebuilds it.

### 5.5 Limits and next steps

* **Number of states.** `sl₄ ω₂` has 180 states, of which 28 are base states with the
  reduction of §5.4. This is more than I expected: only 2 states do not factor through the
  others, but the factorizations form long cycles, and a base has to break them. 28 is what
  the greedy choice finds; it is not known to be minimal.
  `sl₅ ω₂` and `D₄ ω₁` have 5040 states each. The choice of base states alone, from the
  algebra, gives 143 and 124 base states for them (one ordering, factorizations through nearby
  states only, no pruning, about 10 minutes each; an upper bound for what the script can
  reach). These numbers are probably close to what a certificate state by state needs. The
  projectives of the base states must contain every indecomposable projective of the algebra
  as a summand, and the algebra here is the one without the quotient by the violated
  diagrams. If its Grothendieck group is the weight-zero space of `U⁻ ⊗ V(ω) ⊗ V(ω*)`, as I
  understand Webster, there are 34 indecomposable projectives for `sl₄ ω₂` and 143 for
  `sl₅ ω₂` (6 and 10 of them for the quotient by the violated diagrams). This count is mine
  and is not checked. (Corrected on 2026-12-17: this paragraph said 125 for `sl₅ ω₂`, a
  count that took both red strands to be `ω₂`; the second one is `ω₃`. The corrected count
  equals the number of base states that the solver found for `sl₅ ω₂`, and in ten of the
  eleven cases run so far; the exception is `sl₄ ω₂`, with 28 base states against 34:
  `docs/plan-ten-strands.md`, §3.)
  So a better choice of base states can save some of the 143 witnesses, not most of them; a
  certificate that treats the violated states together would (§7, question 5).
* **Witnesses at 8 strands.** The complexes of `sl₅ ω₂` and `D₄ ω₁` have 692 and 554 summands
  instead of 100, and the basis at a state of `sl₅ ω₂` has 2768 elements instead of 200.
  * *Solver.* With the method of §5.4 a base state of `sl₅ ω₂` takes 20 to 35 seconds and
    0.1 GB, for a contractible state and for the cup state (where the homology modulo the dots
    has rank 64). The first version did not finish one state in 15 minutes and used more than
    5 GB. One witness is about 60 000 terms, 2 MB of JSON (0.2 MB compressed with gzip).
    Almost all of the time at a state now goes into writing down the complex, that is, into
    straightening the composites of the basis elements with the differential in Python (20
    to 30 seconds; the linear algebra takes about one second). The Lean check spends its
    time on the same composites.
  * *Lean check.* One witness takes 2 min 20 s on one core (a contractible state 2:21, the cup
    state 2:24). Two changes were needed. The words of the basis are now found by a search
    (`KLRW.Straightening.normalWordsTo`, proved equal to the filter that defines `basisWords`);
    the filter alone did not finish in 12 minutes. And the check of a homotopy straightens every
    basis element once and computes `D h + h D` in the basis (`KLRW/Certificate/Homotopy.lean`);
    before that the check took 19 minutes. What remains is the first test, the straightening of
    the composites of the basis elements with the components of the differential: 19 388
    composites of about 60 rewriting steps each, about 110 of the 140 seconds. The time is
    spread over the planner (about 40%) and the application of the rules, so a better planner
    alone would give less than a factor 1.5.
  * *Compiled checks.* `native_decide` runs the checker in the interpreter, because the modules
    are not compiled. With `precompileModules = true` for the library `KLRW` the same check
    takes 33 seconds instead of 140 (both witnesses; measured in a copy of the repository), and
    the check of the certificate of `sl₅ ω₂` itself 23 seconds instead of 153. The price: Lake
    then compiles the C code of all
    imported modules, and the base files of `KLRW` import all of Mathlib, so this is 9000
    modules, 32 CPU-minutes and 0.6 GB once per machine and in every CI run without a cache.
    If the files of the checker imported only what they use (about 1800 modules of Mathlib),
    and the checks were in a library of their own, it would be about 6 CPU-minutes (estimated
    from the number of modules). Neither is done (§7).
  * *All base states of `sl₅ ω₂`.* The script finds 143 base states (one ordering, reductions
    through nearby states only, no pruning): 142 contracting homotopies and one comparison, at
    the cup state. The run takes about 80 minutes on one core, 67 of them for the witnesses
    (28 seconds each). With `--jobs N` the witnesses are computed in `N` processes after the
    selection: 36 minutes with `--jobs 3`, and the same files. (For this the script predicts
    which base states get a comparison, and stops if a witness disagrees.) The data is 348 MB
    of JSON: 2.4 MB per witness, and 0.3 MB for the 4897
    reductions. In a copy of the repository with compiled modules, Lean checks all of it in 24
    minutes on 4 cores (86 CPU-minutes): each witness in a module of its own, 25 to 59 seconds
    (median 36), and the final module in 79 seconds (the check in degree 0, the chain of
    reductions, and the test that the 5040 states are covered). The result there is
    `KLRW.Certificate.Sl5Omega2.exists_projectiveResolution`, of the same form as for
    `sl₄ ω₂`. It is **not part of the build**: the data is too large for it as it is, and
    without compiled modules the same check is about 5.5 CPU-hours (2.3 minutes per witness;
    estimated, not run). The data and the generated modules are stored compressed in
    `data/sl5_omega2.tar.xz` (see `data/README.md` for its contents, its hash, the numbers of
    the last check and how to run it again). The command that computed the data:

    ```
    python3 -I scripts/klrw_homotopy.py data/kosz26_A4_w2.json --all --reduce --jobs 3 \
      --orders non-violated-first --near-only --no-prune \
      --json-dir KLRW/Certificate/Sl5Omega2 --chunk 1 \
      --lean-prefix KLRW.Certificate.Sl5Omega2 --lean-title '`sl₅`, `ω₂`' --lean-vertices 4
    ```
  * *Two more steps that did not scale.* The reductions composed into factorizations through
    base states (now a chain, §5.4), and the factorizations in degree 0 through violated
    states: the general solver ran out of memory at 8 strands, and the script now factors the
    identity of the state through violated states nearby.
  * *`D₄ ω₁` (`so₈`).* 60 of the 3888 components of the exported complex have the
    coefficient `±1/2` (others have `±2` or `-4`), and no rescaling of the summands by powers
    of 2 makes all coefficients `±1`. So the exported complex lives over `ℤ[1/2]` or `ℚ`; it
    is done over `ℚ`. For this the solver got exact rational arithmetic (it switches to it when
    the export has a coefficient that is not an integer), and the JSON readers read every
    coefficient ring
    with a `FromJson` instance. The solver finds 124 base states (123 contracting homotopies
    and one comparison, at the cup state) and a chain of 4916 reductions, in 39 minutes with
    `--jobs 3`; the data is 426 MB. As for `sl₅ ω₂`, Lean checks it in a copy of the repository
    with compiled modules, one module per witness, and the result there is
    `KLRW.Certificate.D4Omega1.exists_projectiveResolution`; data and modules are in
    `data/d4_omega1.tar.xz`, and the numbers of the check are in `data/README.md`. In the build
    is only the complex (`KLRW/Certificate/Cases/D4Omega1.lean`).
  * *`D₄ ω₁` over `ℤ`.* The coefficients `±1/2` belong to the exported complex, not to the
    case: the complex that `scripts/klrw_complex.py` computes for the same state has integer
    coefficients, and the solver finds integral witnesses for it (§9.6). The result is
    `KLRW.Certificate.D4Omega1Computed.exists_projectiveResolution`, over `ℤ` and hence over
    every commutative ring; data and modules are in `data/d4_omega1_computed.tar.xz`, and the
    complex is in the build (`KLRW/Certificate/Cases/D4Omega1Computed.lean`).
    *The other minuscule weights of `D₄`.* `ω₃` and `ω₄` are exchanged with `ω₁` by the
    automorphisms of the Dynkin diagram (triality). This symmetry is not formalized, and
    upstream has no export for them. Both were run on 2026-12-17 as cases of their own, from
    the type and the weight alone, in the copy of the repository with compiled modules (§9.1):
    `ω₃` by the one command `klrw_cup_case` (85 minutes), `ω₄` with one module per witness
    (41 minutes). Both give `exists_projectiveResolution` and `…_baseChange` over `ℤ`, with
    no `sorry`. Their data and case files are in `data/d4_omega3.tar.xz` and
    `data/d4_omega4.tar.xz` (17 MB and 16 MB; 262 MB and 238 MB unpacked), stored at your
    request; neither case is in the build.
* **The module.** The resolved module is `Submodule.span A {mk e_X}` in
  `A ⧸ (TwoSidedIdeal.span {violatedIdem}).asIdeal`. The branch `L_lambda` defines `cupModule`
  as the left ideal of the quotient ring; the two are identified, and the theorem for
  `cupModuleCat` is tested in a merge of the branches (§9.5). It lands with that branch.
* **Minimal and linear.** The complex is graded with components of degree 1
  (`toIdempotentSumComplex_d_mem_grading`). Done on 2026-12-21: the modules `P_n` are graded
  modules and the maps have degree 0 (§9.9). Minimality as a statement about the resolution
  is not formalized; §9.9 lists three forms it could take.
* **Parameters.** The data is at `r = t = u = 1` over `ℤ`. Done since: the complex is a
  projective resolution over every ring with a homomorphism from the ring of the checks, with
  the parameters in the image (§9.4). Done on 2026-12-21: all parameters that are units, by a
  rescaling of the generators (§9.9). Parameters that are not units need data computed with
  generic parameters.
* **A command.** Done: `klrw_certificate`, `klrw_resolve` and the two commands it is made of,
  `klrw_complex`, `klrw_case?`, and `klrw_cup_case`, which does a whole case from the type and
  the weight (§9). For the cases with 8 strands the checks are still better built by Lake in
  parallel, one module per witness; the script writes these modules (`--lean-prefix`), each of
  them one
  `klrw_witnesses` command.

## 6. Work packages

Sizes are my estimates from the work so far (the certificate checker, about 5000 lines, took one
long session with subagents): S = a day, M = a few days, L = one to two weeks, XL = longer and
with real risk. They are not measured.

| id | package | needs | size | status / who |
|---|---|---|---|---|
| F1 | `q`-grading on `KLRWAlg` (issue #75); homogeneity of certificate components | — | M | done on this branch (`KLRW/Grading/`, `KLRW/Certificate/Grading.lean`); this is LePage–Shende's J-grading (§8) |
| F2 | Left modules `A e_X`, projectivity, the complex of modules of a checked certificate, the cokernel `A e_X / A f A e_X`, the reduction of exactness to states | — | M | done (`KLRW/Exactness/`); the identification with `cupModule` of F5 is open |
| F3 | Polynomial representation: operators on polynomial rings for the generators, all relations | — | L | done (`KLRW/PolynomialRep/`) |
| F4 | Basis theorem: `e_Y A e_X` is free on the normal diagrams. Independence from F3 (expansions over the field of fractions, Dedekind's lemma, specialization from the universal parameters). Spanning in general, by induction over words | F3 | L–XL | done (`KLRW/Basis/`), for every commutative ring and all parameters |
| F5 | `L_λ = A e / A f A e` as a left module | — | — | your team; a sketch is on the branch `L_lambda` (`KLRW/CupModule.lean`, `KLRW/CupFunctor.lean`), with `sorry` |
| A1 | Koszul complex of the variables of a polynomial ring, exact in positive degrees | — | M | done (`KLRW/Exactness/Koszul.lean`), by an explicit contraction |
| A2 | Witnesses per state (homotopy, Koszul comparison): format, check, soundness | F2, F4 | M–L | done (`KLRW/Certificate/`) |
| A3 | Export of the witnesses (`scripts/klrw_homotopy.py`), JSON reader, Lean commands; `sl₄ ω₂` end to end | all | M | done: `sl₄ ω₂` is the one command `klrw_resolve` (§9) |
| A5 | Fewer states: factorizations of identities through base states (§5.4, §5.5) | A2 | M | done (`KLRW/Certificate/StateReduction.lean`, `--reduce`); `sl₄ ω₂` uses 28 of 180 states |
| A6 | Witnesses at 8 strands: all base states of `sl₅ ω₂` and `D₄ ω₁` through the solver and the Lean check | A5 | M–L | done outside the build, in a copy with compiled modules: 143 and 124 witnesses, giving `exists_projectiveResolution` for both (§5.5); the data is in `data/` (decision 2 of §7) |
| A4 | Rescaling of parameters (items 17, 18) | F1 | M | not started |
| B1 | Certificate theorem with item 16 as a hypothesis (items 12–15) | F1, F2, F5 | XL | not started; only for cases too large for §5 |
| C | Item 16 itself | everything, plus theory that is not in Mathlib | beyond planning | not recommended now |

Order: everything on the path to `sl₄ ω₂` is done, and A5, and A6 for `sl₅ ω₂` and `D₄ ω₁`
outside the build, where they stay for now (decided, §7; the data is in `data/`). Next: the
identification with `cupModule` once F5 lands, and the rest of §9.3.

## 7. Decisions and questions

1. **Route.** §5 is built. Item 16 stays unformalized. Is B1 (the certificate theorem with item
   16 as a named hypothesis) still wanted for the large cases?
2. **Data in the repository.** With the reduction A5, the data for `sl₄ ω₂` is 1.5 MB of JSON in
   `KLRW/Certificate/Cases/Sl4Omega2/` (9.6 MB before; the earlier files stay in the git history),
   and checking its two files of witnesses takes 23 and 20 seconds (187 and 216 seconds before the
   changes of §5.5; 22 CPU-minutes before the reduction). For `sl₅ ω₂` the data exists and is
   checked (§5.5), but it is 348 MB of JSON in 145 files, 2.4 MB per base state (about 30 MB with
   gzip). Options: keep the data outside the repository (a release asset, or a second repository)
   and fetch it in a separate CI job; store it compressed and unpack it in a build step; or
   regenerate it in CI with the script, which takes about as long as checking it. (The script could
   also store less: only the images of the homotopies, with the boundaries recomputed in Lean, would
   cut the data by about 70%; not built.) **Decided: `sl₅ ω₂` stays outside the build for now.** No
   library, no release asset and no CI job for it. So that the data is not lost, it is stored
   compressed in the repository, `data/sl5_omega2.tar.xz` (22 MB, with the generated Lean modules);
   nothing in the build reads it. It can also be regenerated with the command of §5.5.
3. **Compiled checks.** *Since 2026-12-19 there is a way that changes nothing for the
   default build:* `lakefile.compiled.toml`, the same package with `precompileModules = true`
   for `KLRW` and its own build directory; `lake -f lakefile.compiled.toml build MyCase` runs
   a case with compiled checks (`data/README.md`, "Compiled checks"; first build 14 minutes).
   The question as it was put: should `KLRW` use `precompileModules = true` (checks 4 times
   faster:
   33 seconds per witness at 8 strands, 86 CPU-minutes for all of `sl₅ ω₂` (measured) instead
   of about 5.5 CPU-hours (estimated); 32 CPU-minutes of C compilation of Mathlib per machine
   and per CI run without a cache)? The
   cheaper variant needs the base files `KLRW/KLRWObjects.lean`, `KLRW/KLRWStrandGens.lean` and
   `KLRW/KLRWAlgebra.lean` to import specific files instead of all of Mathlib, and the checks
   to move to a library of their own (§5.5); these are your team's files. Not needed while
   `sl₅ ω₂` stays outside the build (decision 2); `lakefile.toml` is unchanged.
4. **Who maintains the export.** `scripts/klrw_homotopy.py` is new code in this repository. It
   could move into `klrw_project`, next to the code that produces the complexes.
5. **A scalable certificate of exactness.** Does Ivan see a certificate that does not go state by
   state, for example exactness checked only at one idempotent per type, with a per-case proof
   that the `P(T)` generate? The reduction A5 is my version of this, and it still needs more
   than a hundred witnesses for the 8-strand cases.
6. **The module `L_λ`.** The resolved module has the form of `cupModule X` on the branch
   `L_lambda`. Should I build the identification on top of that branch, or wait until it lands?
   (Since then: everything that does not need the names of that branch is here, and the rest
   is three short theorems, tested in a merge: §9.5. I can add them to `L_lambda`, or to this
   branch after it is merged into `master`, whichever you prefer.)

### 7.1 Decided without you, night of 2026-12-17

You asked me to keep working while you were away. These are the choices I made alone; each can
be reverted.

1. **The exports of `klrw_project` are in this repository.** `data/kosz26_A3_w2.json`,
   `kosz26_A4_w2.json` and `kosz26L_D4_w1.json` are copies of Ivan's files (2.2 MB together; the
   commit and the hashes are in `data/README.md`). The build reads them, so the Lean terms
   generated from them for `sl₅` and `D₄` (`Sl5Omega2Data.lean`, 0.6 MB) are gone. This is
   third-party data in your repository: you said the licence is not an issue, but it is your
   call whether the files belong here or should be fetched.
2. **The theorem of a case is `exists_projectiveResolution`**, not a term of type
   `ProjectiveResolution M`. A reviewer pointed out that the type alone says little
   (`ProjectiveResolution.of M` exists for every module); the content was in the lemma
   `projectiveResolution_complex`. The existence statement contains both.
3. **`sl₄ ω₂` is one command.** `KLRW/Certificate/Cases/Sl4Omega2/Resolution.lean` is now
   `klrw_resolve for check_cert at cupState in "." from "…/kosz26_A3_w2.json"`; the two
   generated modules `States000`, `States001` are gone. The solver options that wrote Lean
   structures (`--lean-structure` and others) are removed.
4. **`D₄` is done for `ω₁` only**, and stays outside the build like `sl₅` (your
   decision 2 above, applied to the new case): the archive `data/d4_omega1.tar.xz` is added,
   nothing in the build reads it, `lakefile.toml` is unchanged. It is done twice: over `ℚ`
   for the exported complex, and over `ℤ` for the complex computed here (item 8), with a
   second archive, `data/d4_omega1_computed.tar.xz` (18 MB), and a second case file in the
   build (`KLRW/Certificate/Cases/D4Omega1Computed.lean`, the check of the complex only: 0.6 MB of
   JSON, two and a half minutes of build time). If the repository should not grow by another
   archive, the archive over `ℚ` is the one to drop: the integral result implies it, for
   another complex of the same shape.
5. **Renames.** `paramsOne` is `KLRWParams.one`; `isExactAt_of_checkStateReductions` is in the
   namespace `RawCertificate`; the Boolean tests `RawState.IsValid`, `RawElt.IsZero`,
   `RawElt.IsFromTo`, `RawElt.IsHomogeneous` (and the like for families) are `isValid`,
   `isZero`, `isFromTo`, `isHomogeneous`, since AGENTS.md reserves UpperCamelCase for
   `Prop`-valued definitions.
6. **Review.** Twelve read-only reviews (the code, the commands, the base change, the
   generator, the documents) and the fixes that followed each (§10). Nothing in your team's
   base files was changed.
7. **Other coefficient rings** (§9.4): I took the next open item of §9.3 that was not blocked,
   since it makes the result usable over `ℂ` or a field of positive characteristic. It
   changed the statements of some soundness theorems (listed in §9.4).
8. **A generator for the complex** (§9.6): new untrusted code in this repository,
   `scripts/klrw_complex.py`, the command `klrw_complex`, and four new cases in the build
   (`sl_n ω₁`, `n ≤ 5`; together 45 seconds of build time and 0.6 MB of JSON). Your first
   message allowed a reimplementation of the Python side. I did it first for the cases where
   it is short (different colours). After the other work of the night was done I went
   further, since it was the one step of the pipeline that Lean could not start: the script
   now treats colours that occur twice, and one more case is in the build
   (`KLRW/Certificate/Cases/Sl4Omega2Computed.lean`: `sl₄ ω₂` again, from a complex computed here;
   1.5 MB of JSON and about a minute and a half of build time). If you would rather have one
   file for `sl₄ ω₂`, either one can go.
9. **Smaller things.** The theorem that the command `klrw_witnesses` states is now called
   `hasWitnessesAtStates` (it was `isExactAtStates`; §10). `KLRW/BaseChange.lean` imports
   `KLRW/ViolatedIdempotents.lean`, one of your team's files, without changing it. The archive
   of `sl₅ ω₂` was rebuilt and the archive of `D₄ ω₁` added, both checked again with the
   sources of the commit named in `data/README.md`. The solver chooses its options for large
   cases (§9.2). The test merge with `L_lambda` (§9.5) exists only in my working copy.
   `formalization.yaml` said 22 `sorry`, 19 of them in definitions; a scan of the sources
   finds 18 (11 in `AdditiveCompletion.lean`, 1 in `ComputableCategories.lean`, 6 in
   `OneBlackStrand.lean`; 16 in definitions and instances, 2 in theorems), here and at the
   merge base with `master`, so I corrected the two numbers. None is in my files.
10. **One command for a case** (§9.1): `klrw_cup_case` computes the cup state from the type
   and the weight and runs the other commands. `KLRW/Certificate/Cases/Sl2Omega1.lean` now consists
   of this command, as a test in the build; its declarations and data files are unchanged. The
   statement of such a case (structure and state) is then not visible in the file, which is
   why `klrw_cup_case?` exists and why the other cases keep their text.
11. **Nothing outward.** No pull request, no release, no comment on GitHub; only pushes to this
   branch.

## 8. Conventions that are settled

* **Modules are left modules** (Hallvard). The certificate stores a component from summand `a` to
  summand `b` as an element of `e_b A e_a` in Lean's product, and upstream lets it act by right
  multiplication on left modules of the algebra with the opposite product. To get left modules in
  Lean, F2 uses the diagram flip: `X ↦ A e_X`, and `f ∈ e_Y A e_X` acts as right multiplication by
  the flipped `f`, from `A e_X` to `A e_Y`. The cup module is characterized by the idempotents
  that act by zero on it, and the flip fixes every idempotent, so `L` corresponds to `L`.
* **Grading.** Dots have degree 2; a crossing of black strands `i`, `j` has degree `-a_ij`
  (Cartan matrix); a crossing of a black strand `i` with a red strand labeled `λ` has degree
  `⟨αᵢ^∨, λ⟩`. The coefficient ring is in degree 0. This is the *J-grading* of LePage–Shende
  (arXiv:2505.00327v1, §2, "Gradings"): of the gradings that rescale the dots and the crossings
  compatibly with the relations, the one that does not rescale the parameters. For `sl₂` they
  rescale the red–black crossing, the black–black crossing and the dot by `(1,0,0)`, `(0,1,0)`,
  `(0,0,1)`; then `u` has degree `(2,0,-1)`, `ℏ` has degree `(0,1,1)`, and J is `(1,-2,2)`.
  Their `u`- and `ℏ`-gradings, `(½,0,1)` and `(0,1,-1)`, give the parameters non-zero degree.
  These need a graded coefficient ring; they are in `KLRW/Grading/TotalGrading.lean`
  (issue #75, item 3).
* **Parameters.** The imported data is at `r = t = u = 1`, checked over ℤ and base-changed.
  The parameter monomials stored in the JSON files are dropped by the importer.
* **Red labels.** For `sl₅ ω₂` the two red strands are labeled `ω₂` and `ω₃` (the dual weight).
  The importer records and checks the labels.

## 9. The pipeline as Lean commands, and what a complete metaprogram still needs

### 9.1 What exists

**From the type and the weight (added 2026-12-17).** For a minuscule fundamental weight of
type `A` or `D`, a case is one command (`KLRW/Certificate/CaseCommand.lean`):

```lean
namespace KLRW.Certificate.Sl2Omega1

klrw_cup_case "A1_w1" in "Sl2Omega1"
```

It computes the cup state of the weight (a path from `ω` to the lowest weight of its
representation, in Lean), computes the complex (`klrw_complex`), defines the structure and
the state, checks the complex (`klrw_certificate`), computes the witnesses and checks them
(`klrw_resolve`), and so proves `exists_projectiveResolution` and
`exists_projectiveResolution_baseChange`. `klrw_cup_case? "A1_w1" in "Sl2Omega1"` suggests the
same commands as text instead of running them, so that the statement stands in the file.
`KLRW/Certificate/Cases/Sl2Omega1.lean` is this one command. Tested from an empty folder for
`sl₃ ω₁` (9 seconds) and for `sl₄ ω₂` (3.5 minutes, almost all of it the solver): the theorem
is proved, and the files are those of `Sl3Omega1/` and `Sl4Omega2Computed/`, byte for byte.
The cup states that it computes for `sl₄ ω₂`, `sl₅ ω₂` and `so₈ ω₁` are the first states of
the exports.

*At 8 strands (tested 2026-12-17).* In the copy of the repository with compiled modules, a
file with the one command `klrw_cup_case "D4_w3" in "D4Omega3" using 3` and an empty folder
gave `exists_projectiveResolution` and `…_baseChange` for `so₈ ω₃` in 85 minutes (117
CPU-minutes): the complex in 12 seconds (554 summands, `1, 9, 26, 35, 83, 76, 94, 76, 83, 35,
26, 9, 1`, as for `ω₁`, and 3874 components), the solver in 28 minutes (124 base states, 4916
reductions, 262 MB in 9 files of witnesses), and the rest for the checks in one Lean process
(4 GB of memory). The axioms are the three standard ones and 14 of `native_decide`. This was
with the Lean code of commit `9f1e40b`; the data is in `data/d4_omega3.tar.xz`.

`so₈ ω₄` was run the other way, as `so₈ ω₁` in `data/README.md`, at the state
`W4 V4 V2 V1 V3 V2 V4 W4` that `klrw_cup_case? "D4_w4"` gives: the complex in 12 seconds (554
summands in the same degrees, 3878 components), the solver with `--chunk 1` in 25 minutes
(124 base states, 4916 reductions, 238 MB), and `lake build` of the 125 modules in 16
minutes (60 CPU-minutes); 41 minutes in all. The axioms are the three standard ones and 129
of `native_decide`. Same Lean code; the data is in `data/d4_omega4.tar.xz`. So one module
per witness is
about twice as fast as the one command at this size, because the modules are checked in
parallel, and the one command needs no setup.

`using n` at the end lets the solver use `n` processes. If one of the commands that it runs
fails, the others are not run.

*Large cases as a tree of modules (2026-12-19).* `klrw_cup_case "A5_w2" in "Dir" with
modules` (and `klrw_resolve … from "export.json" with modules`) is the form for the cases
whose witnesses are too many for one Lean process, which is so from 10 strands on: a
process that has read all family witnesses of `sl₉ ω₁` (42 MB) needs 5.3 GB, and `sl₆ ω₂`
has 27 times as much. The command then checks the complex only. It has
`scripts/klrw_families.py` write the witnesses, with one family in a file, and then one
Lean module for each file (`FamiliesNNN` with `klrw_families`, `StatesNNN` with
`klrw_witnesses`) and the module `Resolution` with `klrw_resolution`, into the folder `Dir`,
which must be the folder of the submodules of the file. These modules import the file and
use its `check_cert` and `cupState`; the theorems are those of `Resolution`, in the namespace
of the file. Lake builds the modules in parallel, each check in a process of its own, and a
module is checked again only when its own file of witnesses changes (the hash of the file
is in its docstring). So a case is two builds: of the file, which writes the modules, and
of `Dir.Resolution`. `KLRW/Certificate/Cases/Sl3Omega1Modules.lean` is a case of the build done in
this way (five families and the cup state: seven generated modules). The solver itself now
solves each family in a process of its own, because a process that solved one family after
the other grew past 4 GB at 10 strands; with `--keep-families` it goes on after an
interruption.

*The solver that the command runs (changed 2026-12-19).* When the folder of a case has no
data, `klrw_cup_case` and `klrw_resolve … from` now run `scripts/klrw_families.py`, which
writes one contracting homotopy for each family of states (§9.8); before, they ran
`scripts/klrw_homotopy.py`, which writes witnesses at base states and reductions (§5.3), and
they still do after `with reductions` (`with families` names the default). A folder that has
data is checked as it is, whatever wrote it. The cases of the build that were computed with
the earlier solver say `with reductions`, so that their folders are what the command
reproduces. The reason for the change is in §9.8: the data is 15 to 24 times smaller at 8
strands, the solver faster, and the check not slower.

*At 8 strands with these defaults (tested 2026-12-19).* The same file as on 2026-12-17,
`klrw_cup_case "D4_w3" in "D4Omega3F" using 3` with an empty folder, in the copy with
compiled modules and three threads: both theorems for `so₈ ω₃` in 25 minutes (72
CPU-minutes) in place of 85, of which the solver takes 4.4 minutes in place of 28, with 12 MB
of data in place of 262 MB (18 family witnesses and 2 comparisons) and 11 axioms of
`native_decide`. The complex is the same file. The data is in
`data/d4_omega3_families.tar.xz`. Run again after the next change (the checks no longer
interpreted, below): 13 minutes (35 CPU-minutes), with the same data files.

*At 9 strands (tested 2026-12-19).* `klrw_cup_case "A7_w1" in "A7Omega1F" using 3` with an
empty folder, in the copy with compiled modules and three threads: both theorems for
`sl₈ ω₁` (1024 summands, 181 440 states) in 4.8 minutes (10 CPU-minutes), of which the solver
takes 83 seconds, with 14 MB of data (35 family witnesses, which cover all states but the cup
state, and one comparison) and 15 axioms of `native_decide`. On 2026-12-17 the same case
took 35 minutes of scripts and 28 minutes of Lean, set up by hand, with 126 MB of data. No
colour is repeated in this case, so every family is one block of states and its witness is
small; the cases with 10 strands and repeated colours are not of this kind
(`docs/plan-ten-strands.md`, §6.2). The data is in `data/sl8_omega1_families.tar.xz`.

*At 10 strands (tested 2026-12-19).* `klrw_cup_case "A8_w1" in "A8Omega1G" using 3` with an
empty folder, in the same setting: both theorems for `sl₉ ω₁` (2304 summands in the degrees 0
to 16, 1 814 400 states) in 23.5 minutes (44 CPU-minutes): 3.5 minutes for the complex, 6.9
for the solver, 13 for the checks, with 45 MB of data (44 family witnesses and one
comparison), 17 axioms of `native_decide`, and 5.3 GB for the Lean process. It is the first
case with 10 strands that Lean has checked. For it the generator's limit on the number of
arrangements was raised to 2 000 000 for states without a repeated colour (it stays 250 000
with one, where the script needs a table of all permutations). The data is in
`data/sl9_omega1_families.tar.xz`. The other two cases with 10 strands, `sl₆ ω₂` and `D₅ ω₁`, have
repeated colours. For `sl₆ ω₂` the solver finds all 37 family witnesses in 4.5 hours, and Lean
checked the complete case on 2026-12-20, as a tree of modules: 16.6 CPU-hours, 4.8 hours on the 4
cores of this machine, at most 5.9 GB in a process, and 43 axioms of `native_decide`
(`docs/plan-ten-strands.md`, §6.2). The case and its witnesses (1.3 GB) are in
`data/sl6_omega2_families.tar.xz` (87 MB). `D₅ ω₁` was checked in the same way on 2026-12-21:
28 family witnesses and one comparison, 5.5 CPU-hours, 1.7 hours, at most 7.9 GB in a process,
and 34 axioms of `native_decide`. Its 457 MB of data are in
`data/d5_omega1_families.tar.xz` (29 MB).

*The checks of the witnesses use all cores (added 2026-12-19; the check of a family witness
runs on one core again, since it has a table of straightened words for each source state:
as tasks its parts cost three times the CPU time, `docs/plan-ten-strands.md`, §6.2).* The
check of a witness at a single state is a
conjunction over the summands of the complex, written with `KLRW.Certificate.allAsync`
(`KLRW/Certificate/Parallel.lean`): as a term `List.all`, evaluated by compiled code with
one task for each summand. So the one command needs no cutting of the data into modules to
use the machine (the comparison above, "one module per witness is about twice as fast as
the one command", was made before this). `LEAN_NUM_THREADS` sets the number of threads.
The check of `d ≫ d = 0` runs on one core: with tasks it was slower in compiled code at 10
strands, because its rows all read the whole certificate (`docs/plan-ten-strands.md`, §6.2).

*The checks run compiled code (fixed 2026-12-19).* Until commit `90dd683` they did not, even
in the copy of the repository with compiled modules: `native_decide` compiles an auxiliary
definition in the module of the case, the compiler specialized the checks for the ring and
the graph of the case, and the specialized copies were part of that module, where code is
interpreted. The six functions that the commands evaluate are now `@[nospecialize]`
(`RawCertificate.check`, `checkStateWitnesses`, `checkFamilyWitnesses`, `checkDegreeZero`,
`checkStateReductionChain`, `coversAllStates`), so a case calls the library as it is
compiled. `sl₅ ω₂` from family witnesses: 32 CPU-minutes in place of 110, 11 minutes on
three cores (`docs/plan-ten-strands.md`, §6.2). The times of Lean checks in this document
that were measured before are too high by about 3.5 in CPU time. Without compiled modules
(the default build) nothing changes: all code of the project is interpreted there.

*Reading the complex (added 2026-12-18).* A certificate is a term, so a case file can print
the resolution that it proves (`KLRW/Certificate/Display.lean`):
`#eval IO.println cert.summary` gives the number of summands in each homological degree by
shift, and `#eval IO.println cert.describe` every summand, as `A e(X) ⟨s⟩` or `A g e(X) ⟨s⟩`
with the idempotent `g`, and every component of the differential. This is text for a reader:
no statement depends on it.
The limits are those of the scripts: the fast method of the generator needs every colour at
most twice and at most 250000 arrangements of the strands, or 2000000 if no colour is
repeated (all cases with at most 9 strands are within both, and so are the three with 10 in
which no colour occurs three times; otherwise the generator uses its general method, §9.7,
which is slow), and
the time
of the solver (1.5 to 20 minutes for the cases with 8 and 9 strands above, with family
witnesses) and of the checks, which from 8 strands on need compiled modules (§5.5). The
statement of such a case is written by Lean code that
nothing checks (`cupStrands?`, `ExportCase.text?`), so it should be read: `Sl2Omega1.lean`
states its structure and its state again after the command.

**The commands that it runs.** For an export, a case is a Lean file with the statement and
two commands (`KLRW/Certificate/Command.lean`); `klrw_case?`
(`KLRW/Certificate/CaseCommand.lean`) writes this text for an export (§9.2):

```lean
/-- The KLRW structure: Dynkin diagram, black strands, labels of the red strands. -/
def structureA3 : KLRWStructure (pathGraph 3) 2 where ...

klrw_certificate "../../../data/kosz26_A3_w2.json" for structureA3
  with KLRWParams.one ℤ (pathGraph 3)

/-- The state of the summand in degree 0. -/
def cupState : List (StrandData (Fin 3) 2) :=
  [.red 0, .black 1, .black 0, .black 2, .black 1, .red 1]

klrw_resolve for check_cert at cupState in "Sl4Omega2" from "../../../data/kosz26_A3_w2.json"
```

After this, the theorem `exists_projectiveResolution` says that the complex of projective left
modules of the certificate is the complex of a `CategoryTheory.ProjectiveResolution` of the left
module `A e_X / A f A e_X`, and `#print axioms exists_projectiveResolution` lists what it
depends on. (The resolution itself is the definition `projectiveResolution`. Its type alone
says little, because every module has some projective resolution; the content is that its
complex is the given one.) This file was checked once as written, with the data of
`KLRW/Certificate/Cases/Sl4Omega2/` present: 1 minute, 7 `native_decide` axioms. It is not in the
repository, where the certificate of `sl₄ ω₂` is checked from a generated Lean term instead
(by the kernel when this was written; by compiled evaluation since the straightening has no
fuel, 2026-12-19).

| step | done by | trusted? |
|---|---|---|
| 1. The complex | `klrw_project` (Sage), exported as JSON, stored in `data/`; or `klrw_complex` = `scripts/klrw_complex.py` (§9.6; by a slow general method when a colour occurs three times, §9.7) | no |
| 2. Read the export, check that it is a complex of projectives | `klrw_certificate` (Lean: `certificateOfExport`, `RawCertificate.check`) | checked |
| 3. Witnesses of exactness, reductions, factorizations | `scripts/klrw_families.py` (Python without dependencies; §9.8), started by `klrw_resolve` when the data is missing; with `with reductions`, `scripts/klrw_homotopy.py` (base states and reductions, §5.3) | no |
| 4. Read and check the data, state and prove the theorems | `klrw_resolve` = `klrw_witnesses` (and `klrw_families`) for each file + `klrw_resolution` | checked |

"Checked" means: evaluated by `native_decide` (compiled code; one axiom per evaluation), and
turned into the theorem by proofs that use the three standard axioms only. No file is trusted:
a file that cannot be read gives empty data, which fails a check (for the complex, the theorem
`cert_summands_length`, which states the number of summands that the command counted in the
file). For `sl₄ ω₂` the
certificate itself was checked by the kernel (`decide +kernel`, from a generated Lean term),
and the resolution depended on 5 `native_decide` axioms; since 2026-12-19 the straightening
is defined by well-founded recursion and that check is a `native_decide` too. Coefficients
are in `ℤ` or `ℚ` (any commutative ring with decidable equality and a JSON reader, for the
Lean side).

In the repository: `sl₄ ω₂` uses `klrw_resolve` (part of the build), `sl₅ ω₂` and `D₄ ω₁` use
`klrw_certificate` (part of the build) and, in the archives of `data/`, one `klrw_witnesses`
per witness and `klrw_resolution` (not part of the build). `sl_n ω₁`, `n = 2, …, 5`, and a
second file for `sl₄ ω₂` use `klrw_complex`, `klrw_certificate` and `klrw_resolve` (part of
the build, §9.6; `sl₂ ω₁` through `klrw_cup_case`, which runs them). A second file for
`D₄ ω₁` uses `klrw_complex` and `klrw_certificate` (part of the build), with its witnesses in
a third archive.

### 9.2 What is still done by hand

* **The export.** When every colour occurs at most twice, the command `klrw_complex`
  computes the complex here (§9.6), and nothing is done by hand. When a colour occurs three
  times or more among the black strands (`sl₆ ω₃` is the first such case), the script turns
  to its general method (§9.7), which is too slow for these cases in Python: in practice step
  1 then still needs Sage and `klrw_project`, and Lean does not start it. If `klrw_project`
  gets a command line entry "type, weight ↦ export", a command can call it in the same way
  as the solver.
* **The statement.** For a cup state of type `A` or `D`, nothing: `klrw_cup_case` computes it
  (§9.1). For an export, the KLRW structure and the cup state stay in the Lean file: they are the
  statement of the theorem, and the export is not trusted. But they need not be typed: the
  command `klrw_case? "export.json" in "Dir"` (`KLRW/Certificate/CaseCommand.lean`) reads the
  name of the case, the first state and the coefficients of the export and suggests ("Try
  this") the whole text above, structure, state and the two commands. For the three exports it
  gives the structures of the case files that were written by hand; its text for `sl₄ ω₂` was
  compiled once as a file (1 minute, the theorem `exists_projectiveResolution`).
* **Large cases.** For 8 strands the compiled build is set up by hand (§5.5,
  `data/README.md`). The solver now chooses its options for a large case itself: with 1000
  states or more, `--reduce` uses `--orders non-violated-first --near-only --no-prune` unless
  one of these is given (tested on the selection alone, `--reduce-estimate`: 143 base states
  for `sl₅ ω₂`, as with the options given by hand; not tested by a full run). `--chunk 1` and
  `--jobs N` are still given by hand.
  *The one command at 8 strands (tested 2026-12-17).* In the copy of the repository with
  compiled modules, a single file with `klrw_resolve for check_cert at cupState in "D4Omega1"`
  read the whole data of `so₈ ω₁` (124 files of witnesses, 426 MB) and proved
  `exists_projectiveResolution` and `…_baseChange`: 104 minutes on one core, 4.4 GB of memory
  at the peak, the same axioms as the build with one module per witness (which takes 119
  CPU-minutes, but on 4 cores). So the one command is enough at 8 strands when the modules are
  compiled; the modules per witness only buy parallelism.

### 9.3 Next steps, in the order I would take them

1. **The module is `cupModule`.** Identify `A e_X / A f A e_X` with `cupModule X` of the branch
   `L_lambda`, once that branch lands (§7, question 6). Until then the theorem is about a module
   that only this development names. Prepared on 2026-12-17: §9.5.
2. **Other coefficient rings.** Done on 2026-12-17: §9.4.
3. **Parameters.** Done on 2026-12-21 for all parameters that are units, without computing
   any case again (§9.9). For parameters that are not units (the universal ones, or `r = 0`):
   the exports carry the parameters as Laurent monomials (the importer drops them), and
   checking with generic parameters needs a computable ring of polynomials in Lean with
   decidable equality, and solver runs over it. Size M–L.
4. **Minimal and linear.** Graded and linear: done on 2026-12-21 (§9.9). Minimal: open, and
   first a question of what the statement should be (§9.9).
5. **More cases.** All exports of `klrw_project` with at most 8 strands are done (`sl₄ ω₂`,
   `sl₅ ω₂`, `D₄ ω₁`), and `D₄ ω₃` and `ω₄`, which have no export, were run from the type and
   the weight (§9.1). With `sl₆ ω₁` and `sl₇ ω₁` (§9.6), every minuscule weight of type `A`
   or `D` with at most 8 strands has now been checked at least once, up to the automorphism
   of the diagram of type `A`; only some of them are in the build or stored (§5.5).
   `sl₈ ω₁` (9 strands, 181 440 states) was checked on 2026-12-17, after two changes of the
   solver: 35 minutes for the scripts and 28 for Lean, data in `data/sl8_omega1.tar.xz`
   (`data/README.md`); and again on 2026-12-19 by the one command with family witnesses, in
   4.8 minutes (§9.1, `data/sl8_omega1_families.tar.xz`). `sl₉ ω₁` (10 strands, 1 814 400
   states) was checked on 2026-12-19 in the same way, in 23.5 minutes (§9.1,
   `data/sl9_omega1_families.tar.xz`). `sl₆ ω₂` (10 strands, 226 800 states, repeated
   colours) was checked on 2026-12-20, in 16.6 CPU-hours, and `D₅ ω₁` (the same numbers of
   strands and states) on 2026-12-21, in 5.5 CPU-hours (§9.1). The next ones are `sl₆ ω₃`
   (11 strands, 831 600 states) and `D₅ ω₅` (12 strands, 4 989 600); the method state by
   state does not reach the cases with 10 strands or more on one machine in a day (§7,
   question 5). What these cases would take, with measurements
   of 2026-12-17 (the complexes of `sl₈ ω₁`, `sl₆ ω₂` and `D₅ ω₁`, and one witness at 10
   strands), is in a plan of its own: `docs/plan-ten-strands.md`. Added on 2026-12-17:
   `sl_n ω₁` for `n ≤ 5`, from complexes computed here (§9.6).
   *Type `E₆`* (your question of 2026-12-17). The cup state of `ω₁` is `W1 V1 V3 V4 V2 V5 V4 V3 V1
   V6 V5 V4 V2 V3 V4 V5 V6 W6`: 16 black strands, the colours 2, 2, 3, 4, 3, 2 times, and 4.6 × 10¹¹
   states (`ω₆` is its mirror image). This is out of reach for three reasons: the generator does not
   treat a colour three or four times (item 6) and lists all states; exactness is checked with one
   witness or one reduction per state; and the complex itself is large (the number of summands is
   close to `dim V · 2^(black strands)` in the six cases computed, which would give about 1.8
   million here; this is an extrapolation). The count that predicts the number of base states gives
   50 604 for it (`docs/plan-ten-strands.md`, §3 and §7). It needs a proof of exactness that is not
   state by state (§1, the structure theorem). Done on 2026-12-17, at your request: the diagrams of
   type `E` (`KLRW/Certificate/TypeE.lean`) and the cup states of `E6_w1`, `E6_w6` and `E7_w7` in
   `klrw_cup_case?`, which says under the suggested text that the fast method of the scripts does
   not apply and that the general one (§9.7) will not finish. This proves nothing about `E₆`. The
   scripts know the diagrams too, and a small case of type `E₆` was run end to end as a test (the
   strands `W1 V1 V3 V4 V2 W2` along the path `1 — 3 — 4 — 2`, 80 summands as for `sl₅ ω₁`, theorem
   proved; not stored). The test found that the solver read every type other than `A` and `D` as
   type `A`, and took the rank from the largest colour of the complex, which is wrong for a state of
   type `D` that does not use the last colour; both are corrected (`load` in
   `scripts/klrw_reference_check.py`). No cup state was affected: a cup state uses every colour.
6. **The complex for a repeated colour.** Done on 2026-12-17 for colours that occur at most
   twice (§9.6): `klrw_complex` now also gives the complexes of `sl₄ ω₂`, `sl₅ ω₂` and
   `so₈ ω₁`. Open: a colour that occurs three times or more (`sl₆ ω₃`, `sl₇ ω₃`). The summands
   are then `A g` for the idempotents of three or more neighbouring strands of one colour
   (primitive idempotents of the nilHecke algebra), and it is not clear that these and the
   idempotents of pairs are all that occurs. These cases have 10 strands or more, where the
   check state by state does not reach anyway (item 5), so this is not the next obstacle.
   Added on 2026-12-17: the general method of §9.7 treats these states in principle, with
   summands `A e_Y` only; in Python it is too slow for them.

### 9.4 Other coefficient rings (done 2026-12-17)

The checks run over a ring with decidable equality (`ℤ` or `ℚ`). For a ring without it, such as
`ℂ`, nothing can be evaluated, and exactness over `ℤ` alone does not imply exactness after a
change of the coefficients. The witnesses do: for every commutative ring `T` and
`f : S →+* T`, each case now has

```lean
theorem exists_projectiveResolution_baseChange {T : Type*} [CommRing T] (f : ℤ →+* T) :
    ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg (θ.map f) P) …),   -- A e_X / A f A e_X over T
      R.complex = leftChainComplex ((𝕋).map (KLRWCat.baseChange f θ))
```

with the same `native_decide` axioms as `exists_projectiveResolution`: no check is evaluated
again. For `sl₄` and `sl₅` (checked over `ℤ`) this is every commutative ring; for the
exported complex of `D₄` (checked over `ℚ`) every `ℚ`-algebra, and for the complex of `D₄`
computed here (checked over `ℤ`, §9.6) again every commutative ring.

How it is proved (about 600 lines, three new files; the general parts are not about KLRW):

* `KLRW/Exactness/BaseChange.lean`. If a semilinear map `φ : M → M'` carries a basis to a
  basis, linear maps extend along it, and identities between the extensions can be tested on
  the image of `φ` (`Module.Basis.exists_linearMap_apply_eq`, `linearMap_ext_of_apply_eq`;
  since the review these two are in `KLRW/ForMathlib/BasisExtension.lean`). A
  semilinear functor maps the families of morphisms (`IdempotentSumComplex.homMap`), so a
  contracting homotopy `D h + h D = G` over `S` gives one over `T`
  (`HasContractingHomotopy.map`).
* `KLRW/Exactness/KoszulComparison.lean`. The argument of the comparison with the Koszul
  complex, which was inside the soundness proof of the check, is now a statement about any
  complex: `HasKoszulComparison` (maps `h`, `g`, `p` with four identities) implies exactness in
  positive degrees, and it has a base change too (`HasKoszulComparison.map`; the Koszul
  complex has the basis of the monomials).
* `KLRW/Certificate/ResolutionBaseChange.lean`. For the KLRW category the hypothesis holds: by
  the basis theorem, base change carries the basis `ψ_v̄ y^e` to the basis
  (`homMap_baseChange_homBasis`). The rest is assembly.
* `KLRW/Certificate/StateReduction.lean` is restated for an arbitrary complex over the KLRW
  category over `T`: a checked reduction is a factorization of `e_Y` in the algebra over `S`,
  and `KLRWAlg.baseChange` maps it to one over `T`. The case `T = S` is `f = RingHom.id S`
  (`KLRWParams.map_id` holds by `rfl`), so nothing is proved twice.

Two routes that I did not take. (a) Showing that straightening commutes with the map of the
coefficients, so that the Boolean checks themselves transfer: this fails for a map that is not
injective, because the engine drops terms with coefficient `0`, so that its run depends on
the coefficients.
(b) Splitting each soundness proof into "the check gives identities" and "the identities give
exactness", and proving the second half over `T`: this would have rewritten 2 000 lines; the
route taken reuses them unchanged.

Changes to existing statements: `RawCertificate.IsExactAt hc Y` is now `IsExactAt 𝕋 Y`
(`KLRW.IsExactAt`, for any complex); `RawCertificate.IsExactAtStates` is now
`RawCertificate.HasWitnessesAtStates` and keeps the witnesses (`KLRW.HasExactnessWitness`: a
contracting homotopy, or a comparison at a state that is not violated) instead of exactness
alone, and the theorem that `klrw_witnesses` states is `hasWitnessesAtStates`;
`exists_homotopy_of_checkStateHomotopy` and `exists_homD_eq_of_checkKoszulComparison` are
`hasContractingHomotopy_of_checkStateHomotopy` and `hasKoszulComparison_of_checkKoszulComparison`.

A reviewer read this work with one question first, whether the new theorems say what is
claimed (§10, "Review of the base change").

### 9.5 The cup module of the branch `L_lambda` (prepared 2026-12-17)

`L_lambda` (at `be739d3`) defines `cupModule X` as the left ideal generated by the class of
`e_X` in the ring `A / A f A`, and `cupModuleCat X` as this ideal with scalars restricted to
`A`. The theorems here are about the `A`-submodule of `A / A f A` spanned by the class of `e_X`.
These are the same subset with the same action. What this branch now has:

* `Ideal.Quotient.spanRestrictScalarsIso` (`KLRW/Exactness/QuotientSpan.lean`): for a two-sided
  ideal `I` of any ring, the isomorphism between the two modules.
* `RawCertificate.exists_projectiveResolution_restrictScalars`: the resolution, for the module
  written as `cupModuleCat` is defined. `cupModuleCat` itself cannot be named here.
* One proof (`RawState.length_eq_of_isValid`) unfolded a definition that `L_lambda` changes; it
  now holds for both.

I merged the two branches in a scratch copy (nothing of it is pushed). The only conflict is the
generated file `KLRW.lean`, which `lake exe mk_all` resolves, and the merged tree builds up to
the `sl₄` case. In it, the following compiles as written (in the namespace `KLRW.Certificate`,
with the variables of `Resolution.lean`). The first proof works because the two modules are
equal by definition; the last statement is checked by the kernel (the code is as it was then:
the argument `fuel` of the checks is gone since 2026-12-19):

```lean
theorem RawCertificate.exists_projectiveResolution_cupModuleCat
    (hcert : cert.check θ P fuel = true) {facs : List (RawElt S V numRed)}
    (hdz : checkDegreeZero θ P fuel cert facs = true)
    (hex : ∀ Y : KLRWObject P, IsExactAt (cert.toIdempotentSumComplexOfCheck θ P fuel hcert) Y)
    {X : KLRWObject P}
    (hX : X.toList = (cert.summands[0]'(length_pos_of_checkDegreeZero hdz)).state) :
    ∃ R : ProjectiveResolution (cupModuleCat (KLRWCat.of θ X)),
      R.complex = leftChainComplex (cert.toIdempotentSumComplexOfCheck θ P fuel hcert) :=
  cert.exists_projectiveResolution_restrictScalars hcert hdz hex hX

open Sl4Omega2 in
theorem Sl4Omega2.exists_projectiveResolution_cupModuleCat :
    ∃ R : ProjectiveResolution (cupModuleCat (KLRWCat.of (KLRWParams.one ℤ _) cupObject)),
      R.complex = leftChainComplex (RawCertificate.toIdempotentSumComplexOfCheck
        (KLRWParams.one ℤ _) structureA3 Sl4Omega2.fuel Sl4Omega2.cert check_cert) :=
  RawCertificate.exists_projectiveResolution_cupModuleCat check_cert checkDegreeZero_cert
    isExactAt_cert cupObject_toList

theorem Sl4Omega2.isCupObject_cupObject :
    IsCupObject (fundamentalWeight (pathGraph 3) 1) Sl4Omega2.cupObject := by
  refine ⟨?_, ?_⟩ <;> decide
```

So after a merge, for `sl₄` and `ω₂`: the object of the case is a cup object for `ω₂` in the
sense of `KLRW/CupModule.lean`, and the complex of the certificate is the complex of a projective
resolution of its cup module `L_{ω₂}`, with the 5 `native_decide` axioms of
`exists_projectiveResolution` and no `sorry` (the definitions of `L_lambda` are complete; its
`sorry`s are in theorems about the cup module, which this does not use). The command
`klrw_resolution` should then state the theorem in this form, and `klrw_case?` can suggest the
proof of `IsCupObject`. I did not do this here because the names do not exist on this branch.

The same was tested, in the same merge, for the cases of §9.6: the objects of `sl_n ω₁`,
`n = 2, …, 5`, are cup objects for `ω₁` (`IsCupObject (fundamentalWeight (pathGraph (n - 1)) 0)
cupObject`, by `decide`), and the theorem for `cupModuleCat` holds for `sl₃ ω₁` with the proof
above.

### 9.6 Complexes computed in this repository: `klrw_complex` (2026-12-17)

The one step that Lean could not start was the first: the complex came from `klrw_project`,
which needs Sage, and only three exports with at most 8 strands exist. This step is now here,
first for states whose black strands have pairwise different colours, and since later the
same night for states in which every colour occurs at most twice. That covers all cases with
at most 8 strands.

* **The script.** `scripts/klrw_complex.py --case A2_w1 --state "W1 V1 V2 W2" --out FILE`
  (Python, standard library, on top of the algebra of `scripts/klrw_reference_check.py` and the
  integer linear algebra of the solver) writes a complex in the format of the exports. It
  computes the *linear strand*: `P_0 = A e_X`; the summands of `P_1` are a basis of the
  morphisms `Y → X` of degree 1 in the ideal of the violated idempotents; the summands of
  `P_(n+1)` are a basis of the families of morphisms of degree 1 from `Y` to the summands of
  `P_n` that compose to zero with the differential; in both cases for one state `Y` in each
  class of states under crossings that are invertible. It stops when there is nothing more.
  With different colours no crossing has negative degree and every `A e_Y` is indecomposable,
  which is what makes this simple.
* **A colour that occurs twice.** Two neighbouring strands of the same colour (a *pair*) have a
  crossing of degree -2, and "a dot on the first strand, then the crossing" is an idempotent `g`
  of degree 0 (all parameters are 1): `A e_Y` is then two shifted copies of `A g`, so the
  summands of a minimal resolution are in general not of the form `A e_Y`. The script takes as
  candidates for the summands, for each class of states under invertible crossings, a state with
  the largest number of pairs and the product of these idempotents; it keeps a candidate if its
  endomorphisms of degree at most 0 are the multiples of the identity, and one of each set of
  isomorphic candidates (for `sl₅ ω₂`, 378 classes of states give 155 such candidates and 143 up
  to isomorphism: the candidates of `(3, 2, 2, 3)` and `(2, 3, 3, 2)` are isomorphic, for
  example). Then it forms the linear strand with the candidates in place of the states. Two
  things are different. The morphisms between two candidates are a lattice `g_Y A_d g_Z`, which
  the script spans by few products (it uses that the polynomials in two dots are free over the
  symmetric ones). And the summands of `P_1` come from the candidates that are summands of
  projectives of violated states, which need not sit at violated states: the script finds them
  by invertible crossings and by the decomposition of `A e_Y` for `Y = (…, i, s, i, …)` into the
  candidates of `(…, i, i, s, …)` and `(…, s, i, i, …)`, when the crossing of `s` and `i` has
  degree 1. None of this is proved, here or in Lean; the complex is checked like every other.
* **What it does not know.** When no colour is repeated, the linear strand is a resolution
  exactly when the kernels are generated in degree 1 (when the module has a linear
  resolution). With a repeated colour one needs in addition that the candidates are the
  indecomposable projectives that occur, with no morphisms of degree 0 or less between
  different ones, and that the candidates of violated states are all found. The script
  decides none of this, and it is not trusted. The solver and the Lean checks decide whether
  the complex is a resolution, as for an export. What Lean proves is about the complex in the
  file; that this complex is the linear strand is a property of the script.
* **The command.** `klrw_complex "Dir/complex.json" for "A2_w1" at "W1 V1 V2 W2"`
  (`KLRW/Certificate/Command.lean`) runs the script if the file is missing. After it,
  `klrw_case? "Dir/complex.json" in "Dir"` suggests the rest of the file. So a new case is
  two lines typed and one suggestion accepted:

  ```lean
  klrw_complex "Sl3Omega1/complex.json" for "A2_w1" at "W1 V1 V2 W2"
  klrw_case? "Sl3Omega1/complex.json" in "Sl3Omega1"
  ```
* **The cases.** `sl_n ω₁` for `n = 2, 3, 4, 5`, with the state
  `(ω₁, α₁, …, α_(n-1), ω_(n-1))`: `KLRW/Certificate/Cases/Sl2Omega1.lean` to `Sl5Omega1.lean`, each
  with its data folder, all in the build. In every case the complex that the script wrote is
  a projective resolution (theorem `exists_projectiveResolution`, and `…_baseChange` over
  every commutative ring).

  | case | strands | states | summands, by degree | base states | data | Lean check |
  |---|---|---|---|---|---|---|
  | `sl₂ ω₁` | 3 | 3 | 4: 1, 2, 1 | 3 | 2 kB | 8 s |
  | `sl₃ ω₁` | 4 | 12 | 12: 1, 3, 4, 3, 1 | 7 | 11 kB | 8 s |
  | `sl₄ ω₁` | 5 | 60 | 32: 1, 4, 7, 8, 7, 4, 1 | 15 | 73 kB | 9 s |
  | `sl₅ ω₁` | 6 | 360 | 80: 1, 5, 11, 15, 16, 15, 11, 5, 1 | 31 | 0.5 MB | 20 s |
  | `sl₄ ω₂` | 6 | 180 | 100: 1, 6, 10, 24, 18, 24, 10, 6, 1 | 28 | 1.5 MB | 1.5 min |

  The script takes less than a second for each of these, and the solver 5 minutes for
  `sl₅ ω₁` (almost all of it for choosing the base states over seven orderings) and seconds
  for the others. The numbers suggest `n 2^(n-1)` summands and `2^n - 1` base states (also
  for `n = 6` and `n = 7`, below).
  The last row is `KLRW/Certificate/Cases/Sl4Omega2Computed.lean`: the theorem of
  `Sl4Omega2/Resolution.lean` for the complex computed here instead of the export (the solver
  takes 3.5 minutes; 60 summands are `A e_Y` and 40 are `A g` for a pair of colour 2).
* **Comparison with the exports.** For the three cases that `klrw_project` exported, the
  script gives complexes with the same numbers of summands in every degree, and the same
  numbers of summands with no, one and two pairs:

  | case | summands | by pairs (0, 1, 2) | components (here / export) | script |
  |---|---|---|---|---|
  | `sl₄ ω₂` | 100 | 60, 40, 0 | 435 / 432 | 0.3 s |
  | `sl₅ ω₂` | 692 | 228, 320, 144 | 4800 / 4847 | 21 s |
  | `so₈ ω₁` | 554 | 182, 260, 112 | 3770 / 3888 | 17 s |

  All three pass `scripts/klrw_reference_check.py` (idempotents, `d² = 0`). The complexes are
  not the exports term by term: the script chooses other states in the classes and other
  bases. For `so₈ ω₁` the difference matters: the export has coefficients `±1/2` and lives
  over `ℚ`, while the complex computed here has integer coefficients (`±1`, and `±2` in 26
  terms).
  So the solver was run on it over `ℤ` (33 minutes with `--jobs 3`): witnesses at 124 base
  states (123 contracting homotopies and one comparison, at the cup state) and a chain of
  4916 reductions, the same numbers as for the export over `ℚ`, 287 MB. Lean checked them in
  the copy of the repository with compiled modules, in 25 minutes (86 CPU-minutes; over `ℚ` it
  was 73 minutes and 119 CPU-minutes, with other jobs on the machine):
  `KLRW.Certificate.D4Omega1Computed.exists_projectiveResolution` and
  `…_baseChange`, with the three standard axioms and 129 axioms of `native_decide`. So
  `A e_X / A f A e_X` for the cup state of `so₈ ω₁` has this resolution over every commutative
  ring (checked outside the build; the identification with `cupModule` is §9.5), and nothing
  in this case comes from `klrw_project`. The complex is checked in the build
  (`KLRW/Certificate/Cases/D4Omega1Computed.lean`), the rest is in
  `data/d4_omega1_computed.tar.xz` (18 MB; `data/README.md`).
* **Checks of the scripts.** For `sl₄ ω₂` the solver with the changes of this night writes
  the same four data files as before, byte for byte. `klrw_complex.py` has no test of its own
  beyond the cases: its output is checked each time it is used. A negative test: with one
  black strand and three red strands (`W1 V1 W1 W1`) the kernel of `P_0 → L` is not generated
  in degree 1, the linear strand (two summands) is not a resolution, and the solver stops
  with "no witness at a base state"; no theorem is stated.
* **`sl₆ ω₁`, tested and left out of the build.** 7 strands, 2520 states. The script takes
  5 seconds (192 summands, `1, 6, 16, 26, 31, 32, 31, 26, 16, 6, 1`), the solver 32 seconds
  (63 base states and 2457 reductions; it chooses the options for large cases itself, §9.2),
  and the Lean file of the same three commands checks in 2 min 52 s: the complex of the
  script is a projective resolution here too. The data is 3.2 MB. I left it out because it
  would add three minutes to every build (CI takes 6 to 10 minutes now); nothing is stored,
  since the file below reproduces all of it in four minutes. It is
  `KLRW/Certificate/Cases/Sl5Omega1.lean` with `Sl6Omega1`, `A5_w1`, `pathGraph 5`, `Fin 5` and one
  more strand:

  ```lean
  klrw_complex "Sl6Omega1/complex.json" for "A5_w1" at "W1 V1 V2 V3 V4 V5 W5"
  klrw_case? "Sl6Omega1/complex.json" in "Sl6Omega1"
  ```
* **`sl₇ ω₁`, tested once.** 8 strands, 20160 states, four times the states of `sl₅ ω₂`. The
  script takes 1.6 minutes (448 summands, 2688 components), the solver 28 minutes on one core
  (127 base states, 20033 reductions, 21 MB of data in 9 files of witnesses), and the Lean
  file of the same three commands checked in 19 minutes without compiled modules:
  `exists_projectiveResolution`, with the three standard axioms and those of `native_decide`.
  So with different colours the method reaches 8 strands inside one ordinary Lean file; the
  witnesses are small because no crossing has negative degree. Nothing of it is stored
  (the same recipe as for `sl₆ ω₁` reproduces it in 50 minutes).
* **Not done.** A colour that occurs three times, by the linear strand (§9.3, item 6; for
  the general method see §9.7). The cup state of a minuscule
  fundamental weight of type `A` or `D` is computed by `klrw_cup_case` (§9.1), by code that
  nothing checks; that it is a cup object in the sense of `IsCupObject` (branch `L_lambda`)
  is not proved here.

### 9.7 The general method of the generator: `scripts/klrw_brane.py` (2026-12-17)

You asked that the generator decide by itself whether its fast method applies, and otherwise
fall back to a complete general implementation, even one that takes too long in practice.

**What was built.** `scripts/klrw_brane.py` (1200 lines, standard library only; written by a
subagent, reviewed and merged by me) is a port of `standard_ebranes` of `klrw_project`
(`klrw/standard_ebranes.py`, `stable_envelopes.py`, `perfect_complex_corrections.py`,
`cones.py`), without Sage, Cython or Gurobi: the weights of the minuscule representation; for
each weight a stable envelope (a cube of `2ⁿ` projectives of states), corrected order by
order in the parameters until `d² = 0`, with integer solves; and cones along a linear
extension of the weights, through a generator of `Ext⁰`, which is checked to be of rank 1.
It applies to the cup state of a minuscule fundamental weight of type `A`, `D` or `E`.
`scripts/klrw_complex.py` has the option `--method auto|linear|brane`. With `auto`, the
default, it uses the linear strand when the tests on the strands allow it (every colour at
most twice, at most `--max-states` arrangements, now 250 000 by default) and the linear
strand does not stop; otherwise it prints the reason and runs the general method. The
default output is the same, byte for byte, on the six complexes stored in the repository.

**One change of the format.** The summands of the general method are `A e_Y` with the trivial
idempotent. At a state with two neighbouring strands of one colour, the grading shift of such
a summand is not the shift that the readers computed from the state (that one belongs to
`A g_Y` with the divided-power idempotent). So a summand of an export may now carry an
integer `offset`, and the Lean reader (`certificateOfExport?`) and the solver use it if it is
there. Nothing is trusted by this: the shifts were always data of the certificate, and
`RawCertificate.check` checks that every component is homogeneous for them. Files without
the field are read as before.

**What was checked** (2026-12-17):

| Case | Summands | Time | `d² = 0` | Lean |
| --- | --- | --- | --- | --- |
| `sl₂` to `sl₅`, `ω₁` | 4, 12, 32, 80 | under 1 s | yes | not run (the solver finds all witnesses and reductions) |
| `sl₄ ω₂` | 96 | under 1 s | yes | the whole case: `exists_projectiveResolution` and `…_baseChange`, 28 base states, 152 reductions |
| `so₈ ω₁` | 512 | 51 s | yes | the whole case: both theorems, 124 base states, 4916 reductions |
| `so₈ ω₃` | 512 | 52 s | yes | not run |
| `sl₆ ω₃` | 10 240 | not finished | | |
| `E₆ ω₁` | 1 769 472 | not finished | | |

`d² = 0` was checked by the reference checker at the parameters 1 and at random parameters,
and by the port itself with generic parameters (Laurent polynomials); each time a changed
component is detected. For `sl_n ω₁` the complex has the same numbers of summands in every
degree as the linear strand. With a repeated colour it is larger than the minimal one as a
sum of indecomposables (`sl₄ ω₂`: 96 summands `A e_Y`, 8 of which are sums of two
indecomposables, against 100; `so₈ ω₁`: 512 against 554 summands of the linear strand, 58 of
them such sums): the cancellation of the port removes only components that are invertible as
they stand, and found none. The Lean checks were run in the copy of the repository with
compiled modules; they are not in the build, and their data is not stored. `sl₄ ω₂`: the
solver in 3 minutes, Lean in 14 seconds. `so₈ ω₁`: the solver in 39 minutes with three
processes (471 MB of witnesses), Lean in 55 minutes with two modules at a time, 25 modules of
five witnesses, at most 8.1 GB for one process; the complex has the SHA-256 hash
`33fdda60…0f646112`. Both theorems of both cases have the three standard axioms and those of
`native_decide` (10 and 30), and no `sorry`. The witnesses for this complex of `so₈ ω₁` cost
more than for the linear strand of the same case (`data/README.md`: 39 against 33 minutes
for the solver, 55 against 25 for Lean, measured under different loads), although it has
fewer summands; it has more components (4447 against 3770).

**Where it stops.** For `sl₆ ω₃`, the first case that the linear strand does not treat, the
first two stable envelopes (512 summands each) close in 3 minutes, and the first `Ext⁰` has
770 006 unknowns; the port was stopped after 25 minutes and 3.5 GB in that step, with 18 more
cones to go. For `E₆ ω₁` the first cube has 65 536 summands and its first correction about
5.6 × 10⁸ pairs of summands. So the general method is complete and too slow, as you allowed:
it is the reference for a compiled implementation, not a way to compute these cases. What
type `E` needs beyond it is in `docs/plan-ten-strands.md`, §7.

**The Lean commands.** `klrw_complex` starts the script with its defaults, so it now starts
the general method where it used to stop with an error, and waits for it.
`klrw_cup_case?` says under its suggestion when this will happen
(`ExportCase.generalMethodReason?`, which was `beyondScripts?`).

### 9.8 Witnesses for families of states (2026-12-18)

A second form of the data of step 3, built to make the certificates smaller
(`docs/plan-ten-strands.md`, §6.2, has the mathematics, the counts and what is missing). In
place of one witness at each base state and a reduction of every other state, one contracting
homotopy serves a whole *family* of states: the states that have given strands in each block
of a decomposition of the positions into consecutive blocks. The homotopy is linear over the
diagrams inside the blocks, so it is given by its values on the shuffles, and the families
`(P | a | rest)` and `(rest | a | S)` hold every state outside the cup class.

```
klrw_cup_case "A3_w2" in "Dir"
klrw_resolve for check_cert at cupState in "Dir" from "Dir/complex.json" using 2
klrw_families "Dir/families_000.json" for check_cert
```

The first line is a whole case from the type and the weight, as in §9.1; the second is the
form for a complex that is already checked; the third is the command that the second runs for
each file of family witnesses. It declares `families`, `states`, `acyclic` and
`hasWitnessesAtStates`, like `klrw_witnesses`, so `klrw_resolution` and the theorems of a case
are the same. The script `scripts/klrw_families.py --json-dir Dir` writes the files
`families_NNN.json`, and `states_NNN.json` with single witnesses for the states that no solved
family holds (the cup class, where the witness is a comparison with a Koszul complex, and the
states of a family that the solver gave up on, `--family-time-limit`).

* Lean: `KLRW/Certificate/Family.lean` (data and check), `FamilySoundness.lean`
  (`hasContractingHomotopy_of_checkFamilyWitness`: three standard axioms), `FamilyStates.lean`
  (the states of a family, and `hasWitnessesAtStates_of_checkFamilyWitnesses`), on top of
  `KLRW/Basis/BlockSpan.lean`. Blueprint: "Diagrams inside the blocks" in the chapter on the
  basis theorem, "One homotopy for a family of states" in the chapter on certificates.
* In the build: `KLRW/Certificate/Cases/Sl4Omega2Families.lean`, the resolution of the complex of
  `Sl4Omega2Computed` from 10 family witnesses, one comparison and one reduction (until
  2026-12-19: 2 comparisons and no reductions; the solver now reduces the cup class to the cup
  state). Run
  once from an empty folder with the one command: `sl₂ ω₁`, `sl₃ ω₁`, `sl₅ ω₁` (2026-12-18).
* The solver works in block coordinates since 2026-12-18 (`FamilySolver.solve`: an element
  at a state of the family is a combination of a diagram inside the blocks and a generator,
  and only diagrams inside the blocks are multiplied), which made it faster than the solver
  of §5.3 at 8 strands.
* At 8 strands (2026-12-19, in the copy of the repository with compiled modules, two cores):
  `sl₅ ω₂` from 20 families and 5 comparisons, 23 MB of data, solver 20 minutes, check 93
  CPU-minutes; `so₈ ω₁` (the complex of `D4Omega1Computed`) from 18 families and 2
  comparisons, 12 MB, solver 6 minutes, check 42 CPU-minutes. Both theorems of both cases,
  with the three standard axioms and 11 of `native_decide`. The data is in
  `data/sl5_omega2_families.tar.xz` and `data/d4_omega1_computed_families.tar.xz`
  (`data/README.md`); `docs/plan-ten-strands.md`, §6.2, has the comparison with §5.3 and
  where the time of the check goes.
* The commands run this solver by default since 2026-12-19 (§9.1).
* Not done: family witnesses modulo dots; a check that works in block coordinates, or
  sparser homotopies, for the few families that take most of the time of the check; a run
  at 10 strands.

### 9.9 Parameters that are units, and the grading of the resolution (2026-12-21)

Both were written by subagents and reviewed, built and committed by me; neither computes a
case again, and the general theorems use no axiom beyond the three standard ones.

**Parameters.** `KLRW/Rescaling/` (`Basic`, `Algebra`, `Category`, `Normalization`),
`KLRW/ForMathlib/SimpleGraph.lean`, `KLRW/Certificate/DynkinAcyclic.lean`,
`KLRW/Certificate/ResolutionRescaling.lean`.

* A rescaling `ρ : KLRWRescaling S Γ` multiplies a dot on a black strand `i` by `β i`, a
  crossing of black strands `i`, `j` by `γ i j`, and a crossing of a red strand `m` with a
  black strand `i` by `δ i ^ ⟨αᵢ^∨, λₘ⟩`. It carries the relations for `θ` to those for `θ'`
  when `r i = β i γ i i r' i`, `β i t(i,j) = γ i j γ j i t'(i,j)`, `β i u i = δ i u' i`, and
  `γ i j γ j i = 1` for distinct non-adjacent `i`, `j` (`KLRWRescaling.IsCompatible`).
* With inverse scalars it is an isomorphism `KLRWAlg θ P ≃ₐ[S] KLRWAlg θ' P`
  (`KLRWRescaling.algEquiv`) that fixes the idempotents and preserves the spaces of morphisms,
  the ideal of the violated idempotent and the `q`-grading; on the categories,
  `KLRWCat.rescaleEquiv`.
* On an acyclic graph all parameters that are units are carried to `1`
  (`KLRWRescaling.exists_isCompatible_one`). The only obstruction on a general graph is the
  product of `t(i,j) / t(j,i)` around a cycle. Types `A`, `D`, `E` are acyclic
  (`isAcyclic_pathGraph` of Mathlib, `isAcyclic_dynkinD`, `isAcyclic_dynkinE`).
* `RawCertificate.exists_projectiveResolution_of_isUnit`: a certificate checked at the
  parameters `1` over `S` gives, for `f : S →+* T` and any parameters over `T` that are units,
  a projective resolution of `A e_X / A f A e_X` over the KLRW algebra with those parameters.
  `klrw_resolution` states it for every case, as `exists_projectiveResolution_of_isUnit` of
  the case (since the afternoon of 2026-12-21; before, it was written by hand for `Sl3Omega1`
  only). The theorem never depended on the case: the command needs the parameters `1` in the
  certificate and a graph that it knows to be acyclic (a path, `dynkinD n`, `dynkinE n`).
* `RawCertificate.exists_projectiveResolution_generic` (2026-12-28, §13.5) is the same
  statement over the ring `UnitParamRing S Γ` of Laurent polynomials in the parameters, with
  the parameters `univUnitParams S Γ` whose values are the variables. Every choice of unit
  parameters over a ring `T` is the image of these under exactly one homomorphism that extends
  `f : S →+* T` (`existsUnique_ringHom_univUnitParams`), and
  `exists_projectiveResolution_specialization` gives the resolution over `T` from the generic
  rescaling. `klrw_resolution` states the generic theorem for every case as well.

*Not covered:* parameters that are not units (for `sl_n ω₁` see `docs/plan-type-e.md`, §9.6: there
the complex of the pilot is a resolution only under conditions on the parameters, proved in Lean on
2026-12-28). Two of the three proofs with a case analysis over the relations
(`klrwRel_freeMap_of_implicit` and `klrwRel_freeMap_of_explicit`) were longer than the 30 lines of
`AGENTS.md`, with one short branch for each of the 13 and 8 relations; since the review of
2026-12-26 (§13) they have 31 and 29 lines.

**Graded and linear.** `KLRW/ForMathlib/GradedModule.lean`, `KLRW/Grading/Flip.lean`,
`KLRW/Grading/LeftModule.lean`, `KLRW/Certificate/GradedResolution.lean`.

* A graded module is Mathlib's: submodules `ℳ : ℤ → Submodule S M` with a
  `DirectSum.Decomposition` and `SetLike.GradedSMul`. No new notion of graded module or of
  graded map was added; "degree 0" is stated as `x ∈ ℳ j → f x ∈ 𝒩 j`.
* `IsGradedComplex T s`: the idempotents have degree 0 and the component from `a` to `b` has
  degree `s a - s b`. Then `P_n` is a graded module generated by the idempotents in the
  degrees `s a`, the differential has degree 0, `A / A f A` and `L = A e_X / A f A e_X` are
  graded, and the augmentation has degree `-s a₀`.
* For a checked certificate `s a = h_a + o_a` (`RawCertificate.isGradedComplex`); with all
  offsets 0, `P_n` is generated in degree `n` (`isGradedComplex_deg`).
* Every case: `klrw_resolution` states `isGradedComplex`, and evaluates by `native_decide`
  whether the offsets are 0 (`isGradedComplex_deg`), whether they are `stateOffset`, the
  number of pairs of neighbouring strands of one colour (`isGradedComplex_stateOffset`), and
  whether the first offset is 0 (the augmentation has degree 0). It states what holds. In the
  build: `Sl3Omega1` has all of them, `Sl4Omega2Families` all but `isGradedComplex_deg`.

*Not covered.* (1) The offset is a convention of the generator, not a property that Lean
derives from the idempotent: that `stateOffset` is the shift for which `A g_Y` is the self-dual
indecomposable projective is in the docstrings and not proved. If "linear" is to mean
"`P_n` is a sum of self-dual indecomposable projectives shifted by `n`", this is the missing
link. (2) The degree of the augmentation is stated for `projectiveResolutionAt`, the
definition the commands use, not for an arbitrary resolution with the same complex.

**Minimal: three forms.** M3 was chosen on 2026-12-21 and is done, see below.

* *(M1) No component of the differential is an isomorphism.* By the grading this follows from
  two facts: each summand is graded-local (`g A_{<0} g = 0`, `g A_0 g = S g`), a finite check
  per summand with the basis theorem, and an isomorphism between such summands preserves the
  degree of the generator. A component has degree `1 + o_a - o_b`, so only pairs with
  `o_b = o_a + 1` need the check. Size M. Elementary, and weaker than what "minimal" usually
  means.
* *(M2) The image of the differential lies in the radical.* The algebra is not graded in
  non-negative degrees (a crossing of two strands of one colour has degree -2), so the radical
  is not `A_{>0} P`; it would have to be defined (graded Jacobson radical), which Mathlib does
  not have. Size L. The textbook definition.
* *(M3) `Hom_A(P_•, L)` has zero differential,* so that `Ext^n(L, L)` is read off the summands
  of `P_n`. A finite check of the kind of `checkDegreeZero`: each component, multiplied with a
  basis of `g_b A e_X`, lies in `A f A`. Size M. It is the form that gives a result one can
  quote (the `Ext` groups). It follows from M2 when `L` is simple and does not imply it
  (that would need all simple modules in place of `L`).

I would take M3, with M1 as a corollary where the offsets allow it.

**M3, done (2026-12-21).** `KLRW/Exactness/Minimal.lean`, `KLRW/Certificate/Minimal.lean`,
`KLRW/ForMathlib/ProjectiveResolutionExt.lean`, additions to
`KLRW/Certificate/StateReduction.lean`.

* The check turned out smaller than the sketch above. A component `d_ab` acts by zero on `L`
  as soon as the complex of morphisms from the state of `a` *or* of `b` is exact in degree 0
  (`KLRW.comp_leftDRestrict_eq_zero`), and the checked witnesses and reductions already give
  this at every state outside a short list, the non-acyclic states: the cup state and the
  states reduced to it (`nonAcyclicStates`,
  `RawCertificate.isExactInDegree_of_not_mem_nonAcyclicStates`; 1 state for `sl₃ ω₁`, 2 for
  `sl₄ ω₂`). No basis of `g_b A e_X` is needed.
* What is left is `checkMinimal`: every component between two summands at non-acyclic states
  passes through a violated state or straightens to zero. In both cases of the build the
  summands at these states have even homological degree (`sl₃ ω₁`: degrees 0, 2, 4;
  `sl₄ ω₂`: 0, 2, 4, 4, 6, 8), so there is no such component and the check is empty. If a
  case has such a component that is not in `A f A`, the check fails and the command leaves
  the statement out; the composites with a spanning set of morphisms would then have to be
  checked, which is not implemented.
* Results: `RawCertificate.comp_leftDRestrict_eq_zero` (`φ ∘ ∂ = 0` for every `A`-linear
  `φ : P_n → L`), `…projectiveResolutionAt_d_comp_eq_zero`, and
  `…projectiveResolutionAt_extMk_bijective`: the class map of Mathlib is a bijection
  `Hom_A(P_n, L) → Ext^n_A(L, L)` for all `n`. `klrw_resolution` states them for every case
  (`checkMinimal_cert`, `comp_leftDRestrict_eq_zero`, `projectiveResolution_d_comp_eq_zero`,
  `projectiveResolution_extMk_bijective`).
* Not done: the same over other rings and parameters (the base change of the minimality
  statements), and the description of `Hom_A(P_n, L)` as a free module on the summands of
  `P_n` at the cup-class states, which would give the ranks of the `Ext` groups.

**Uniqueness (question of 2026-12-21: are the `ħ` corrections of the reference code unique up
to chain homotopy?).** Three statements have to be kept apart.

* *(U1) Two complexes that both pass the checks for the same `L` are homotopy equivalent.*
  Done: `RawCertificate.nonempty_homotopyEquiv_leftChainComplex`, from Mathlib's
  `ProjectiveResolution.homotopyEquiv`. It needs no assumption on how the complexes were
  found, and it holds where our theorems hold: over a ring in which the parameters are units.
  Example of two different complexes for one module: `sl₄ ω₂`, the export of `klrw_project`
  (432 components) and the complex of `scripts/klrw_complex.py` (435 components); the two
  files define the same KLRW structure by two terms that are equal but not definitionally
  equal, so the instance is not stated in Lean.
* *(U2) Isomorphic, not only homotopy equivalent.* For minimal complexes of graded projectives
  a homotopy equivalence is an isomorphism. This needs minimality in the form M2 (radical),
  which we do not have; M3 is not enough.
* *(U3) The literal statement about the corrections.* Over the polynomial ring of the
  parameters: any two graded `∂`, `∂'` with `∂² = ∂'² = 0` and the same part `∂₀` at the
  parameters 0 are conjugate by an automorphism `1 + (terms of positive order)`. Order by
  order this is the vanishing of `H¹` of the complex of endomorphisms `(End(P), [∂₀, ·])` at
  the parameters 0. U1 does not give it: U1 needs both complexes to be resolutions of `L`,
  which we know only where the parameters are units (over the polynomial ring the reference
  proof for `ω₁` says that the homology is different, and does not compute it), so exactness
  of a second solution cannot be taken for granted; and a conjugation found over the ring
  with inverted parameters may have denominators. The notes of the reference project record
  U3 as verified by computer in the minuscule cases tested, and as false in the strict form
  for a non-minuscule word (`1212` with red `2`), where it can hold only up to conjugation.
  They give no proof for all minuscule cases.

  **Formalized on 2026-12-22, for the stable envelopes, to every order.** The reference
  implementation corrects the differentials of the *stable envelopes* (cubes of projectives
  with a leading differential `d₀` that squares to zero at the parameters 0) and then builds
  the complex of the cup state from them by cones. The Lean statement is about the first
  step.

  * `KLRW/ForMathlib/FilteredGauge.lean`: in a ring with a decreasing multiplicative
    filtration by two-sided ideals `F k`, two square-zero elements that agree modulo `F 1`
    are conjugate by `1 + h` modulo `F N`, if cocycles are coboundaries on every graded piece
    (`TwoSidedIdeal.exists_mul_one_add_sub_mem`). The error `y = d'(1 + h) − (1 + h)d` of an
    approximate gauge satisfies `d y + y d = (d − d') y`, which is one order smaller.
  * `KLRW/Deformation/GradedEnd.lean`: the graded endomorphisms `KLRW.gradedEnd` of the
    right module `⊕ₐ g_a A` of homological degree `−k`, as matrices over the algebra (the
    entry `x b a` is in `g_b A g_a`; `KLRW.KLRWAlg.flip` passes to left modules), and
    `KLRW.IsRigid`: every `x` of degree `−1` with `D x + x D = 0` is `D h − h D`.
  * `KLRW/Deformation/Polynomial.lean`: `KLRW.exists_gauge_of_isRigid`. Over a polynomial
    ring `k[x_i]` of parameters, if the summands are rigid for `D₀` at the origin, two
    graded differentials with the same value at the origin are gauge equivalent modulo
    `I^N A` for every `N` (`I` the ideal of the variables). It uses a basis of the whole
    KLRW algebra (`KLRW.algBasis`, `KLRW/Basis/Algebra.lean`, from the Peirce decomposition
    and the basis theorem) to split an element of `I^k A` into monomials times elements at
    the origin.
  * `KLRW/Certificate/Rigidity.lean`, `RigiditySoundness.lean`: a finite witness of rigidity
    and its check. The witness is a scalar `c ≠ 0` and two tables `σ : C¹ → C⁰`,
    `τ : C² → C¹` with `c (E − [D₀, σ E]) = τ (D₀ E + E D₀)` for every basis element `E` of
    `C¹`; over a domain this gives rigidity (`RawCertificate.isRigid_of_checkRigidity`). The
    enumeration of the basis words of a given degree is proved complete
    (`normalFormGens_mem_degreeWords`, `KLRW/Certificate/DegreeWordsCompleteness.lean`).
  * `KLRW/Certificate/Deformation.lean`: the two together, for a certificate with trivial
    idempotents (`RawCertificate.exists_gauge_of_checkRigidity`); the command
    `klrw_rigidity` states it for a case.
  * `scripts/klrw_rigidity.py` computes `d₀` and the witness for every stable envelope of a
    cup state (integer column operations; standard library only).
  * Checked in the build, over `ℤ`: all stable envelopes of `sl₂ ω₁` (2), `sl₃ ω₁` (3) and
    `sl₄ ω₂` (6, with 16 summands each; `C¹` has 72 or 78 basis elements; 28 s for the six).
    All witnesses have `c = 1`. Since 2026-12-26 the five envelopes of `sl₅ ω₁` (16 summands
    each, `c = 1`) are in the build as well (`KLRW/Certificate/Cases/Sl5Omega1Envelopes.lean`, 7 s).
    For `sl₅ ω₂` one envelope did not finish in 4 minutes with this script (the first,
    unoptimized version).

  **Exact conjugation, 2026-12-26.** With a second grading in which the parameters have
  positive degrees, the statement is an equality and the gauge is invertible.

  * `KLRW/Grading/ParameterDegree.lean`: weights `w : KLRW.GeneratorWeights V` of the
    generators (a degree for the dots of each label, for the crossings of black strands of
    each pair of equal or adjacent labels, and for the crossings with a red strand `ωᵢ`), as
    in LePage–Shende (arXiv:2505.00327, Section 2). The relations are homogeneous if the
    parameters have the degrees `w.paramDegree`: `|r i| = cross i i + dot i`,
    `|t (i, j)| = 2 cross i j − dot i`, `|u i| = 2 red i − dot i`. The `q`-grading is the
    case `(dot, cross i i, cross i j, red) = (2, −2, 1, 1)`, where these are 0; for
    `GeneratorWeights.unit = (1, 0, 1, 1)` all parameters have degree 1. Degrees are
    integers, so the `u`-grading of the paper appears doubled.
  * `KLRW/ForMathlib/GradedCoefficients.lean`, `KLRW/Grading/TotalGrading.lean`: a quotient
    of a free algebra over a graded coefficient ring by relations that are homogeneous for
    the total degree is a graded ring; so the KLRW algebra over a graded commutative ring
    `S` (for example `k[x_i]` with weighted variables) is a graded ring for the total degree
    if the parameters are homogeneous (`KLRW.KLRWAlg.totalGradedRing`,
    `KLRW.KLRWParams.IsHomogeneous`). The universal parameters are homogeneous for all
    weights (`KLRW.univParams_isHomogeneous`). If all of `S` has degree 0, the total grading
    for the `q`-weights is the `q`-grading (`KLRW.KLRWAlg.mem_totalGrading_qWeights_iff`,
    `KLRW/Grading/QWeights.lean`). The degree of a word for the `q`-weights is the old
    `strandGenSeqDegree` if the word has no dot on a red strand (proved for words of
    crossings): such a dot has degree 2 there and 0 here (it is zero in the algebra).
  * `KLRW/Grading/TotalGradingBasis.lean`: only finitely many normal diagrams have a given
    `q`-degree, so an element that is homogeneous for both gradings and lies in `I^N A` for
    a large `N` is zero (`KLRW.exists_forall_eq_zero_of_mem_pow`; the variables must have
    positive degrees).
  * `KLRW/Deformation/Exact.lean`: `KLRW.exists_gauge_eq_of_isRigid`. If `D` and `D'` are in
    addition homogeneous for the total degree (with some shifts `s'` of the summands), there
    is one `H`, graded for both gradings and zero at the origin, with `1 + H` invertible and
    `D' (1 + H) = (1 + H) D`. In the induction over the order the correction is replaced by
    its component of the right total degree; the error then vanishes for a large order, and
    `H` is nilpotent for the same reason.
  * `KLRW/Certificate/DeformationExact.lean`: the same for a certificate with a checked
    witness of rigidity (`RawCertificate.exists_gauge_eq_of_checkRigidity`), and for the
    universal parameters (`RawCertificate.exists_gauge_eq_univParams`). It applies to the
    envelopes in the build with the weights `GeneratorWeights.unit` (tried on one envelope
    of `sl₄ ω₂` and one of `sl₅ ω₁`; not stated as declarations, and the command
    `klrw_rigidity` still states only the version modulo `I^N`).
  * The new hypothesis is on `D` and `D'`: they must be homogeneous for the total degree.
    No Lean check tests it for a concrete correction. A test outside the repository with the
    functions of `scripts/klrw_brane.py` (`stable_envelope`, `correct`, `Multigrading`)
    found no inhomogeneous term for the full multigrading in the corrected differentials of
    16 envelopes (`sl₂ ω₁`, `sl₃ ω₁`, `sl₄ ω₂`, `sl₅ ω₁`; corrections occur in two envelopes
    of `sl₄ ω₂` only, four terms each). Without the hypothesis only the statement modulo
    `I^N` is proved. The converse "the relations are homogeneous only for these degrees of
    the parameters" is explained in a docstring and not formalized.

  **Rigidity by proof at the parameters zero, 2026-12-26.** For the cube of a state the
  witness of rigidity is not needed: rigidity is a theorem, for every graph and every state.

  * `KLRW/Deformation/RigidOfExact.lean`: `KLRW.isRigid_of_isExactBelow`. If for every summand
    `a` of positive homological degree the complex of the maps of right modules from `g_a A`
    to `⊕_b g_b A` (the columns with entries in `g_b A g_a`) is exact one degree below `a`
    (`KLRW.IsExactBelow`), the summands are rigid. The homotopy is built one homological
    degree at a time. The complex need not be a resolution.
  * `KLRW/ZeroParams/Relations.lean`, `PermMorph.lean`: at parameters zero
    (`KLRW.KLRWParams.IsZero`) a bigon is the identity or zero and the braid relation has no
    correction, so the product of two permutation diagrams is the diagram of the composite
    or zero (`KLRW.permMorph_mul_permMorph`, for all pairs of permutations). What needs no
    condition on the parameters is outside this folder: `KLRW/Basis/PermDiagram.lean` (the
    diagrams `KLRW.permMorph` and the basis of the morphisms by permutations with dots at
    the source, `KLRW.permBasis`), `KLRW/Basis/NormalWordCross.lean`,
    `KLRW/Grading/PermDiagram.lean`, `KLRW/Standard/MovePerm.lean` and
    `KLRW/Exactness/DiagonalCube.lean`.
  * `KLRW/ZeroParams/Cube.lean`: the cube of a state `Y` (`KLRW.cubeMatrix`): a vertex for
    every set `T` of black strands, the state in which the strands of `T` have moved to the
    left end of their block; edges are the diagrams that return one strand, with Koszul
    signs. At parameters zero it is a differential on the right module `⊕_T e_{Y_T} A`: it
    squares to zero (`KLRW.cubeMatrix_mul_cubeMatrix`) and is exact below every vertex `T ≠ ∅`
    (`KLRW.isExactBelow_cubeMatrix`): in the bases of permutation diagrams the edges are
    diagonal with entries 0 and 1, and a counting argument finds an entry 1.
  * `KLRW/ZeroParams/CubeRigid.lean`, `DualCube.lean`: `KLRW.isRigid_cubeMatrix`, the same
    for the reflected cube (`KLRW.isRigid_flipMatrix_cubeMatrix`), and the consequence
    `KLRW.exists_gauge_of_map_eq_cubeMatrix` (and `…_flipMatrix_cubeMatrix`): two graded
    differentials over polynomial parameters without constant terms that are the cube at
    the origin are gauge equivalent modulo every power of the ideal of the variables.
  * Not proved: that the stable envelopes of the certificates are these reflected cubes. A
    comparison outside Lean of the sixteen envelopes of the build found equal states and
    edges that are the reflections up to sign and the choice of a reduced word; a second
    one found the same for the six cube certificates of `sl₄ ω₂` (two of them have four
    further terms, at parameters 1). So the cases of the build still use their witnesses.
  * What fails at parameters zero (computed outside Lean, or by hand; none of it was formalized on
    2026-12-26. Since 2026-12-28 the statements about the cup module of `sl₂` are theorems,
    `docs/plan-type-e.md` §9.6: the module is `S[y]/(u y)`, and its complex is a resolution exactly
    when `u` is not a zero divisor). The cube need not be a resolution of a standard module (`sl₂`:
    `H₁ ≠ 0`). The basis theorem for standard modules (`standardBasis`) is false with the ideal as
    defined; in the computed cases (`sl₃ ω₁`, `sl₄ ω₂`, `D₄ ω₁`) the ranks are right for the ideal
    generated by the exits and the dots. The map that binds a strand is not injective, and the cup
    module of `sl₂` has no finite projective resolution. For a parameter that is neither zero nor a
    unit, the cup module of `sl₂` over `k[u]` is `k[u, y]/(u y)`, with the torsion
    `y k[u, y]/(u y)`. The general theorems about resolutions therefore stay at unit parameters:
    the proofs divide by `r`, `t` and `u` (`KLRW/Minuscule/Vanishing.lean`,
    `Minuscule/Presentation.lean`, `FreeStrand/BlockVanishing.lean`,
    `FreeStrand/BindStrandInjective.lean`).

  What this does **not** say:

  * *Existence.* Until 2026-12-29 no statement said that a corrected differential exists.
    For the cubes it is now a theorem, see "Existence for the cubes" below. What stays true:
    Lean has no computable polynomial ring in which the check of a certificate over the
    parameters could be evaluated, so no certificate is checked over polynomial parameters
    (the certificates are checked at parameters all 1 or all 0; the only family over
    polynomial parameters in Lean is `KLRW.SlOmega1.cupComplex`). A sentence of mine to the
    contrary, in the session of 2026-12-28, was wrong.
  * *Exact conjugation without homogeneity.* For differentials that are graded only for
    the `q`-grading, in which the parameters have degree 0, the gauge `1 + H` depends on `N`
    and the statement is modulo `I^N` for every `N`. The equality needs the second grading
    (see "Exact conjugation" above).
  * *The cones.* The statement is for each stable envelope, not for the complex of the cup
    state built from them.
  * *All cases.* Rigidity is proved for the cubes of `KLRW/ZeroParams/` in general, but the
    stable envelopes of a case are identified with them only by computation; in Lean the
    rigidity of an envelope is still checked per case, by compiled evaluation.

  **Existence for the cubes (2026-12-29).** Notation: `D` is the matrix of the cube of a state
  at parameters zero. A graded endomorphism of homological degree `-k` maps every summand to
  summands `k` steps lower. On these, `δ x = D x − (−1)^k x D`, and `H^k` is the cohomology of
  `δ` in the degree `k`. `H¹` contains the obstructions to uniqueness, `H²` those to existence.
  Marks: [Lean] a theorem of the library; [computed] a computation outside Lean; [paper] an
  argument on paper; [guess].

  * [Lean] `H^k = 0` for all `k ≥ 1`, for every graph, every state and every commutative ring
    (`KLRW.exists_eq_commutator_cubeMatrix`, `KLRW/ZeroParams/CubeDeformation.lean`). The case
    `k = 1` is the rigidity above; the case `k = 2` is `KLRW.isUnobstructed_cubeMatrix`. The
    reason: for every vertex `T ≠ ∅` the whole column complex is exact
    (`KLRW.isExactAtDepth_cubeMatrix`), not only its last step. The criterion is
    `KLRW.exists_eq_commutator_of_isExactAtDepth` (`KLRW/Deformation/Unobstructed.lean`), of
    which `KLRW.isRigid_of_isExactBelow` is the case `k = 0` of its statement.
  * [Lean] The abstract step is `TwoSidedIdeal.exists_sub_mem_mul_self_mem`
    (`KLRW/ForMathlib/FilteredObstruction.lean`), the companion of the gauge lemma: if
    `d² ∈ F₁` and the obstruction classes vanish, there is `d'` with `d' − d ∈ F₁` and
    `d'² ∈ F_N`.
  * [Lean] Polynomial parameters without constant terms: for every `N` a graded `D` that is the
    cube at the origin with `D² ≡ 0` modulo `I^N` (`KLRW.exists_mul_self_mem_of_isZero`; in
    general `KLRW.exists_mul_self_mem_of_isUnobstructed`, `KLRW/Deformation/Existence.lean`).
  * [Lean] With the total grading (variables of positive degrees, homogeneous parameters): a
    graded differential, `D² = 0`, homogeneous for the total degree, that is the cube at the
    origin (`KLRW.exists_differential_map_eq_cubeMatrix`), and two such are conjugate
    (`KLRW.exists_gauge_eq_of_map_eq_cubeMatrix`). For the universal parameters these are
    `KLRW.exists_isCorrectedCube` and `KLRW.IsCorrectedCube.isConj`.
  * [Lean] All parameters in any commutative ring: a graded differential that agrees with the
    cube modulo the ideal generated by the parameters
    (`KLRW.exists_differential_sub_cubeMatrix_mem`). If a parameter is a unit this ideal is the
    whole ring, and the statement only says that some graded differential exists.
  * [Lean] The same for the reflected cube, which has the shape of the stable envelopes
    (`KLRW/ZeroParams/DualCubeDeformation.lean`).
  * Not claimed: that the corrected differential is a resolution, at any parameters. Still not
    proved: that the envelopes of the certificates are these cubes.
  * [computed, `scripts/study/endomorphism_cohomology.py envelopes`] `H¹ = H² = 0` at the
    origin for all envelopes of `sl₂ ω₁`, `sl₃ ω₁`, `sl₄ ω₂` and `sl₅ ω₁`, ranks modulo 2, 3
    and 1000003 (the agent's run; I ran `sl₃ ω₁` and `sl₄ ω₂` again, with the same output).
  * [computed, the same script with `cone`; all four run again by me] For the **cones**, the
    complex of the cup state, the groups at the origin are not zero. Ranks of `H⁰, H¹, H²`
    modulo 1000003: 1, 1, 1 for `sl₂ ω₁`; 3, 6, 7 for `sl₃ ω₁`; 4, 12, 21 for `sl₄ ω₁`;
    5, 29, 95 for `sl₄ ω₂`. So neither hypothesis holds for the cones, and the theorems above
    say nothing about them.
  * [computed by a second subagent, a referee, with a program of its own; its four runs
    repeated by me with the same output; the two hand arguments checked by me] **The cones in
    the small cases.**
    - `sl₂ ω₁`: nothing needs a correction. The cone has four components, single crossings with
      coefficients `±1` and no parameters. For coefficients `a, b, c, d` its square is
      `(ab + cd) u y` (`y` a dot), and the signs of the cone give `0`. So the corrected
      differential exists (it is the cone) and is unique, although `H¹` and `H²` have rank 1.
      What `H² ≠ 0` detects is another differential at the origin: with all four coefficients
      `1` the square is `2 u y`, and this differential has no lift, not even modulo `u²`.
    - `sl₃ ω₁` and `sl₄ ω₁`: uniqueness fails at the origin. The cone (24 components for `sl₃`)
      and the direct sum of its envelopes (12 components) are differentials over the polynomial
      ring, homogeneous for the same gradings, with the same value at the origin. They are not
      conjugate by any invertible matrix: at all parameters `1` the ranks of `H⁰, H¹, H²` of
      the endomorphisms are 1, 0, 0 for the cone and 3, 2, 0 for the sum (4, 3, 0 for `sl₄`).
      In `sl₂ ω₁` and `sl₄ ω₂` connecting terms survive at the origin, so this is not a
      statement about all cones.
    - Correction: an earlier version of this item said that for `sl₂` the square of the
      uncorrected cone is a multiple of `u y` that is not a coboundary. That was the claim of
      the subagent, marked as not checked, and it is wrong for the cone.
  * [computed by the referee and repeated by me; that it is the right general statement is a
    guess] **Good base points.** For `sl₂`, `sl₃`, `sl₄` with `ω₁`, set every parameter to `0`
    or `1` (2, 16 and 64 points). At each point the following three hold together or fail
    together: the endomorphisms of the cone have `H⁰, H¹, H²` of ranks 1, 0, 0; at every step
    the maps from the envelope to the cone of the earlier ones have `H⁰, H¹` of ranks 1, 0;
    some maximal minor of the matrix of the coefficients of the edge polynomials is not zero
    (the minors are `u` for `sl₂` and `t₁₂u₂`, `u₁u₂`, `t₂₁u₁` for `sl₃`). There are 1, 8 and
    20 such points. So the origin is a bad base point, unit parameters are good, and they are
    not the only good ones. At a good point the hypotheses of the theorems above hold for the
    cone. The earlier guess in this place was not right: there are no negative powers of the
    parameters for `sl₂ ω₁`, and the maps from an envelope to the earlier cone, modulo
    homotopy, are a free module of rank one already over the polynomial ring; what fails at
    the origin is that its generator becomes `0` there. The follow-on task works from this.

  **The cones around unit parameters (2026-12-29, the follow-on task).** The right base point
  for the complex of a cup state is a point where it resolves the cup module `L`. There the
  cohomology `H^k` of its graded endomorphisms is the part of internal degree 0 of
  `Ext^k(L, L)`, and `L` sits in internal degree 0.

  * [Lean] For a minuscule state `X` and unit parameters, every homogeneous element of `e_X A`
    of a degree other than 0 lies in `A f A`
    (`KLRW.KLRWObject.IsMinuscule.isCupModuleInDegreeZero`,
    `KLRW/Minuscule/CupModuleDegree.lean`).
  * [Lean] Let `T` be a graded complex that resolves the cup module of such a state, with one
    summand `a₀` of degree 0. If no summand of homological degree `k + 1` has the shift of
    `a₀`, then `H^{k+1} = 0` (`KLRW.exists_eq_commutator_dMatrix`,
    `KLRW/Deformation/CupComplex.lean`; the cases `k = 0, 1` are `KLRW.isRigid_dMatrix` and
    `KLRW.isUnobstructed_dMatrix`). The criterion of `Unobstructed.lean` was weakened for
    this: it now needs the exactness of the columns only for homogeneous families
    (`KLRW.IsGradedExactAtDepth`; the old statement
    `KLRW.exists_eq_commutator_of_isExactAtDepth` is unchanged and follows).
  * [Lean] Hence, for parameters `θ` in a polynomial ring with the value `θ₀` at `x = 0`: for
    every `N` the differential extends to a graded matrix with `D² ≡ 0` modulo `(x)^N`
    (`KLRW.exists_deformation_dMatrix`), and two graded differentials with the value of `T` at
    `x = 0` are conjugate modulo `(x)^N` by some `1 + H` with `H(0) = 0`
    (`KLRW.exists_gauge_dMatrix`, `KLRW/Deformation/CupComplexDeformation.lean`). This is
    formal in the variables, order by order; it says nothing about points far from `θ₀`.
  * [Lean] Cases: the complex of `sl_{n+2}` with `ω₁` for every `n` and every commutative ring
    (`KLRW/SlOmega1/Deformation.lean`, which also proves that its cup object is minuscule);
    every graded iterated cone over named states (`KLRW/Deformation/NamedCone.lean`); every
    certificate of a cone of cubes that passes `checkCone` and the test of the shifts
    `checkConeShift` (`KLRW/Certificate/ConeDeformation.lean`); and the cone of the six cubes
    of `sl₄ ω₂` at the parameters 1 over `ℤ`
    (`KLRW/Certificate/Cases/Sl4Omega2ConeDeformation.lean`; its five statements depend on the
    compiled evaluations `check_cert`, `check_cone` and `check_shift`).
  * [Lean] The uniqueness of a cone itself, as a statement about rings with idempotents: two
    iterated cones with conjugate blocks are conjugate if all connecting maps generate the
    closed maps modulo homotopy and those of the first cone are free
    (`KLRW.exists_isGauge_of_forall_isConnectingGenerator`, `KLRW/ForMathlib/IteratedCone.lean`).
    Its hypotheses are not proved in Lean for any cone of cubes.
  * [computed by the agent, `cone_hom.py` in its scratch folder; the five steps of `sl₄ ω₂`
    run again by me with the same output] With polynomial coefficients, the maps from a cube
    to the cone of the earlier ones have cohomology of ranks 0, 1, 0 in the degrees -1, 0, 1,
    at all 14 recorded steps (`sl₃`, `sl₄`, `sl₅` with `ω₁`, and `sl₄ ω₂`).
  * [computed by the agent, `strata.py`; all 64 points of `sl₃ ω₁` and six points of `sl₄ ω₂`
    run again by me with the same output] Points with parameters in `{0, 1}`. For `sl₃ ω₁`,
    32 of the 64 points have `H⁰, H¹, H²` of ranks 1, 0, 0; the two parameters `r` do not
    matter. For `sl₄ ω₂`, 17 points were run: the five where `r₂`, `t₁₂`, `t₃₂`, `u₂` are all
    1 give 1, 0, 0, and the twelve where one of the four is 0 give other ranks (for instance
    2, 1, 0 for `r₂ = 0`, and 1, 1, 1 for `t₁₂ = 0` and for `t₃₂ = 0`). [guess] For
    `sl₄ ω₂` a point is good exactly if `r₂ t₁₂ t₃₂ u₂ ≠ 0`.
  * Not proved: that the cone of cubes of an arbitrary case is graded (it is for the
    certificates); which points with some parameters zero are good; the freeness of the
    connecting maps; the case `D₄ ω₁`, where only the test of the shifts is missing.

**Also on 2026-12-21:** the archives of `data/` can be checked again by a script and a
workflow (`data/README.md`, "Checking an archive again"), and a study of type `E` is in
`docs/plan-type-e.md`.

## 10. Review of the Lean code (2026-12-17)

Six reviewers (subagents, read-only; later six more, for the commands, the base change, the
generator, the command from type and weight, and the documents: see the paragraphs below)
went through the Lean code of this branch, about 17 000 lines, with three questions: are the
proofs short and the names meaningful; does anything duplicate Mathlib or Tau Ceti; are the
layers of abstraction right. Each measured the lengths of
all proofs with a script. Their findings were then applied by other agents, one area at a time,
each with a full build. (Tau Ceti targets a newer Lean and is not a dependency; it was searched
for overlaps only.)

| area | lines | lemmas | proofs of ≤ 5 lines | over 30 lines |
|---|---|---|---|---|
| `KLRW/Straightening/` | 3 200 | 249 | 82% | 0 |
| certificate core, `KLRW/Exactness/` (modules, cokernel) | 3 100 | 201 | 88% | 0 |
| witnesses: `Homotopy*`, `Koszul*`, `StateReduction` | 3 500 | 211 | 67% | 0 |
| `KLRW/PolynomialRep/`, `KLRW/Basis/` | 4 200 | 300 | 69% | 0 |
| `KLRW/Grading/`, base change, flip | 2 000 | 162 | 87% | 3 |
| commands and JSON readers | 900 | (meta code) | | |

(The numbers are from before the fixes; AGENTS.md asks for at least half of the proofs at 5 lines
or fewer and almost none over 30.)

**Applied.**

* *Grading, base change.* The base change of a free algebra is stated generally
  (`FreeAlgebra.map` and eight lemmas, in the namespace of Mathlib's `FreeAlgebra`); base change
  is a graded homomorphism (`KLRWAlg.baseChangeGraded`); the hypothesis that the relations are
  homogeneous has a name (`FreeAlgebra.IsHomogeneousRelPair`); the three proofs over 30 lines
  are split.
* *Polynomial representation, basis.* `polyRep` is defined with Mathlib's `RingCon.liftₐ`; six
  lemmas about `MvPolynomial.rename` and swaps were Mathlib facts and are gone; general facts
  about polynomials moved to the namespace `MvPolynomial`; the pieces of the filtration in the
  spanning proof have a name (`normalSpan`); linear independence is stated with Mathlib's
  `LinearIndependent` over the polynomial ring; duplicated arguments about normal words are
  lemmas in `Basis/NormalWord.lean`.
* *Certificate core.* The hypothesis "the complexes of morphisms are exact" was written out in
  12 statements; they now use `IdempotentSumComplex.IsExactInDegree`. A duplicate lemma and an
  unused constructor are gone; two exactness proofs use Mathlib's lemmas; the raw violation
  tests have a file of their own (`Certificate/Violated.lean`); `projectiveResolutionAt` no
  longer transports data along an equality of objects; the four longest proofs are split.
  Earlier the same night: `KLRWParams.one`, `RawCertificate.toChainComplexOver` and
  `RawCertificate.HasWitnessesAtStates` (first named `IsExactAtStates`) replaced code that every
  case file repeated.
* *Straightening.* `RawWord.interp` is defined with `KLRWObject.ofList` instead of a choice;
  the statement that a raw combination names a combination of words has a name (`RawNames`,
  `RawWordRule`), which shortens 19 statements; the case split "the state is the state of an
  object, or it is not valid" is one lemma, used in 6 proofs; 15 unused lemmas and two general
  lemmas about lists are gone; all non-terminal `simp`s are squeezed.
* *Witnesses (homotopies, Koszul comparison).* A block of 5 lines that occurred in three proofs
  is a definition with a lemma (`dotlessIndex`, `homBasis_eq_homPrecomp_dotlessIndex`); the two
  entry loops of the checks share one soundness lemma; hand-made liftings of lists use the
  `lift` tactic; `checkBasisTerm` has an `iff` lemma; the soundness theorem of a homotopy
  is stated for an object with the given state.
* *Commands and readers.* No way was found for a wrong data file to give a false theorem. The
  main finding was about the statement: a term of type `ProjectiveResolution M` says little,
  because every module has one. The commands now prove `exists_projectiveResolution`: the
  complex of the certificate is the complex of a projective resolution. Also: the syntax that
  the commands generate from the type of `check_cert` is tested to elaborate to the same term;
  the kernel or compiled evaluation is chosen when the command runs, and the docstring says
  which; strands out of range in the data are an error; the witness files are parsed once;
  three hand-written JSON readers were instances of core Lean; the solver writes into a
  temporary folder, its files are moved in when it has finished, and it is stopped when the
  elaboration is interrupted.

**Second review of the commands.** After `klrw_resolve` and `klrw_case?` were written, a seventh
reviewer read the commands again, with one question first: can anything a command reads (an
export, a witness file, the output of the solver) lead to a false theorem? It found no way:
every generated statement is about the certificate that Lean read, and each is proved by
evaluating a check. Two findings concerned `klrw_case?`, which proves nothing but prints text to
paste: the name of the case in the export went into the suggested text unchecked (now only
letters, digits and `_` are accepted), and the suggested docstring said more than the commands
check (reworded). Also applied: the solver is waited for after it is stopped; a temporary
folder that cannot be removed is not an error; an export with no red strands gives valid text.
Not applied: see "Deferred" below.

**Review of the base change.** An eighth reviewer read the work of §9.4 (830 new lines), first
for the statements. It found no way in which they claim more than is proved or are vacuous: the
module is `A_T e_X / A_T f A_T e_X` for the parameters `θ.map f` (all three families are
mapped); the complex is the base change of the whole complex; the hypotheses are satisfiable
(the theorem is instantiated at `Int.castRingHom (ZMod 2)`, at the identity and at the zero
ring, where it is true and trivial); a homomorphism that is not injective is covered, because
the basis theorem has no hypothesis on the ring; the general theorems use the three standard
axioms only. Of the 45 new or changed proofs, 30 have at most 5 lines and none more than 30.
Mathlib has no lemma for extending linear maps along a semilinear map of bases, and no
semilinear functors, so nothing is duplicated (Tau Ceti has the dual construction,
`Module.Basis.semilinearMap`). Applied: a predicate for "a contracting homotopy, or a
comparison at a state that is not violated" (`KLRW.HasExactnessWitness`, which was written out
three times), with the structure renamed to `HasWitnessesAtStates`; an argument that two proofs
shared is a lemma (`exists_homD_eq_of_homD_eq`) and an unused theorem is gone; three general
facts moved out of the certificate file (`KLRWAlg.baseChange_violatedIdem`,
`baseChange_conormalBasis`, and `TwoSidedIdeal.apply_mem_span_image_of_mem_span`, which Mathlib
does not have); the docstrings no longer use `f` for both the ring homomorphism and the
violated idempotent. Not applied: a general semilinear `MvPolynomial.map`; another name for
`KLRW.IsExactAt`, which is specific to KLRW (it mentions violated objects) but sounds general.

**Review of the generator.** A ninth reviewer read `scripts/klrw_complex.py`, the command
`klrw_complex`, the four new case files and their documentation (§9.6), read-only. It
regenerated the four complexes byte for byte and compared every number in the docstrings, the
blueprint and the plan with the data files: all agree. It found nothing false in the
mathematics of the script (no negative degrees, morphisms of degree 0, one state for each
class, the two degree splits in the ideal), and these points, all applied: the basis of `P_1`
is a basis of the lattice that the products span, not of "integer solutions"; the theorem of
the blueprint and the plan said "the linear strand is a resolution", while Lean proves this of
the complex in the file, and that the file is the linear strand is a property of the script;
"Koszul" is not defined over `ℤ` (now "has a linear resolution"); the script now checks its
input and gives its errors as messages, not as failed assertions; and `klrw_complex` now
refuses an existing file that is the complex of another case or state. It confirmed that the
shared script runner leaves the behaviour of `klrw_resolve` as it was.

**Second review of the generator.** A tenth reviewer read the extension of
`scripts/klrw_complex.py` to colours that occur twice, with its documentation, read-only. It
checked the three points the method rests on and found them right: the polynomials in the
two dots of a pair are free over the symmetric ones with basis `1, x_k`, and the idempotents
commute with what they should, so the products that the script forms span the lattices
`g_Y A_d g_Z` over `ℤ`; the shifts are consistent (it verified at `W1 V1 V2 V1 W1` that
`A e_(i s i)` is the sum of the two candidates, with products of morphisms of degrees `+1`
and `-1` giving the two idempotents, for a black `s` and for a red one); and the tests for
"only multiples of the identity" and for isomorphic candidates are sound. It ran every state
of 9 sets of strands with a repeated colour: no crash, every complex that is written passes
the reference check, and the output is the same in two runs. It reproduced the complex of
`sl₄ ω₂` byte for byte and compared the summands of all three cases with the exports, by
degree and number of pairs jointly. Its findings were about the texts, and all are applied:
the definition of a free crossing did not exclude two strands of the same colour; "the
result is a resolution if …" claimed more than is known (now "one expects … none of this is
proved", with the degrees counted with the shifts); the scope ("every colour at most twice")
did not say that the script stops at states it cannot treat, such as states with a pair;
"the minimal resolution has summands of this kind" was not proved; the blueprint said
"numbers of the complex" where only the numbers of summands agree with the export. Two small
fixes in the script: an empty state and a missing output folder give messages, not
tracebacks.

**Review of the command from type and weight.** An eleventh reviewer read `klrw_cup_case` and
`klrw_cup_case?` (§9.1), read-only. It confirmed the mathematics of the cup state (the path
for every `A_n` and `D_n`, the duals of the spin weights, the bound on the number of steps,
and that all pairings on the path are `1` exactly for minuscule weights), that a name cannot
put text into the generated Lean code or into the arguments of a script, and that running
generated commands by parsing their text is what Lean core itself does for code in
docstrings. Its findings are applied: an empty folder name made the paths absolute (now an
error, also in `klrw_resolve`; absolute names and `..` are refused as well); a failing
generated command did not stop the following ones, so that the solver could start on a file
that had failed its check (now the command stops at the first error, and it elaborates the
generated commands with `Elab.async false`, because the error of a failed check is otherwise
reported only later: tested with a complex in which one coefficient is wrong, where the
check now fails and the solver is not started); the statement of the
theorems is no longer in the file and comes from code that nothing checks (now said in the
docstrings, and `Sl2Omega1.lean` states its structure and state again, with `example … :=
rfl`); `D_n` for `n < 4` and very large ranks were accepted (now `n ≥ 4` and rank at most 30);
the adjacency of the diagrams was written twice (now it is evaluated from the Lean diagrams);
a parse error lost the message of the parser. Testing the second point turned up a bug in the
script: for `sl₆ ω₃`, where a colour occurs three times, it listed all 831600
arrangements of the strands before it looked at the colours, and was stopped by the system
for lack of memory after a minute. The two tests on the state now come first, and a state
whose strands have more than 50000 arrangements is refused (8 strands have at most 20160).

**A check of the documents against the repository.** A twelfth reviewer compared the plan,
`data/README.md`, the README, `formalization.yaml`, the two blueprint chapters and the module
docstrings with the repository, read-only. It found no reference to a file, a declaration, an
option or a label that does not exist, and it recomputed every hash, size and count that the
documents state (summands, components, base states, reductions, files in the archives,
modules that use `native_decide`): all agree. It found sentences that the last additions had
made stale or that claimed too much, and these are corrected: places that still described a
case as two commands or the cup state as not computed, the exports as "the input of
everything", a count of double crossings that was a count of single words, "5 MB" for 2.2 MB
of exports, the explanation of a difference of two timings that were not measured under the
same conditions, "the linear strand" inside the statement of a theorem (it is not checked),
"the cup module has this resolution" (the theorem is about `A e_X / A f A e_X`), and the
`sorry` counts of `formalization.yaml` (§7.1, item 9).

**Overlap with Tau Ceti.** Tau Ceti targets Lean 4.37 and cannot be imported here, so nothing
was replaced; this is what the reviewers found by reading it, for your decision. The paths are
in the Tau Ceti repository, and the comparisons were made by reading, not by compiling.

* *Large: the polynomial representation and the basis theorem.* Tau Ceti has quiver Hecke (KLR)
  algebras *without red strands*, with most of what `KLRW/PolynomialRep/` and `KLRW/Basis/`
  prove, in more generality:
  `RingTheory/MvPolynomial/Demazure/Basic.lean` (`TauCeti.demazure`: the divided differences,
  lemma for lemma the 39 lemmas of `PolynomialRep/DividedDifference.lean`);
  `RingTheory/MvPolynomial/IndependentRenaming.lean` (independence of the renamings over every
  commutative ring, where `Expansion.lean` needs a domain);
  `RepresentationTheory/KLR/Polynomial/` (the polynomial representation and the independence
  of the crossing words, for every choice of reduced words);
  `GroupTheory/Perm/Coxeter.lean`, `GroupTheory/Coxeter/Matsumoto.lean` and `KLR/Spanning.lean`
  (the Coxeter system of the symmetric group, Matsumoto's theorem, spanning by straightening in
  a filtered module); `KLR/BaseChange.lean` (the base change isomorphism, where this project
  has the comparison map one way). What Tau Ceti does not have is the red strands, the
  objects, and the normal words of this project. If Tau Ceti becomes a dependency, the
  KLRW-specific layer could be rebuilt on it, and about 4000 lines here would shrink to the
  red-strand part; within Mathlib alone the present development is not a duplicate.
* *Koszul complex.* `RingTheory/KoszulComplex/` (4200 lines) has the Koszul complex on exterior
  powers and its exactness for the variables of a polynomial ring
  (`TauCeti.koszulComplex.exactAt_X`), which is the content of `MvPolynomial.exists_koszulD_eq`
  in `KLRW/Exactness/Koszul.lean`. The project's form (indexed by finite sets, with an explicit
  contraction, 300 lines) is what the comparison check uses.
* *Homological algebra.* `quasiIso_toSingle₀Equiv_symm`
  (`Algebra/Homology/ChainComplex/Exact.lean`) is the general lemma behind the quasi-isomorphism
  of `leftProjectiveResolution`; `HomologicalComplex.acyclic_of_isSeparating` is the abstract
  form of "exact if all complexes of morphisms from the generators are exact";
  `TauCeti.ModCat.karoubiMatEquivProj` is the equivalence between `Karoubi (Mat_ C)` and
  finitely generated projective modules, the missing link between the two models of the
  complex (below).
* *Nothing* in Tau Ceti overlaps with the rewriting engine, the certificates or the witnesses.

**Deferred, with the reason.**

* *A folder for general mathematics.* `IdempotentSumComplex`, `HomFrom`, the Koszul complex of
  a polynomial ring, `ProjectiveResolution.ofIso`, and some lemmas about lists are not about
  KLRW algebras and are candidates for Mathlib. Moving them is a decision about the layout of
  the library, which is yours.
* *The team's base files.* Several findings want lemmas next to the definitions in
  `KLRW/KLRWObjects.lean`, `KLRWCategory.lean` and `KLRWAlgebra.lean` (for example
  `StrandColor.ne_red_iff`, `KLRWCat.sum_val`, a derived `Hashable` instance). These files are
  being refactored on `L_lambda`, so nothing was moved into them.
* *Definitions that the checks evaluate.* `swapAdj` is Batteries' `List.swap`, `toOps?` is
  `List.mapM`, `runGens` is `List.foldrM`, and two loops of the checks are the same function.
  Changing them changes what the kernel and the compiler run on 150 MB of data, so they were
  left alone; the lemmas about them were cleaned up.
  Since `5bae3c3` of 2026-12-28 the two row checks collect their two-step paths with one
  function (§13.5); `swapAdj`, `toOps?` and `runGens` are as they were.
* *Two models of the complex.* The complex in `Karoubi (Mat_ C)` and the complex of left
  modules are not related by a theorem (the functor `X ↦ A e_X` extended to the Karoubi
  envelope). This is an addition of size M, not a cleanup.
* *Names.* The pairs `toIdempotentSumComplex` / `toIdempotentSumComplexOfCheck` (and
  `toChainComplex` / `toChainComplexOfCheck`) should be one function each; this changes the
  statements of most soundness lemmas. (The other finding about names, Boolean tests in
  UpperCamelCase, is applied: §7.1.)
* *Smaller ones.* One lemma of the engine (`klrwRel_mk'_smul`) has a more general form that
  two other files would have to follow. (The two other items of this list were applied in
  the review of 2026-12-26: the first part of `Straightening/Interpretation.lean` is
  `Straightening/RawObject.lean` now, and the three proofs that the interpretation is linear
  share `RawElt.interp_mem`.)
* *Error messages.* A data file that parses as JSON but has the wrong shape is reported as
  "`native_decide` evaluated the proposition to false", not with the reader's message.
* Three structural suggestions in the basis proof (a structure for the cycle expansion, named
  projections for the index set of the basis, a general base change lemma for coordinates).
* *Commands, from the second review.* If Lean itself is killed while `klrw_resolve` runs the
  solver, the solver keeps running (it would have to watch its standard input). `klrw_case?`
  has no test of its printed text (`#guard_msgs`). The two readers of strand names (in
  `Export.lean` and `CaseText.lean`) should be one; two summands with the
  same id in an export are read without a warning (the check decides); the names that the
  commands generate (`cert`, `check_cert`, ...) are resolved in the current namespace, so a
  case belongs in a namespace of its own, as `klrw_case?` suggests.

The reports are not in the repository; their findings are summarized here.

## 11. Review of the Lean code of 2026-12-18

Two more reviewers (subagents, each in a worktree of its own, with a full build after its
changes) went through the code written on 2026-12-18 with the same three questions:
`KLRW/Basis/` (4 500 lines; the basis for other reduced words, the block form and
`BlockSpan.lean` are new), and the family witnesses and the homotopy modulo the dots in
`KLRW/Certificate/` (six files, 2 400 lines). One proof is over 30 lines after the changes
(below).

**Applied.**

* *Basis.* `IsBlockWord` is `CrossingsIn` (an `abbrev`); `shuffleMorph_mem_klrwHom` had a
  hypothesis that it did not use; two lemmas about permutations that fix the positions from
  `m` on replace four copies (`Equiv.Perm.val_apply_lt_of_forall_le`,
  `Equiv.Perm.inv_apply_eq_self_of_forall_le`); the braid step of `CrossNormalWord.lean` is
  shared; that a reduced word is crossable follows from its inversions in `ReducedBasis.lean`;
  long proofs in `BlockFactor.lean`, `BlockIndex.lean` and `LehmerCode.lean` are split.
* *Certificates.* Six lemmas about lists that are not about KLRW algebras are in the namespace
  `List` (`List.Pairwise.sublist_range`, `List.drop_range`, `List.getD_ofFn`, ...); the long
  proofs of `FamilySoundness.lean` are split into named steps (`interp_shuffleWord`,
  `familyImage_eq_of_entry?`, `familyHomotopy_identity_single_of_entry`, ...), and the
  extension from the shuffles uses `KLRW.linearMap_apply_eq_of_mem_span`; the lemmas about
  vectors modulo the dots are in the namespace `RawVec`; the docstrings number the tests as
  the check does, and
  the blueprint's definition of "zero modulo the dots" allows terms with coefficient zero, as
  `RawVec.isZeroModDots` does.
* *Afterwards.* `RawFamilyWitness.states` listed a state once for every ordering of equal
  strands in a block; it now lists each state once (`rearrangements`, `blockPermutations` in
  `FamilyStates.lean`).

**Not applied, with the reason.**

* *The team's base files, again.* `adjSwap_inv` and `adjSwap_mul_self` belong in
  `KLRWStrandGens.lean`, and the `swapAdj` lemmas are general facts that sit in
  `KLRW/Certificate/`. They wait for the refactoring on `L_lambda`.
  (`strandGenSeqDegree_map_dot` and `idemMorph_mul_mul_idemMorph_mem_grading`, named here
  before, are in `KLRW/Grading/` since `2f7f4fd`.)
* *A special case with a public name.* `weightProj` and `mem_span_inter_of_mem_weightSpan`
  (`KLRW/Certificate/HomFromWeight.lean`) are the case of `Submodule.mem_span_of_mem_graded`
  (`KLRW/ForMathlib/GradedBasis.lean`) for a set of indices and the grading
  `Submodule.shiftedPi`; kept because the names are public.
* *Mathlib.* `cyclePerm` is `Fin.cycleIcc` up to its indexing; the lemmas about it here are
  stated for the indexing of the basis theorem. Not replaced: every use would change.
* *Tau Ceti.* It has the Coxeter system of the symmetric group (`permCoxeterSystem`), the
  inversions of a permutation as a `Finset`, and parabolic subgroups with their minimal coset
  representatives. These are `wordPerm`, `inversions` and the factorization
  `exists_blocks_mul` of this project. Tau Ceti is not a dependency (§10), so nothing was
  replaced; this is the part of the block form that would shrink most on top of it.
* *A predicate for the shuffles.* The hypothesis "`σ⁻¹` is increasing on each block" is written
  out in about ten statements of `KLRW/Basis/`. A named predicate would shorten them; it
  changes the statements that `FamilySoundness.lean` uses, so it is left for a quiet moment.
* *Data structures of the check.* `RawFamilyWitness.entry?` is a linear search in the list of
  entries (a hash map would do, the soundness proof needs only `entry?_spec`);
  `RawFamilyEntry` has two type parameters that it does not use; `checkFamilyTerm` accepts a
  crossing of two red strands inside a block (harmless: such a term is zero in the algebra and
  the proof does not need the exclusion).
* *Error messages.* `familiesOfString` and `witnessesOfString` return the empty list for a
  file of the wrong shape, so the failure is reported by the test that all states are covered
  and not with the reader's message (the limitation of §10, in the new readers too). (Since
  2026-12-19 the commands report a file that is not JSON or lacks the list of its data, for
  example a file of the wrong kind, by its name: `checkDataField` in
  `KLRW/Certificate/CommandSyntax.lean`. Since `3b16871` a command also runs the reader with
  error messages first (`checkReader`, over `ℤ` and `ℚ`), so a fault inside an entry is an
  error that names the file.)
* *Smaller ones.* Settled in the review of 2026-12-26: the `have`s of more than three lines
  in `HomotopyModDotsSoundness.lean` (its general parts are now `DotsSpan.lean` and
  `HomFromWeight.lean`), and the docstring of `BlockSpan.lean` that said "in exactly one
  way" for a statement that is two theorems.

## 12. Review of the Lean code of 2026-12-19

The code of 2026-12-19 is the straightening without a bound on its steps: its termination
(`Termination.lean`), the shape of its normal forms (`NormalForm.lean`), that no step of a plan
fails (`Progress.lean`), that the normal forms are a basis and the test for zero is complete
(`Completeness.lean`), the straightening with tables (`StepTable.lean`), and the check of a family
by source state (`KLRW/Certificate/Family.lean`). Two passes by subagents, each in a worktree with
a full build after its changes, and a full build and the checks of the axioms here afterwards.

**A pass for the form of the proofs.** Every `have` of more than three lines became shorter or a
lemma, and `straightenLT_of_mem_applySteps_plan` (34 lines) is split by the case of the planner.
The longest proof of these files is now `LocalRule.runGens_of_rhs` (28 lines, one case analysis
over the rules).

**An independent review** (a reviewer that had not seen the code, read-only, with every claim
of a duplicate checked by compiling) found nothing that concerns soundness, and 14 points about
duplication and layers. Applied:

* *General lemmas on lists.* Eleven lemmas that are not about KLRW algebras were stated for
  lists of raw generators or sat in files of the certificates. They are stated for any type, have
  names in the namespace `List`, and are in one file, `KLRW/ForMathlib/List.lean`. None is in
  Mathlib (searched with `exact?`); two became one line with Mathlib's lemmas.
* *Lemmas next to their definitions.* More than thirty lemmas on `swapAdj`, `isRedAt`,
  `RawGen.apply`, `endState` and `runGens` had been proved in the first file that needed them;
  they are in `SwapAdj.lean`, `RawState.lean` and `RawWord.lean` now, with their namespaces.
  The lemmas on `addTerm` and `addTerms` are with these definitions, and three lemmas on
  reduced words are in `KLRW/Basis/`.
* *The planner, described once.* `Termination.lean` and `Progress.lean` each characterised what
  `findRed`, `findDotBack` and `findCross` find, by an induction of its own. The strong forms are
  in `Planner.lean`, and the weak forms of `findDotBack` and `findCross` follow from them in a few
  lines. (`findRed_eq_some` keeps its induction: the strong form needs the red positions of the
  word, which the weak one does not assume.)
* *Smaller ones.* `swapAdj_add` replaces a copy of itself; four special cases that saved typing
  in one proof are gone; `Hashable RawGen` is derived (the family check is as fast as before:
  86 to 88 s for a sample that took 79 to 88 s); `RawWord.ext` comes from `@[ext]`; `addTerm`
  and `addTerms` need an addition only; two lemmas are renamed after Mathlib's conventions.

**Not applied.** `runGens` is `List.foldrM` of one step, and two of its lemmas are then lemmas
of `foldrM`: the definition is used everywhere, so it was left. The checks at single states keep
their own table of straightened words (a hash map with a lemma about it, `straightAt` in
`KLRW/Certificate/Homotopy.lean`), next to `NormalTable`, which carries its invariant; one
mechanism would do for both. Nothing in Tau Ceti matched these lemmas.

## 13. Review of the whole branch (2026-12-26)

A review of everything this work added to the repository: 92 708 lines in 101 sections of about
900 lines (Lean by folder, scripts, the Rust crate, blueprint, documents), one reviewer per
section, who had not seen the code, and a lead reviewer who checked every finding, applied what
could be applied without changing a name or a statement, and gave each section's changes back
to its reviewer. Eight further sections cover the files that were written during the review
(§13.3).

### 13.1 Findings

1103 findings: 25 rated as bugs, 226 major, 631 minor, 221 nits.

* **No finding concerns the soundness of the Lean code.** The reviewers read each Boolean check
  against its soundness theorem; no theorem states more than its checks give.
* *Of the 25 rated as bugs, in Lean:* the reader of an export did not compare the field
  `"right_state"` of a term with the summands, so that a file whose terms do not fit was read
  as other elements. It affects no theorem (a theorem is about the data that was read) and no
  file in `data/`; the reader now refuses such a file (`checkExportEltStates`).
* *In the documents:* one sentence of the blueprint lacked a hypothesis that the Lean theorem
  has, and `formalization.yaml` omitted two modules from its list of the modules that use
  `native_decide` and had a stray sentence that contradicted the text above it. Corrected.
* *In the scripts and the Rust crate* (20 of the 25): `klrw_brane.py` used the changed
  components where a correction step needed the old differential; four scripts ended with
  exit status `0` after a failure; the reference check drew the cone of types `D` and `E` with
  the diagram of type `A`; `klrw_check_archive.py` left files behind when unpacking failed.
  These are fixed and tested on small cases. Seven more are confirmed and are being fixed: a
  missing factorization ends the family solver with exit status `0`, `--modules-only` can
  delete data, `reductions.json` is written before the data is complete, a dead worker
  process hangs the pool, and three smaller ones. None of them can make Lean accept a false
  statement: the scripts are not trusted, and Lean checks what they write.
* *Left and right.* The docstrings of `KLRW/Deformation/` called the matrices of endomorphisms
  endomorphisms of a left module; with the product of the algebra they act on the right
  module `⊕ₐ g_a A`. The statements were right and the text is corrected.

### 13.2 What was done with them

| Decision | Findings |
| --- | --- |
| applied (279 as proposed, 33 in another way, 22 the docstring part, 2 earlier) | 336 |
| recommendation, open | 673 |
| would change a name, a statement or a folder that archives use | 81 |
| superseded or rejected | 13 |

The applied part is one commit (`2e39423`): 192 files, 169 of them Lean, in 134 of which only
comments and docstrings change. It was verified by a full build and by comparing all 7395
public declarations of `KLRW` before and after: none removed, one statement changed (the order
of the implicit arguments of `RawElt.interp_one_nil`, which moved to the file of `interp`), and
four bodies of definitions changed (the reader above and the docstrings that two commands give
to the declarations they generate). In the second look the reviewers objected to 37 of the
changes, in 26 sections; all 37 were corrected as they wrote.

The 673 open recommendations are mostly of four kinds: files of more than 500 lines to split
(the old module then re-exports the parts), proofs of more than 30 lines with a proposed
lemma, arguments that exist twice, and lemmas that sit in the first file that needed them.
They are being applied area by area, each change with a module build, a full build here, the
comparison of declarations, and a second look by a reviewer.

The 81 findings that need a decision are about names and layout: `KLRW/Certificate/` holds
four kinds of files (checkers, soundness proofs, commands, cases); general mathematics
(`IdempotentSumComplex`, the Koszul complex, graded endomorphisms) is outside `ForMathlib`;
some public names do not follow Mathlib's conventions. Changing them breaks the archives in
`data/`, which import modules and declarations by name, unless the archives are rebuilt.

### 13.3 The files written during the review

The uniqueness of corrections with exact conjugation, the cubes at parameters zero, and the
row test by insertion were reviewed in the same way (sections XA to XD, 16 + 5 files): no bug.
One long proof is gone: the induction over a normal word in `KLRW/Basis/CrossNormalWord.lean`
repeated the one that `IsNormalWord.exists_rel_cross` states for an abstract relation; it is
now an instance of that lemma for the congruence `CrossCongr` (`918c22b`).

### 13.4 The open recommendations, area by area (from 2026-12-26)

*How.* One agent per area gets the open findings of its sections and a work tree with a build
folder of its own. Its rules: no public name, statement or module that existed before is
changed or removed (a file is split only if the old module re-exports the parts), the bodies
of the compiled checks stay as they are, and nothing is committed. Each patch is then checked
here: the header, the line lengths and the `have`s of the changed files; a full build; the
comparison of all public declarations of `KLRW`, their statements and their axioms, before and
after; the names of the blueprint. Then a reviewer per section reads the diff next to the
findings and answers "ok" or "not ok" for each; what is not ok is corrected, and the reviewer
confirms the corrections.

*Done.*

| Area | Recommendations | Commits |
| --- | --- | --- |
| Python scripts (12 sections) | 145 | `7b4d108`, `18235c8`, `1b1a279`, `2e3f3d0`, `cd690fc`, `332e696`, `c0ab1fa`, `58f8de9`, `025b9cc`, `3e7b600`, `ffbc728`, `bbbd6bb`, `8df2138` |
| Scripts that write Lean cases (section X3) | 14 | `c3b97a5` |
| Blueprint, chapters 7 to 9 | 32 | `36d3af7` |
| Lean: `Basis/`, `Minuscule/`, `FreeStrand/` (first four sections) | 111 | `6f27e12`, `3b9895a`, `b00456d` |
| Documents | 10 | settled by `6baa7d3`, `2adb295`, `17ec7f4`, `4f2cfc1` |
| Compiled generator `scripts/klrw_gen` (6 sections) | 60 | `6f995a1`, `c53c8e2` |
| Lean: `Straightening/` (7 sections) | 26 | `84e38d4`, `742e797` |
| Lean: `Exactness/`, `SlOmega1/` (9 sections) | 49 | `84e38d4`, `742e797` |
| Lean: `Standard/` (9 sections) | 60 | `84e38d4`, `742e797` |
| Lean: `Certificate/`, cubes, cones, families, retracts (8 sections) | 26 | `84e38d4`, `6d50f7c` |
| Lean: the rest of `FreeStrand/` (3 sections) | 23 | `742e797`, `e910f2d` |
| Lean: `Certificate/`, base checks and homotopies (7 sections) | 27 | `742e797`, `e910f2d` |

These are 583 of the 673. The commits of the fourth row also hold the findings on the row
test by insertion (sections XD1 to XD3 of 13.3), which are not among the 673.

For the Lean areas the second look had 212 answers in 20 sections: 198 "ok" and 14 "not ok",
none of them about correctness (a lemma in the wrong file, a proof still written twice, a
docstring). The corrections (`3b9895a`) cover 85 items; with them five files moved to the
folder of their topic (`Basis/IdemQuotient.lean`, `Basis/BlockHom.lean`,
`Basis/Permutation.lean`, `Standard/CycleShuffle.lean`, `Straightening/SingleMoves.lean`; all
five were new in `6f27e12`, so no archive names them). Before and after `3b9895a` the library
has 7540 and 7541 public declarations: one gone and two new, two with another order of
arguments, 67 in another module, no definition with another value, and the same axioms for
every declaration. The reviewers confirmed 82 of the 83 corrections they were asked about;
the last one and five of their seven new remarks are in `b00456d` (the other two do not
compile, or would change the order of implicit arguments).

For the compiled generator the second look had 66 answers, all "ok", and eleven remarks,
of which ten are applied (`c53c8e2`; its message says nine); the reviewer confirmed all
twelve points asked.

For the four Lean areas of `84e38d4` the second look had 323 answers in 33 sections: 293 "ok"
and 30 "not ok" (`Straightening/` 4, `Exactness/` 7, `SlOmega1/` 2, `Standard/` 13,
`Certificate/` 4). None is about correctness; nearly all say that a general lemma sits in the
file or folder of its first use. The corrections are `742e797` and, for `Certificate/`,
`6d50f7c`; with them the general parts of `Exactness/` that are not about exactness moved to
`Basis/` and `ForMathlib/`. The reviewers confirmed every correction they were asked about: 30
of 30, 30 of 30, 39 of 39 and 32 of 32. Between `84e38d4` and `6d50f7c` the public declarations
of `KLRW` went from 7638 to 7664: two gone (both new in `84e38d4`), 28 new, 317 and then 9 moved
to another module, no statement of an older declaration changed, and the same axioms for every
declaration. For the modules that the stored archives import, one thing changed:
`Certificate/CubeProduct.lean` no longer re-exports 22 declarations of `Minuscule/Heap.lean` and
`Standard/FarCycle.lean` (an import that nothing needed is gone). No file of the 41 archives
names one of them. No archive was built again after these commits.

*A lesson.* The build folder of a work tree must be a copy. With hard links between build
folders, the build of one agent overwrote files that another agent's tree was reading.

For the last two rows the second look had 92 answers in ten sections: 84 "ok" and 8 "not ok",
again general lemmas in the file of their first use. The corrections are `e910f2d`; with them
`FreeStrand/ConeComponents.lean` (new in `742e797`) is `Exactness/ConeComponents.lean`. The
reviewer confirmed all 22 points asked. The public declarations of `KLRW` went from 7664 to
7665: one renamed (`sub_mul_add_mul_eq`, new in `742e797`, now in the namespace `KLRW`), one
new, 15 in another module, no statement changed, and the same axioms for every declaration.

*The last four groups* (2026-12-27). With them every one of the 673 has an outcome.

| Area | Recommendations | State |
| --- | --- | --- |
| Lean: `Certificate/`, readers, commands, cases (6 sections) | 29 | fixes in `c294467`: 9 applied, 1 was settled, 5 in the docstring only, 1 goes to the last group; second look 42 "ok", 3 "not ok", 19 "deferred" |
| Lean: `ForMathlib/`, `Grading/`, `PolynomialRep/`, `Rescaling/`, `MultiplicityFree/`, `Deformation/` (9 sections) | 45 | fixes in `2f7f4fd`: 39 applied (7 of them differently), 1 in part, 3 were settled, 2 need a base file of the team; second look 73 "ok", 6 "not ok", 27 remarks; corrections in `9889852` (three objections and the remarks; the other three objections are moves across folders, in the last group); confirmed by three reviewers, 29 of 29 items, one new remark on binders |
| The commands: error messages, long generators | (the 19 deferred above) | fixes in `3b16871`: 20 items, of them 14 findings of the review and 6 points of the second looks (17 applied, 3 differently); second look: 16 "ok", no "not ok", 7 remarks on docstrings, applied in `9889852` and confirmed, 7 of 7, with two new remarks on wording |
| Module boundaries (sections X1 and X2) | 16 | seven were settled by earlier commits (the workflow, `docs/commands.md`, the README table, two splits of files); the other nine are the last group, with the moves across areas that the second looks asked for: fixes in `f3538d2` (22 items: 15 applied, 3 differently, 3 were settled, 1 not applied); second look 21 "ok", 3 "not ok", 8 remarks; corrections in `743d373` (all eleven points; its message counts twelve), confirmed by the reviewer, 11 of 11, with two new remarks, applied in `eab2ecc` |

`c294467` splits `Command.lean` (1100 lines) into `CommandSyntax.lean`, `WitnessCommand.lean`,
`ResolutionCommand.lean` and `SolverCommand.lean`, and `CaseCommand.lean` into itself,
`CupState.lean` and `CaseText.lean`. The code moved verbatim and the two old modules re-export
the parts, so a case imports them as before. Declarations: 7665 to 7671 (six new lemmas, 128 in
another module, no statement changed), the same axioms. The "deferred" findings change the body
of a command, a generator or a reader. Those on the commands (an optional corollary that fails
says "the statement does not hold" whatever the error was; generators of 50 to 90 lines with
repeated parts) are a group of their own (`3b16871`, below), with one test: every declaration that a
command generates in a case of the build must come out the same. Those on the readers that the
statements of the cases mention wait with the compiled checks (below).

`2f7f4fd` moves general material to `ForMathlib/` in files that import Mathlib only (free
algebras and their gradings, permutation expansions of polynomial operators, two-sided ideals),
splits `PolynomialRep/Relations.lean` and `MultiplicityFree/SourceEquiv.lean`, and puts the
parameters of the algebra into `KLRW/Parameters.lean`. Declarations: 7671 to 7702 (34 new;
`exists_length_flatMap_take_le`, newer than the archives, is now in `List`; 135 in another
module), the same axioms. Fifteen older declarations elaborate to another signature, in two ways
that change no meaning: `DirectSum.decomposeProj`, its `_apply` lemma and
`strandGenSeqDegree_map_dot` take their instance arguments in another order, and twelve
statements on `MvPolynomial.HasExpansion` name the module structure of polynomials by Mathlib's
ordinary instance instead of `MvPolynomial.instModuleSelf` (equal by definition; the new file
does not import the Mathlib file that declares it). No file of the archives names one of the
fifteen. For both commits every declaration that the archives could see through their imports is
still visible; no archive was built again.

`3b16871` is the group on the commands. A corollary of `klrw_resolution` that fails is now
reported with its error; if the error is not a compiled evaluation to `false`, the message is a
warning, where before a missing import read like "the statement does not hold". Every command
runs the reader with error messages on its data files first. The generators of `klrw_resolution`
and `klrw_presentation` are split into parts of one purpose. Declarations: 7702 to 7728 (26 new,
all of them code of the commands; no signature changed, also not of a declaration that a command
generates in a case of the build), the same axioms. The readers themselves and the compiled
checks are unchanged.

`9889852` has the corrections after the second looks at the two groups above. In the small
folders: the two lemmas on the degree of a braid word follow from one new lemma, a nested `have`
is gone, and `PolynomialRep/Strands.lean` (new in `2f7f4fd`) is now
`Straightening/Strands.lean`, since its lemmas are about the strands at a crossing. In the
commands: six docstrings, and `elabCommandOrErrors` is in `CommandSyntax.lean`. Declarations:
7728 to 7731 (three new lemmas, 15 in another module, no signature changed), the same axioms.

`f3538d2` is the last group, on the boundaries between modules. A case file no longer pulls in more
than it uses: the certificate of the computed `sl₄` case and the structure of `sl₄ ω₂` have modules
of their own (`Sl4Omega2ComputedCertificate.lean`, `Sl4Omega2Structure.lean`), so
`Standard/Cases.lean` imports no compiled check for `sl₄`, and the test of a spanning witness is
split from its soundness (`CupSpanCheck.lean`). `Cone.lean` and `MoveElt.lean` no longer import the
soundness of the cubes; `ConeSoundness.lean` does. Sixteen general lemmas moved, with their full
names, to the file of their topic, in `Exactness/`, `ForMathlib/`, `Straightening/` and `Basis/`
and one in `Certificate/Cube.lean` (`Exactness/Rescaling.lean` is new). Declarations: 7731 to 7732
(one new lemma, 62 in another module, two lemmas newer than the archives with an instance argument
at another place; four definitions that the commands generate in the computed `sl₄` case mention
their auxiliary proofs under other names, and no other definition has another value), the same
axioms; the two private axioms of `native_decide` of the computed `sl₄` certificate carry the name
of its new module. Some modules now reach fewer declarations through their imports (`Cone.lean`
alone 310 fewer). For the stored archives what counts is the union of the imports of each of their
files, and every such union reaches all it reached before. One item is not applied:
`normalFormBasis` and `sourceDotBasis` stay two definitions with one body, since merging them
changes the value of a definition that statements mention (merged on 2026-12-28, §13.5).

`743d373` has the corrections after the second look at this group. The file of the stable
envelopes of `sl₄` imports the certificate, not the resolution; the two lemmas on words of dots
are in `Straightening/Crossings.lean`; the new lemma `normalFormBasis_eq_sourceDotBasis` (by
`rfl`) says that the two bases above are one; two lemmas newer than the archives no longer repeat
the variables of their files; four docstrings. Declarations: 7732 to 7733 (one new, two in another
module, the two changes of the order of implicit arguments, no definition with another value),
the same axioms, and the same reach for the imports of the archives. `eab2ecc` has the two
remarks of the confirmation: `Grading/ParameterDegree.lean` imports `KLRWAlgebra.lean` and
`Straightening/Crossings.lean`, which is all it uses, and a docstring lists the new lemma.

*Not done, and why.* Three kinds of recommendation are left out on purpose. (1) Those that
rename or delete a public name, change a statement, or sort `KLRW/Certificate/` into folders by
kind of file: stored archives import modules and declarations by name. (2) Those that change the
body of a compiled check or of a reader that the statements mention (for example one loop for
the three tests of a homotopy, a shared table of two-step paths in the row checks, readers that
keep the error message): this is the code that `native_decide` runs, and a change there asks for
the archives to be checked again. (3) A CI job for the compiled generator. All three waited for a
decision; it was taken on 2026-12-28 (§13.5).

Four single items waited with them (all four are done, §13.5): the `E₆` half of the split of the
case imports (`Minuscule/TypeE.lean` still imports the `E₆` presentation with its compiled checks;
the split needs `klrw_presentation` to skip declarations that exist already); the instance
`DecidableEq (KLRWObject P)`, which belongs in a base file of the team (two findings); one
definition in place of `normalFormBasis` and `sourceDotBasis`; and the binder names of the theorems
that the commands generate.

*The archives after the fixes* (2026-12-27). Seven of the 43 stored archives, at least one of each
kind, were checked again by `scripts/klrw_check_archive.py` against the library at `eab2ecc`, with
the compiled Lake file: `sl5_omega2_cone` and `sl6_omega2_cone` (cones of cubes),
`d4_omega3_families` and `d4_omega1_computed_families` (family witnesses; the second is a case of
`klrw_cup_case`), `e7_omega7_presentation`, `e6_omega1_cube06` (a product of block cubes) and
`d4_omega1_computed` (witnesses state by state, 129 compiled checks). Lean accepted all seven, with
no warning, in 39 minutes and 1.3 CPU-hours, the rebuild of the compiled library included. The
other 36 archives were not built again; for them there is the comparison of declarations and of the
reach of their imports above.

### 13.5 The decisions of 2026-12-28

The three kinds of recommendation and the four single items at the end of §13.4 were put to a
decision on 2026-12-28:

| Question | Answer |
| --- | --- |
| Public names that do not follow the conventions | rename, and keep each old name as a deprecated alias; no statement changes, nothing deleted |
| Layout of `KLRW/Certificate/` | move only the case files, to `Cases/`; checks, soundness and commands stay |
| Bodies of compiled checks and of readers | apply, and check the same seven archives again |
| The four single items | all four |
| CI for the compiled generator | a job that runs when the crate changes |
| Default list of the workflow "Archived cases" | add a cone of cubes and a cube of `E₆` |
| Parameters | state the universal case of invertible parameters as a theorem |
| Pull request | not yet |

*Checks and readers* (`5bae3c3`). Eight findings are applied as proposed. The three table-based
implementations of the checks of cubes and cones read the components that leave a summand through
one function (`RawCertificate.dEltFrom`); `checkCubeMaps` is `checkCubeMapsWith` at the differential
of the certificate, and the test of the moves of a cone has the same form (`checkConeMovesWith`);
the two-step paths of a row are collected by one function (`sumPathsByTarget`) in both row checks;
`NormalTable.lookup` computes the normal form once. The tests of a homotopy and of a homotopy modulo
dots run over one list of entries (`RawStateHomotopy.allEntries`); the third loop of that finding,
in `checkKoszulComparison`, is left as it is, because it also uses the summand. The readers of lists
say where an error is (`readEntries?`, `listOfJson?`, `listFieldOfJson?`): a message now reads
`states: [0]: entries: [1]: [0]: a term is [tgt, coeff, dots, word]`. The form of this reader that
the finding proposed was about 25 % slower on lists in a compiled test, so the loop is that of
`List.mapM` and the index is computed only when there is an error. For every changed body the
generated C code was compared with the code before, function by function: the same loops, and in the
row checks one function call more per row. Timed afterwards, the compiled checks take the same
time as before (see the times below). The record of 2026-12-17 in §10 describes the bodies
before this commit.

*The four single items* (`00f3725`). The structure and the cup state of `E₆ ω₁` are in a file of
their own, and `klrw_presentation`, `klrw_resolution` and `klrw_cup_case` leave out
`isValid_cupState` and `cupObject` when the namespace has them already, for the same structure and
state; so `Minuscule/TypeE.lean` imports no compiled check. The instance `DecidableEq (KLRWObject
P)` is in `KLRW/KLRWObjects.lean`, a base file of the team; this one addition there was part of the
decision. `normalFormBasis θ X Y` is defined as `sourceDotBasis θ X Y`. The theorems that the
commands generate have binders with the names that their code gives them (`Y`, `T`, `f`), not names
with a macro scope.

*Generic parameters* (`c68e91f`, blueprint Chapter 9). `UnitParamRing S Γ` is the ring of Laurent
polynomials over `S` in the parameters of the graph `Γ` (the localization of the polynomial ring at
the monomials), and `univUnitParams S Γ` are the parameters whose values are the variables. For a
homomorphism `f : S →+* T` and parameters `θ` over `T` whose values are units there is exactly one
homomorphism `UnitParamRing S Γ →+* T` that extends `f` and maps `univUnitParams S Γ` to `θ`
(`existsUnique_ringHom_univUnitParams`). `RawCertificate.exists_projectiveResolution_generic` states
the resolution over this ring, for an acyclic graph and a certificate checked with all parameters
`1`; `exists_projectiveResolution_specialization` gives the resolution for `θ` from it, and
`map_rescale_map_baseChange` says that its complex is the base change of the generic one. Exactness
over the target ring is a hypothesis of these theorems; the witnesses of a case give it for every
`f`. `klrw_resolution` states `exists_projectiveResolution_generic` for every case in which it
states the theorem for unit parameters (eight cases of the build), with no further evaluation.

*Renames* (`b393af5`, `082cd5d`). 73 declarations of 16 findings have a new name, and each old name
is a deprecated alias (`since := "2026-12-28"`), so that code written with the old names still
builds, with a warning that gives the new name.

| Finding | Renamed |
| --- | --- |
| CE02-08, CE11-02, CE14-10 | nine lemmas on lists, sums and spans leave `KLRW.Certificate` for `List`, `Submodule` or the root namespace (`ForMathlib/BigOperators.lean`, `List.lean`, `GradedBasis.lean`) |
| CE03-07 | the structure `RawBoundaryTerm` is `RawBasisTerm`; `boundaryVec` is `basisTermsVec`, `checkBoundaryTerm` is `checkBasisTerm`; 13 lemmas with them |
| CE04-11 | `homFrom_ext`, `idemMorph_mul_mul_of_mem`, `toOps?_map_dot_eq_none` are in the namespace of what they are about |
| CE19-10 | `ExportCase.subscript`, `ExportCase.wrap` are `subscriptDigits`, `wrapItems` |
| EX2-07 | the seven ring lemmas of `Exactness/NilpotentLift.lean` leave `KLRW` (`IsNilpotent.exists_mul_add_mul_eq`, `Commute.mul_add_mul_of_mul_self_eq_zero`, ...) |
| EX2-08 | `MvPolynomial.koszulSign` and its seven lemmas are in `Finset` |
| EX5-08 | `IsObjectChange.conj_mul_conj`, `conj_mem`, `conj_eq_zero_iff` |
| FM1-11, MI2-12 | five lemmas on ideals are in `Ideal`, `TwoSidedIdeal` or `AddSubgroup`; three lemmas `mem_of_…` name what is a member (`idemMorph_mem_and_dot_mem_of_adj`, ...) |
| FS5-11 | `Finset.card_erase_max'`, `Finset.two_pow_card_eq`, `mem_iff_le_max'_of_lastBlockFirst_le` |
| MI1-07, MI5-11 | five lemmas leave the namespaces `KLRWObject` and `KLRWObject.IsMinuscule`, which they do not use |
| SL1-09 | `SlOmega1.edgeCount` and its two lemmas are `unreversedEdgeCount` |
| ST3-09 | `WordRule.interp_context` |

Three lemmas that state the same as another lemma are deprecated in favour of it
(`cross_mul_pushRightMorph_adjLeft`, `IsMinuscule.redStrands_eq_one_of_red_black`,
`exists_eq_braidCross`). The reader `boundaryTermsOfJson?`, new in `5bae3c3`, is `basisTermsOfJson?`
without an alias. The first pass had left out the structure, the ring lemmas and the duplicates; its
second look found them, and `082cd5d` applies them. For a structure the alias covers the type, the
constructor and the projections (anonymous constructors, structure notation and pattern matches with
the old name elaborate), but not the declarations that Lean generates for it (`.rec`, `.casesOn`,
`.mk.injEq`, `.noConfusion`); and `rw` with an old lemma does not find a term written with an old
function name. No file of the library or of the archives uses one of the old names.

*Second looks.* A reviewer who had not written the code read each of the four groups. No statement
was wrong. The corrections are `d29c553`: three docstrings of the generic theorems that left out a
hypothesis, the docstring that `klrw_resolution` gives the generic theorem, one sentence on error
messages, and two imports that were no longer needed. Not applied, as suggested but not asked: the
messages of the readers still do not name the fields `"strands"`, `"elt"`, `"value"` and
`"spanning"`, and `klrw_witnesses` and `klrw_families` still compute the shapes before they run the
reader with messages.

*Case files* (`b70c00b`, `da99be0`). The 28 case files of the build, with their folders (171 files,
50 Lean modules), are in `KLRW/Certificate/Cases/`. The namespaces and the names of the declarations
are unchanged. 32 of the 43 archives import a case file of the build by its module name
(`KLRW.Certificate.D4Omega1`: 1 archive, `D4Omega1Computed`: 2, `Sl5Omega2`: 2,
`E6Omega1Presentation`: 27); each of these four names is now a module that only imports the case
file, so the archives build as stored. The generators that write a case have an option `--package`,
and with `--package KLRW.Certificate.Cases` they reproduce the 62 generated files of the build byte
for byte. Unpacked archives and large generated cases stay one level up, in `KLRW/Certificate/`
(`data/README.md`, "The two folders").

*CI* (`103ba40`). The workflow "Generator (Rust)" builds and tests `scripts/klrw_gen` when the
crate, one of the two stored cones that its tests read, or the workflow changes. The default list of
"Archived cases" has `sl5_omega2_cone` and `e6_omega1_cube06` in addition; three archives of the
list now import a case file through one of the four modules above. On `103ba40` all workflows
passed: the tests of the generator in 77 s, the seven archives in 44 minutes.

*Verification.* Each group was read as a patch, built in full (no error; the 14 warnings on `sorry`
in older files, no other), and compared with the state before it, declaration by declaration. From
`eab2ecc` to the end of this round the public declarations of `KLRW` go from 7733 to 7852: 50 new
(the helpers of the checks and readers, the declarations of the generic case, eight generated
theorems), 4 gone (lemmas that Lean generates for two checks whose form changed), and 73 more
because a renamed declaration is there under both names. With the old names put back, the types are
the same except for the order of the implicit arguments of the instance `DecidableEq (KLRWObject
P)`, and 45 definitions have another value: readers, checks, the code of commands and
`normalFormBasis`, which were meant to change, and two definitions whose value contains one of
these. The second rename commit, taken alone, changes no type and no value, and the case move
changes only the module of 789 declarations. No declaration depends on other axioms than before; the
eight new generated theorems depend on the `native_decide` axioms of their cases, as the docstrings
say. For the imports of the stored archives, every declaration that was visible before is visible
now, apart from the four generated lemmas, which no archive names.

*The archives after these changes* (2026-12-28). The seven archives of §13.4 were checked again
against the library at `082cd5d`, in the same way:

| Archive | `eab2ecc`, 12-27: elapsed, CPU | `082cd5d`, 12-28: elapsed, CPU |
| --- | --- | --- |
| the compiled library | changed modules, in the first row | all modules, 524 s, 1502 s |
| `sl5_omega2_cone` | 303 s, 771 s (with the library) | 29 s, 33 s |
| `d4_omega3_families` | 120 s, 170 s | 123 s, 154 s |
| `d4_omega1_computed_families` | 80 s, 182 s | 81 s, 175 s |
| `e7_omega7_presentation` | 473 s, 476 s | 553 s, 555 s |
| `sl6_omega2_cone` | 285 s, 287 s | 365 s, 368 s |
| `e6_omega1_cube06` | 276 s, 637 s | 404 s, 961 s |
| `d4_omega1_computed` | 788 s, 2315 s | 845 s, 2481 s |

Lean accepted all seven, with no warning, in 49 minutes and 1.73 CPU-hours. That is more than on
2026-12-27, because the base file `KLRW/KLRWObjects.lean` changed (the instance) and the whole
compiled library was built again.

*The times.* Three archives took longer than the day before: the product of block cubes (46 % more
elapsed time), the cone of `sl₆ ω₂` (28 %) and the presentation of `E₇ ω₇` (17 %); three others were
within 8 %, and the first row cannot be compared, since its time of 2026-12-27 includes the library.
To see whether the changed checks are the cause, the compiled library of `eab2ecc` was built again
in a second tree, and the same modules were built by the two libraries at the same time, each on one
core. The modules `E6Omega1Cube06`, `Rows01`, `Rows04` and `Rows07` of the cube took 26, 34, 36 and
43 s with both libraries; `Sl6Omega2Cone` 352 s with the old one and 358 s with the new one;
`E7Omega7Presentation` 516 s and 524 s. So the checks take the same time as before, within 2 %, and
the difference between the two days is the machine: on 2026-12-28 the old library was as slow as the
new one. (The runs on GitHub vary as much: `e7_omega7_presentation` took 533 s on 2026-12-24, 439 s
on 2026-12-26 and 533 s on 2026-12-28.)

The other 36 archives were not built again; their last complete check is older than `5bae3c3`.

*What stays open.* Of the findings that were held back in §13.4, 96 are not applied: 61 would change
a statement (drop a hypothesis, generalize, another form), 15 would delete a declaration, 4 are of
other kinds (a new command, how a command compiles its data), and 16 concern modules. Of the last,
six were already settled by earlier moves, the layout of `KLRW/Certificate/` is decided above, and
nine would move other files (the Koszul complex and the diagrams to other folders, a split of
`Exactness/`, a new name for `FreeStrand/`). They are listed, with file and line, in the tables of
the review. No pull request is open.

### 13.6 The statement findings of 2026-12-28

Of the 61 findings that would change a statement, 35 were approved on 2026-12-28 ("the renamings
etc. you suggest applying"): the ones that drop a hypothesis that is not used, weaken a hypothesis,
generalize a type class or a universe, or change the order or the kind of a binder. The other 26
are not approved: 24 would state a theorem in another form, and XD1-01 and GR1-01 are being
discussed. Two agents applied the 35, one in the foundations (18) and one in the upper layers (17).

| Outcome | Count | Findings |
| --- | --- | --- |
| applied as proposed | 24 | FM1-03, FM1-04, FM1-05, FM2-04, FM2-06, GR1-08, BA2-12, BA5-06, BA5-12, PR1-02, PR1-07, PR2-08, ST4-09, CE05-04, CE06-05, CE09-10, CE10-09, CE12-08, EX3-14, SD3-13, SD4-10, SD5-09, SD8-03, SL3-08 |
| applied in another form | 4 | BA1-08, BA4-04, SD6-09, SL2-02 |
| already done by an earlier change | 4 | XA1-03, XA2-02, XC1-05, XC1-09 |
| not applied | 3 | ST2-04, EX1-12, the rest of EX4-04 |

What a user of the library sees:

* *Hypotheses dropped.* `ProjectiveResolution.ofRetract` no longer asks that the objects of the
  retract are projective (they are, as retracts of projective objects).
  `MvPolynomial.eq_zero_of_sum_mul_rename_eq_zero` holds over every commutative ring, not only over
  a domain. `wordAction_cross_cross` no longer asks that the two strands are not both red,
  `MvPolynomial.divDiff_comm` asks for one inequality less, `conormalMorph_of_count_eq` and
  `Certificate.exists_bounds_dotlessWeight` lose a hypothesis each, and
  `SimpleGraph.IsAcyclic.sup_edge_of_forall_not_adj` no longer asks `u ≠ v`.
* *`r` is not needed for the complex of standard modules.*
  `map_standardDifferential_standardDegreePart_add_two` and
  `exists_standardDifferential_eq_of_mem_standardDegreePart_succ` have no hypothesis on `r`: the
  complex of standard modules is exact in positive degrees when `t` and `u` are units. (The
  theorems on the cup module still ask that `r` is a unit; plan of type E, §9.6.)
* *Weaker hypotheses.* `SlOmega1.hasKoszulComparison_cupComplex` asks that one coefficient is a
  unit, not all. `comp_leftDRestrict_eq_zero_of_smul_eq_zero` asks its condition only for the
  components between the two degrees concerned and only on the generators. The two theorems
  `RawCertificate.projectiveResolutionAt_d_comp_eq_zero` and `…_extMk_bijective` no longer take
  the exactness as a hypothesis; they get it from the checked witnesses.
* *More general.* The six lemmas on unitriangular bases need a preorder, not a linear order.
  `DirectSum.decomposeProj` is stated for semirings, `Ideal.mul_mem_of_mem_span` too.
  `RawSpanTrees` is universe polymorphic. The operators of the commutative model of `sl_n ω₁`
  are stated for `Finset E × κ` with any `κ`.
* *New.* `KLRW/Exactness/KoszulFamily.lean`: the Koszul differential of a family of commuting
  elements, `Finset.koszulDiff`, with `koszulDiff_koszulDiff`; the Koszul complex of the variables
  is its special case (`MvPolynomial.koszulD_eq_koszulDiff`). `IdempotentSumComplex.homPrecompBilin`
  is the bilinear map of precomposition, of which `Certificate.precompBilin` is a case.
* *Arguments.* `coreducedBasis θ Y X` takes the objects in the other order.
  `Straightening.plan Γ w` and its three helpers take the graph explicitly. Seven lemmas take `θ`
  implicitly or have their implicit arguments in another order.
  `mul_pushRightMorph_mul_farMorph_mem_span_standardMorph_sup` states only the first of its two
  conclusions (the second was a consequence of the hypotheses alone).
* `isCrossable_reverse_of_isReducedWord` is a deprecated alias of `KLRWObject.IsCrossable.reverse`.

Code written against the old statements has to change at these places. 108 declarations have
another type: 38 are the operators of the model of `sl_n ω₁` with their lemmas (one more implicit
argument), 20 are generated by Lean for `RawSpanTrees` and for the definitions of the
straightening, and 50 are the declarations named above and in the outcome table. No stored
archive names a declaration whose type, module or value changed (the 1153 Lean files of the 43
archives were searched for the 134 names). The command `klrw_resolution` passes one argument less
to the two theorems that lost the exactness hypothesis; the statements that it generates are the
same, and the nine archives that use it name neither theorem.

*Not applied.* ST2-04 would make an argument of `wordMorph_mul_wordMorph` implicit;
`KLRW/Flip.lean`, a file of the team that is not to be changed, passes it by position. EX1-12
would make the index type of `IdempotentSumComplex` universe polymorphic; the type `Mat_` of
Mathlib, on which it is built, has its index type in `Type`. The rest of EX4-04 (three lemmas on
ideals for semirings) has a patch that was only checked in a scratch file, so it is left out.

*Left as it is, noted by the agents.* `sum_mul_discr_pow_mul_eq_zero` keeps `[IsDomain S]`, and
`divDiff_crossOp` keeps a hypothesis that its proof does not use; both were outside the approved
findings. `KLRW/ForMathlib/PermutationExpansion.lean` now imports
`KLRW/PolynomialRep/DividedDifference.lean`, the first import of a file of `ForMathlib/` from
outside that folder. The blueprint states the independence theorem of the polynomial
representation for a domain, as the Lean theorem `linearIndependent_wordAction_normalIndexSet`
does; only the lemma under it is more general now.

*Verification.* Both patches were read in full. Full build: no error, the 14 warnings on `sorry`
of older files, no other. Two files that state every old statement and prove it from the new
library compile (338 and 479 lines). Declaration by declaration against `7db9b2e`: 7915 before,
7924 after, none gone, 9 new, 108 with another type as listed, 17 in another module (the Koszul
signs, `homRestrict_homBasis`), 10 definitions with the same type and another value. The 737
declarations that depend on a `native_decide` axiom are the same 737, with the same axioms; no
declaration depends on an axiom that it did not depend on before. The tags of the blueprint
(1062 names) all name declarations of the library.

*What stays open now.* 26 statement findings (24 restatements, XD1-01, GR1-01), 15 deletions, 4 of
other kinds and 9 module moves. No pull request is open. (GR1-01 was approved later the same
day; see 13.7.)

### 13.7 The gradings in the style of Mathlib (GR1-01)

Finding GR1-01 asked that the grading of a quotient of a free algebra be built as Mathlib builds
the gradings of the tensor, exterior and Clifford algebras, and not through a coaction into a
monoid algebra. It was approved on 2026-12-28 for both files ("try B with A as fallback"; "Exterior
grading is preferred"). Both files are rewritten; the fallback was not needed.

*The construction now.* Let `Q` be the quotient of the free algebra `R⟨X⟩` by the relations `r`,
and `Q_n` its component of degree `n` (the image of the homogeneous elements of degree `n`).

* `KLRW/ForMathlib/FreeAlgebraQuotientGrading.lean` (generators have degrees, `R` is in degree
  0). The universal property of the free algebra gives the algebra map `R⟨X⟩ → ⨁ n, Q_n` that
  sends a generator `x` to its class in degree `deg x` (`FreeAlgebra.weightedToDirectSum`). It
  sends related elements to the same element, so it descends to `Q`
  (`FreeAlgebra.quotientDecompose`), and Mathlib's `GradedAlgebra.ofAlgHom` makes the grading
  from it.
* `KLRW/ForMathlib/GradedCoefficients.lean` (the ring `R` is graded too). Here the components
  are only additive subgroups, and the decomposition is only a ring homomorphism, so
  `GradedAlgebra.ofAlgHom` does not apply. The direct sum `⨁ n, Q_n` is made an `R`-algebra
  through the map that sends `c ∈ ℛ i` to its class in degree `i`
  (`FreeAlgebra.coefficientToDirectSum`, `FreeAlgebra.directSumAlgebra`); then the same two steps
  give `FreeAlgebra.totalToDirectSum` and `FreeAlgebra.quotientTotalDecompose`.
* `KLRW/ForMathlib/GradedRing.lean` (new, nothing about KLRW algebras, a candidate for Mathlib):
  `GradedRing.ofRingHom`, the version of `GradedAlgebra.ofAlgHom` for a ring homomorphism
  `A →+* ⨁ i, 𝒜 i` and components that are only closed under addition;
  `GradedRingHom.toDirectSum`, the ring homomorphism into the direct sum of the components of
  the target that a homomorphism of graded rings induces; and `DirectSum.of_eq_of_coe_eq`, which
  compares elements of two components whose degrees are equal only by a proof.

*What users see.* The 23 declarations that the rest of the library and the blueprint use keep
their names and types: the components, the membership lemmas, the two `gradedMonoid` instances,
the two predicates on relations, `FreeAlgebra.quotientGradedAlgebra`,
`FreeAlgebra.quotientTotalGradedRing` and the two `isInternal` theorems. The decompositions are
now explicit maps and no longer chosen from a proof that the sum is direct, so the two gradings
have other values than before. The 27 declarations of the coaction are removed, with the file
`KLRW/ForMathlib/GradedCoaction.lean`; nothing outside the three files used them. The two lemmas
`coe_decompose_quotientGrading_apply` and `coe_decompose_quotientTotalGrading_apply`, which
computed a component as a coefficient of the coaction, are replaced by
`decompose_quotientGrading_mk'` and `decompose_quotientGrading_apply` (and the same two for the
total grading): the class of a homogeneous element of degree `n` has only a component of degree
`n`, and every decomposition is the explicit map.

*What stays open now.* 25 statement findings (24 restatements, XD1-01), 15 deletions, 4 of other
kinds and 9 module moves. No pull request is open.
