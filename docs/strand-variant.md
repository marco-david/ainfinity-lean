# Resolutions built one strand at a time: statements and proofs on paper

**Status (2026-12-30).** This note answers the two points that `docs/plan-type-e.md`, §11.29, calls
"new, open": the module of a state with two blocks, and a version of
`KLRW/FreeStrand/RetractCone.lean` that does not read its leading maps from the cube of a state. It
was written by a subagent of the working session at the request "start both agents". The Lean
statements at the end were compiled against the commit `f58ffb1`, with the proofs left out.

*Proved in Lean since then (state of 2027-01-01):* **Theorem 1** with everything that it uses
(sections 2 to 5), **Theorem 2** with the row criterion of 7.3 and the lemma on `d·d` of 7.2,
**Theorem 3**, and that a program which tests raw data is sound. These are all 13 rows of the table
in section 10, where the names are listed. A case with data, `sl₄ ω₂`, is in the build. **Not proved
in Lean:** Theorem 1', which is not needed. Nothing is proved about `E₆ ω₁` by this route: its data
do not exist yet.

*What the lead of the session checked.* The statements were compiled again. The proofs of Lemma AC,
Lemma R, the step of the induction and Theorem 2 were followed line by line, with the library lemmas
they use open next to them; Theorem 3 was compared with its model,
`KLRW/FreeStrand/StandardConeExistence.lean`. All tests of section 11 were run again, and Theorem 1
was tested in four more cases (included in the table). Not checked beyond one reading: Theorem 1',
which is not needed, and the sizes in section 10, which are guesses.

Marks: [library: name] for a declaration of this repository, [paper] = proved here on paper,
[computed], [guess]. File names are relative to `KLRW/`.

## 0. Result

The setting: a *block* is a red strand followed by black strands. For each block there is a small
complex of projective modules, found by a program strand by strand, and Lean is meant to test
identities between its entries only.

* **Two blocks** (Theorem 1) [paper, and proved in Lean]. If `M_a` and `M_b` are built strand by
  strand and pass the tests of one strand (section 5), then the product complex `M_a ⊠ M_b` resolves
  the module of the state with both blocks, with any fixed strands to the left, between and to the
  right.
* **The whole complex** (Theorem 2) [paper, and proved in Lean]. If the blocks are resolutions, and
  the components between the blocks satisfy a leading identity and `d·d = 0`, then the whole complex
  is a projective resolution of the cup module. Most of this is in the library already:
  `KLRW.IsAugmentedCone` (`FreeStrand/AugmentedCone.lean`) allows a general augmentation. Only the
  way to its hypotheses is new.
* **The components between the blocks need not be given** (Theorem 3) [paper, and proved in Lean].
  If only the
  *existence* of a resolution with the given summands is claimed, there is no test at all between
  different blocks: components that pass all tests exist. If the components are part of the claim,
  `d·d = 0` has to be tested between different blocks, and only there.
* **The tests of one retract are fewer than planned.** In place of an identity of matrices at all
  summands of degree 0, one identity of rows is enough: (T3) in section 5.
* **One trap.** The leading identity must be tested as an identity of rows, `X = u·m·v + w·d`. The
  form that is closer to `IsRetractCone`, `X·u_l = u_k·m + w·(d·u_l)`, can be unsatisfiable for a
  correct certificate, because `v·u - e` need not be a combination of the entries of `d·u` (example
  in 7.3, computed).
* **The hypothesis of the induction.** "`M_b` resolves its module next to all fixed strands" does
  not go through the step when there is a second block. The hypothesis that does is (R2) in section
  5: the *product* with a fixed left block resolves its module. One block is the case where the left
  block is empty, so there is one induction, not two.
* Theorem 1' (two arbitrary complexes, resolutions over their own small algebras) is stronger than
  Theorem 1. Its proof is longer, and a checker does not need it.

No gap is known. The proofs of Theorems 1 and 2 and of the lemmas are written out. Those of Theorems
1' and 3 are shorter: standard steps (homotopy equivalences, the induction copied from the library)
are named, not written out. What is not proved at all is listed in section 9.

## 1. Notation

`A = KLRWAlg θ P`, `θ = (r, t, u)` the parameters, `e_X` the idempotent of a state `X`. A complex
`M` is an `IdempotentSumComplex (KLRWCat θ P)`: summands `a` with degree `|a|`, state `X_a`,
idempotent `ĝ_a ∈ e_{X_a} A e_{X_a}` (`leftIdem`) and entries `d_ab ∈ ĝ_a A ĝ_b` (`leftComponent`).
It stands for the left modules `M_n = ⊕_{|a| = n} A ĝ_a`; elements are rows `x`, maps are matrices
that multiply rows from the right, `(x d)_b = Σ x_a d_ab` (`leftD`). A product `xy` is read from
left to right. For a set `B` of glued crossings of `Y`: `J_B(Y) = cyclotomicIdeal θ (gluedBlock B)
Y`, a left ideal.

**Augmented block** `D = (M, Y, B, u, v)` (`AugmentedBlock`): a complex; a state with glued
crossings; a column `u_a ∈ ĝ_a A e_Y`, zero for `|a| ≠ 0`; a row `v_a ∈ e_Y A ĝ_a`, zero for `|a| ≠
0`. Put `vu = Σ v_a u_a`.

**`D` is a resolution** (`IsResolution`) if (E) `M` is exact in degrees `> 0`; (B) `x ∈ M_0` is a
boundary iff `x u ∈ J_B(Y)`; (S) `vu - e_Y ∈ J_B(Y)`. Then `x ↦ [x u]` is onto `A e_Y / J_B(Y)` with
the boundaries as kernel, so `M` resolves this module. (E) and (B) are the library's `IsResolutionOn
M |·| 0 h 0 N` with `N = {x | x u ∈ J_B(Y)}` for `h` above all degrees [library:
`leftModuleOn_eq_leftModule`, `leftDOn_eq_leftD`, `Exactness/IntervalResolution.lean`].

## 2. The placing map

**Placement** `ι : P → P'` (`Placement`): a number `s`, an order preserving map `ρ` of the red
strands with `P'.redStrands (ρ m) = P.redStrands m`, and a map `X ↦ ιX` of states: at the positions
`s + p` the state `ιX` has the strands of `X` (red strands renamed by `ρ`), at the other positions
strands that do not depend on `X`, black **or red**.

**Proposition 1** [paper]. There is exactly one `S`-linear multiplicative map `ι : A_P → A_{P'}`
with `ι(word at X) = shifted word at ιX`. It sends `e_X` to `e_{ιX}`, a dot at `p` to a dot at `s +
p`, a crossing `k` to the crossing `s + k`, and `1` to `Σ_X e_{ιX}`, so it is a homomorphism to a
corner of `A_{P'}`, not a unital one. It has degree 0 for the usual grading.

*Proof.* Uniqueness: the words span `A_P`. Existence: `X ↦ ιX` is injective, so `c = Σ_X e_{ιX}` is
an idempotent and the formulas define a unital homomorphism from the free algebra to `c A_{P'} c`.
The relations of `KLRWAlgebra.lean` (`KLRWImplicitConRel`, `KLRWExplicitConRel`) are respected:
1. `ι(X after crossing k) = ιX after crossing s + k`: inside the window by definition, outside
   nothing moves. If both strands are red, both sides are unchanged.
2. `bad_comp`: different states stay different. `idem_left`, `idem_right`: clear. `id_sum`: the unit
   of the corner is `c`.
3. `cross_cross_comm`, `dot_dot_comm`, `cross_dot_far_comm`: the distances of positions do not
   change.
4. `dot_on_red`, `cross_two_red`, `dot_slide_*`, `bigon_far`, `bigon_same`, `bigon_adjacent`,
   `dot_cross_*`, `braid`, `braid_adjacent`: the hypotheses and the coefficients (`r_i`, `t_ij`)
   only use colours of strands in the window.
5. `bigon_red_left/right`, `braid_red`: the coefficient is `u_i^n` with `n` the pairing of the
   colour `i` with the label `P.redStrands m`. The label is the same by the condition on `ρ`. The
   parameters `θ` do not depend on `P`. ∎

So **one placing map is enough**, for a block with a red strand and for free strands on both sides.
The labels of the red strands are the only thing that must match (control in test 1). `ι` is
additive and gives a functor `KLRWCat θ P ⥤ KLRWCat θ P'` (`Placement.functor`); `M` next to free
strands is `M.map ι.functor` [library: `IdempotentSumComplex.map`]. `ι` commutes with the reflection
`KLRWAlg.flip` (a word goes to the reversed word), hence `leftIdem`, `leftComponent` of the placed
complex are the placed ones. The placed block is `ιD = (ιM, ιY, s + B, ι(u), ι(v))`
(`AugmentedBlock.place`).

**Lemma 2** [paper]. If the blocks of `(Y, B)` are minuscule words (`Y.IsGluedMinuscule B`), so are
those of `(ιY, s + B)`.

*Proof.* Both conditions of `IsGluedMinuscule` speak about the strands of glued crossings. The
number `blockPairingBefore` at a glued strand is a sum over the strands between it and the last red
strand before it. By [library: `IsGluedMinuscule.exists_first`, `FreeStrand/GluedBlock.lean`] this
red strand is in the window. ∎

Moreover `ι(J_B(Y)) ⊆ J_{s+B}(ιY)`: this ideal is generated by the words inside the blocks from `Y`
to a state with a red strand that is not the first of its block [library: `cyclotomicIdeal`,
`IsBlockViolated`, `FreeStrand/CyclotomicIdeal.lean`], and `ι` sends such words to such words. (Used
only in section 6.)

## 3. Two windows and the product

**Bi-placement** `β : (P_1, P_2) → P'` (`BiPlacement`): two disjoint windows, the first to the left
of the second, and states `β(X_1, X_2)`, with fixed strands left, between and right. For fixed `X_2`
it is a placement of `P_1`, and for fixed `X_1` one of `P_2`. Put `x ⊗ y = (Σ_{X_2} β(·,X_2)(x)) ·
(Σ_{X_1} β(X_1,·)(y))` for `x ∈ A_{P_1}`, `y ∈ A_{P_2}` (`tmul`).

**Lemma 3** [paper]. `(x ⊗ y)(x' ⊗ y') = xx' ⊗ yy'` and `e_X ⊗ e_Y = e_{β(X,Y)}`. No sign appears.

*Proof.* Each factor is multiplicative, since the terms for different idle states are orthogonal.
The two factors commute: a crossing `k` of the first window and `l` of the second have `l ≥ k + 2`,
and a dot of one window is not on a strand of a crossing of the other, so `cross_cross_comm`,
`dot_dot_comm`, `cross_dot_far_comm` apply. ∎

**Product** (`BiPlacement.prod`). Index set `I_a × I_b`, degree `|a| + |b|`, state `β(X_a, X_b)`,
idempotent `ĝ_a ⊗ ĝ_b`, differential **`d_a ⊗ 1 + (-1)^{|a|} 1 ⊗ d_b`**, augmentation `u_a ⊗ u_b`,
section `v_a ⊗ v_b`, state `β(Y_a, Y_b)`, glued crossings `β(B_a, B_b)`. `d·d = 0` by Lemma 3 and
`(-1)^{|a|} + (-1)^{|a| - 1} = 0`.

These are the signs of `RawCertificate.cubeProduct` (`Certificate/CubeProduct.lean`: `hi` = right
block, sign by the degree in `lo` = left block) and of the data of `docs/plan-type-e.md`, §11.29.
The formula at the start of `docs/plan-type-e.md` §11.8 has the other convention, `(-1)^{|b|} d_a ⊗
1 + 1 ⊗ d_b`; both are complexes, but they must not be mixed. *Reuse:* the numbering and the signs
of `cubeProduct`, as raw data. *No reuse:* its use of cubes (`checkCube`), since `M_a`, `M_b` are
not cubes. Nothing is proved about `cubeProduct` in the library.

## 4. Two lemmas about resolutions

**Lemma AC (cone with augmentations)** (`IsResolutionOn.cone_of_augmentation`) [paper]. Let `T` be
triangular for a rank, with a lower block `L` in ranks `[lo, mid)` and an upper block `U` in `[mid,
hi)`. Let `Y, Y'` be states, `m ∈ e_{Y'} A e_Y`, and `I_1`, `I_2`, `I_3` left ideals. Suppose

* (1) `L` is a resolution from degree `k` with boundaries `{x | x u ∈ I_2}`; `u` is zero outside
  `L`;
* (2) `U` is a resolution from degree `k + 1` with boundaries `{y | y u' ∈ I_1}`, and `u' e_{Y'} =
  u'`;
* (3) `I_1 m ⊆ I_2`;
* (4) if `x e_{Y'} = x` and `x m ∈ I_2` then `x ∈ I_1`;
* (5) `I_3 = I_2 + A m`;
* (6) `Σ_{b ∈ L} d_ab u_b - u'_a m ∈ I_2` for `a ∈ U` of degree `k + 1`;
* (7) there is `y⁰ ∈ U_{k+1}` with `y⁰ u' - e_{Y'} ∈ I_1`.

Then `[lo, hi)` is a resolution from degree `k` with boundaries `{x | x u ∈ I_3}`.

((3)-(5) say that `0 → A e_{Y'}/I_1 →(·m) A e_Y/I_2 → A e_Y/I_3 → 0` is exact, for `I_i` inside `A
e` up to the idempotents.)

*Proof.* Let `∂ : U_{k+1} → L_k` be the part of the differential. By (6), and since `I_2` is a left
ideal, `(∂y) u ≡ (y u') m mod I_2` (∗).

Injectivity: if `(∂y) u ∈ I_2`, then `(y u') m ∈ I_2`, so `y u' ∈ I_1` by (2), (4). This is the
hypothesis `hinj` of [library: `IsResolutionOn.cone`, `Exactness/ConeResolution.lean`], which gives
a resolution with boundaries `N = {x | x u ∈ I_2} + ∂ U_{k+1}`. In degree `k` the tuples of `[lo,
hi)` live on `L`. For such `x`: `x ∈ N` implies `x u ∈ I_2 + A m = I_3` by (∗). Conversely let `x
u = c + z m` with `c ∈ I_2`; replace `z` by `z e_{Y'}`, as `m = e_{Y'} m`. Then `z y⁰ ∈ U_{k+1}`,
`(z y⁰) u' - z ∈ I_1`, so by (∗) and (3) `(∂(z y⁰)) u ≡ z m`, and `(x - ∂(z y⁰)) u ∈ I_2`, so `x ∈
N`. Change of `N` on the tuples in question: [library: `IsResolutionOn.congr`]. ∎

**Lemma R (retract)** (`IsResolution.of_retract`) [paper]. Let `C` be a resolution, and `M` a
complex with chain maps `f : M → C`, `g : C → M`, `f g = 1`. Put `u_M = f u`, `v_M = v g`. If `v g
f + h d_C = v` for a row `h ∈ C_1`, then `(M, u_M, v_M)` is a resolution for the same `(Y, B)`.

*Proof.* (E), (B): [library: `IsBlockRetract.isResolutionOn`, `Exactness/BlockRetract.lean`]; its
boundaries are `{x | (x f) u ∈ J}`, and `(x f) u = x u_M`. (S): `v_M u_M = v g f u = v u - (h d_C)
u`, and `(h d_C) u ∈ J` by (B) for `C`. ∎

*Remarks.* (a) (S) does not follow from `f g = 1` (take `M = 0`), so this test is needed. It is one
row, not the matrix identity `g_0 f_0 + h_0 d = 1` at all summands of degree 0, which the
measurement of `docs/plan-type-e.md`, §11.29 had planned; put `h = v h_0`. A row `h` exists whenever
the statement is true, by exactness of `C`. (b) `d_M d_M = d_M d_M f g = f d_C d_C g = 0`: no test.

## 5. Statement 1

**(R1)** `D` resolves its module next to all fixed strands: `ιD` is a resolution for all placements
`ι` into all `P'` (`IsUniversalResolution`).

**(R2)** `D_1` resolves beside `D_2`: `D_1 ⊠_β D_2` is a resolution for all bi-placements `β` into
all `P'` (`ResolvesBeside D₁ D₂`). **This is the common hypothesis.** `D_1` stays the same during
the induction.

The *tests of one strand* (`IsStrandStep`) for blocks `D = (M, Y, ·, u, v)` over `P` (red strand and
`N - 1` black ones) and `E = (M⁺, Y⁺, ·, u⁺, v⁺)` over `Q` (one more strand `i`), all crossings
glued. `κr`, `κl` are the placements of `P` in `Q` with `i` at the right and at the left end; `Y⁺ =
κr Y`, and `κl Y` is `Y⁺` with the last strand pulled to the left end; `m = pullLeftMorph θ Y⁺ 0 N`,
the word of all `N` crossings. All identities are in the small algebra `A_Q`:

* (T1) `φ : κl M → κr M` is a chain map of degree 0, and `φ_0 = κl(u) m κr(v)`;
* (T2) with `K = cone(φ)`: summands `b` of `κr M`, and `c` of `κl M` in degree `|c| + 1`,
  differential `κr(d)` on the first, `-κl(d) + φ` on the second: `f : M⁺ → K`, `g : K → M⁺` are
  chain maps with `f g = 1`;
* (T3) `u⁺ = f u`, `v⁺ = v g`, `v g f + h d_K = v`, where `u`, `v` mean `κr(u)`, `κr(v)` on the
  first part and 0 on the second;
* (T4) idempotents, absorption on both sides, degrees. (On the left: section 8, point 1.)

**Base** (`resolvesBeside_single`) [paper]. If `D_1` has (R1) and `D_2` is one summand `A e_Y` with
no glued crossing (one red strand, or no strand at all), then (R2) holds: `D_1 ⊠_β D_2` is `D_1`
placed by `β(·, Y)`, by `(a, *) ↦ a`; indeed `x ⊗ e_Y = β(·,Y)(x)`, `d_2 = 0`, and the glued
crossings agree. The transport along the bijection is Lemma R with identity matrices. The empty left
block has (R1): the placed complex is `A e_{ιY}` in degree 0 and `J_∅ = 0` [library:
`cyclotomicIdeal_gluedBlock_empty`, `FreeStrand/GluedBlock.lean`].

**Step** (`ResolvesBeside.of_isStrandStep`) [paper]. *Let `r_i, t_ij, u_i` be units, `D_1` with (R1)
and minuscule blocks, `E` with a minuscule word. If `D_1` resolves beside `D` and the tests of one
strand hold, then `D_1` resolves beside `E`.*

*Proof.* Fix `β : (P_1, Q) → P'`, with the second window at `s`. Put `Y' = β(Y_1, Y⁺)`, `B' = β(B_1,
all)`.
1. *The exact sequence.* `B'` is nonempty, `Y'.IsGluedMinuscule B'` by Lemma 2 (in the form for two
   windows). Its last block is the second window: `B'.max' = s + N - 1`, and `lastBlockFirst B' =
   s`, because the crossings `s, …, s + N - 1` are glued and `s - 1` is not: it lies in no window
   [library: `lastBlockFirst_eq`, `FreeStrand/LastBlock.lean`]. Let `Y'' = Y'.pullLeft s (s+N)` and
   `m' = pullLeftMorph θ Y' s (s+N) = e_{Y_1} ⊗ m`. With `I_1 = J_{B' - {s}}(Y'')`, `I_2 = J_{B' -
   {s+N-1}}(Y')`, `I_3 = J_{B'}(Y')`: (3) is [library:
   `KLRWObject.IsGluedMinuscule.mul_pullLeftMorph_mem`], (4) is [library:
   `….mem_cyclotomicIdeal_of_mul_mem`, needs the units], (5) is [library:
   `….cyclotomicIdeal_eq_sup_span`], all in `FreeStrand/GluedBlockIdeal.lean`, for every state with
   minuscule blocks, so with free strands and a second block.
2. *The hypothesis is used twice.* `β∘κr` and `β∘κl` are bi-placements of `(P_1, P)`
   (`BiPlacement.compSnd`): the strand `i` counts as a fixed strand, right of the window or between
   the windows. Their states are `Y'` and `Y''`, their glued crossings are `B' - {s+N-1}` and `B' -
   {s}`. So `R := D_1 ⊠_{β∘κr} D` is a resolution for `I_2` and `L := D_1 ⊠_{β∘κl} D` one for `I_1`.
3. *The big cone.* `Z = M_1 ⊠_β K`. Its summands `(a, b)` form a block equal to `R`. On the summands
   `(a, c)` the differential inside the block is `d_1 ⊗ 1 - (-1)^{|a|} 1 ⊗ κl(d)`, so the block is
   `L` one degree higher, after the change of basis by the sign `(-1)^{|c|}`. The part from `(a, c)`
   to `(a, b)` is `(-1)^{|a|} ĝ_a ⊗ φ_cb`. As rank take the degree on the first block and `H +`
   degree on the second one, `H` large: then `Z` is triangular. The two blocks are resolutions by
   [library: `IsBlockRetract.isResolutionOn`] for the matrices `±ĝ`; boundaries `{x (u_1 ⊗ κr u) ∈
   I_2}` and `{x (u_1 ⊗ κl u) ∈ I_1}` (the sign is `+` where `|c| = 0`).
4. *Lemma S:* `e_{Y_1} ⊗ (κr(vu) - e) ∈ I_2`. Put `p = v_1 u_1`, `w = κr(vu)`. By (S) for `R`, `p ⊗
   w - e ⊗ e ∈ I_2`. By (R1) for `D_1` at the placement `β(·, Y⁺)`, `(p - e) ⊗ e ∈ J_{B_1}(Y') ⊆
   I_2` [library: `cyclotomicIdeal_mono`]. As `I_2` is a left ideal and the factors commute, `(p -
   e) ⊗ w = (e ⊗ w)((p - e) ⊗ e) ∈ I_2`. Subtract.
5. *(6) of Lemma AC.* The lowest summands of the upper block are `(a, c)` with `|a| = |c| = 0`. The
   sum over the lower block is `u_{1,a} ⊗ (φ_0 κr(u))_c = u_{1,a} ⊗ κl(u_c) m κr(vu)`, and
   `u'_{(a,c)} m' = u_{1,a} ⊗ κl(u_c) m`. The difference is `(u_{1,a} ⊗ κl(u_c) m) · (e ⊗ (κr(vu) -
   e)) ∈ I_2` by Lemma S. (7) is (S) for `L`, with `y⁰ = v_1 ⊗ κl(v)`.
6. Lemma AC with `k = 0`: `Z` with `u_1 ⊗ κr u` and `v_1 ⊗ κr v` is a resolution for `I_3` ((S)
   holds as `I_2 ⊆ I_3`).
7. *Retract.* `ĝ_a ⊗ f` and `ĝ_a ⊗ g` make `M_1 ⊠ M⁺` a retract of `Z`: they have degree 0 and
   commute with `d_1 ⊗ 1` and with the signs `(-1)^{|a|}`. The row `v_1 ⊗ h` gives the last
   condition of Lemma R: in `(v_1 ⊗ h) d_Z` the part `v_1 d_1 ⊗ h` is zero, since `v_1` has degree
   0, and the rest is `v_1 ⊗ h d_K` with sign `+`. Lemma R gives the claim. ∎

**Theorem 1** [paper]. *(a) A tower `D_2` (one red strand, then tests of one strand) has (R1).* *(b)
If `D_1` has (R1) and minuscule blocks and `D_2` is a tower, then `D_1 ⊠_β D_2` is a resolution for
all `β`.* *(c) If moreover `D` is a retract of `D_1 ⊠_β D_2` as in Lemma R, `D` is a resolution.*

*Proof.* (b) Induction with base and step. (a) (b) for the empty left block: a placement `ι` of `P`
is a bi-placement of `(∅, P)`, and `(empty) ⊠ D_2 = ι D_2`. (c) Lemma R. ∎ In the Lean file these
three conclusions are deduced from the statements above them (`IsStrandTower.resolvesBeside`,
`.isUniversalResolution`, `.isResolution_of_retract`), so the statements fit together.

More than two blocks: `D_1 ⊠ D_2` over `P'` has (R1), as placements compose, so (b) can be repeated.

## 6. The general form, and other proofs that were considered

**Theorem 1'** (`AugmentedBlock.IsResolution.resolvesBeside`) [paper, shorter proof]. *Let the
parameters be units, `D_1`, `D_2` blocks with minuscule words over `P_1`, `P_2`, resolutions over
`A_{P_1}`, `A_{P_2}`. Then `D_1 ⊠_β D_2` is a resolution for all `β`.*

*Proof.* Let `C_i` be the cube of `(Y_i, B_i)` over `P_i` with `u = v = e` at its first summand; it
exists and is a resolution [library: `exists_hasCubeMaps_cubeStates`,
`FreeStrand/CubeExistence.lean`; `HasCubeMaps.isResolutionOn`, `FreeStrand/CubeResolution.lean`].
`D_i` and `C_i` give projective resolutions of the same module, so there are chain maps `α_i : D_i →
C_i`, `γ_i` back, homotopies `α_i γ_i ≃ 1`, `γ_i α_i ≃ 1`, and `α_i u_{C_i} ≡ u_i` modulo the ideal.
All are matrices over `A_{P_i}`, so `α_1 ⊗ α_2`, `γ_1 ⊗ γ_2` are homotopy equivalences between `D_1
⊠ D_2` and `C_1 ⊠ C_2`, and `(α_1 ⊗ α_2)(u ⊗ u) ≡ u_1 ⊗ u_2` modulo `J`. Here `x ⊗ y - x' ⊗ y' = (e
⊗ y)((x - x') ⊗ e) + (x' ⊗ e)(e ⊗ (y - y'))`, and the last part of Lemma 2 is used. (E), (B), (S)
pass through such an equivalence. Finally `C_1 ⊠_β C_2` has the states and the leading maps of the
cube of `β(Y_1, Y_2)`: by induction on the last block, with the order "right block first" of
`cubeProduct`; the leading maps start at `|a| = 0`, where the sign is `+`, and `m' = e ⊗ m`. So
[library: `HasCubeMaps.isResolutionOn`] applies to it. ∎

Extra cost in Lean: comparison as matrices, homotopy invariance, "product of placed cubes is a
cube": about 600 lines.

Use: a block could then be certified in any way over its own algebra, also by today's
`IsBlockRetract` with its own cube.

*Freeness and Künneth.* It would show that `A_{P'} e` is a free right module over `A_{P_1} ⊗
A_{P_2}`. The library has `blockBasis` (`Basis/BlockBasis.lean`), a basis over `S` of each `klrwHom`
by block diagrams and shuffles, and spanning statements (`Basis/RelativeBlock.lean`). Missing: that
`blockHom` is `A_{P_1} ⊗ A_{P_2}` (injectivity of `⊗`), the freeness as a module, flatness of the
standard modules over `S`, and a Künneth theorem for these complexes. Longest.

*The induction of section 5* binds the strands of `b` while `a` is bound all the time. It needs from
the library only the exact sequence, the cone and the retract, and is the shortest.

## 7. Statement 2: the consumer

`W` has two red strands and weight 0; `Y_k` (`k ∈ κ`) is a named family [library: `IsNamedFamily`];
`ℓ_k = Y_k.lastBlockLength`; `m_kl = moveElt θ Y_k Y_l`. For each `k` a block `D_k = (M_k, Y_k, all
glued, u_k, v_k)`.

### 7.1 What is tested (`IsBlockCone`)

* (C1) The summands of `T` are those of the `M_k`, with degrees raised by `ℓ_k`; the diagonal block
  of `k` is `M_k`.
* (C2) A component from block `k` to block `l ≠ k` is zero unless `ℓ_k > ℓ_l`. (Order the blocks by
  `ℓ`.)
* (C3) **Leading identity**, for `ℓ_k = ℓ_l + 1`, for `a` in `M_k` and `b` in `M_l` of degree 0:
  `X_ab = u_{k,a} · m_kl · v_{l,b} + Σ_c w_ac (d_l)_cb`, with witnesses `w`; `w = 0` can always be
  reached, see 7.3.
* (C4) `d·d = 0` between different blocks: `d_k X_kl + Σ_j X_kj X_jl + X_kl d_l = 0` for `ℓ_k >
  ℓ_l`, `j` with `ℓ_k > ℓ_j > ℓ_l`.
* (C5) The entries of `X` absorb the idempotents. (Part of the raw check of a certificate,
  `RawCertificate.check`.)

**Theorem 2** (`IsBlockCone.exists_isAugmentedCone`, `.exists_projectiveResolution`) [paper, and
proved in Lean]. *If the
parameters are units, the tests hold, each `D_k` is a resolution, and only `Y_{k₀}` has `ℓ = 0`,
then `T` is a projective resolution of the cup module of `Y_{k₀}`.*

*Proof.* Let `w_k` be `u_k`, extended by 0 to `T`. The fields of [library: `IsAugmentedCone`,
`FreeStrand/AugmentedCone.lean`]: `exists_mem`, `disjoint`, `hi_le_lo`, `isTriangular`,
`leftComponent_eq_zero` are (C1), (C2) (inside a block the rank follows the degree).
`mul_idemMorph`, `eq_zero`: the conditions on `u_k`. `isResolutionOn_block`: the block is a retract
of `M_k` by identity matrices, degrees raised by `ℓ_k` [library: `IsBlockRetract.isResolutionOn`];
the ideal is `standardIdeal θ Y_k` [library: `cyclotomicIdeal_gluedBlock_blackCrossings`, needs the
units and `IsBlockMinuscule`]. `exists_sub_mem`: `v_k` and (S). `sum_sub_mem`: multiply (C3) by
`u_l`: `Σ_b X_ab u_{l,b} - u_{k,a} m_kl = u_{k,a} m_kl (v_l u_l - e) + Σ_c w_ac (d_l u_l)_c`. The
first term is in the left ideal by (S), the second by (B): the row `(d_l)_c·` is a boundary. Terms
with `|b| > 0` vanish as `u_l` does. Then [library: `IsAugmentedCone.projectiveResolution`,
`FreeStrand/NamedAugmentedCone.lean`]. ∎

The resolution statement for `D_k`: `Y_k = red_1 w_a red_2 w_b` is `β(red_1 w_a, red_2 w_b)` with no
free strands. All crossings except the one before `red_2` are glued, and these are
`Y_k.blackCrossings`. Theorem 1 (c) with the towers of `w_a`, `w_b`. An empty word gives the block
with one summand. If one of the words is empty, the last retract is the identity.

### 7.2 `d·d = 0`, and what can be left out
* Inside a block: no test. It is `d_k d_k = 0`, which follows from the chain maps and `f g = 1`
  (Lemma R, remark b); no other block contributes, because components do not go back up
  (`sum_comp_eq_zero_of_blocks`).
* Between different blocks: (C4) must be tested if the explicit components are part of the claim. It
  does not follow from the rest (section 11, test 7: with `X_20 = 0` everything else holds, `d·d ≠
  0`).
* **Theorem 3** (`IsBlockDecomposition.exists_isBlockCone`) [paper, and proved in Lean]. *If the `D_k` are resolutions,
  components between the blocks that pass all tests exist, with `w = 0`.* So "there is a resolution
  of the cup module with exactly these summands" needs **no data and no test between the blocks**.
  *Proof.* As in `FreeStrand/StandardConeExistence.lean`: descending induction on `n`; the blocks
  with `ℓ ≥ n + 1` resolve the boundaries of the complex of standard modules in degree `n`, the
  blocks with `ℓ = n` the sum of these modules. Take `X = u_k m_kl v_l` as matrix in [library:
  `exists_isResolutionOn_cone`, `Exactness/ConeExtension.lean`]. It absorbs the idempotents and `(y
  X) u_l ≡ (y u_k) m_kl`, so on classes it is the differential of the standard complex. Its square
  is zero (`hmN`) and it is exact (`hinj`), both in the library, used in the same way in
  `StandardConeExistence.lean` and `AugmentedCone.isResolutionOn`. The library's complex of standard
  modules is indexed by chosen states of the far classes; `u_k`, `v_k` are multiplied by far
  morphisms as in `IsAugmentedCone.withFarReps`, and `u_k m_kl v_l` stays the same since `m` is
  natural [library: `farMorph_mul_moveElt`, `moveElt_mul_farMorph`]. ∎ The components it gives are
  not computed and not known to be homogeneous.

### 7.3 Why rows
The identity (C3) holds for some `w` iff `X_a u_l - u_{k,a} m_kl ∈ standardIdeal`
(`exists_row_eq_iff`) [paper]: `X_a - u_{k,a} m_kl v_l` is a row of degree 0, its product with `u_l`
is `≡ X_a u_l - u_{k,a} m_kl` by (S), and (B) turns "in the ideal" into "boundary". The column form
`X_a u_l = u_{k,a} m_kl + Σ_c w_ac (d_l u_l)_c` says less in general: the `(d_l u_l)_c` generate the
ideal only if `v_l u_l = e` exactly. They do in `IsRetractCone`, where the complex starts with `A
e_Y` itself. Example [computed, section 11, test 6]: D4, state `a12b1243` (red strands `a`, `b` with
label `ω_1`), `M_0 = A ĝ` with `ĝ = x2 x4 s2 s4` at the state `ab112243`: `vu - e` has two terms,
lies in the ideal, and is not in the left ideal of the entries of `d u`.

`w = 0` is reachable: replace `T` by `(1 - w) T (1 + w)`, with `w` as a map of degree 0 from block
`k` to block `l`. A generator that starts the lift with `u_k m_kl v_l` has it at once.

### 7.4 Cost
| test | matrices | remark |
| --- | --- | --- |
| (C3), `w = 0` | `u_k · m_kl · v_l`, one row per summand of degree 0 | `m_kl` has at most one word per colour; most `m_kl = 0`, then `X_ab = 0`, no product |
| (C4) | `d_k · X_kl`, `X_kl · d_l`, `X_kj · X_jl` | the expensive one; only degrees `n → n - 2` |
| (C5) | `ĝ · X`, `X · ĝ` | one product per entry and side |
| last retract | `f · d`, `d_M · f`, `d · g`, `g · d_M`, `f · g`, `v g f + h d` with `d` of `M_a ⊠ M_b` | per block, counted in `docs/plan-type-e.md`, §11.29 |

## 8. Points where the proofs could go wrong

1. *Left absorption.* `IsBlockRetract` asks only `f ĝ = f`, `g ĝ = g`. In step 7, `(d_1 ⊗ 1)(ĝ ⊗
   f) = (ĝ ⊗ f)(d_1 ⊗ 1)` needs `ĝ f = f` and `ĝ g = g` too. It is a field of `IsStrandStep`. It
   costs nothing if one replaces `f`, `g` by `ĝ f`, `ĝ g`: all other identities stay true (`d_M ĝ =
   d_M`, `f ĝ = f`). Then `u⁺ = ĝ f u`, `v⁺ = v g`.
2. *Units.* Used only for (4) of the exact sequence and for `J = standardIdeal` and the cup module.
   The placing map, products, Lemma AC and Lemma R hold for all parameters.
3. *First strand black.* The library's `IsBlockMinuscule` needs a red first strand,
   `IsGluedMinuscule` does not. The step uses only the second, so black free strands at the left end
   are allowed.
4. *`N = 1`.* `P` is one red strand, `K` has two summands, `m` is one crossing, `B' - {s}` and `B' -
   {s + N - 1}` are both `β(B_1, ∅)`. Fine. *No free strands, one block, empty block, both blocks
   empty:* cases of the statements, no separate proof.
5. *Window at the right end, or touching windows.* Only `s_1 + N_1 ≤ s_2` is used; crossings then
   differ by at least 2, since the last crossing of the first window is `s_1 + N_1 - 2`.
6. *Degrees in `Z`.* `d_1` lowers `|a|`, so from `(a, c)` with `|a| = 0` only `φ` reaches the lower
   block, with the sign `+`.
7. *`(p - e) ⊗ w = (e ⊗ w)((p - e) ⊗ e)`* uses `w = e w e`; true as `u e_Y = u` and `e_Y v = v`. The
   second is a condition on the data (`idemMorph_mul_v`), otherwise replace `v` by `e v`.
8. *`B_1` arbitrary.* Lemma 2 needs that the first red strand of each block of `B_1` is in the
   window; it is, by `exists_first`.

## 9. Minimality, rings, parameters; what is not proved

* *M3* (`Hom_A(P_•, L)` has zero differential):
  `KLRWObject.IsMinuscule.leftChainComplex_d_comp_eq_zero` (`Minuscule/Minimal.lean`) uses only `T`
  and the entries between summands in the far class, not how exactness was proved. It applies
  unchanged. As noted in plan §11.21, M3 does not say that the complex is minimal; for that no
  component may be an isomorphism of summands and the summands must be indecomposable. Inside the
  blocks this can be read off the data. With Theorem 3 the components between blocks are unknown, so
  there M3 follows only if no two far-class summands have neighbouring degrees (the case of all even
  degrees).
* *Rings.* All tests are equations, so they pass along `ψ : S → R` (`IsStrandTower.baseChange`,
  `IsBlockCone.baseChange`; base change commutes with placing since both are defined on words). The
  resolution statement is concluded over `R`, where the parameters must be units. So tests over
  `ℤ[1/N]` with parameters 1 (`Certificate/IntAway.lean`, scaled integers as in
  `Certificate/RetractConeScaled.lean`) serve all rings in which `N` is a unit. Different blocks may
  use different `N`.
* *Parameters.* Only the final resolution is rescaled:
  `IsAugmentedCone.exists_projectiveResolution_rescale` (`Certificate/RetractConeParams.lean`) takes
  `IsAugmentedCone`, which Theorem 2 gives. No rescaling of towers is needed.
* *Not proved here:* a homogeneous version of Theorem 3; that a minimal `f`, `g` exist. That a
  checker on raw data is sound is proved in Lean since then (row 13 of section 10).

## 10. Plan for the formalization (sizes are guesses, in lines)

| no. | lemma | lines | kind |
| --- | --- | --- | --- |
| 1 | `Placement`: moves, states, `obj_strandGenSeqEnd`, transfer of `SameBlack`, `AtCross`, `BothRed`, braid conditions | 150 | **proved in Lean**, see below |
| 2 | `S`-algebra structure on `IsIdempotentElem.Corner` (not in Mathlib), `existsUnique_hom` | 220 | **proved in Lean**, without the corner |
| 3 | functor, additivity, `hom_unop_flip`, entries of placed complexes, base change | 90 | **proved in Lean** |
| 4 | `BiPlacement`, `tmul`, Lemma 3, `compSnd`, `tmul x (κ y)` | 200 | **proved in Lean** |
| 5 | `BiPlacement.prod`, its `leftIdem`, `leftComponent`, `d·d = 0` | 180 | **proved in Lean** |
| 6 | glued crossings in windows: Lemma 2, `max'`, `lastBlockFirst`, `erase`, `pullLeft`, `m' = e ⊗ m` | 220 | **proved in Lean**, see below |
| 7 | `AugmentedBlock`, `place`, `prod`, `single`, change to `IsResolutionOn` | 150 | **proved in Lean** |
| 8 | Lemma AC, Lemma R | 160 | **proved in Lean**, see below |
| 9 | cone of a chain map; the two blocks of `Z` with the signs | 180 | **proved in Lean** |
| 10 | Lemma S, `1 ⊗ f`, `1 ⊗ g`, step, base, glue | 330 | **proved in Lean** |
| 11 | row criterion, `IsBlockCone` to `IsAugmentedCone`, `d·d` lemma, base change | 260 | **proved in Lean**, see below |
| 12 | Theorem 3 | 200 | **proved in Lean**, see below |
| 13 | checker and soundness on raw data | 600 to 900 | **proved in Lean**, see below |

Order: 8 and 11 first (they do not need placing, and 11 can be tried on today's certificates), then
1 to 7, 9, 10, 13; 12 when wanted. All rows are done.

**Rows 1 to 5 in Lean** (2119 lines in ten files; the guess was 840). Of these, about 490 lines are
not in the plan: placements from lists of strands, examples, degrees, general lemmas on
homomorphisms that do not preserve the unit.

| statement | declaration | file |
| --- | --- | --- |
| placement, moves, a window in a window | `KLRW.Placement`, `.obj_strandGenSeqEnd`, `.comp` | `Placement/Basic.lean` |
| Proposition 1 | `KLRW.Placement.hom`, `.hom_wordMorph`, `.existsUnique_hom` | `Placement/Hom.lean` |
| functor, reflection, base change, entries of placed complexes | `KLRW.Placement.functor`, `.hom_unop_flip`, `.hom_baseChange`, `.leftComponent_map_functor` | `Placement/Functor.lean` |
| degrees | `KLRW.Placement.hom_mem_grading`, `KLRW.BiPlacement.tmul_mem_grading` | `Placement/Grading.lean` |
| two windows | `KLRW.BiPlacement`, `.compFst`, `.compSnd`, `KLRW.Placement.compBi`, `.ofEmptyFst` | `Placement/BiPlacement.lean` |
| Lemma 3, `x ⊗ κ(y)` | `KLRW.BiPlacement.tmul`, `.tmul_mul_tmul`, `.tmul_hom_right` | `Placement/TensorProduct.lean` |
| product complex | `KLRW.BiPlacement.prod`, `.leftComponent_prod`, `.leftD_prod_tmul`, `.prod_map_functor_right` | `Placement/ProductComplex.lean` |
| states `L x R` and `L x₁ M x₂ R` from lists | `KLRW.Placement.ofList`, `KLRW.BiPlacement.ofList`, `.append` | `Placement/OfList.lean` |

Everything holds for every graph, every commutative ring and all parameters. The proofs found no
error in sections 2 and 3. Differences from section 12:
* The homomorphism is `x ↦ c · F x`, where `F` is the unital homomorphism from the free algebra and
  `c = Σ_X e_{ιX}` commutes with its image. So no algebra structure on a corner is needed, and only
  the relation `id_sum` uses `c`. This settles risk 1.
* `redMap` is a plain function. That it is injective follows from the states
  (`KLRW.Placement.redMap_injective`), and that it is increasing is not used.
* `tmul` is a bilinear map. `tmul_idemMorph` is called `tmul_idemMorph_idemMorph`.
* `d·d = 0` comes from Mathlib's Kronecker products of matrices, with no casts. This settles risk 2.
  The signs are those of `RawCertificate.cubeProduct`, compared by reading, not by a theorem.

**Rows 8 and 11 in Lean** (968 lines with the part of row 7 that they need; the guess was 420):

| statement | declaration | file |
| --- | --- | --- |
| Lemma AC | `KLRW.IsResolutionOn.cone_of_augmentation` | `Exactness/AugmentedConeLemma.lean` |
| augmented block, (E), (B), (S) | `KLRW.AugmentedBlock`, `KLRW.AugmentedBlock.IsResolution` | `FreeStrand/AugmentedBlock.lean` |
| Lemma R | `KLRW.AugmentedBlock.IsResolution.of_retract` | same file |
| row criterion (7.3) | `KLRW.AugmentedBlock.IsResolution.exists_row_eq_iff` | same file |
| (C1) to (C3), Theorem 2 | `KLRW.IsBlockCone`, `.exists_isAugmentedCone`, `.exists_projectiveResolution` | `FreeStrand/BlockCone.lean` |
| `d·d` only between blocks (7.2) | `KLRW.sum_comp_eq_zero_of_blocks` | same file |
| base change, other parameters | `KLRW.IsBlockCone.map_baseChange`, `.exists_projectiveResolution_rescale` | same file, `Certificate/BlockConeParams.lean` |

The proofs found no gap in sections 4 and 7. The statements differ from those of section 12, always
towards fewer hypotheses:
* Lemma AC has any element `e` with `e m = m` in place of the state `Y'`, and `I_2 + A m` is written
  into the conclusion.
* In Lemma R neither `h ∈ C_1` nor `v_M = v g` is assumed, and the equation of rows is needed in
  degree 0 only.
* `u` and `v` are called `augmentation` and `lift`. An augmented block does not ask that they absorb
  idempotents on the left; the step of the induction (row 10) will need this as an extra hypothesis.
* `IsBlockCone` has no rank function and no intervals: they are constructed
  (`KLRW.exists_rank_of_blocks`). The witness `w` of (C3) stands inside an existence statement.

*Test of the definition:* every cone over retracts of standard resolutions is an `IsBlockCone`
(`KLRW.IsRetractCone.isBlockCone`, `FreeStrand/RetractConeBlocks.lean`), so the certificates for
`sl₄ ω₂` in the build are instances. Theorem 2 gives back the theorem on these cones,
`KLRW.IsRetractCone.projectiveResolution`.

**Rows 6, 7, 9 and 10 in Lean** (1908 lines in nine files, and 141 for the example; the guess was
880):

| statement | declaration | file |
| --- | --- | --- |
| Lemma 2, the last block, the diagram of the moving strand in a window | `KLRW.Placement.isGluedMinuscule_obj`, `.lastBlockFirst_union_image_crossing`, `.hom_pullLeftMorph`, `KLRW.BiPlacement.isGluedMinuscule_obj` | `Placement/GluedCrossings.lean` |
| blocks in windows, products, one summand | `KLRW.AugmentedBlock.place`, `.prod`, `.single` | `Placement/AugmentedBlock.lean` |
| (R1), (R2), the base | `KLRW.AugmentedBlock.IsUniversalResolution`, `.ResolvesBeside`, `.IsUniversalResolution.resolvesBeside_single` | same file |
| cone of a chain map | `CategoryTheory.IdempotentSumComplex.ChainMap.cone` | `Exactness/MappingCone.lean` |
| chain maps give retracts of blocks | `KLRW.isBlockRetract_of_chainMap` | `Exactness/LeftMappingCone.lean` |
| a block of a complex that is given by an injection of summands | `KLRW.isResolutionOn_of_embedding` | `Exactness/BlockEmbedding.lean` |
| the cone resolves the module with one more glued crossing (steps 1, 3, 5, 6) | `KLRW.AugmentedBlock.IsResolution.cone`, `.cone_of_isGluedMinuscule` | `FreeStrand/AugmentedBlockCone.lean` |
| `1 ⊗ φ`; the product with a cone is a cone | `KLRW.BiPlacement.prodMap`, `.prodConeEquiv`, `.leftComponent_prod_cone` | `Placement/ProductChainMap.lean` |
| Lemma S; product with a retract (steps 4, 7) | `KLRW.AugmentedBlock.IsResolution.tmul_sum_sub_mem`, `.prod_cone`, `.prod_of_retract` | `Placement/ProductAugmented.lean` |
| tests of one strand, the step | `KLRW.AugmentedBlock.StrandStep`, `.ResolvesBeside.of_strandStep` | `Placement/StrandTower.lean` |
| Theorem 1 (a) | `KLRW.AugmentedBlock.IsStrandTower.isMinusculeResolution` | same file |
| Theorem 1 (b), also for more than two blocks | `KLRW.AugmentedBlock.IsMinusculeResolution.resolvesBeside`, `.prod` | same file |

Theorem 1 (c) is Lemma R applied to the product and has no name of its own. The parameters are
units, as in section 5; the graph and the commutative ring are arbitrary. The proofs found no gap in
section 5. Differences from sections 5 and 12:
* *Signs.* The differential of the cone is `d` on the summands `b`, `d` on the summands `c`, and
  `(-1)^{|c|} φ` between them, where (T2) has `-d` and `φ`. The two complexes are isomorphic by
  signs on the summands `c`. **A program that writes data for Lean has to use the signs of Lean, for
  `f`, `g` and `h` too.**
* `StrandStep` is the list of tests (T1) to (T4), without `v⁺ = v g` and without absorption on the
  left for the lifts: the proof does not use them. It is data, not a proposition: the maps `φ`, `f`,
  `g`, `h` are part of it.
* It is not assumed that all crossings are glued. `D` and `E` can have several blocks and free
  strands; the new strand is the last one of the last block.
* What the step needs of `D_1` is one property, `IsMinusculeResolution`: minuscule blocks, (R1), and
  an augmentation that absorbs idempotents on the left. The product of `D_1` with a tower has it
  again.
* If `φ` satisfies (T1), the cone itself is a step, with `f = g = 1` and `h = 0`
  (`KLRW.AugmentedBlock.StrandStep.ofCone`). So the other tests ask for nothing that is not there.

*Test of the definition:* the smallest step for two adjacent labels, the complex of two summands
that binds one black strand to a red one, written out in `Placement/StrandTowerExample.lean`
(`KLRW.Placement.Examples.stepR1`).

**Row 12 in Lean** (725 lines in three new files; the guess was 200). The older proof for cubes,
`KLRW.IsStandardDecomposition.exists_isStandardCone`, is now the special case where the augmentation
has one entry, and lost 189 lines:

| statement | declaration | file |
| --- | --- | --- |
| a complex divided into resolutions, without a condition between the blocks | `KLRW.IsAugmentedDecomposition`, `KLRW.IsBlockDecomposition` | `FreeStrand/AugmentedCone.lean`, `FreeStrand/BlockCone.lean` |
| a matrix that induces the differential of the complex of standard modules | `KLRW.InducesMoves`, `KLRW.IsLeadingMatrix`, `KLRW.leadingMatrix` | `FreeStrand/AugmentedCone.lean`, `FreeStrand/AugmentedConeExistence.lean` |
| one step of the induction | `KLRW.IsAugmentedDecomposition.exists_isLeftDifferential_succ` | `FreeStrand/AugmentedConeExistence.lean` |
| the components exist, for the chosen states and for named states | `.exists_isLeftDifferential_of_isLeadingMatrix`, `.exists_isAugmentedCone` | same file, `FreeStrand/BlockConeExistence.lean` |
| Theorem 3 | `KLRW.IsBlockDecomposition.exists_isBlockCone` | `FreeStrand/BlockConeExistence.lean` |
| a resolution from a finite family of blocks | `KLRW.exists_projectiveResolution_of_blocks` | same file |
| the same for data that pass their tests | `KLRW.Certificate.RawBlockCone.exists_projectiveResolution_of_blocks` | `Certificate/Strand/RawBlockCone.lean` |

What the theorem says: the components between the blocks exist, and those of lowest degree are
`u_k m_kl v_l`, so `w = 0`. It does not compute the others, and it says nothing about their degrees.
One point was missing on paper: `u_k m_kl v_l` has to absorb the idempotents on the left, so `u_k`
must. The blocks of Theorem 1 have this property. Any other block gets it by multiplying `u_k` with
the idempotents, which changes nothing else (`KLRW.AugmentedBlock.normalize`). So the final theorem
has no extra hypothesis. Of the parameters, the existence of the components needs only `t` and `u`
to be units; `r` is needed to know that a block resolves the standard module.

**Row 13 in Lean** (3700 lines in 14 files, 151 of them for reading the file; the guess was 600 to
900, for a checker that reuses more):

| statement | declaration | file |
| --- | --- | --- |
| raw data and the complex that they describe | `KLRW.Certificate.IsGivenBy`, `KLRW.Certificate.RawBlock.Describes` | `Certificate/Strand/GivenComplex.lean`, `RawBlock.lean` |
| raw windows and products of diagrams | `KLRW.Certificate.RawWindow.interp_elt`, `KLRW.Certificate.interp_concat` | `RawPlacement.lean` |
| raw matrices as chain maps | `KLRW.Certificate.RawMatrix.isChainMap_of_check` | `RawChainMap.lean` |
| test of a retract | `KLRW.Certificate.RawRetract.check`, `.exists_isRetract_of_check` | `RawRetractCheck.lean` |
| test of one strand, of a tower | `KLRW.Certificate.RawStrandStep.check`, `KLRW.Certificate.checkTower`, `.exists_isStrandTower` | `RawStrandStep.lean`, `RawTower.lean` |
| test of a block with two red strands | `KLRW.Certificate.RawPairBlock.check`, `.exists_isResolution` | `RawPairBlock.lean` |
| test of the whole complex | `KLRW.Certificate.RawBlockCone.check`, `.exists_projectiveResolution` | `RawBlockCone.lean` |
| rows by the faster test of plan §11.32 | `KLRW.Certificate.checkRowsEq`, `.leftEntry_eq_of_checkRowsEq` | `RowSum.lean` |

So there are two theorems for data, both for all unit parameters:
* *with the components between the blocks:* the complex of the file is the complex of a projective
  resolution (`.exists_projectiveResolution`);
* *with the blocks alone:* the cup module has a projective resolution with the summands of the file
  (`.exists_projectiveResolution_of_blocks`). No matrix between blocks is read, and `d·d = 0` is not
  tested.

The data come from `scripts/klrw_strand_blocks.py`, a program for small cases. Lean does not trust
it. Neither theorem says that the resolution is minimal.

*Cases* [computed]. "Blocks" is the time for the tests of the blocks, "all" for these and the whole
complex, each without compiling the library and with reading the file:

| case | summands | blocks | all | in the build |
| --- | --- | --- | --- | --- |
| `sl₃ ω₁` | 12 | | accepted | no |
| `sl₄ ω₂` | 88 | | 6 s | **yes**, both theorems, `Certificate/Cases/Sl4Omega2Strand.lean` |
| `D₄ ω₁` | 430 | 8 s | 11 s | no |
| `sl₅ ω₂` | 536 | 8 s | 12 s | no |

* For `D₄ ω₁` I also let Lean prove the theorem with the blocks alone, from a file in which the
  matrices between the blocks are deleted: 10 s in all. With the cone of cubes this case has 512
  summands.
* *Controls:* 63 files for `sl₄ ω₂` and 6 for `D₄ ω₁`, each with one mistake, are all rejected.
* *At 10 strands that program is too slow.* Since then `klrw_gen strands` computes the blocks alone in
  a compiled program. From its files Lean accepts `D₅ ω₁` and `sl₆ ω₂` in about 70 s each, by the
  theorem with the blocks alone (`docs/plan-type-e.md`, §11.35). With summands split into
  indecomposable pieces it takes 12 minutes for `D₅ ω₅`, which has 12 strands (§11.37).
* *For `E₆ ω₁`* the checker still looks up summands in lists, from the front. That is fine for some
  hundred summands. For 10⁵ it needs tables or a file in parts.

* **Risk 1** (settled): the homomorphism to a corner. The relations are stated with `Fin (P.numStrands - 1)`,
  and `P'` has another number of strands, so every relation needs a transport of positions. `id_sum`
  is the only one that is not local.
* **Risk 2** (settled): objects of the product depend on both indices, the entries contain `if a = a'`. Work
  with values in `A_{P'}` and `tmul`, never with casts of morphisms.
* **Risk 3** (settled): `lastBlockFirst`, `max'`, `erase` of images of `Finset`s. It took 248 lines,
  for a union of an image with glued crossings to the left of the window.

## 11. Tests

With the Python normalizer of the repository. The programs and their data (blocks built strand by
strand, from the measurement of `docs/plan-type-e.md`, §11.29) are not in the repository. "Exact"
means: dimensions of graded pieces modulo 2147483647, parameters 1: `H_n = 0` for `n > 0` and `dim
H_0 = dim (A e_Y / J)`, with `J` spanned directly from its definition, in some states and low
degrees. All rows [computed].

| no. | what | result | control |
| --- | --- | --- | --- |
| 1, 2 | the placing map on 800 random words, `A_3` and `D_4`, random parameters | respects normal forms, two windows commute: 0 failures | wrong red label 96, dots shifted 201, overlapping windows 291 failures |
| 3, 4 | products of two blocks of `sl_4 ω_2` and `D_4 ω_1` | `d·d = 0` for both sign conventions; the blocks of `Z` as in step 3; leading identity; `1 ⊗ f`, `1 ⊗ g` | no sign: fails; other signs on the block: fail; `φ_0` doubled: fails |
| 5 | Theorem 1 for `sl_4 ω_2` and `D_4 ω_1`, with black and red free strands | exact: 192 pieces in 9 runs, 0 failures; 85 more pieces in 4 runs with other strands, 0 failures | one generator of `J` only: always fails; last summand removed: fails in 9 of the 13 runs, else not visible in the tested degrees |
| 6 | the minimal complex of two states of `D_4 ω_1` with two blocks | exact; `vu - e ∈ J`; the row identity of Lemma R | one row of `d_1` set to 0: fails (1 of 12 pieces) |
| 7 | Theorem 2 for `sl_3`, three blocks, 12 summands | (C3), (C4), exact in all 12 states, degrees -2 to 8, also with rescaled `u`, `v` | `X_10 = 0`, `X_20 = 0`: `d·d` and exactness fail |

## 12. The statements in Lean

The file imports `KLRW.FreeStrand.CubeExistence`, `KLRW.FreeStrand.RetractCone` and
`KLRW.Certificate.RetractConeParams` and opens `CategoryTheory` and `KLRWObject` in `namespace
KLRW`. Proofs that are missing are left out here; a statement without `:=` has no proof in Lean.
Where a short proof is shown, Lean accepts it, but it uses statements without a proof. This text is
not part of the library, and the names are proposals. The parts on placements, two windows, the
product, Lemma AC, Lemma R, `IsBlockCone` and Theorem 3 are superseded by the library (section 10);
they are kept because the other statements refer to them.

```lean
universe u u'

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {S : Type u'} [CommRing S]

/-! ## 1. Placing the strands of a small algebra next to further strands -/

/-- A strand with the red labels changed by `e`. -/
def StrandData.mapRed {n n' : ℕ} (e : Fin n → Fin n') : StrandData V n → StrandData V n'
  | .black i => .black i
  | .red m => .red (e m)

/-- A placement of the strands of `P` in a window of the strands of `P'`: the states of `P` are
continued to states of `P'` by fixed strands, black or red, to the left and to the right. -/
structure Placement {n n' : ℕ} (P : KLRWStructure Γ n) (P' : KLRWStructure Γ n') where
  /-- The number of strands to the left of the window. -/
  shift : ℕ
  /-- The window fits. -/
  shift_add_le : shift + P.numStrands ≤ P'.numStrands
  /-- The new names of the red strands. -/
  redMap : Fin n ↪o Fin n'
  /-- The labels of the red strands are the same. -/
  redStrands_redMap : ∀ m, P'.redStrands (redMap m) = P.redStrands m
  /-- The state of `P'` made from a state of `P`. -/
  obj : KLRWObject P → KLRWObject P'
  /-- Inside the window there are the strands of the state of `P`. -/
  strandSeq_obj : ∀ (X : KLRWObject P) (p : Fin P.numStrands),
    (obj X).strandSeq ⟨shift + p.1, by omega⟩ = (X.strandSeq p).mapRed redMap
  /-- Outside of the window the strands are fixed. -/
  strandSeq_obj_eq : ∀ (X X' : KLRWObject P) (q : Fin P'.numStrands),
    q.1 < shift ∨ shift + P.numStrands ≤ q.1 → (obj X).strandSeq q = (obj X').strandSeq q

namespace Placement

variable {n n' n'' : ℕ} {P : KLRWStructure Γ n} {P' : KLRWStructure Γ n'}
variable {P'' : KLRWStructure Γ n''} (ι : Placement P P')

/-- The position of a strand of the window. -/
def pos (p : Fin P.numStrands) : Fin P'.numStrands :=
  ⟨ι.shift + p.1, by have := ι.shift_add_le; omega⟩

/-- The position of a crossing of the window. -/
def crossing (k : Fin (P.numStrands - 1)) : Fin (P'.numStrands - 1) :=
  ⟨ι.shift + k.1, by have := ι.shift_add_le; omega⟩

/-- The crossings of the window that are the images of the crossings in `B`. -/
def crossings (B : Finset (Fin (P.numStrands - 1))) : Finset (Fin (P'.numStrands - 1)) :=
  B.image ι.crossing

/-- A move in the window. -/
def op : StrandGenOp P → StrandGenOp P'
  | .dot p => .dot (ι.pos p)
  | .cross k => .cross (ι.crossing k)
  | .idem => .idem

/-- The end of a word is placed at the end of the placed word. -/
theorem obj_strandGenSeqEnd (X : KLRWObject P) (ops : List (StrandGenOp P)) :
    ι.obj (strandGenSeqEnd X ops) = strandGenSeqEnd (ι.obj X) (ops.map ι.op)

/-- **The placing map exists and is unique**: a homomorphism of algebras without unit that maps
the diagram of a word at `X` to the diagram of the placed word at `ι.obj X`. -/
theorem existsUnique_hom (θ : KLRWParams S Γ) : ∃! φ : KLRWAlg θ P →ₙₐ[S] KLRWAlg θ P',
    ∀ X ops, φ (wordMorph θ X ops) = wordMorph θ (ι.obj X) (ops.map ι.op)

/-- The placing map. It sends `1` to the sum of the idempotents of the states `ι.obj X`. -/
noncomputable def hom (θ : KLRWParams S Γ) : KLRWAlg θ P →ₙₐ[S] KLRWAlg θ P' :=
  (ι.existsUnique_hom θ).choose

lemma hom_wordMorph (θ : KLRWParams S Γ) (X : KLRWObject P) (ops : List (StrandGenOp P)) :
    ι.hom θ (wordMorph θ X ops) = wordMorph θ (ι.obj X) (ops.map ι.op) :=
  (ι.existsUnique_hom θ).choose_spec.1 X ops

lemma hom_mem_klrwHom {θ : KLRWParams S Γ} {X Y : KLRWObject P} {a : KLRWAlg θ P}
    (ha : a ∈ klrwHom θ X Y) : ι.hom θ a ∈ klrwHom θ (ι.obj X) (ι.obj Y) := by
  have h (Z : KLRWObject P) : ι.hom θ (idemMorph θ Z) = idemMorph θ (ι.obj Z) :=
    ι.hom_wordMorph θ Z []
  rw [mem_klrwHom_iff] at ha ⊢
  rw [← h, ← h, ← map_mul, ← map_mul, ha]

/-- The placing map commutes with the reflection. -/
lemma hom_unop_flip {θ : KLRWParams S Γ} (a : KLRWAlg θ P) :
    ι.hom θ (KLRWAlg.flip θ a).unop = (KLRWAlg.flip θ (ι.hom θ a)).unop

/-- The placing functor. A complex `T` next to the fixed strands is `T.map (ι.functor θ)`. -/
noncomputable def functor (θ : KLRWParams S Γ) : KLRWCat θ P ⥤ KLRWCat θ P' where
  obj X := KLRWCat.of θ (ι.obj X.toKLRWObject)
  map g := ⟨ι.hom θ g.val, ι.hom_mem_klrwHom g.property⟩
  map_id X := KLRWCat.hom_ext (ι.hom_wordMorph θ X.toKLRWObject [])
  map_comp g h := KLRWCat.hom_ext (map_mul (ι.hom θ) h.val g.val)

instance (θ : KLRWParams S Γ) : (ι.functor θ).Additive where
  map_add {_ _ g h} := KLRWCat.hom_ext (map_add (ι.hom θ) g.val h.val)

/-- Minuscule words stay minuscule words in a window. (The same holds for
`BiPlacement.crossings`.) -/
theorem isGluedMinuscule [DecidableRel Γ.Adj] {Y : KLRWObject P}
    {B : Finset (Fin (P.numStrands - 1))} (h : Y.IsGluedMinuscule B) :
    (ι.obj Y).IsGluedMinuscule (ι.crossings B)

end Placement

/-- Two windows in the strands of `P'`, the first one to the left of the second one, with fixed
strands to the left, between and to the right. -/
structure BiPlacement {n₁ n₂ n' : ℕ} (P₁ : KLRWStructure Γ n₁) (P₂ : KLRWStructure Γ n₂)
    (P' : KLRWStructure Γ n') where
  /-- The number of strands to the left of the first window. -/
  shift₁ : ℕ
  /-- The number of strands to the left of the second window. -/
  shift₂ : ℕ
  /-- The first window is to the left of the second one. -/
  shift₁_add_le : shift₁ + P₁.numStrands ≤ shift₂
  /-- The second window fits. -/
  shift₂_add_le : shift₂ + P₂.numStrands ≤ P'.numStrands
  /-- The new names of the red strands of the first window. -/
  redMap₁ : Fin n₁ ↪o Fin n'
  /-- The new names of the red strands of the second window. -/
  redMap₂ : Fin n₂ ↪o Fin n'
  /-- The labels of the red strands of the first window are the same. -/
  redStrands_redMap₁ : ∀ m, P'.redStrands (redMap₁ m) = P₁.redStrands m
  /-- The labels of the red strands of the second window are the same. -/
  redStrands_redMap₂ : ∀ m, P'.redStrands (redMap₂ m) = P₂.redStrands m
  /-- The state of `P'` made from a state for each window. -/
  obj : KLRWObject P₁ → KLRWObject P₂ → KLRWObject P'
  /-- The strands of the first window. -/
  strandSeq_obj₁ : ∀ X₁ X₂ (p : Fin P₁.numStrands),
    (obj X₁ X₂).strandSeq ⟨shift₁ + p.1, by omega⟩ = (X₁.strandSeq p).mapRed redMap₁
  /-- The strands of the second window. -/
  strandSeq_obj₂ : ∀ X₁ X₂ (p : Fin P₂.numStrands),
    (obj X₁ X₂).strandSeq ⟨shift₂ + p.1, by omega⟩ = (X₂.strandSeq p).mapRed redMap₂
  /-- The other strands are fixed. -/
  strandSeq_obj_eq : ∀ X₁ X₂ X₁' X₂' (q : Fin P'.numStrands),
    ¬(shift₁ ≤ q.1 ∧ q.1 < shift₁ + P₁.numStrands) →
      ¬(shift₂ ≤ q.1 ∧ q.1 < shift₂ + P₂.numStrands) →
        (obj X₁ X₂).strandSeq q = (obj X₁' X₂').strandSeq q

namespace BiPlacement

variable {n₁ n₂ n₃ n' : ℕ} {P₁ : KLRWStructure Γ n₁} {P₂ : KLRWStructure Γ n₂}
variable {P₃ : KLRWStructure Γ n₃} {P' : KLRWStructure Γ n'} (β : BiPlacement P₁ P₂ P')

/-- The placement of the first window, for a fixed state of the second one. -/
def fst (X₂ : KLRWObject P₂) : Placement P₁ P' where
  shift := β.shift₁
  shift_add_le := by have := β.shift₁_add_le; have := β.shift₂_add_le; omega
  redMap := β.redMap₁
  redStrands_redMap := β.redStrands_redMap₁
  obj X₁ := β.obj X₁ X₂
  strandSeq_obj X₁ p := β.strandSeq_obj₁ X₁ X₂ p
  strandSeq_obj_eq X X' q hq := by
    by_cases h : β.shift₂ ≤ q.1 ∧ q.1 < β.shift₂ + P₂.numStrands
    · have hq' : q = ⟨β.shift₂ + (⟨q.1 - β.shift₂, by omega⟩ : Fin P₂.numStrands).1, by
        have := q.2; dsimp only; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hq', β.strandSeq_obj₂, β.strandSeq_obj₂]
    · exact β.strandSeq_obj_eq _ _ _ _ q (by omega) h

/-- The placement of the second window, for a fixed state of the first one. -/
def snd (X₁ : KLRWObject P₁) : Placement P₂ P' where
  shift := β.shift₂
  shift_add_le := β.shift₂_add_le
  redMap := β.redMap₂
  redStrands_redMap := β.redStrands_redMap₂
  obj X₂ := β.obj X₁ X₂
  strandSeq_obj X₂ p := β.strandSeq_obj₂ X₁ X₂ p
  strandSeq_obj_eq X X' q hq := by
    by_cases h : β.shift₁ ≤ q.1 ∧ q.1 < β.shift₁ + P₁.numStrands
    · have hq' : q = ⟨β.shift₁ + (⟨q.1 - β.shift₁, by omega⟩ : Fin P₁.numStrands).1, by
        have := q.2; dsimp only; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hq', β.strandSeq_obj₁, β.strandSeq_obj₁]
    · exact β.strandSeq_obj_eq _ _ _ _ q h (by omega)

/-- The glued crossings of both windows. -/
def crossings (B₁ : Finset (Fin (P₁.numStrands - 1))) (B₂ : Finset (Fin (P₂.numStrands - 1))) :
    Finset (Fin (P'.numStrands - 1)) :=
  (B₁.image fun k => ⟨β.shift₁ + k.1, by
    have := β.shift₁_add_le; have := β.shift₂_add_le; omega⟩) ∪
  B₂.image fun k => ⟨β.shift₂ + k.1, by have := β.shift₂_add_le; omega⟩

/-- The diagram `x ⊗ y`: `x` in the first window and `y` in the second one. -/
noncomputable def tmul (θ : KLRWParams S Γ) (x : KLRWAlg θ P₁) (y : KLRWAlg θ P₂) :
    KLRWAlg θ P' :=
  (∑ X₂, (β.fst X₂).hom θ x) * ∑ X₁, (β.snd X₁).hom θ y

/-- Diagrams in different windows commute. -/
theorem tmul_mul_tmul (θ : KLRWParams S Γ) (x x' : KLRWAlg θ P₁) (y y' : KLRWAlg θ P₂) :
    β.tmul θ x y * β.tmul θ x' y' = β.tmul θ (x * x') (y * y')

lemma tmul_idemMorph (θ : KLRWParams S Γ) (X₁ : KLRWObject P₁) (X₂ : KLRWObject P₂) :
    β.tmul θ (idemMorph θ X₁) (idemMorph θ X₂) = idemMorph θ (β.obj X₁ X₂)

lemma tmul_mem_klrwHom {θ : KLRWParams S Γ} {X₁ Y₁ : KLRWObject P₁} {X₂ Y₂ : KLRWObject P₂}
    {x : KLRWAlg θ P₁} {y : KLRWAlg θ P₂} (hx : x ∈ klrwHom θ X₁ Y₁) (hy : y ∈ klrwHom θ X₂ Y₂) :
    β.tmul θ x y ∈ klrwHom θ (β.obj X₁ X₂) (β.obj Y₁ Y₂) := by
  rw [mem_klrwHom_iff] at hx hy ⊢
  rw [← tmul_idemMorph, ← tmul_idemMorph, tmul_mul_tmul, tmul_mul_tmul, hx, hy]

open Classical in
/-- **The product of two complexes** in two windows. The index set is the product, the degrees are
added, and the differential is `d ⊗ 1 + (-1) ^ |a| (1 ⊗ d)`, with the degree `|a|` of the summand of
the first (left) complex. These are the signs of `RawCertificate.cubeProduct`. -/
noncomputable def prod {θ : KLRWParams S Γ} (M₁ : IdempotentSumComplex (KLRWCat θ P₁))
    (M₂ : IdempotentSumComplex (KLRWCat θ P₂)) : IdempotentSumComplex (KLRWCat θ P') where
  ι := M₁.ι × M₂.ι
  deg a := M₁.deg a.1 + M₂.deg a.2
  obj a := KLRWCat.of θ (β.obj (M₁.obj a.1).toKLRWObject (M₂.obj a.2).toKLRWObject)
  idem a := ⟨β.tmul θ (M₁.idem a.1).val (M₂.idem a.2).val,
    β.tmul_mem_klrwHom (M₁.idem a.1).property (M₂.idem a.2).property⟩
  -- fields that are proofs are left out
  d a b := ⟨(if a.2 = b.2 then β.tmul θ (M₁.d a.1 b.1).val (M₂.idem a.2).val else 0) +
      if a.1 = b.1 then (-1 : ℤ) ^ M₁.deg a.1 • β.tmul θ (M₁.idem a.1).val (M₂.d a.2 b.2).val
      else 0,
    ⋯⟩
  -- fields that are proofs are left out

/-- The second window is a window inside a larger second window. -/
def compSnd (β : BiPlacement P₁ P₃ P') (κ : Placement P₂ P₃) : BiPlacement P₁ P₂ P' where
  shift₁ := β.shift₁
  shift₂ := β.shift₂ + κ.shift
  shift₁_add_le := by have := β.shift₁_add_le; omega
  shift₂_add_le := by have := β.shift₂_add_le; have := κ.shift_add_le; omega
  redMap₁ := β.redMap₁
  redMap₂ := κ.redMap.trans β.redMap₂
  redStrands_redMap₁ := β.redStrands_redMap₁
  redStrands_redMap₂ m := (β.redStrands_redMap₂ _).trans (κ.redStrands_redMap m)
  obj X₁ X₂ := β.obj X₁ (κ.obj X₂)
  strandSeq_obj₁ X₁ X₂ p := β.strandSeq_obj₁ X₁ _ p
  -- fields that are proofs are left out

end BiPlacement

/-! ## 2. Augmented complexes and the two hypotheses of the induction -/

variable {n : ℕ} {P : KLRWStructure Γ n} {θ : KLRWParams S Γ}

/-- The data of a block: a complex, a state `Y` with a set of glued crossings, an augmentation `u`
from the summands of degree zero to `A e_Y`, and a section `v`. The conditions are the tests
"idempotents and degrees" of the checker. -/
structure AugmentedBlock (θ : KLRWParams S Γ) (P : KLRWStructure Γ n) where
  /-- The complex. -/
  complex : IdempotentSumComplex (KLRWCat θ P)
  /-- The state. -/
  state : KLRWObject P
  /-- The glued crossings of the state. -/
  glued : Finset (Fin (P.numStrands - 1))
  /-- The augmentation: `A ĝ_a → A e_Y` is the multiplication by `u a`. -/
  u : complex.ι → KLRWAlg θ P
  /-- The section: the row vector `v` is a tuple of degree zero. -/
  v : complex.ι → KLRWAlg θ P
  u_mul_idemMorph : ∀ a, u a * idemMorph θ state = u a
  leftIdem_mul_u : ∀ a, leftIdem complex a * u a = u a
  u_eq_zero : ∀ a, complex.deg a ≠ 0 → u a = 0
  idemMorph_mul_v : ∀ a, idemMorph θ state * v a = v a
  v_mem : v ∈ leftModule complex 0

namespace AugmentedBlock

/-- The ideal of the module `A e_Y / J` that the block is meant to resolve. -/
noncomputable def ideal (D : AugmentedBlock θ P) : Ideal (KLRWAlg θ P) :=
  cyclotomicIdeal θ (gluedBlock D.glued) D.state

/-- **The complex resolves `A e_Y / J`**: it is exact in positive degrees, a tuple of degree zero is
a boundary if and only if the augmentation maps it to `J`, and `v` is a section modulo `J`. -/
structure IsResolution (D : AugmentedBlock θ P) : Prop where
  exact : ∀ m, 0 < m → ∀ x ∈ leftModule D.complex m, leftD D.complex x = 0 →
    ∃ w ∈ leftModule D.complex (m + 1), leftD D.complex w = x
  boundary : ∀ x ∈ leftModule D.complex 0,
    (∃ w ∈ leftModule D.complex 1, leftD D.complex w = x) ↔ ∑ a, x a * D.u a ∈ D.ideal
  section_mem : ∑ a, D.v a * D.u a - idemMorph θ D.state ∈ D.ideal

variable {n₁ n₂ n' : ℕ} {P₁ : KLRWStructure Γ n₁} {P₂ : KLRWStructure Γ n₂}
variable {P' : KLRWStructure Γ n'}

/-- A block next to fixed strands. -/
noncomputable def place (D : AugmentedBlock θ P) (ι : Placement P P') : AugmentedBlock θ P' where
  complex := D.complex.map (ι.functor θ)
  state := ι.obj D.state
  glued := ι.crossings D.glued
  u a := ι.hom θ (D.u a)
  v a := ι.hom θ (D.v a)
  -- fields that are proofs are left out

/-- The product of two blocks in two windows. -/
noncomputable def prod (D₁ : AugmentedBlock θ P₁) (D₂ : AugmentedBlock θ P₂)
    (β : BiPlacement P₁ P₂ P') : AugmentedBlock θ P' where
  complex := β.prod D₁.complex D₂.complex
  state := β.obj D₁.state D₂.state
  glued := β.crossings D₁.glued D₂.glued
  u a := β.tmul θ (D₁.u a.1) (D₂.u a.2)
  v a := β.tmul θ (D₁.v a.1) (D₂.v a.2)
  -- fields that are proofs are left out

/-- **(R1)** The block resolves its module next to all fixed strands. -/
def IsUniversalResolution (D : AugmentedBlock θ P) : Prop :=
  ∀ (n' : ℕ) (P' : KLRWStructure Γ n') (ι : Placement P P'), (D.place ι).IsResolution

/-- **(R2)** The product with the fixed left block `D₁` resolves its module, with all fixed strands
to the left, between and to the right. This is the common hypothesis of the induction. -/
def ResolvesBeside (D₁ : AugmentedBlock θ P₁) (D₂ : AugmentedBlock θ P₂) : Prop :=
  ∀ (n' : ℕ) (P' : KLRWStructure Γ n') (β : BiPlacement P₁ P₂ P'), (D₁.prod D₂ β).IsResolution

/-- The block with one summand `A e_Y`, without glued crossings. It is used for the empty set of
strands and for one red strand. -/
noncomputable def single (θ : KLRWParams S Γ) (Y : KLRWObject P) : AugmentedBlock θ P where
  complex :=
    { ι := Unit, deg := fun _ => 0, obj := fun _ => KLRWCat.of θ Y, idem := fun _ => 𝟙 _
      idem_idem := fun _ => Category.id_comp _, d := fun _ _ => 0, d_eq_zero := fun _ _ _ => rfl
      idem_comp_d := by simp, d_comp_idem := by simp, sum_d_comp_d := by simp }
  state := Y
  glued := ∅
  u _ := idemMorph θ Y
  v _ := idemMorph θ Y
  -- fields that are proofs are left out
  u_eq_zero _ h := absurd rfl h
  -- fields that are proofs are left out

end AugmentedBlock

/-! ## 3. The two general lemmas about resolutions -/

section General

variable {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ} {lo mid hi k : ℕ}

/-- **Lemma AC, the cone with augmentations.** The lower block `[lo, mid)` resolves `A e_Y / I₂`
and the upper block `[mid, hi)`, one degree higher, resolves `A e_{Y'} / I₁`. Let
`0 → A e_{Y'} / I₁ → A e_Y / I₂ → A e_Y / I₃ → 0` be exact, with the multiplication by `m` as first
map (`h_le`, `h_inj`, `h_sup`), and let the lowest components between the blocks induce this map
(`h_lead`). Then both blocks together resolve `A e_Y / I₃`. -/
theorem IsResolutionOn.cone_of_augmentation (hT : IsTriangular T rank) (h₁ : lo ≤ mid)
    (h₂ : mid ≤ hi) {Y Y' : KLRWObject P} {I₁ I₂ I₃ : Ideal (KLRWAlg θ P)} {m : KLRWAlg θ P}
    {u u' : T.ι → KLRWAlg θ P} (hm : m ∈ klrwHom θ Y Y')
    (hu' : ∀ a, u' a * idemMorph θ Y' = u' a)
    (hs : IsResolutionOn T rank lo mid k
      (Submodule.comap (Fintype.linearCombination (KLRWAlg θ P) u) I₂))
    (ht : IsResolutionOn T rank mid hi (k + 1)
      (Submodule.comap (Fintype.linearCombination (KLRWAlg θ P) u') I₁))
    (hu0 : ∀ a, ¬(lo ≤ rank a ∧ rank a < mid) → u a = 0)
    (h_le : ∀ x ∈ I₁, x * m ∈ I₂)
    (h_inj : ∀ x, x * idemMorph θ Y' = x → x * m ∈ I₂ → x ∈ I₁)
    (h_sup : I₃ = I₂ ⊔ Ideal.span {m})
    (h_lead : ∀ a, mid ≤ rank a → rank a < hi → T.deg a = k + 1 →
      ∑ b, leftComponent T a b * u b - u' a * m ∈ I₂)
    (h_surj : ∃ y ∈ leftModuleOn T rank mid hi (k + 1), ∑ a, y a * u' a - idemMorph θ Y' ∈ I₁) :
    IsResolutionOn T rank lo hi k
      (Submodule.comap (Fintype.linearCombination (KLRWAlg θ P) u) I₃)

/-- **Lemma R, a retract of a resolution.** Let `D` be a retract of `C` by `f` and `g`, with the
same state and ideal, the augmentation `f u` and the section `v g`. If `v g f = v` up to the
boundary of a tuple `h` of degree one, then `D` resolves the same module as `C`. -/
theorem AugmentedBlock.IsResolution.of_retract {C D : AugmentedBlock θ P} (hC : C.IsResolution)
    (hstate : D.state = C.state) (hglued : D.glued = C.glued)
    {f : D.complex.ι → C.complex.ι → KLRWAlg θ P} {g : C.complex.ι → D.complex.ι → KLRWAlg θ P}
    {hi : ℕ} (hhi : ∀ a, D.complex.deg a < hi)
    (hfg : IsBlockRetract D.complex C.complex D.complex.deg 0 hi 0 f g)
    (hu : ∀ a, D.u a = ∑ b, f a b * C.u b) (hv : ∀ a, D.v a = ∑ b, C.v b * g b a)
    {h : C.complex.ι → KLRWAlg θ P} (hh : h ∈ leftModule C.complex 1)
    (hsec : ∀ b, ∑ a, D.v a * f a b + leftD C.complex h b = C.v b) :
    D.IsResolution

end General

/-! ## 4. One strand -/

/-- A chain map of degree zero between two complexes of formal direct summands, as a matrix. -/
structure _root_.CategoryTheory.IdempotentSumComplex.Map {C : Type*} [Category* C] [Preadditive C]
    (L R : IdempotentSumComplex C) where
  /-- The entries of the matrix. -/
  app : ∀ c b, L.obj c ⟶ R.obj b
  app_eq_zero : ∀ c b, L.deg c ≠ R.deg b → app c b = 0
  idem_comp : ∀ c b, L.idem c ≫ app c b = app c b
  comp_idem : ∀ c b, app c b ≫ R.idem b = app c b
  comm : ∀ c b, ∑ b', app c b' ≫ R.d b' b = ∑ c', L.d c c' ≫ app c' b

/-- The cone of a chain map `φ` from `L` to `R`: the summands of `R`, and those of `L` one degree
higher. The differential is `d` on `R`, and `-d + φ` on `L`. -/
def _root_.CategoryTheory.IdempotentSumComplex.Map.cone {C : Type*} [Category* C] [Preadditive C]
    {L R : IdempotentSumComplex C} (φ : L.Map R) : IdempotentSumComplex C where
  ι := R.ι ⊕ L.ι
  deg := Sum.elim R.deg fun c => L.deg c + 1
  obj := Sum.elim R.obj L.obj
  idem | .inl b => R.idem b | .inr c => L.idem c
  idem_idem | .inl b => R.idem_idem b | .inr c => L.idem_idem c
  d | .inl b, .inl b' => R.d b b' | .inl _, .inr _ => 0
    | .inr c, .inl b => φ.app c b | .inr c, .inr c' => -L.d c c'
  -- fields that are proofs are left out

/-- A morphism of the KLRW category as the matrix entry that multiplies row vectors. -/
noncomputable def leftEntry {X Y : KLRWCat θ P} (φ : X ⟶ Y) : KLRWAlg θ P :=
  (KLRWAlg.flip θ φ.val).unop

variable {n₁ n₂ n' : ℕ} {P₁ : KLRWStructure Γ n₁} {P₂ : KLRWStructure Γ n₂}
variable {P' : KLRWStructure Γ n'}

/-- **The tests of one strand.** `D` is the certified block of the first strands, and `E` the one
with one more strand `i`. The placements `κr` and `κl` put `i` at the right and at the left end. The
complex of `E` is a retract of the cone of `φ`. Every field is an identity between explicit elements
of the algebra of the strands of `E`. -/
structure IsStrandStep {P Q : KLRWStructure Γ 1} (D : AugmentedBlock θ P) (E : AugmentedBlock θ Q)
    (κr κl : Placement P Q) (φ : (D.place κl).complex.Map (D.place κr).complex)
    (f : E.complex.ι → φ.cone.ι → KLRWAlg θ Q) (g : φ.cone.ι → E.complex.ι → KLRWAlg θ Q)
    (h : φ.cone.ι → KLRWAlg θ Q) : Prop where
  /-- One strand more, at the right end for `κr` and at the left end for `κl`. -/
  numStrands_eq : Q.numStrands = P.numStrands + 1
  shift_right : κr.shift = 0
  shift_left : κl.shift = 1
  /-- All crossings are glued. -/
  glued_eq : D.glued = Finset.univ
  glued_eq' : E.glued = Finset.univ
  state_right : κr.obj D.state = E.state
  state_left : κl.obj D.state = E.state.pullLeft 0 P.numStrands
  /-- In degree zero `φ` is the augmentation, the strand `i` pulled to the left, the section. -/
  leftEntry_eq : ∀ c b, D.complex.deg c = 0 → D.complex.deg b = 0 → leftEntry (φ.app c b) =
    (D.place κl).u c * pullLeftMorph θ E.state 0 P.numStrands * (D.place κr).v b
  /-- The complex of `E` is a retract of the cone. -/
  isRetract : ∃ hi, (∀ a, E.complex.deg a < hi) ∧
    IsBlockRetract E.complex φ.cone E.complex.deg 0 hi 0 f g
  /-- The entries of `f` and `g` absorb the idempotents on the left, too. -/
  leftIdem_mul_f : ∀ a b, leftIdem E.complex a * f a b = f a b
  leftIdem_mul_g : ∀ b a, leftIdem φ.cone b * g b a = g b a
  /-- The augmentation of `E` is `f u`, and its section is `v g`. -/
  u_eq : ∀ a, E.u a = ∑ b, f a (.inl b) * (D.place κr).u b
  v_eq : ∀ a, E.v a = ∑ b, (D.place κr).v b * g (.inl b) a
  /-- `v g f = v` up to the boundary of `h`. -/
  h_mem : h ∈ leftModule φ.cone 1
  section_eq : ∀ b, ∑ a, E.v a * f a b + leftD φ.cone h b = Sum.elim (D.place κr).v (fun _ => 0) b

/-! ## 5. Statement 1 -/

section Statement1

open AugmentedBlock

/-- **Base case for the left block**: no glued crossings. Used for the empty set of strands. -/
theorem AugmentedBlock.isUniversalResolution_single (Y : KLRWObject P) :
    (single θ Y).IsUniversalResolution

/-- **Base case of the induction**: the right block has no glued crossings. It is used for one red
strand. -/
theorem AugmentedBlock.IsUniversalResolution.resolvesBeside_single {D₁ : AugmentedBlock θ P₁}
    (hD₁ : D₁.IsUniversalResolution) (Y : KLRWObject P₂) : D₁.ResolvesBeside (single θ Y)

/-- A block that resolves its module beside the empty block does so next to all fixed strands. -/
theorem AugmentedBlock.ResolvesBeside.isUniversalResolution {P₀ : KLRWStructure Γ 0}
    (h : P₀.numStrands = 0) {Y : KLRWObject P₀} {D : AugmentedBlock θ P}
    (hD : (single θ Y).ResolvesBeside D) :
    D.IsUniversalResolution

variable [DecidableRel Γ.Adj]
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
include hr ht hu

/-- **The step of the induction**: one more strand of the right block. -/
theorem AugmentedBlock.ResolvesBeside.of_isStrandStep {D₁ : AugmentedBlock θ P₁}
    (hU₁ : D₁.IsUniversalResolution) (hY₁ : D₁.state.IsGluedMinuscule D₁.glued)
    {P Q : KLRWStructure Γ 1} {D : AugmentedBlock θ P}
    {E : AugmentedBlock θ Q} (hE : E.state.IsGluedMinuscule E.glued) {κr κl : Placement P Q}
    {φ f g h} (hs : IsStrandStep D E κr κl φ f g h) (hD : D₁.ResolvesBeside D) :
    D₁.ResolvesBeside E

omit [DecidableRel Γ.Adj] hr ht hu in
/-- A block that is certified strand by strand, starting with one red strand. -/
inductive IsStrandTower [DecidableRel Γ.Adj] :
    ∀ {Q : KLRWStructure Γ 1}, AugmentedBlock θ Q → Prop
  | single {Q : KLRWStructure Γ 1} (hQ : Q.numStrands = 1) (Y : KLRWObject Q) :
      IsStrandTower (AugmentedBlock.single θ Y)
  | step {P Q : KLRWStructure Γ 1} {D : AugmentedBlock θ P} {E : AugmentedBlock θ Q}
      (hD : IsStrandTower D) (hE : E.state.IsGluedMinuscule E.glued) {κr κl φ f g h}
      (hs : IsStrandStep D E κr κl φ f g h) : IsStrandTower E

/-- **Statement 1, two blocks.** The left block is any block that resolves its module next to all
fixed strands, the right block is a tower. -/
theorem IsStrandTower.resolvesBeside {D₁ : AugmentedBlock θ P₁}
    (hU₁ : D₁.IsUniversalResolution) (hY₁ : D₁.state.IsGluedMinuscule D₁.glued)
    {Q : KLRWStructure Γ 1} {D₂ : AugmentedBlock θ Q} (hD₂ : IsStrandTower D₂) :
    D₁.ResolvesBeside D₂ := by
  induction hD₂ with
  | single hQ Y => exact hU₁.resolvesBeside_single Y
  | step hD hE hs ih => exact ih.of_isStrandStep hr ht hu hU₁ hY₁ hE hs

/-- **One block.** A tower resolves its module next to all fixed strands. -/
theorem IsStrandTower.isUniversalResolution {Q : KLRWStructure Γ 1} {D : AugmentedBlock θ Q}
    (hD : IsStrandTower D) : D.IsUniversalResolution := by
  let P₀ : KLRWStructure Γ 0 := ⟨0, Fin.elim0⟩
  have h₀ : P₀.numStrands = 0 := by simp [P₀, KLRWStructure.numStrands]
  have : IsEmpty (Fin P₀.numStrands) := ⟨fun p => absurd p.2 (by omega)⟩
  let Y₀ : KLRWObject P₀ := ⟨isEmptyElim, by simp [content, P₀], fun p => isEmptyElim p⟩
  exact (hD.resolvesBeside hr ht hu (isUniversalResolution_single Y₀)
    ⟨fun k hk => absurd hk (Finset.notMem_empty k), fun k hk =>
      absurd hk (Finset.notMem_empty k)⟩).isUniversalResolution h₀

omit hr ht hu in
/-- The state of a tower is a minuscule word. -/
lemma IsStrandTower.isGluedMinuscule {Q : KLRWStructure Γ 1} {D : AugmentedBlock θ Q}
    (hD : IsStrandTower D) : D.state.IsGluedMinuscule D.glued := by
  cases hD with
  | single hQ Y => exact ⟨fun k hk => absurd hk (Finset.notMem_empty k), fun k hk =>
      absurd hk (Finset.notMem_empty k)⟩
  | step hD hE hs => exact hE

/-- **What the checker uses for the block of a named state**: `D` is a retract of the product of two
towers. (An empty block is `AugmentedBlock.single` of one red strand.) -/
theorem IsStrandTower.isResolution_of_retract {Q₁ Q₂ : KLRWStructure Γ 1}
    {D₁ : AugmentedBlock θ Q₁} {D₂ : AugmentedBlock θ Q₂} (hD₁ : IsStrandTower D₁)
    (hD₂ : IsStrandTower D₂) (β : BiPlacement Q₁ Q₂ P) {D : AugmentedBlock θ P}
    (hstate : D.state = β.obj D₁.state D₂.state)
    (hglued : D.glued = β.crossings D₁.glued D₂.glued)
    {f : D.complex.ι → (D₁.prod D₂ β).complex.ι → KLRWAlg θ P}
    {g : (D₁.prod D₂ β).complex.ι → D.complex.ι → KLRWAlg θ P} {hi : ℕ}
    (hhi : ∀ a, D.complex.deg a < hi)
    (hfg : IsBlockRetract D.complex (D₁.prod D₂ β).complex D.complex.deg 0 hi 0 f g)
    (hu' : ∀ a, D.u a = ∑ b, f a b * (D₁.prod D₂ β).u b)
    (hv : ∀ a, D.v a = ∑ b, (D₁.prod D₂ β).v b * g b a)
    {h : (D₁.prod D₂ β).complex.ι → KLRWAlg θ P} (hh : h ∈ leftModule (D₁.prod D₂ β).complex 1)
    (hsec : ∀ b, ∑ a, D.v a * f a b + leftD (D₁.prod D₂ β).complex h b = (D₁.prod D₂ β).v b) :
    D.IsResolution :=
  AugmentedBlock.IsResolution.of_retract (hD₂.resolvesBeside hr ht hu
    (hD₁.isUniversalResolution hr ht hu) hD₁.isGluedMinuscule _ P β) hstate hglued hhi hfg hu' hv hh
      hsec

/-- **Theorem 1'**: two arbitrary complexes that resolve
their modules over the *small* algebras. The fixed strands come for free. The proof
(section 6) compares with the cubes and is longer. -/
theorem AugmentedBlock.IsResolution.resolvesBeside {D₁ : AugmentedBlock θ P₁}
    {D₂ : AugmentedBlock θ P₂} (hY₁ : D₁.state.IsGluedMinuscule D₁.glued)
    (hY₂ : D₂.state.IsGluedMinuscule D₂.glued) (h₁ : D₁.IsResolution) (h₂ : D₂.IsResolution) :
    D₁.ResolvesBeside D₂

omit [DecidableRel Γ.Adj] in
/-- For a state whose blocks are minuscule words, with all blocks glued, the module of the block is
the standard module. -/
theorem AugmentedBlock.ideal_eq_standardIdeal [DecidableRel Γ.Adj] {D : AugmentedBlock θ P}
    (hY : D.state.IsBlockMinuscule) (hB : D.glued = D.state.blackCrossings) :
    D.ideal = standardIdeal θ D.state := by
  rw [AugmentedBlock.ideal, hB, cyclotomicIdeal_gluedBlock_blackCrossings hr ht hu hY]

end Statement1

/-! ## 6. Statement 2 -/

/-- **`d ≫ d = 0` from the blocks.** Let the components between different blocks go to blocks of
smaller length. If the diagonal blocks have square zero, only the pairs of summands in blocks of
different length have to be tested. -/
theorem sum_comp_eq_zero_of_blocks {C : Type*} [Category* C] [Preadditive C] {ι κ : Type*}
    [Fintype ι] [DecidableEq κ] (X : ι → C) (d : ∀ a b, X a ⟶ X b) (blk : ι → κ) (len : κ → ℕ)
    (hlen : ∀ a b, blk a ≠ blk b → ¬len (blk b) < len (blk a) → d a b = 0)
    (hdiag : ∀ a c, blk a = blk c →
      ∑ b ∈ Finset.univ.filter (fun b => blk b = blk a), d a b ≫ d b c = 0)
    (hoff : ∀ a c, len (blk c) < len (blk a) → ∑ b, d a b ≫ d b c = 0) (a c : ι) :
    ∑ b, d a b ≫ d b c = 0

variable [DecidableRel Γ.Adj] [LinearOrder V] {W : KLRWStructure Γ 2} {κ : Type*}

/-- **The tests of the whole complex.** The block of `k` in `T` is the complex of `D k`, with the
degrees raised, by the maps `emb k` of the summands. The leading components between two blocks
induce the maps between the standard modules, up to boundaries with the witness `x`. -/
structure IsBlockCone (T : IdempotentSumComplex (KLRWCat θ W)) (rank : T.ι → ℕ) (lo hi : κ → ℕ)
    (D : κ → AugmentedBlock θ W) (emb : ∀ k, (D k).complex.ι → T.ι)
    (x : ∀ k l, (D k).complex.ι → (D l).complex.ι → KLRWAlg θ W) : Prop where
  /-- The blocks are intervals for the rank, ordered by the degrees of the states. -/
  injective : ∀ k, Function.Injective (emb k)
  exists_mem : ∀ a, ∃ k, lo k ≤ rank a ∧ rank a < hi k
  mem_iff : ∀ k a, (lo k ≤ rank a ∧ rank a < hi k) ↔ ∃ i, emb k i = a
  disjoint : ∀ k l, k ≠ l → hi k ≤ lo l ∨ hi l ≤ lo k
  hi_le_lo : ∀ k l, (D k).state.lastBlockLength < (D l).state.lastBlockLength → hi k ≤ lo l
  isTriangular : IsTriangular T rank
  /-- There are no components between different blocks of the same degree. -/
  leftComponent_eq_zero : ∀ k l, k ≠ l →
    (D k).state.lastBlockLength = (D l).state.lastBlockLength →
      ∀ i j, leftComponent T (emb k i) (emb l j) = 0
  /-- The diagonal blocks are the complexes of the blocks. -/
  deg_emb : ∀ k i, T.deg (emb k i) = (D k).state.lastBlockLength + (D k).complex.deg i
  leftIdem_emb : ∀ k i, leftIdem T (emb k i) = leftIdem (D k).complex i
  leftComponent_emb : ∀ k i j,
    leftComponent T (emb k i) (emb k j) = leftComponent (D k).complex i j
  /-- The leading identity: the lowest component is `u · moveElt · v`, up to boundaries. With
  `x = 0` it is an identity without witness. -/
  leading : ∀ k l, (D k).state.lastBlockLength = (D l).state.lastBlockLength + 1 →
    ∀ i j, (D k).complex.deg i = 0 → (D l).complex.deg j = 0 →
      leftComponent T (emb k i) (emb l j) =
        (D k).u i * moveElt θ (D k).state (D l).state * (D l).v j +
          ∑ j', x k l i j' * leftComponent (D l).complex j' j

/-- **The leading identity says that the lowest components induce the map between the standard
modules.** Here `X` is the row of the components from a summand of `D` of degree zero to `D'`, and
`m` is the element that defines the map. The witness exists if and only if the congruence holds. -/
theorem AugmentedBlock.IsResolution.exists_row_eq_iff {D' : AugmentedBlock θ P}
    (hD' : D'.IsResolution) {X : D'.complex.ι → KLRWAlg θ P} (hX : X ∈ leftModule D'.complex 0)
    {c : KLRWAlg θ P} (hc : c * idemMorph θ D'.state = c) :
    (∃ x : D'.complex.ι → KLRWAlg θ P, ∀ j, D'.complex.deg j = 0 →
      X j = c * D'.v j + ∑ j', x j' * leftComponent D'.complex j' j) ↔
        ∑ j, X j * D'.u j - c ∈ D'.ideal

/-- The augmentation of a block, extended by zero to all summands of `T`. -/
noncomputable def blockAugmentation {T : IdempotentSumComplex (KLRWCat θ W)}
    (D : κ → AugmentedBlock θ W) (emb : ∀ k, (D k).complex.ι → T.ι) (k : κ) (a : T.ι) :
    KLRWAlg θ W :=
  open Classical in ∑ i, if emb k i = a then (D k).u i else 0

section Statement2

variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
variable {T : IdempotentSumComplex (KLRWCat θ W)} {rank : T.ι → ℕ} {lo hi : κ → ℕ}
variable {D : κ → AugmentedBlock θ W} {emb : ∀ k, (D k).complex.ι → T.ι}
variable {x : ∀ k l, (D k).complex.ι → (D l).complex.ι → KLRWAlg θ W}
include hr ht hu

/-- **Statement 2.** The tests and the resolution statement for each block give the hypotheses of
the library theorem `KLRW.IsAugmentedCone.projectiveResolution`. -/
theorem IsBlockCone.isAugmentedCone (hT : IsBlockCone T rank lo hi D emb x)
    (hY : ∀ k, (D k).state.IsBlockMinuscule)
    (hB : ∀ k, (D k).glued = (D k).state.blackCrossings) (hD : ∀ k, (D k).IsResolution) :
    IsAugmentedCone T rank (fun k => (D k).state) lo hi (blockAugmentation D emb)

/-- **The resolution of the cup module.** This is the consumer of the checker. -/
theorem IsBlockCone.exists_projectiveResolution (hT : IsBlockCone T rank lo hi D emb x)
    (hN : IsNamedFamily fun k => (D k).state)
    (hB : ∀ k, (D k).glued = (D k).state.blackCrossings) (hD : ∀ k, (D k).IsResolution)
    (hw : W.weight = 0) {k₀ : κ} (h₀ : ∀ l, (D l).state.lastBlockLength = 0 → l = k₀) :
    ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ W) (Submodule.span (KLRWAlg θ W)
        {(Submodule.Quotient.mk (idemMorph θ (D k₀).state) :
          KLRWAlg θ W ⧸ (TwoSidedIdeal.span {violatedIdem θ W}).asIdeal)})),
      R.complex = leftChainComplex T :=
  ⟨(hT.isAugmentedCone hr ht hu hN.isBlockMinuscule hB hD).projectiveResolution hN hw hr ht hu h₀,
    rfl⟩

/-- **All unit parameters.** Only the last resolution is rescaled, not the blocks. With
`IsBlockCone.baseChange` this gives the statements over every ring where the denominators of the
tests and the parameters are units, as in `KLRW/Certificate/RetractConeParams.lean`. -/
theorem IsBlockCone.exists_projectiveResolution_rescale (hT : IsBlockCone T rank lo hi D emb x)
    (hN : IsNamedFamily fun k => (D k).state)
    (hB : ∀ k, (D k).glued = (D k).state.blackCrossings) (hD : ∀ k, (D k).IsResolution)
    (hw : W.weight = 0) {k₀ : κ} (h₀ : ∀ l, (D l).state.lastBlockLength = 0 → l = k₀)
    {θ' : KLRWParams S Γ} {ρ ρ' : KLRWRescaling S Γ} (hρ : ρ.IsCompatible θ θ')
    (hinv : ρ.IsInverse ρ') :
    ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ' W) (Submodule.span (KLRWAlg θ' W)
        {(Submodule.Quotient.mk (idemMorph θ' (D k₀).state) :
          KLRWAlg θ' W ⧸ (TwoSidedIdeal.span {violatedIdem θ' W}).asIdeal)})),
      R.complex = leftChainComplex (T.map (KLRWCat.rescale hρ)) :=
  (hT.isAugmentedCone hr ht hu hN.isBlockMinuscule hB hD).exists_projectiveResolution_rescale hN hw
    hr ht hu h₀ hρ hinv

/-- **Without components between the blocks.** If the blocks resolve the standard modules, then
components between them that pass all tests exist. So a resolution with the summands of the blocks
exists, and nothing about the components between the blocks has to be tested if they are not wanted
explicitly. -/
theorem exists_isBlockCone [Finite κ] (hN : IsNamedFamily fun k => (D k).state)
    (hB : ∀ k, (D k).glued = (D k).state.blackCrossings) (hD : ∀ k, (D k).IsResolution)
    (hw : W.weight = 0) :
    ∃ (T : IdempotentSumComplex (KLRWCat θ W)) (rank : T.ι → ℕ) (lo hi : κ → ℕ)
      (emb : ∀ k, (D k).complex.ι → T.ι)
      (x : ∀ k l, (D k).complex.ι → (D l).complex.ι → KLRWAlg θ W),
      IsBlockCone T rank lo hi D emb x

omit hr ht hu in
/-- Base change of the data of a block. -/
noncomputable def AugmentedBlock.baseChange {R : Type*} [CommRing R] (ψ : S →+* R)
    (D : AugmentedBlock θ P) : AugmentedBlock (θ.map ψ) P where
  complex := D.complex.map (KLRWCat.baseChange ψ θ)
  state := D.state
  glued := D.glued
  u a := KLRWAlg.baseChange ψ θ (D.u a)
  v a := KLRWAlg.baseChange ψ θ (D.v a)
  -- fields that are proofs are left out

omit [LinearOrder V] hr ht hu in
/-- The tests of the strands are equations, so they survive base change. -/
theorem IsStrandTower.baseChange {R : Type*} [CommRing R] (ψ : S →+* R) {Q : KLRWStructure Γ 1}
    {D : AugmentedBlock θ Q} (hD : IsStrandTower D) : IsStrandTower (D.baseChange ψ)

omit hr ht hu in
/-- The tests of the whole complex survive base change. -/
theorem IsBlockCone.baseChange {R : Type*} [CommRing R] (ψ : S →+* R)
    (hT : IsBlockCone T rank lo hi D emb x) :
    IsBlockCone (T.map (KLRWCat.baseChange ψ θ)) rank lo hi (fun k => (D k).baseChange ψ) emb
      fun k l i j => KLRWAlg.baseChange ψ θ (x k l i j)

end Statement2

end KLRW
```
