/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.FineBlock
public import KLRW.Standard.HomogeneousFunctional
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Linear independence in the standard modules

Let `Y` be a standard state, `A` the KLRW algebra and `N_Y` the left ideal
`KLRW.standardIdeal θ Y`. This file proves that the far morphisms from `Y`, followed by the shuffles
of the blocks of `Y`, are linearly independent in the standard module `A e_Y / N_Y`, for every
commutative ring and all parameters.

## Main definitions

* `KLRW.KLRWObject.standardIndexSet Y`: the pairs of a state `Z` and a shuffle of the blocks of
  `Y` into `Z` whose source is in the far class of `Y`.
* `KLRW.standardMorph θ Y c`: the far morphism from `Y` to the source of the shuffle, followed by
  the shuffle.

## Main statements

* `KLRW.standardMorph_mk_one`: for the identity shuffle this is the far morphism.
* `KLRW.KLRWObject.IsStandard.isHomogeneousClass_image_withRedStrands`: for red labels that pair to
  at least `2` with every simple root, the far class of a standard state is homogeneous.
* `KLRW.KLRWObject.IsStandard.exists_linearMap_farMorph_eq_one`: a functional with the value `1` on
  a far morphism that vanishes on the exits of `Y` with a black right strand, followed by
  diagrams inside the blocks.
* `KLRW.KLRWObject.IsStandard.exists_linearMap_standardMorph`: the functionals dual to the
  morphisms `KLRW.standardMorph`. They vanish on `N_Y`.
* `KLRW.KLRWObject.IsStandard.linearIndependent_mk_standardMorph`: the linear independence.

## Proof

Inside the fine blocks no red strand is crossed, so the red labels can be replaced by large ones.
Then the far class of `Y` is homogeneous, and the homogeneous representation gives a functional that
recognizes the words of far crossings (`KLRW.exists_linearMap_blockWord_eq_ite`). It vanishes on the
exits with a black right strand, followed by diagrams inside the blocks, and
`KLRW.exists_linearMap_shuffleMorph_mul` extends it to all morphisms from `Y`.
-/

@[expose] public section

namespace KLRW

open KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {W Y : KLRWObject P}

/-! ## The index set and the morphisms -/

/-- The index set of the basis of the standard module of `Y`: the pairs of a state `Z` and a
shuffle `σ` of the blocks of `Y` into `Z` whose source is in the far class of `Y`. -/
def KLRWObject.standardIndexSet (Y : KLRWObject P) :
    Set (KLRWObject P × Equiv.Perm (Fin P.numStrands)) :=
  {c | c.2 ∈ shuffleSet Y.redBlock c.1 ∧ (shuffleSource c.1 c.2).IsFarReachable Y}

variable {Y Y₁ Z : KLRWObject P} {σ : Equiv.Perm (Fin P.numStrands)} in
/-- If `(Z, σ)` is a cut for `Y` and for `Y₁`, that is, an element of both index sets, then `Y` and
`Y₁` are in one far class. -/
lemma KLRWObject.isFarReachable_of_mem_standardIndexSet (h : (Z, σ) ∈ Y.standardIndexSet)
    (h₁ : (Z, σ) ∈ Y₁.standardIndexSet) : Y.IsFarReachable Y₁ :=
  h.2.symm.trans h₁.2

variable (θ) in
/-- The far morphism from `Y` to the source of the shuffle, followed by the shuffle. -/
noncomputable def standardMorph (Y : KLRWObject P)
    (c : KLRWObject P × Equiv.Perm (Fin P.numStrands)) : KLRWAlg θ P :=
  shuffleMorph θ c.1 c.2 * farMorph θ (shuffleSource c.1 c.2) Y

variable (θ) in
/-- The morphism of a pair `(Z, σ)` goes from `Y` to `Z`. -/
lemma standardMorph_mem_klrwHom (Y : KLRWObject P)
    (c : KLRWObject P × Equiv.Perm (Fin P.numStrands)) : standardMorph θ Y c ∈ klrwHom θ Y c.1 :=
  mul_mem_klrwHom (farMorph_mem_klrwHom θ _ Y) (shuffleMorph_mem_klrwHom θ c.1 c.2)

variable {S : Type*} [CommRing S] {numRed : ℕ} {P : KLRWStructure Γ numRed} in
/-- The morphism of the cut `(Z, 1)` is the far morphism from `Y` to `Z`. -/
theorem standardMorph_mk_one (θ : KLRWParams S Γ) (Y Z : KLRWObject P) :
    standardMorph θ Y (Z, 1) = farMorph θ Z Y := by
  rw [standardMorph, shuffleMorph_one, shuffleSource, normalWord_one, List.map_nil,
    strandGenSeqEnd_nil, idemMorph_mul_of_mem _ (farMorph_mem_klrwHom θ Z Y)]

/-! ## The homogeneous set of states -/

/-- For red labels that pair to at least `2` with every simple root, the far class of a standard
state is a homogeneous set of states. -/
theorem KLRWObject.IsStandard.isHomogeneousClass_image_withRedStrands (hY : Y.IsStandard)
    {R : Fin numRed → DominantWeight Γ} (hR : ∀ m i, 2 ≤ R m i) :
    IsHomogeneousClass
      ((fun W : KLRWObject P => W.withRedStrands R) '' {W | W.IsFarReachable Y}) where
  afterCross_mem := by
    rintro _ k ⟨W, hW, rfl⟩ hk
    exact ⟨W.afterCross k, (hW.symm.afterCross hk).symm, (W.afterCross_withRedStrands R k).symm⟩
  not_sameBlack := by
    rintro _ k i ⟨W, hW, rfl⟩
    exact hY.not_sameBlack hW k i
  not_braidAdjacent := by
    rintro _ k i j ⟨W, hW, rfl⟩
    exact hY.not_braidAdjacent hW k i j
  redStrands_ne_one_of_braidRed {_ _ m i} _ _ := (Nat.lt_of_succ_le (hR m i)).ne'
  redStrands_pos_of_red_black {_ _ m i} _ _ := two_pos.trans_le (hR m i)
  redStrands_pos_of_black_red {_ _ m i} _ _ := two_pos.trans_le (hR m i)

/-! ## The functional inside the blocks -/

/-- Crossing back after an exit of a red strand and a black strand with pairing `1`: the result is
`u_i` times the far word to the state of the exit, followed by a dot on the black strand. -/
lemma KLRWObject.Exit.wordMorph_cross_mul_comorph (e : Y.Exit) {m : Fin numRed} {i : V}
    (h : e.state.AtCross e.crossing (.red m) (.black i)) (h1 : P.redStrands m i = 1)
    {w : List (Fin (P.numStrands - 1))} (hw : Y.IsFarWord w)
    (hwV : strandGenSeqEnd Y (w.map .cross) = e.state) :
    wordMorph θ (e.state.afterCross e.crossing) [.cross e.crossing] * e.comorph θ =
      θ.u i • wordMorph θ Y (.dot (adjRight e.crossing) :: w.map .cross) := by
  rw [comorph, ← mul_assoc, wordMorph_mul_wordMorph θ _ (e.state.afterCross _) rfl,
    List.singleton_append, wordMorph_bigon_red_left θ h, h1, pow_one, smul_mul_assoc,
    farMorph_eq_wordMorph θ hw hwV, wordMorph_mul_wordMorph θ _ _ hwV]
  rfl

section Functional

variable {ψ : KLRWAlg θ P →ₗ[S] S}

/-- Let `ψ` vanish on the words from `Y` to `W` inside the blocks that are not homogeneous. Then
it vanishes on a word that is not homogeneous, followed by a diagram inside the blocks. -/
lemma apply_mul_wordMorph_eq_zero {α : Type*} {blk : Fin P.numStrands → α}
    (hψ : ∀ ops, IsBlockWord blk ops → strandGenSeqEnd Y ops = W → ¬ Y.IsHomogeneousWord ops →
      ψ (wordMorph θ Y ops) = 0) {ops : List (StrandGenOp P)} (hops : IsBlockWord blk ops)
    (hh : ¬ Y.IsHomogeneousWord ops) {x : KLRWAlg θ P}
    (hx : x ∈ blockHom θ blk (strandGenSeqEnd Y ops) W) : ψ (x * wordMorph θ Y ops) = 0 := by
  refine LinearMap.eqOn_span (f := ψ ∘ₗ LinearMap.mulRight S (wordMorph θ Y ops)) (g := 0) ?_ hx
  rintro _ ⟨ops', hops', hW, rfl⟩
  rw [LinearMap.comp_apply, LinearMap.mulRight_apply, ← wordMorph_append]
  exact hψ _ ((crossingsIn_append _ _).2 ⟨hops', hops⟩)
    ((strandGenSeqEnd_append _ _ _).trans hW) fun h => hh h.of_append

variable (hψ : ∀ ops, IsBlockWord Y.fineBlock ops → strandGenSeqEnd Y ops = W →
  ¬ Y.IsHomogeneousWord ops → ψ (wordMorph θ Y ops) = 0)

include hψ

/-- The functional vanishes on an exit of two black strands, followed by a diagram inside the
blocks. -/
lemma KLRWObject.Exit.apply_mul_comorph_eq_zero_of_black (hW : W.IsFarReachable Y) (e : Y.Exit)
    (hl : (e.state.strandSeq (adjLeft e.crossing)).color = .black)
    (hr : (e.state.strandSeq (adjRight e.crossing)).color = .black) {u : KLRWAlg θ P}
    (hu : u ∈ blockHom θ Y.redBlock e.target W) : ψ (u * e.comorph θ) = 0 := by
  have hV := e.isFarReachable.symm
  replace hu := blockHom_redBlock_le_blockHom_fineBlock (fun p =>
    (color_afterCross_of_color_eq (hl.trans hr.symm) p).trans (hV.color_eq p)) hW.color_eq hu
  obtain ⟨w, hw, hwV⟩ := id hV
  have hend : strandGenSeqEnd Y (.cross e.crossing :: w.map .cross) = e.target :=
    congrArg (afterCross · e.crossing) hwV
  rw [comorph, farMorph_eq_wordMorph θ hw hwV, wordMorph_mul_wordMorph θ _ _ hwV]
  refine apply_mul_wordMorph_eq_zero hψ ((crossingsIn_cons_cross _ _).2
    ⟨hV.fineBlock_eq hl hr, hw.isBlockWord_fineBlock⟩) (fun h => e.not_isFarCross ?_)
    (hend ▸ hu)
  exact hwV ▸ h.2

/-- The functional vanishes on an exit of a red strand and a black strand with pairing `1`,
followed by a diagram inside the blocks. -/
lemma KLRWObject.Exit.apply_mul_comorph_eq_zero_of_red (hW : W.IsFarReachable Y) (e : Y.Exit)
    {m : Fin numRed} {i : V} (h : e.state.AtCross e.crossing (.red m) (.black i))
    (h1 : P.redStrands m i = 1) {u : KLRWAlg θ P}
    (hu : u ∈ blockHom θ Y.redBlock e.target W) : ψ (u * e.comorph θ) = 0 := by
  have hV := e.isFarReachable.symm
  obtain ⟨z, hz, rfl⟩ := exists_eq_mul_wordMorph_cross_of_mem_blockHom_redBlock hV.color_eq
    hW.color_eq (by rw [h.1]; rfl) (by rw [h.2]; rfl) hu
  obtain ⟨w, hw, hwV⟩ := id hV
  rw [mul_assoc, e.wordMorph_cross_mul_comorph h h1 hw hwV, mul_smul_comm, map_smul,
    apply_mul_wordMorph_eq_zero hψ
      ((crossingsIn_cons_dot _ _).2 hw.isBlockWord_fineBlock) (fun h => h.2)
      (show z ∈ blockHom θ Y.fineBlock (strandGenSeqEnd Y (w.map .cross)) W from hwV ▸ hz),
    smul_zero]

end Functional

/-- **The functional inside the blocks.** Let `Y` be a standard state and `W` a state of its far
class. For every commutative ring and all parameters there is a linear functional on the KLRW
algebra with the value `1` on the far morphism from `Y` to `W` that vanishes on every exit of `Y`
with a black right strand, followed by a diagram inside the blocks to `W`. -/
theorem KLRWObject.IsStandard.exists_linearMap_farMorph_eq_one (hY : Y.IsStandard)
    (θ : KLRWParams S Γ) {W : KLRWObject P} (hW : W.IsFarReachable Y) :
    ∃ ψ : KLRWAlg θ P →ₗ[S] S, ψ (farMorph θ W Y) = 1 ∧
      ∀ e : Y.Exit, (e.state.strandSeq (adjRight e.crossing)).color = .black →
        ∀ u ∈ blockHom θ Y.redBlock e.target W, ψ (u * e.comorph θ) = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_linearMap_blockWord_eq_ite θ Y.fineBlock_monotone (fun _ => ⟨fun _ => 2⟩)
    (hY.isHomogeneousClass_image_withRedStrands fun _ _ => le_rfl) ⟨Y, .refl Y, rfl⟩
    (fun _ _ => eq_of_fineBlock_eq_of_color_eq_red) W
  have hψ0 (ops) (h : IsBlockWord Y.fineBlock ops) (hW : strandGenSeqEnd Y ops = W)
      (hh : ¬ Y.IsHomogeneousWord ops) : ψ (wordMorph θ Y ops) = 0 :=
    (hψ ops h hW).trans (ite_eq_right hh)
  refine ⟨ψ, ?_, fun e he u hu => ?_⟩
  · obtain ⟨w, hw, hwW⟩ := hW
    rw [farMorph_eq_wordMorph θ hw hwW, hψ _ hw.isBlockWord_fineBlock hwW,
      ite_eq_left ((Y.isHomogeneousWord_map_cross_iff w).2 hw)]
  rcases hr : e.state.strandSeq (adjRight e.crossing) with i | m
  · rcases hl : e.state.strandSeq (adjLeft e.crossing) with j | m
    · exact e.apply_mul_comorph_eq_zero_of_black hψ0 hW (by rw [hl]; rfl) he hu
    · exact e.apply_mul_comorph_eq_zero_of_red hψ0 hW ⟨hl, hr⟩
        (hY.redStrands_eq_one e.isFarReachable.symm ⟨hl, hr⟩) hu
  · simp [hr] at he

/-! ## The functional on all morphisms -/

/-- A linear functional vanishes on the left ideal of a standard module if it vanishes on the
left multiples of the generators. -/
lemma apply_eq_zero_of_mem_standardIdeal {φ : KLRWAlg θ P →ₗ[S] S}
    (h : ∀ e : Y.Exit, (e.state.strandSeq (adjRight e.crossing)).color = .black →
      ∀ a, φ (a * e.comorph θ) = 0) {x : KLRWAlg θ P} (hx : x ∈ standardIdeal θ Y) :
    φ x = 0 := by
  suffices ∀ a, φ (a * x) = 0 by simpa using this 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, rfl⟩ := hx
    exact h e he
  | zero => simp
  | add x y _ _ hx hy => simp [mul_add, hx, hy]
  | smul b x _ hx => exact fun a => by rw [smul_eq_mul, ← mul_assoc, hx]

/-- Let `φ` depend only on the part of an element that ends at `X`. If `φ` vanishes on an exit of
`Y`, followed by a diagram inside the blocks and a shuffle into `X`, then it vanishes on all left
multiples of the exit. -/
lemma KLRWObject.Exit.apply_mul_comorph_eq_zero {X : KLRWObject P} {φ : KLRWAlg θ P →ₗ[S] S}
    (e : Y.Exit) (hφ : ∀ y, φ (idemMorph θ X * y) = φ y)
    (h : ∀ σ ∈ shuffleSet Y.redBlock X,
      ∀ u ∈ blockHom θ Y.redBlock e.target (shuffleSource X σ),
        φ (shuffleMorph θ X σ * (u * e.comorph θ)) = 0) (a : KLRWAlg θ P) :
    φ (a * e.comorph θ) = 0 := by
  rw [← idemMorph_mul_of_mem _ (e.comorph_mem_klrwHom θ), ← mul_assoc, ← hφ, ← mul_assoc,
    ← mul_assoc]
  refine LinearMap.eqOn_span (f := φ ∘ₗ LinearMap.mulRight S (e.comorph θ)) (g := 0) ?_
    (klrwHom_le_span_shuffleMorph_mul θ Y.redBlock_monotone X _
      (idemMorph_mul_mul_idemMorph_mem_klrwHom e.target X a))
  rintro _ ⟨σ, hσ, ds, b, hb, rfl⟩
  exact (congrArg φ (mul_assoc _ _ _)).trans
    (h σ hσ _ (conormalMorph_mem_blockHom Y.redBlock_monotone hb))

open Classical in
/-- **The dual family.** Let `Y` be a standard state. For every element `c₀` of the index set there
is a linear functional that vanishes on the left ideal of the standard module of `Y` and has the
value `1` on the morphism of `c₀` and `0` on the morphisms of the other elements. -/
theorem KLRWObject.IsStandard.exists_linearMap_standardMorph (hY : Y.IsStandard)
    (θ : KLRWParams S Γ) {c₀ : KLRWObject P × Equiv.Perm (Fin P.numStrands)}
    (hc₀ : c₀ ∈ Y.standardIndexSet) :
    ∃ φ : KLRWAlg θ P →ₗ[S] S, (∀ x ∈ standardIdeal θ Y, φ x = 0) ∧
      ∀ c ∈ Y.standardIndexSet, φ (standardMorph θ Y c) = if c = c₀ then 1 else 0 := by
  obtain ⟨Z₀, σ₀⟩ := c₀
  obtain ⟨ψ, hψ1, hψ0⟩ := hY.exists_linearMap_farMorph_eq_one θ hc₀.2
  obtain ⟨φ, hφ, hφσ⟩ := exists_linearMap_shuffleMorph_mul Y.redBlock_monotone Z₀ Y σ₀ ψ
  refine ⟨φ, fun x => apply_eq_zero_of_mem_standardIdeal fun e he =>
    e.apply_mul_comorph_eq_zero hφ fun σ hσ u hu => ?_, ?_⟩
  · rw [hφσ σ hσ _ (mul_mem_blockHom (e.comorph_mem_blockHom θ he) hu)]
    split_ifs with h
    · exact hψ0 e he u (h ▸ hu)
    · rfl
  rintro ⟨Z, σ⟩ hc
  by_cases hZ : Z = Z₀
  · subst hZ
    rw [standardMorph, hφσ σ hc.1 _ (hc.2.farMorph_mem_blockHom θ)]
    by_cases hσ : σ = σ₀
    · subst hσ
      simpa using hψ1
    · simp [hσ]
  · rw [← hφ, ← idemMorph_mul_of_mem _ (standardMorph_mem_klrwHom θ Y _), ← mul_assoc,
      completeOrthogonalIdempotents_idemMorph.ortho (Ne.symm hZ), zero_mul, map_zero]
    simp [hZ]

/-- A linear map over `R` that vanishes on an `A`-submodule factors through the quotient. -/
lemma exists_linearMap_quotient_mk_eq {R A M X : Type*} [Ring R] [Ring A] [SMul R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [AddCommGroup X] [Module R X]
    (N : Submodule A M) (φ : M →ₗ[R] X) (h : ∀ x ∈ N, φ x = 0) :
    ∃ f : (M ⧸ N) →ₗ[R] X, ∀ x, f (Submodule.Quotient.mk x) = φ x :=
  ⟨(N.restrictScalars R).liftQ φ h ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R N).symm.toLinearMap, fun _ => rfl⟩

/-- **Linear independence.** Let `Y` be a standard state. The far morphisms from `Y` to the states
of its far class, followed by the shuffles of the blocks of `Y`, are linearly independent in the
standard module of `Y`. This holds for every commutative ring and all parameters. -/
theorem KLRWObject.IsStandard.linearIndependent_mk_standardMorph (hY : Y.IsStandard)
    (θ : KLRWParams S Γ) :
    LinearIndependent S fun c : Y.standardIndexSet =>
      (Submodule.Quotient.mk (standardMorph θ Y c.1) : KLRWAlg θ P ⧸ standardIdeal θ Y) := by
  choose φ hφ0 hφ using fun c : Y.standardIndexSet => hY.exists_linearMap_standardMorph θ c.2
  choose f hf using fun c => exists_linearMap_quotient_mk_eq (standardIdeal θ Y) (φ c) (hφ0 c)
  exact .of_pairwise_dual_eq_zero_one _ f
    (fun c d hcd => (hf c _).trans ((hφ c d.1 d.2).trans
      (ite_eq_right fun h => hcd (Subtype.ext h.symm))))
    fun c => (hf c _).trans ((hφ c c.1 c.2).trans (ite_eq_left rfl))

end KLRW
