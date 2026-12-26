/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.BlockSpan
public import KLRW.Standard.Basic

/-! # The spanning half of the basis theorem for standard modules

Let `Y` be a standard state, `A` the KLRW algebra and `N_Y` the left ideal
`KLRW.standardIdeal θ Y`. The parameters `t` and `u` of the algebra are units; nothing is assumed of
the parameters `r`. This file proves that the standard module `A e_Y / N_Y` is spanned over the ring
of coefficients by the products of a far morphism from `Y` to a state `W` of its far class and a
shuffle of the blocks of `Y` from `W` to another state.

## Main statements

* `KLRW.wordMorph_dot_mul_farMorph_mem_standardIdeal`: a dot on a state of the far class of `Y`,
  after the far morphism from `Y`, lies in `N_Y`.
* `KLRW.blockHom_le_span_farMorph_sup_standardIdeal`: modulo `N_Y`, a diagram from `Y` to `W` inside
  the blocks is a multiple of the far morphism, and it is zero if `W` is not in the far class of
  `Y`.
* `KLRW.klrwHom_le_span_shuffleMorph_mul_farMorph_sup`: modulo `N_Y`, every morphism from `Y` is a
  combination of far morphisms followed by shuffles.

## Proof

The statement on dots is the reflection of the statement on right ideals
`KLRW.KLRWObject.IsFarReachable.farMorph_mul_wordMorph_dot_mem_of_exit_mem`. For the diagrams inside
the blocks we use induction on the word: apply one more move to the far morphism from `Y` to `W`. A
dot gives an element of `N_Y`. A far crossing gives a far morphism. Any other crossing inside a
block has a black right strand, because a red strand is the first strand of its block, so it gives a
generator of `N_Y`. The last statement follows because every morphism from `Y` is a combination
of diagrams inside the blocks of `Y` followed by shuffles
(`KLRW.klrwHom_le_span_shuffleMorph_mul`).
-/

@[expose] public section

namespace KLRW

open KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {W Y : KLRWObject P}

/-! ## One move after a far morphism -/

/-- The far morphism from `Y` to `W`, followed by a far crossing, is the far morphism from `Y` to
`W.afterCross k`. -/
lemma wordMorph_cross_mul_farMorph (h : W.IsFarReachable Y) {k : Fin (P.numStrands - 1)}
    (hk : W.IsFarCross k) :
    wordMorph θ W [.cross k] * farMorph θ W Y = farMorph θ (W.afterCross k) Y := by
  obtain ⟨w, hw, rfl⟩ := h
  rw [farMorph_eq_wordMorph θ hw rfl, ← wordMorph_cons]
  exact (farMorph_eq_wordMorph θ (w := k :: w) ⟨hw, hk⟩ rfl).symm

variable (θ) in
/-- A far crossing after a far morphism is a far morphism, for all pairs of states: if they are not
in one far class, both sides are `0`. -/
lemma wordMorph_cross_mul_farMorph_of_isFarCross {W : KLRWObject P} (Z : KLRWObject P)
    {k : Fin (P.numStrands - 1)} (hk : W.IsFarCross k) :
    wordMorph θ W [.cross k] * farMorph θ W Z = farMorph θ (W.afterCross k) Z := by
  by_cases h : W.IsFarReachable Z
  · exact wordMorph_cross_mul_farMorph h hk
  · rw [farMorph_of_not_isFarReachable θ h, mul_zero, farMorph_of_not_isFarReachable θ
      fun h' => h (((IsFarReachable.refl W).afterCross hk).trans h')]

variable (θ) in
/-- The reflection of a left ideal `I` is a right ideal: the elements whose reflection lies in `I`
form a submodule `N` that is closed under right multiplication. -/
lemma exists_submodule_mem_iff_unop_flip_mem (I : Ideal (KLRWAlg θ P)) :
    ∃ N : Submodule S (KLRWAlg θ P), (∀ x, x ∈ N ↔ (KLRWAlg.flip θ x).unop ∈ I) ∧
      ∀ x ∈ N, ∀ z, x * z ∈ N := by
  let F : KLRWAlg θ P →ₗ[S] KLRWAlg θ P :=
    (MulOpposite.opLinearEquiv S).symm.toLinearMap ∘ₗ (KLRWAlg.flip θ).toLinearMap
  refine ⟨(I.restrictScalars S).comap F, fun _ => Iff.rfl, fun x hx z => ?_⟩
  change (KLRWAlg.flip θ (x * z)).unop ∈ I
  exact unop_flip_mul x z ▸ I.mul_mem_left _ hx

/-- **Dots lie in the ideal.** Let `Y` be a standard state. A dot on a state `W` of the far class of
`Y`, after the far morphism from `Y` to `W`, lies in the left ideal of the standard module of
`Y`. -/
theorem wordMorph_dot_mul_farMorph_mem_standardIdeal (hY : Y.IsStandard)
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (h : W.IsFarReachable Y)
    (p : Fin P.numStrands) :
    wordMorph θ W [.dot p] * farMorph θ W Y ∈ standardIdeal θ Y := by
  obtain ⟨N, hN, hmul⟩ := exists_submodule_mem_iff_unop_flip_mem θ (standardIdeal θ Y)
  have hexit (e : Y.Exit) (he : (e.state.strandSeq (adjRight e.crossing)).color = .black) :
      e.morph θ ∈ N := (hN _).2 (e.unop_flip_morph θ ▸ e.comorph_mem_standardIdeal he)
  have hdot := h.symm.farMorph_mul_wordMorph_dot_mem_of_exit_mem hmul hexit ht hu
    (fun _ hW => (hW.symm.isStandard hY).color_eq_red_of_val_eq_zero)
    (fun _ hW => hY.not_sameBlack hW.symm) (fun _ hW _ _ _ => hY.redStrands_eq_one hW.symm) p
  rwa [hN, unop_flip_mul, IsMinuscule.unop_flip_farMorph θ h.symm, KLRWAlg.flip_wordMorph] at hdot

/-! ## The diagrams inside the blocks -/

variable {Z : KLRWObject P} {k : Fin (P.numStrands - 1)} in
/-- A crossing that is not far and whose right strand is black, after a far morphism, lies in the
ideal. -/
lemma wordMorph_cross_mul_farMorph_mem_standardIdeal_of_black (h : W.IsFarReachable Z)
    (hb : (W.strandSeq (adjRight k)).color = .black) (hfar : ¬ W.IsFarCross k) :
    wordMorph θ W [.cross k] * farMorph θ W Z ∈ standardIdeal θ Z :=
  Exit.comorph_mem_standardIdeal
    ⟨W, k, h.symm, hfar, fun hred => absurd (hb.symm.trans hred.2) (by decide)⟩ hb

/-- A crossing inside a block of `Y` that is not far, after the far morphism from `Y` to `W`, lies
in the ideal. -/
lemma wordMorph_cross_mul_farMorph_mem_standardIdeal (h : W.IsFarReachable Y)
    {k : Fin (P.numStrands - 1)} (hk : Y.redBlock (adjLeft k) = Y.redBlock (adjRight k))
    (hfar : ¬ W.IsFarCross k) :
    wordMorph θ W [.cross k] * farMorph θ W Y ∈ standardIdeal θ Y :=
  wordMorph_cross_mul_farMorph_mem_standardIdeal_of_black h
    ((h.color_eq _).trans ((Y.redBlock_adjLeft_eq_adjRight_iff k).1 hk)) hfar

/-- A crossing inside a block of `Y`, after the far morphism from `Y` to `W`, is a far morphism up
to the ideal. -/
lemma wordMorph_cross_mul_farMorph_mem (h : W.IsFarReachable Y) {k : Fin (P.numStrands - 1)}
    (hk : Y.redBlock (adjLeft k) = Y.redBlock (adjRight k)) :
    wordMorph θ W [.cross k] * farMorph θ W Y ∈
      Submodule.span S {farMorph θ (W.afterCross k) Y} ⊔
        (standardIdeal θ Y).restrictScalars S := by
  by_cases hfar : W.IsFarCross k
  · rw [wordMorph_cross_mul_farMorph h hfar]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  · exact Submodule.mem_sup_right (wordMorph_cross_mul_farMorph_mem_standardIdeal h hk hfar)

/-- A move inside a block of `Y`, after the far morphism from `Y` to `W`, is a far morphism up to
the ideal. -/
lemma wordMorph_singleton_mul_farMorph_mem (hY : Y.IsStandard) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) {op : StrandGenOp P} (hop : IsBlockWord Y.redBlock [op]) :
    wordMorph θ W [op] * farMorph θ W Y ∈
      Submodule.span S {farMorph θ (op.apply W) Y} ⊔ (standardIdeal θ Y).restrictScalars S := by
  by_cases h : W.IsFarReachable Y
  swap
  · rw [farMorph_of_not_isFarReachable θ h, mul_zero]
    exact zero_mem _
  cases op with
  | dot p =>
    exact Submodule.mem_sup_right (wordMorph_dot_mul_farMorph_mem_standardIdeal hY ht hu h p)
  | cross k => exact wordMorph_cross_mul_farMorph_mem h ((crossingsIn_cons_cross _ _).1 hop).1
  | idem =>
    rw [wordMorph_cons_idem, wordMorph_nil, idemMorph_mul_of_mem _ (farMorph_mem_klrwHom θ W Y)]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)

/-- **A word inside the blocks** from `Y` is a multiple of a far morphism up to the ideal. -/
lemma wordMorph_mem_span_farMorph_sup_standardIdeal (hY : Y.IsStandard)
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) {ops : List (StrandGenOp P)}
    (hops : IsBlockWord Y.redBlock ops) :
    wordMorph θ Y ops ∈
      Submodule.span S {farMorph θ (strandGenSeqEnd Y ops) Y} ⊔
        (standardIdeal θ Y).restrictScalars S := by
  induction ops with
  | nil =>
    rw [wordMorph_nil, ← farMorph_self]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  | cons op ops ih =>
    obtain ⟨hop, hops⟩ := (crossingsIn_append [op] ops).1 hops
    obtain ⟨_, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (ih hops)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [wordMorph_cons, ← hyz, mul_add, mul_smul_comm]
    exact add_mem (Submodule.smul_mem _ c (wordMorph_singleton_mul_farMorph_mem hY ht hu hop))
      (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ hz))

/-- **Spanning inside the blocks.** Let `Y` be a standard state. Modulo the left ideal of the
standard module of `Y`, every diagram from `Y` to `W` inside the blocks of `Y` is a multiple of the
far morphism from `Y` to `W`. If `W` is not in the far class of `Y`, the far morphism is `0`, so
the diagram lies in the ideal. -/
theorem blockHom_le_span_farMorph_sup_standardIdeal (hY : Y.IsStandard)
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (W : KLRWObject P) :
    blockHom θ Y.redBlock Y W ≤
      Submodule.span S {farMorph θ W Y} ⊔ (standardIdeal θ Y).restrictScalars S := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨ops, hops, rfl, rfl⟩
  exact wordMorph_mem_span_farMorph_sup_standardIdeal hY ht hu hops

/-! ## All morphisms from a standard state -/

/-- **The spanning half of the basis theorem for standard modules.** Let `Y` be a standard state.
Modulo the left ideal of the standard module of `Y`, every morphism from `Y` to `Z` is a combination
of the products of a far morphism from `Y` to a state of its far class and a shuffle of the
blocks of `Y` from this state to `Z`. -/
theorem klrwHom_le_span_shuffleMorph_mul_farMorph_sup (hY : Y.IsStandard)
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (Z : KLRWObject P) :
    klrwHom θ Y Z ≤ Submodule.span S {x | ∃ σ ∈ shuffleSet Y.redBlock Z,
        (shuffleSource Z σ).IsFarReachable Y ∧
        x = shuffleMorph θ Z σ * farMorph θ (shuffleSource Z σ) Y} ⊔
      (standardIdeal θ Y).restrictScalars S := by
  refine (klrwHom_le_span_shuffleMorph_mul θ Y.redBlock_monotone Z Y).trans
    (Submodule.span_le.2 ?_)
  rintro _ ⟨σ, hσ, ds, b, hb, rfl⟩
  obtain ⟨_, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (blockHom_le_span_farMorph_sup_standardIdeal
    hY ht hu _ (conormalMorph_mem_blockHom (θ := θ) Y.redBlock_monotone hb))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [← hyz, mul_add, mul_smul_comm]
  refine add_mem (Submodule.smul_mem _ c ?_) (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ hz))
  by_cases h : (shuffleSource Z σ).IsFarReachable Y
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨σ, hσ, h, rfl⟩)
  · rw [farMorph_of_not_isFarReachable θ h, mul_zero]
    exact zero_mem _

end KLRW
