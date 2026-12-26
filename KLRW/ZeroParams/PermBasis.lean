/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ZeroParams.PermMorph

/-! # The basis of permutation diagrams with the dots at the source

The morphisms from `X` to `Y` in the KLRW algebra have the basis of the elements `ψ_π y^a e_X`: for
every permutation `π` that carries the strands of `X` to those of `Y`, and every assignment `a` of
dots to the black strands of `X`, the dots at `X` followed by the permutation diagram of `π`
(`KLRW.permBasis`). This holds for all parameters. It is the basis `KLRW.coreducedBasis` for the
normal words of the permutations from `X` to `Y`, indexed by the permutations.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) {X Y : KLRWObject P}
variable {π : Equiv.Perm (Fin P.numStrands)}

/-- A permutation that carries the strands of `X` to those of `Y` keeps the order of the red
strands, because they have the same order in all objects. -/
lemma KLRWObject.keepsRed_of_comp_eq (h : Y.strandSeq ∘ π = X.strandSeq) : X.KeepsRed π := by
  rintro ⟨p, q⟩ hx ⟨hp, hq⟩
  rw [mem_inversions] at hx
  have hp' := StrandData.eq_red_redIndex _ hp
  have hq' := StrandData.eq_red_redIndex _ hq
  refine lt_asymm (X.red_ordered hp' hq' hx.1) (Y.red_ordered ?_ ?_ hx.2)
  · exact (congrFun h q).trans hq'
  · exact (congrFun h p).trans hp'

lemma strandSeq_inv_apply_of_comp_eq (h : Y.strandSeq ∘ π = X.strandSeq) (p : Fin P.numStrands) :
    X.strandSeq (π⁻¹ p) = Y.strandSeq p := by
  simp [← h]

/-- The diagram of a permutation that carries the strands of `X` to those of `Y` ends at `Y`. -/
lemma permEnd_eq_of_comp_eq (h : Y.strandSeq ∘ π = X.strandSeq) : permEnd X π = Y := by
  ext1
  rw [strandSeq_permEnd (KLRWObject.keepsRed_of_comp_eq h), ← h]
  ext p
  simp

variable (X Y) in
/-- The indices `(a, π)` of the basis elements `ψ_π y^a e_X` of the morphisms from `X` to `Y`: the
permutation `π` carries the strands of `X` to those of `Y`, and `a` puts no dots on the red
strands. -/
def permIndexSet : Set ((Fin P.numStrands → ℕ) × Equiv.Perm (Fin P.numStrands)) :=
  {i | Y.strandSeq ∘ i.2 = X.strandSeq ∧ ∀ p, (X.strandSeq p).color = .red → i.1 p = 0}

lemma mem_permIndexSet_of_mem_normalIndexSet {a : Fin P.numStrands → ℕ}
    {v : List (Fin (P.numStrands - 1))} (h : (a, v) ∈ normalIndexSet Y X) :
    (a, (wordPerm v)⁻¹) ∈ permIndexSet X Y := by
  refine ⟨?_, h.2.2.2⟩
  rw [← h.2.2.1, strandSeq_strandGenSeqEnd_map_cross h.2.1]

lemma mem_normalIndexSet_of_mem_permIndexSet {a : Fin P.numStrands → ℕ}
    (h : (a, π) ∈ permIndexSet X Y) : (a, normalWord π⁻¹) ∈ normalIndexSet Y X := by
  have h' : X.strandSeq ∘ ⇑π⁻¹ = Y.strandSeq := funext (strandSeq_inv_apply_of_comp_eq h.1)
  refine ⟨isNormalWord_normalWord _, ?_, permEnd_eq_of_comp_eq h', h.2⟩
  rw [isCrossable_iff_of_isReducedWord (isReducedWord_normalWord _), wordPerm_normalWord]
  exact KLRWObject.keepsRed_of_comp_eq h'

variable (X Y) in
/-- The normal words from `Y` to `X` correspond to the permutations from `X` to `Y`, by the
inverse permutation. -/
noncomputable def normalIndexEquivPerm : normalIndexSet Y X ≃ permIndexSet X Y where
  toFun i := ⟨(i.1.1, (wordPerm i.1.2)⁻¹), mem_permIndexSet_of_mem_normalIndexSet i.2⟩
  invFun i := ⟨(i.1.1, normalWord i.1.2⁻¹), mem_normalIndexSet_of_mem_permIndexSet i.2⟩
  left_inv i := by simp [normalWord_wordPerm i.2.1]
  right_inv i := by simp

variable (X Y) in
/-- **The basis of permutation diagrams** of the morphisms from `X` to `Y`, with the dots at the
source. -/
noncomputable def permBasis : Module.Basis (permIndexSet X Y) S (klrwHom θ X Y) :=
  (coreducedBasis θ Y X (fun i => (normalWord (wordPerm i.1.2)⁻¹).reverse)
    (fun _ => (isReducedWord_normalWord _).reverse) (fun i => by simp)).reindex
      (normalIndexEquivPerm X Y)

/-- The basis element `(a, π)` is the diagram of `π` on top of the dots `y^a`. -/
lemma coe_permBasis (i : permIndexSet X Y) :
    (permBasis θ X Y i : KLRWAlg θ P) =
      permMorph θ X i.1.2 * wordMorph θ X (dotsWord i.1.1) := by
  rw [permBasis, Module.Basis.reindex_apply,
    coe_coreducedBasis θ _ _ _ _ _ _ (count_flatMap_finRange_replicate _), conormalMorph,
    dotsWord_eq_map, permMorph, wordMorph_mul_wordMorph _ _ _ (strandGenSeqEnd_map_dot _ _)]
  simp [normalIndexEquivPerm]

end KLRW
