/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.ReducedBasis

/-! # Permutation diagrams

For a permutation `π` of the positions, `KLRW.permMorph θ X π` is the diagram without dots that
starts at `X` and permutes the strands by `π`, drawn with the normal word of `π`. It is zero if `π`
exchanges two red strands (`KLRW.permMorph_eq_zero`).

The morphisms from `X` to `Y` in the KLRW algebra have the basis of the elements `ψ_π y^a e_X`: for
every permutation `π` that carries the strands of `X` to those of `Y`, and every assignment `a` of
dots to the black strands of `X`, the dots at `X` followed by the permutation diagram of `π`
(`KLRW.permBasis`). Everything in this file holds for all parameters. The products of permutation
diagrams at parameters zero are in `KLRW/ZeroParams/PermMorph.lean`.

## Main definitions

* `KLRW.permEnd X π`: the object at which the diagram of `π` that starts at `X` ends.
* `KLRW.permMorph θ X π`: the diagram of `π` that starts at `X`.
* `KLRW.KLRWObject.KeepsRed X π`: the permutation `π` keeps the order of the red strands of `X`.
* `KLRW.sourceDotBasis θ X Y`: the basis with the dots at the source, indexed by normal words.
* `KLRW.permBasis θ X Y`: the same basis, indexed by permutations. Up to the index set, both are the
  basis `KLRW.Straightening.normalFormBasis` of the normal forms of straightening.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {X Y : KLRWObject P}

/-- If two words from `X` are equal in the algebra, they stay equal with a word `pre` on top. Their
end objects need not agree. -/
lemma wordMorph_append_congr {ops ops' : List (StrandGenOp P)}
    (h : wordMorph θ X ops = wordMorph θ X ops') (pre : List (StrandGenOp P)) :
    wordMorph θ X (pre ++ ops) = wordMorph θ X (pre ++ ops') := by
  rw [← sum_wordMorph_mul_wordMorph, ← sum_wordMorph_mul_wordMorph, h]

/-! ## Permutation diagrams -/

/-- The object at which the permutation diagram of `π` that starts at `X` ends. -/
noncomputable def permEnd (X : KLRWObject P) (π : Equiv.Perm (Fin P.numStrands)) : KLRWObject P :=
  strandGenSeqEnd X ((normalWord π).map .cross)

variable (θ X) in
/-- The permutation diagram of `π` without dots that starts at `X`: the crossings of the normal
word of `π`. -/
noncomputable def permMorph (π : Equiv.Perm (Fin P.numStrands)) : KLRWAlg θ P :=
  wordMorph θ X ((normalWord π).map .cross)

variable {π : Equiv.Perm (Fin P.numStrands)}

@[simp] lemma permMorph_one : permMorph θ X 1 = idemMorph θ X := by
  simp [permMorph, wordMorph_nil]

lemma permMorph_mem_klrwHom : permMorph θ X π ∈ klrwHom θ X (permEnd X π) :=
  wordMorph_mem_klrwHom θ X _

/-- The permutation `π` keeps the order of the red strands of `X`: its normal word never crosses two
of them (`KLRW.KLRWObject.isCrossable_normalWord_iff`). -/
def KLRWObject.KeepsRed (X : KLRWObject P) (π : Equiv.Perm (Fin P.numStrands)) : Prop :=
  ∀ x ∈ inversions π, ¬ ((X.strandSeq x.1).color = .red ∧ (X.strandSeq x.2).color = .red)

/-- A permutation keeps the order of the red strands if and only if its normal word never crosses
two red strands. -/
lemma KLRWObject.isCrossable_normalWord_iff : X.IsCrossable (normalWord π) ↔ X.KeepsRed π := by
  rw [isCrossable_iff_of_isReducedWord (isReducedWord_normalWord π), wordPerm_normalWord]
  rfl

/-- The diagram of a permutation that exchanges two red strands is zero. -/
lemma permMorph_eq_zero (h : ¬ X.KeepsRed π) : permMorph θ X π = 0 :=
  wordMorph_append_map_cross_eq_zero θ (mt KLRWObject.isCrossable_normalWord_iff.1 h) []

/-- If `π` keeps the order of the red strands of `X`, it permutes the strands of `X`. -/
lemma strandSeq_permEnd (h : X.KeepsRed π) : (permEnd X π).strandSeq = X.strandSeq ∘ ⇑π⁻¹ := by
  rw [permEnd, strandSeq_strandGenSeqEnd_map_cross (KLRWObject.isCrossable_normalWord_iff.2 h),
    wordPerm_normalWord]

/-- If both factors keep the order of the red strands, so does the product. -/
lemma KLRWObject.KeepsRed.mul {τ : Equiv.Perm (Fin P.numStrands)} (h : X.KeepsRed π)
    (hτ : (permEnd X π).KeepsRed τ) : X.KeepsRed (τ * π) := by
  rintro ⟨p, q⟩ hx hred
  rw [mem_inversions] at hx
  by_cases hπ : π q < π p
  · exact h (p, q) (mem_inversions.2 ⟨hx.1, hπ⟩) hred
  · refine hτ (π p, π q) (mem_inversions.2 ⟨?_, hx.2⟩) ?_
    · exact lt_of_le_of_ne (not_lt.1 hπ) (π.injective.ne hx.1.ne)
    · simpa [strandSeq_permEnd h] using hred

/-- If `π` and `τ * π` keep the order of the red strands of `X`, then `τ` keeps the order of the red
strands where the diagram of `π` ends. -/
lemma KLRWObject.KeepsRed.keepsRed_permEnd {τ : Equiv.Perm (Fin P.numStrands)} (hπ : X.KeepsRed π)
    (h : X.KeepsRed (τ * π)) : (permEnd X π).KeepsRed τ := by
  rintro ⟨p, q⟩ hx hred
  rw [mem_inversions] at hx
  simp only [strandSeq_permEnd hπ, Function.comp_apply] at hred
  rcases lt_or_ge (π⁻¹ p) (π⁻¹ q) with hlt | hge
  · exact h (π⁻¹ p, π⁻¹ q) (mem_inversions.2 ⟨hlt, by simpa using hx.2⟩) hred
  · have hlt := lt_of_le_of_ne hge (π⁻¹.injective.ne hx.1.ne')
    exact hπ (π⁻¹ q, π⁻¹ p) (mem_inversions.2 ⟨hlt, by simpa using hx.1⟩) hred.symm

/-- Undoing a crossing of two strands that `π` crosses keeps the order of the red strands. -/
lemma KLRWObject.KeepsRed.adjSwap_mul (hπ : X.KeepsRed π) {k : Fin (P.numStrands - 1)}
    (h : ¬ IsLeftAscent π k) : X.KeepsRed (adjSwap k * π) := fun x hx => by
  have := inversions_adjSwap_mul (isLeftAscent_adjSwap_mul h)
  rw [← mul_assoc, adjSwap_mul_self, one_mul] at this
  exact hπ x (this ▸ Finset.mem_insert_of_mem hx)

/-- A reduced word on top of the diagram of `π` ends where the diagram of the product ends. -/
lemma strandGenSeqEnd_permEnd_map_cross (hπ : X.KeepsRed π) {w : List (Fin (P.numStrands - 1))}
    (hw : IsReducedWord w) (hr : (permEnd X π).KeepsRed (wordPerm w)) :
    strandGenSeqEnd (permEnd X π) (w.map .cross) = permEnd X (wordPerm w * π) := by
  ext1
  rw [strandSeq_strandGenSeqEnd_map_cross ((isCrossable_iff_of_isReducedWord hw).2 hr),
    strandSeq_permEnd hπ, strandSeq_permEnd (hπ.mul hr), mul_inv_rev]
  rfl

/-! ## The permutations from one object to another -/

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

/-! ## The basis -/

variable (θ X Y) in
/-- The basis of the diagrams `ψ_u y^a e_X` of the morphisms from `X` to `Y`, with the dots at the
source and `u` a normal word. It is the reflected basis `KLRW.coreducedBasis` of the indices from
`Y` to `X`. -/
noncomputable def sourceDotBasis : Module.Basis (normalIndexSet Y X) S (klrwHom θ X Y) :=
  coreducedBasis θ Y X (fun i => (normalWord (wordPerm i.1.2)⁻¹).reverse)
    (fun _ => (isReducedWord_normalWord _).reverse) (fun _ => by simp)

variable (θ X Y) in
/-- **The basis of permutation diagrams** of the morphisms from `X` to `Y`, with the dots at the
source: the basis `KLRW.sourceDotBasis`, indexed by permutations. -/
noncomputable def permBasis : Module.Basis (permIndexSet X Y) S (klrwHom θ X Y) :=
  (sourceDotBasis θ X Y).reindex (normalIndexEquivPerm X Y)

/-- The basis element `(a, π)` is the diagram of `π` on top of the dots `y^a`. -/
lemma coe_permBasis (i : permIndexSet X Y) :
    (permBasis θ X Y i : KLRWAlg θ P) =
      permMorph θ X i.1.2 * wordMorph θ X (dotsWord i.1.1) := by
  rw [permBasis, Module.Basis.reindex_apply, sourceDotBasis,
    coe_coreducedBasis θ _ _ _ _ _ _ (count_flatMap_finRange_replicate _), conormalMorph,
    dotsWord_eq_map, permMorph, wordMorph_mul_wordMorph _ _ _ (strandGenSeqEnd_map_dot _ _)]
  simp [normalIndexEquivPerm]

end KLRW
