/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.NormalWordCross
public import KLRW.Basis.PermDiagram
public import KLRW.ZeroParams.Relations

/-! # Products of permutation diagrams at parameters zero

If the parameters `r` are zero, every reduced word of a permutation `π` gives the same diagram
`KLRW.permMorph θ X π` (`KLRW.wordMorph_map_cross_of_isReducedWord`). If all parameters are zero,
the product of two permutation diagrams is the diagram of the product if only orthogonal strands
cross twice, and zero otherwise (`KLRW.permMorph_mul_permMorph`).

## Main definitions

* `KLRW.KLRWObject.IsReducedPair X τ π`: only orthogonal strands of `X` are crossed by both `π` and
  `τ`.

## Main statements

* `KLRW.wordMorph_map_cross_of_isReducedWord`: the diagram of a reduced word depends only on its
  permutation.
* `KLRW.wordMorph_cross_normalWord`: one more crossing on top of a permutation diagram.
* `KLRW.permMorph_mul_permMorph`: the product of permutation diagrams.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {X : KLRWObject P}
variable {π : Equiv.Perm (Fin P.numStrands)}

/-! ## Reduced words -/

/-- The braid relation for `r = 0`, inside a longer word. -/
lemma wordMorph_append_braid_of_r_eq_zero (hr : ∀ i, θ.r i = 0) (pre post : List (StrandGenOp P))
    (b : Fin (P.numStrands - 2)) :
    wordMorph θ X (pre ++ .cross (braidCrossRight b) :: .cross (braidCrossLeft b) ::
      .cross (braidCrossRight b) :: post) =
    wordMorph θ X (pre ++ .cross (braidCrossLeft b) :: .cross (braidCrossRight b) ::
      .cross (braidCrossLeft b) :: post) := by
  have h := (WordRule.single (wordMorph_braid_of_r_eq_zero hr (N := strandGenSeqEnd X post) b)
    (by simpa using (KLRWObject.afterCross_braid _ b))).context_single pre
  simpa using h

/-- If `r = 0`, a crossing inside a cycle word passes it with one braid relation. -/
lemma wordMorph_cross_cycleWord_of_r_eq_zero (hr : ∀ i, θ.r i = 0) {m j : ℕ}
    {w : List (Fin (P.numStrands - 1))} {k' k : Fin (P.numStrands - 1)} (hk : k'.val + 1 = k.val)
    (hjk : j ≤ k'.val) (hkm : k.val < m) :
    wordMorph θ X ((k :: (cycleWord j m ++ w)).map .cross) =
      wordMorph θ X ((cycleWord j m ++ k' :: w).map .cross) := by
  obtain ⟨b, rfl, rfl⟩ : ∃ b : Fin (P.numStrands - 2), braidCrossLeft b = k' ∧
      braidCrossRight b = k := ⟨⟨k'.val, by omega⟩, Fin.ext rfl, Fin.ext hk⟩
  have h1 := wordMorph_cross_cycleWord_comm (θ := θ) X []
    ((braidCrossLeft b :: braidCrossRight b :: (cycleWord (b.val + 2) m ++ w)).map .cross)
    (braidCrossRight b) j b.val (.inr (Nat.lt_succ_self _))
  have h3 := wordMorph_cross_cycleWord_comm (θ := θ) X
    ((cycleWord j b.val).map .cross ++ [.cross (braidCrossLeft b), .cross (braidCrossRight b)])
    (w.map .cross) (braidCrossLeft b) (b.val + 2) m (.inl (Nat.lt_succ_self _))
  have h2 := wordMorph_append_braid_of_r_eq_zero hr (X := X) ((cycleWord j b.val).map .cross)
    ((cycleWord (b.val + 2) m ++ w).map .cross) b
  rw [cycleWord_eq_append_braidCross b hjk hkm]
  simp only [List.map_cons, List.map_append, List.nil_append, List.cons_append,
    List.append_assoc] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

/-- **A crossing on top of a normal word for `r = 0`**, when the two strands have not crossed yet:
the result is the normal word of the permutation `s_k ∘ wordPerm w`. -/
lemma exists_isNormalWord_cross_eq_of_r_eq_zero (hr : ∀ i, θ.r i = 0) {m : ℕ}
    {w : List (Fin (P.numStrands - 1))} (hw : IsNormalWord m w)
    (k : Fin (P.numStrands - 1)) (hk : k.val + 1 < m) (hasc : IsLeftAscent (wordPerm w) k) :
    ∃ w', IsNormalWord m w' ∧ wordPerm w' = adjSwap k * wordPerm w ∧
      wordMorph θ X ((k :: w).map .cross) = wordMorph θ X (w'.map .cross) :=
  hw.exists_rel_cross
    (R := fun u v => wordMorph θ X (u.map .cross) = wordMorph θ X (v.map .cross))
    (fun _ => rfl) Eq.trans
    (fun j m _ _ h => by simpa using wordMorph_append_congr h ((cycleWord j m).map .cross))
    (fun _ h => (wordMorph_cross_cycleWord_append_eq h).trans (by rw [List.map_append]))
    (fun _ => wordMorph_cross_cycleWord_of_r_eq_zero hr) k hk hasc

/-- A crossing of two strands that have not crossed yet, on top of a permutation diagram, for
`r = 0`. -/
lemma wordMorph_cross_normalWord_of_isLeftAscent (hr : ∀ i, θ.r i = 0) {k : Fin (P.numStrands - 1)}
    (h : IsLeftAscent π k) :
    wordMorph θ X ((k :: normalWord π).map .cross) = permMorph θ X (adjSwap k * π) := by
  obtain ⟨w, hw, hperm, hmorph⟩ := exists_isNormalWord_cross_eq_of_r_eq_zero (X := X) hr
    (isNormalWord_normalWord π) k (by omega) (by rwa [wordPerm_normalWord])
  rw [hmorph, permMorph, ← normalWord_wordPerm hw, hperm, wordPerm_normalWord]

/-- **For `r = 0`, every reduced word of a permutation gives the same diagram.** -/
theorem wordMorph_map_cross_of_isReducedWord (hr : ∀ i, θ.r i = 0)
    {w : List (Fin (P.numStrands - 1))} (hw : IsReducedWord w) :
    wordMorph θ X (w.map .cross) = permMorph θ X (wordPerm w) := by
  induction w with
  | nil => simp [wordMorph_nil]
  | cons k w ih =>
    rw [wordPerm_cons, ← wordMorph_cross_normalWord_of_isLeftAscent hr hw.2]
    exact wordMorph_append_congr (ih hw.1) [.cross k]

/-! ## One more crossing -/

/-- A crossing of two strands that have crossed already, on top of a permutation diagram, is a
bigon on top of a shorter permutation diagram, for `r = 0`. -/
lemma wordMorph_cross_normalWord_eq_bigon_mul (hr : ∀ i, θ.r i = 0) {k : Fin (P.numStrands - 1)}
    (h : ¬ IsLeftAscent π k) :
    wordMorph θ X ((k :: normalWord π).map .cross) =
      wordMorph θ (permEnd X (adjSwap k * π)) [.cross k, .cross k] *
        permMorph θ X (adjSwap k * π) := by
  have hρ := wordMorph_cross_normalWord_of_isLeftAscent (X := X) hr (isLeftAscent_adjSwap_mul h)
  rw [← mul_assoc, adjSwap_mul_self, one_mul] at hρ
  exact (wordMorph_append_congr hρ [.cross k]).symm.trans (wordMorph_append θ X [_, _] _)

open Classical in
/-- A crossing of two strands that have crossed already, on top of a permutation diagram: the
crossings cancel if the strands are orthogonal, and the result is zero otherwise. -/
lemma wordMorph_cross_normalWord_of_not_isLeftAscent (hθ : θ.IsZero) {k : Fin (P.numStrands - 1)}
    (hπ : X.KeepsRed π) (h : ¬ IsLeftAscent π k) :
    wordMorph θ X ((k :: normalWord π).map .cross) =
      if (X.strandSeq (π⁻¹ (adjLeft k))).IsOrthogonal P (X.strandSeq (π⁻¹ (adjRight k))) then
        permMorph θ X (adjSwap k * π) else 0 := by
  have hend := strandSeq_permEnd (hπ.adjSwap_mul h)
  rw [wordMorph_cross_normalWord_eq_bigon_mul hθ.r_eq_zero h]
  split_ifs with hfar
  · rw [wordMorph_bigon_of_isOrthogonal, wordMorph_nil]
    · exact idemMorph_mul_wordMorph θ X _
    · simpa [hend, StrandData.isOrthogonal_comm] using hfar
  · rw [wordMorph_bigon_of_not_isOrthogonal hθ, zero_mul]
    rw [StrandData.isOrthogonal_comm]
    simpa [hend] using hfar

/-- The strands of `X` that the permutation `τ` crosses, after `π`, are orthogonal or have not been
crossed by `π`. -/
def KLRWObject.IsReducedPair (X : KLRWObject P) (τ π : Equiv.Perm (Fin P.numStrands)) : Prop :=
  ∀ x ∈ inversions τ, π⁻¹ x.1 < π⁻¹ x.2 ∨
    (X.strandSeq (π⁻¹ x.1)).IsOrthogonal P (X.strandSeq (π⁻¹ x.2))

/-- If the diagram of `π` followed by that of `τ` crosses only orthogonal strands twice, and the
product keeps the order of the red strands, then so does `π`. -/
lemma KLRWObject.IsReducedPair.keepsRed {τ : Equiv.Perm (Fin P.numStrands)}
    (hr : X.IsReducedPair τ π) (h : X.KeepsRed (τ * π)) : X.KeepsRed π := by
  rintro ⟨p, q⟩ hx hred
  rw [mem_inversions] at hx
  rcases lt_or_ge (τ (π q)) (τ (π p)) with hτ | hτ
  · exact h (p, q) (mem_inversions.2 ⟨hx.1, hτ⟩) hred
  · have hlt := lt_of_le_of_ne hτ ((τ.injective.comp π.injective).ne hx.1.ne)
    rcases hr (π q, π p) (mem_inversions.2 ⟨hx.2, hlt⟩) with h' | h'
    · exact absurd (by simpa using h') hx.1.not_gt
    · exact absurd (by simpa using h') (StrandData.not_isOrthogonal_of_red hred.2 hred.1)

lemma KLRWObject.isReducedPair_adjSwap_mul (X : KLRWObject P) {τ : Equiv.Perm (Fin P.numStrands)}
    {k : Fin (P.numStrands - 1)} (h : IsLeftAscent τ k) : X.IsReducedPair (adjSwap k * τ) π ↔
      X.IsReducedPair τ π ∧ (π⁻¹ (τ⁻¹ (adjLeft k)) < π⁻¹ (τ⁻¹ (adjRight k)) ∨
        (X.strandSeq (π⁻¹ (τ⁻¹ (adjLeft k)))).IsOrthogonal P
          (X.strandSeq (π⁻¹ (τ⁻¹ (adjRight k))))) := by
  rw [IsReducedPair, inversions_adjSwap_mul h, Finset.forall_mem_insert, and_comm]
  rfl

open Classical in
/-- One more crossing on top of a permutation diagram: it is the diagram of the product, unless the
two strands have crossed already and are not orthogonal. -/
lemma wordMorph_cross_normalWord (hθ : θ.IsZero) {k : Fin (P.numStrands - 1)}
    (hπ : X.KeepsRed π) :
    wordMorph θ X ((k :: normalWord π).map .cross) =
      if π⁻¹ (adjLeft k) < π⁻¹ (adjRight k) ∨
          (X.strandSeq (π⁻¹ (adjLeft k))).IsOrthogonal P (X.strandSeq (π⁻¹ (adjRight k))) then
        permMorph θ X (adjSwap k * π) else 0 := by
  by_cases h : IsLeftAscent π k
  · rw [wordMorph_cross_normalWord_of_isLeftAscent hθ.r_eq_zero h, ite_eq_left (.inl h)]
  · rw [wordMorph_cross_normalWord_of_not_isLeftAscent hθ hπ h]
    exact if_congr (or_iff_right h).symm rfl rfl

/-! ## The product -/

open Classical in
/-- A reduced word on top of a permutation diagram. -/
lemma wordMorph_map_cross_mul_permMorph (hθ : θ.IsZero) (hπ : X.KeepsRed π)
    {w : List (Fin (P.numStrands - 1))} (hw : IsReducedWord w)
    (hr : (permEnd X π).KeepsRed (wordPerm w)) :
    wordMorph θ (permEnd X π) (w.map .cross) * permMorph θ X π =
      if X.IsReducedPair (wordPerm w) π then permMorph θ X (wordPerm w * π) else 0 := by
  induction w with
  | nil => simp [KLRWObject.IsReducedPair, wordMorph_nil, permMorph, permEnd]
  | cons k w ih =>
    rw [wordPerm_cons, KLRWObject.KeepsRed, inversions_adjSwap_mul hw.2,
      Finset.forall_mem_insert] at hr
    have hcross := wordMorph_cross_normalWord hθ (k := k) (hπ.mul hr.2)
    rw [List.map_cons, wordMorph_cons, ← permEnd, ← permMorph] at hcross
    rw [List.map_cons, wordMorph_cons, mul_assoc, ih hw.1 hr.2, wordPerm_cons,
      X.isReducedPair_adjSwap_mul hw.2,
      strandGenSeqEnd_permEnd_map_cross hπ hw.1 hr.2, mul_ite, mul_zero, hcross, mul_assoc]
    simp only [mul_inv_rev, Equiv.Perm.mul_apply]
    split_ifs <;> first | rfl | tauto

open Classical in
/-- **The product of permutation diagrams at parameters zero.** It is the diagram of the product of
the permutations if only orthogonal strands cross twice, and zero otherwise. If one of the
permutations exchanges two red strands, both sides are zero. -/
theorem permMorph_mul_permMorph (hθ : θ.IsZero) (τ π : Equiv.Perm (Fin P.numStrands)) :
    permMorph θ (permEnd X π) τ * permMorph θ X π =
      if X.IsReducedPair τ π then permMorph θ X (τ * π) else 0 := by
  by_cases hπ : X.KeepsRed π
  · by_cases hτ : (permEnd X π).KeepsRed τ
    · have h := wordMorph_map_cross_mul_permMorph hθ hπ (isReducedWord_normalWord τ)
        (by rwa [wordPerm_normalWord])
      rwa [wordPerm_normalWord] at h
    · rw [permMorph_eq_zero hτ, zero_mul, permMorph_eq_zero (mt hπ.keepsRed_permEnd hτ), ite_self]
  · rw [permMorph_eq_zero hπ, mul_zero]
    split_ifs with hr
    exacts [(permMorph_eq_zero (mt hr.keepsRed hπ)).symm, rfl]

end KLRW
