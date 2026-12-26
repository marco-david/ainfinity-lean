/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.ReducedBasis
public import KLRW.ZeroParams.Relations

/-! # Permutation diagrams at parameters zero

For a permutation `π` of the positions, `KLRW.permMorph θ X π` is the diagram without dots that
starts at `X` and permutes the strands by `π`, drawn with the normal word of `π`. If all parameters
are zero, every reduced word of `π` gives the same diagram, and the product of two permutation
diagrams is the diagram of the product if only orthogonal strands cross twice, and zero otherwise
(`KLRW.permMorph_mul_permMorph`).

## Main definitions

* `KLRW.permEnd X π`: the object at which the diagram of `π` that starts at `X` ends.
* `KLRW.permMorph θ X π`: the diagram of `π` that starts at `X`.
* `KLRW.KLRWObject.IsReducedPair X τ π`: only orthogonal strands of `X` are crossed by both `π` and
  `τ`.

## Main statements

* `KLRW.wordMorph_cross_normalWord`: one more crossing on top of a permutation diagram.
* `KLRW.permMorph_mul_permMorph`: the product of permutation diagrams.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {X : KLRWObject P}

/-! ## A crossing on top of a normal word -/

/-- Words with the same value have the same value under every word `pre`, even if the words end at
different objects: then both are zero. -/
lemma wordMorph_append_congr {ops ops' : List (StrandGenOp P)}
    (h : wordMorph θ X ops = wordMorph θ X ops') (pre : List (StrandGenOp P)) :
    wordMorph θ X (pre ++ ops) = wordMorph θ X (pre ++ ops') := by
  by_cases hend : strandGenSeqEnd X ops = strandGenSeqEnd X ops'
  · rw [wordMorph_append, wordMorph_append, h, hend]
  · have h0 : wordMorph θ X ops = 0 := by
      rw [← idemMorph_mul_wordMorph, h, ← wordMorph_nil]
      exact wordMorph_mul_wordMorph_of_ne θ X _ (Ne.symm hend)
    rw [wordMorph_append, wordMorph_append, ← h, h0, mul_zero, mul_zero]

/-- The braid relation at parameters zero, inside a longer word. -/
lemma wordMorph_append_braid_of_isZero (hθ : θ.IsZero) (pre post : List (StrandGenOp P))
    (b : Fin (P.numStrands - 2)) :
    wordMorph θ X (pre ++ .cross (braidCrossRight b) :: .cross (braidCrossLeft b) ::
      .cross (braidCrossRight b) :: post) =
    wordMorph θ X (pre ++ .cross (braidCrossLeft b) :: .cross (braidCrossRight b) ::
      .cross (braidCrossLeft b) :: post) := by
  have h := (WordRule.single (wordMorph_braid_of_isZero hθ (N := strandGenSeqEnd X post) b)
    (by simpa using (KLRWObject.afterCross_braid _ b))).context pre
  simpa using h

/-- At parameters zero, a crossing inside a cycle word passes it with one braid relation. -/
lemma wordMorph_cross_cycleWord_of_isZero (hθ : θ.IsZero) {m j : ℕ}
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
  have h2 := wordMorph_append_braid_of_isZero hθ (X := X) ((cycleWord j b.val).map .cross)
    ((cycleWord (b.val + 2) m ++ w).map .cross) b
  rw [cycleWord_eq_append_braidCross b hjk hkm]
  simp only [List.map_cons, List.map_append, List.nil_append, List.cons_append,
    List.append_assoc] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

/-- A crossing `ψ_k` that passes a cycle word, becoming `ψ_l`, gives a normal word if `ψ_l` does
on top of the rest of the word. -/
lemma exists_isNormalWord_cross_cycleWord_append_eq {m j : ℕ} (hj : j ≤ m) (hm : m < P.numStrands)
    {v : List (Fin (P.numStrands - 1))} {k l : Fin (P.numStrands - 1)}
    (hkl : adjSwap k * cyclePerm j m = cyclePerm j m * adjSwap l)
    (hpass : wordMorph θ X ((k :: (cycleWord j m ++ v)).map .cross) =
      wordMorph θ X ((cycleWord j m ++ l :: v).map .cross))
    (h : ∃ w, IsNormalWord m w ∧ wordPerm w = adjSwap l * wordPerm v ∧
      wordMorph θ X ((l :: v).map .cross) = wordMorph θ X (w.map .cross)) :
    ∃ w, IsNormalWord (m + 1) w ∧ wordPerm w = adjSwap k * wordPerm (cycleWord j m ++ v) ∧
      wordMorph θ X ((k :: (cycleWord j m ++ v)).map .cross) = wordMorph θ X (w.map .cross) := by
  obtain ⟨w, hw, hperm, hmorph⟩ := h
  refine ⟨_, .succ j hj hm hw, ?_, ?_⟩
  · rw [wordPerm_append, wordPerm_append, hperm, wordPerm_cycleWord, ← mul_assoc, ← mul_assoc,
      hkl]
  · rw [hpass, List.map_append, List.map_append, wordMorph_append_congr hmorph]

/-- **A crossing on top of a normal word at parameters zero**, when the two strands have not
crossed yet: the result is the normal word of the permutation `s_k ∘ wordPerm w`. -/
theorem exists_isNormalWord_cross_eq_of_isZero (hθ : θ.IsZero) {m : ℕ}
    {w : List (Fin (P.numStrands - 1))} (hw : IsNormalWord m w)
    (k : Fin (P.numStrands - 1)) (hk : k.val + 1 < m) (hasc : IsLeftAscent (wordPerm w) k) :
    ∃ w', IsNormalWord m w' ∧ wordPerm w' = adjSwap k * wordPerm w ∧
      wordMorph θ X ((k :: w).map .cross) = wordMorph θ X (w'.map .cross) := by
  induction hw generalizing k with
  | zero => omega
  | @succ m v j hj hm hv ih =>
    rw [wordPerm_append, wordPerm_cycleWord] at hasc
    rcases lt_or_ge (k.val + 1) j with hkj | hkj
    · exact exists_isNormalWord_cross_cycleWord_append_eq hj hm (adjSwap_mul_cyclePerm_of_lt hkj)
        ((wordMorph_cross_cycleWord_append_eq hkj).trans (by rw [List.map_append]))
        (ih k (by omega) ((isLeftAscent_cyclePerm_mul_iff_of_lt hkj).mp hasc))
    rcases hkj.eq_or_lt with hkj | hkj
    · have hcyc : k :: cycleWord j m = cycleWord k.val m := by
        rw [cycleWord_eq_cons (by omega : k.val < m), hkj]
      refine ⟨_, .succ k.val (by omega) hm hv, ?_, ?_⟩ <;> rw [← hcyc, List.cons_append]
      rw [wordPerm_cons]
    rcases (Nat.lt_succ_iff.mp hkj).eq_or_lt with hkj | hkj
    · subst hkj
      exact absurd hasc (not_isLeftAscent_cyclePerm_mul_self
        (fun _ hp => hv.wordPerm_apply_of_le hp) hm (by omega))
    obtain ⟨k', hk'⟩ : ∃ k' : Fin (P.numStrands - 1), k'.val + 1 = k.val :=
      ⟨⟨k.val - 1, by omega⟩, by dsimp only; omega⟩
    exact exists_isNormalWord_cross_cycleWord_append_eq hj hm
      (adjSwap_mul_cyclePerm_of_gt hk' (by omega) (by omega))
      (wordMorph_cross_cycleWord_of_isZero hθ hk' (by omega) (by omega))
      (ih k' (by omega) ((isLeftAscent_cyclePerm_mul_iff_of_gt hm hk' (by omega)
        (by omega)).mp hasc))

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

/-- The permutation `π` keeps the order of the red strands of `X`. -/
def KLRWObject.KeepsRed (X : KLRWObject P) (π : Equiv.Perm (Fin P.numStrands)) : Prop :=
  ∀ x ∈ inversions π, ¬ ((X.strandSeq x.1).color = .red ∧ (X.strandSeq x.2).color = .red)

/-- If `π` keeps the order of the red strands of `X`, it permutes the strands of `X`. -/
lemma strandSeq_permEnd (h : X.KeepsRed π) : (permEnd X π).strandSeq = X.strandSeq ∘ ⇑π⁻¹ := by
  have hc := (isCrossable_iff_of_isReducedWord (X := X) (isReducedWord_normalWord π)).2
    (by rwa [wordPerm_normalWord])
  rw [permEnd, strandSeq_strandGenSeqEnd_map_cross hc, wordPerm_normalWord]

/-- A crossing of two strands that have not crossed yet, on top of a permutation diagram. -/
lemma wordMorph_cross_normalWord_of_isLeftAscent (hθ : θ.IsZero) {k : Fin (P.numStrands - 1)}
    (h : IsLeftAscent π k) :
    wordMorph θ X ((k :: normalWord π).map .cross) = permMorph θ X (adjSwap k * π) := by
  obtain ⟨w, hw, hperm, hmorph⟩ := exists_isNormalWord_cross_eq_of_isZero (X := X) hθ
    (isNormalWord_normalWord π) k (by omega) (by rwa [wordPerm_normalWord])
  rw [hmorph, permMorph, ← normalWord_wordPerm hw, hperm, wordPerm_normalWord]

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

/-- A crossing of two strands that have crossed already, on top of a permutation diagram, is a
bigon on top of a shorter permutation diagram. -/
lemma wordMorph_cross_normalWord_eq_bigon_mul (hθ : θ.IsZero) {k : Fin (P.numStrands - 1)}
    (h : ¬ IsLeftAscent π k) :
    wordMorph θ X ((k :: normalWord π).map .cross) =
      wordMorph θ (permEnd X (adjSwap k * π)) [.cross k, .cross k] *
        permMorph θ X (adjSwap k * π) := by
  have hρ := wordMorph_cross_normalWord_of_isLeftAscent (X := X) hθ (isLeftAscent_adjSwap_mul h)
  rw [← mul_assoc, adjSwap_mul_self, one_mul] at hρ
  exact (wordMorph_append_congr hρ [.cross k]).symm.trans (wordMorph_append θ X [_, _] _)

/-- Undoing a crossing of two strands that `π` crosses keeps the order of the red strands. -/
lemma KLRWObject.KeepsRed.adjSwap_mul (hπ : X.KeepsRed π) {k : Fin (P.numStrands - 1)}
    (h : ¬ IsLeftAscent π k) : X.KeepsRed (adjSwap k * π) := fun x hx => by
  have := inversions_adjSwap_mul (isLeftAscent_adjSwap_mul h)
  rw [← mul_assoc, adjSwap_mul_self, one_mul] at this
  exact hπ x (this ▸ Finset.mem_insert_of_mem hx)

open Classical in
/-- A crossing of two strands that have crossed already, on top of a permutation diagram: the
crossings cancel if the strands are orthogonal, and the result is zero otherwise. -/
lemma wordMorph_cross_normalWord_of_not_isLeftAscent (hθ : θ.IsZero) {k : Fin (P.numStrands - 1)}
    (hπ : X.KeepsRed π) (h : ¬ IsLeftAscent π k) :
    wordMorph θ X ((k :: normalWord π).map .cross) =
      if (X.strandSeq (π⁻¹ (adjLeft k))).IsOrthogonal P (X.strandSeq (π⁻¹ (adjRight k))) then
        permMorph θ X (adjSwap k * π) else 0 := by
  have hend := strandSeq_permEnd (hπ.adjSwap_mul h)
  rw [wordMorph_cross_normalWord_eq_bigon_mul hθ h]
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
  · rw [wordMorph_cross_normalWord_of_isLeftAscent hθ h, ite_eq_left (.inl h)]
  · rw [wordMorph_cross_normalWord_of_not_isLeftAscent hθ hπ h]
    exact if_congr (or_iff_right h).symm rfl rfl

/-- A reduced word on top of the diagram of `π` ends where the diagram of the product ends. -/
lemma strandGenSeqEnd_permEnd_map_cross (hπ : X.KeepsRed π) {w : List (Fin (P.numStrands - 1))}
    (hw : IsReducedWord w) (hr : (permEnd X π).KeepsRed (wordPerm w)) :
    strandGenSeqEnd (permEnd X π) (w.map .cross) = permEnd X (wordPerm w * π) := by
  ext1
  rw [strandSeq_strandGenSeqEnd_map_cross ((isCrossable_iff_of_isReducedWord hw).2 hr),
    strandSeq_permEnd hπ, strandSeq_permEnd (hπ.mul hr), mul_inv_rev]
  rfl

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
the permutations if only orthogonal strands cross twice, and zero otherwise. -/
theorem permMorph_mul_permMorph (hθ : θ.IsZero) (hπ : X.KeepsRed π)
    {τ : Equiv.Perm (Fin P.numStrands)} (hτ : (permEnd X π).KeepsRed τ) :
    permMorph θ (permEnd X π) τ * permMorph θ X π =
      if X.IsReducedPair τ π then permMorph θ X (τ * π) else 0 := by
  have h := wordMorph_map_cross_mul_permMorph hθ hπ (isReducedWord_normalWord τ)
    (by rwa [wordPerm_normalWord])
  rwa [wordPerm_normalWord] at h

end KLRW
