/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.Cube
public import KLRW.Minuscule.FarUnique
public import KLRW.Standard.BlockMove
public import KLRW.Standard.LastBlockLength

/-! # The states of a cube in the far class of a minuscule state

Let `P` have two red strands and weight zero, let `Y` be a state whose blocks are minuscule words,
and let `X` be a minuscule state, that is, a cup state. The cube of `Y`
(`KLRW.KLRWObject.cubeStates`) lists the summands of a projective resolution of the standard module
of `Y`. This file proves that exactly one state of this list is in the far class of `X`, and
computes its position and its degree. No ring and no parameters are involved.

Let `r` be the number of black strands of the last block of `Y` (`KLRW.KLRWObject.lastBlockLength`)
and `m` the number of crossings of `Y` with a black right strand. Each step of the recursion of the
cube either cuts the last strand of the last glued block, or moves it to the left of the red strand
of its block. A strand that is cut in the last block stays to the right of the last red strand, and
a strand that is moved out of the first block becomes the first strand. So a state of the cube with
a red first strand and a red last strand arises in one way only: all `r` strands of the last block
are moved, and then all strands of the first block are cut. It has the degree `r` in the cube, and
it is the entry `2 ^ m - 2 ^ (m - r)`.

## Main statements

* `KLRW.KLRWObject.IsGluedMinuscule.snd_add_lastBlockLength`: in a cube, the degree of a state with
  a red first strand is the number of strands that have left the last block.
* `KLRW.KLRWObject.IsGluedMinuscule.getElem_cubeStates_red_iff`: the position of the only state of
  the cube with a red first strand and an empty last block.
* `KLRW.KLRWObject.IsBlockMinuscule.isMinuscule_of_mem_cubeStates`: this state is minuscule.
* `KLRW.KLRWObject.IsBlockMinuscule.isFarReachable_getElem_cubeStates_iff`: **exactly one state of
  the cube of `Y` is in the far class of `X`**, the entry `2 ^ m - 2 ^ (m - r)`.
* `KLRW.KLRWObject.IsBlockMinuscule.snd_eq_of_isFarReachable`: its degree is `r`.
-/

@[expose] public section

namespace KLRW.KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {P : KLRWStructure Γ 2} {X Y : KLRWObject P} {B : Finset (Fin (P.numStrands - 1))}
variable {p₀ a : Fin P.numStrands} {e : KLRWObject P × ℕ}

namespace IsGluedMinuscule

/-! ## One step of the recursion -/

omit [DecidableEq V] [DecidableRel Γ.Adj] in
/-- The red strand of the last glued block is to the left of its last strand. -/
lemma adjLeft_lastBlockFirst_lt (hB : B.Nonempty) :
    adjLeft (lastBlockFirst B hB) < adjRight (B.max' hB) := by
  have := Fin.le_def.1 (lastBlockFirst_le_max' hB)
  rw [Fin.lt_def, val_adjLeft, val_adjRight]
  omega

/-- The last strand of the last glued block is black. -/
lemma color_adjRight_max' (h : Y.IsGluedMinuscule B) (hB : B.Nonempty) :
    (Y.strandSeq (adjRight (B.max' hB))).color = .black := by
  obtain ⟨i, hi, -⟩ := h.exists_black _ (B.max'_mem hB)
  rw [hi]
  rfl

/-- If the first strand is red after the last strand of the last glued block has moved to the left
of the red strand of its block, then this red strand is not the first strand. -/
lemma val_adjLeft_ne_zero (h : Y.IsGluedMinuscule B) (hB : B.Nonempty) (hp₀ : p₀.val = 0)
    (hred : ((Y.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB))).strandSeq
      p₀).color = .red) : (adjLeft (lastBlockFirst B hB)).val ≠ 0 := fun h0 => by
  rw [strandSeq_pullLeft_of_eq (h.color_adjRight_max' hB) (adjLeft_lastBlockFirst_lt hB).le
    (hp₀.trans h0.symm), h.color_adjRight_max' hB] at hred
  cases hred

/-- If the first strand is red after the move, it was red before. -/
lemma color_eq_red_of_pullLeft (h : Y.IsGluedMinuscule B) (hB : B.Nonempty) (hp₀ : p₀.val = 0)
    (hred : ((Y.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB))).strandSeq
      p₀).color = .red) : (Y.strandSeq p₀).color = .red := by
  have h0 := h.val_adjLeft_ne_zero hB hp₀ hred
  rwa [strandSeq_pullLeft_of_far (h.color_adjRight_max' hB) (.inl (by omega))] at hred

omit [DecidableRel Γ.Adj] in
/-- A red strand that is not the first strand is the last red strand, if there are two red strands
and the first strand is red. -/
lemma _root_.KLRW.KLRWObject.isLastRed_of_val_ne_zero (hp₀ : p₀.val = 0)
    (hred : (Y.strandSeq p₀).color = .red) (ha : (Y.strandSeq a).color = .red)
    (ha₀ : a.val ≠ 0) : Y.IsLastRed a := by
  refine ⟨ha, fun p hp => (StrandColor.eq_black_or_eq_red _).resolve_right fun hr => ?_⟩
  have h₁ := one_le_redBlock (Y := Y) (fun p hp => Fin.ext (hp.trans hp₀.symm) ▸ hred) p₀
  have h₂ := redBlock_lt_of_color_eq_red (Fin.lt_def.2 (by omega) : p₀ < a) ha
  have h₃ := redBlock_lt_of_color_eq_red hp hr
  have := Y.redBlock_le p
  omega

/-- If the first strand is red after the move, the strand has moved out of the last block. -/
lemma isLastRed_adjLeft (h : Y.IsGluedMinuscule B) (hB : B.Nonempty) (hp₀ : p₀.val = 0)
    (hred : ((Y.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB))).strandSeq
      p₀).color = .red) : Y.IsLastRed (adjLeft (lastBlockFirst B hB)) :=
  isLastRed_of_val_ne_zero hp₀ (h.color_eq_red_of_pullLeft hB hp₀ hred)
    (h.color_adjLeft_lastBlockFirst hB) (h.val_adjLeft_ne_zero hB hp₀ hred)

/-! ## The states of the cube with a red first strand -/

/-- If a state of the cube of `(Y, B)` has a red first strand, so has `Y`. -/
lemma color_eq_red_of_mem_cubeStates (h : Y.IsGluedMinuscule B) (hp₀ : p₀.val = 0)
    (he : e ∈ Y.cubeStates B) (hred : (e.1.strandSeq p₀).color = .red) :
    (Y.strandSeq p₀).color = .red := by
  induction Y, B using cubeStates.induct generalizing e with
  | case1 Y B hB ih₀ ih₁ =>
    rw [cubeStates_of_nonempty Y hB, List.mem_append, List.mem_map] at he
    obtain he | ⟨e, he, rfl⟩ := he
    · exact ih₀ (h.erase_max' hB) he hred
    · exact h.color_eq_red_of_pullLeft hB hp₀
        (ih₁ (h.pullLeft_erase_lastBlockFirst hB) he hred)
  | case2 Y B hB =>
    obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hB
    rw [cubeStates_empty, List.mem_singleton] at he
    subst he
    exact hred

/-- **The degree in the cube.** If a state of the cube of `(Y, B)` has a red first strand, its
degree is the number of strands that have moved out of the last block of `Y`. -/
theorem snd_add_lastBlockLength (h : Y.IsGluedMinuscule B) (hp₀ : p₀.val = 0)
    (he : e ∈ Y.cubeStates B) (hred : (e.1.strandSeq p₀).color = .red) :
    e.2 + e.1.lastBlockLength = Y.lastBlockLength := by
  induction Y, B using cubeStates.induct generalizing e with
  | case1 Y B hB ih₀ ih₁ =>
    rw [cubeStates_of_nonempty Y hB, List.mem_append, List.mem_map] at he
    obtain he | ⟨e, he, rfl⟩ := he
    · exact ih₀ (h.erase_max' hB) he hred
    · have h₁ := h.pullLeft_erase_lastBlockFirst hB
      have ha := h.isLastRed_adjLeft hB hp₀ (h₁.color_eq_red_of_mem_cubeStates hp₀ he hred)
      have hlt := adjLeft_lastBlockFirst_lt hB
      have hlast := (ha.pullLeft_add_one hlt).lastBlockLength_eq
      have := ih₁ h₁ he hred
      have := ha.lastBlockLength_eq
      have := (adjRight (B.max' hB)).isLt
      rw [Fin.lt_def] at hlt
      dsimp only [Prod.map_fst, Prod.map_snd, id_eq] at *
      omega
  | case2 Y B hB =>
    obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hB
    rw [cubeStates_empty, List.mem_singleton] at he
    subst he
    exact Nat.zero_add _

/-- If a crossing to the right of the last red strand of `Y` is not glued, no state of the cube of
`(Y, B)` with a red first strand has an empty last block. -/
lemma lastBlockLength_pos_of_notMem (h : Y.IsGluedMinuscule B) (hp₀ : p₀.val = 0)
    (ha : Y.IsLastRed a) {k : Fin (P.numStrands - 1)} (hak : a.val ≤ k.val) (hk : k ∉ B)
    (he : e ∈ Y.cubeStates B) (hred : (e.1.strandSeq p₀).color = .red) :
    0 < e.1.lastBlockLength := by
  induction Y, B using cubeStates.induct generalizing e a with
  | case1 Y B hB ih₀ ih₁ =>
    rw [cubeStates_of_nonempty Y hB, List.mem_append, List.mem_map] at he
    obtain he | ⟨e, he, rfl⟩ := he
    · exact ih₀ (h.erase_max' hB) ha hak (fun h' => hk (Finset.mem_of_mem_erase h')) he hred
    · dsimp only [Prod.map_fst, id_eq] at hred ⊢
      have h₁ := h.pullLeft_erase_lastBlockFirst hB
      have ha' := h.isLastRed_adjLeft hB hp₀ (h₁.color_eq_red_of_mem_cubeStates hp₀ he hred)
      obtain rfl := ha.eq ha'
      have hne : k.val ≠ (lastBlockFirst B hB).val := fun h' =>
        hk (Fin.ext h' ▸ lastBlockFirst_mem hB)
      rw [val_adjLeft] at hak
      exact ih₁ h₁ (ha.pullLeft_add_one (adjLeft_lastBlockFirst_lt hB))
        (by simp only [val_adjLeft]; omega) (fun h' => hk (Finset.mem_of_mem_erase h')) he hred
  | case2 Y B hB =>
    obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hB
    rw [cubeStates_empty, List.mem_singleton] at he
    subst he
    have := k.isLt
    rw [ha.lastBlockLength_eq]
    omega

/-! ## The state with a red first strand and an empty last block -/

/-- The step of `getElem_cubeStates_red_iff` if the last glued block is the last block. -/
lemma getElem_cubeStates_red_iff_of_isLastRed (h : Y.IsGluedMinuscule B) (hB : B.Nonempty)
    (hp₀ : p₀.val = 0) (ha : Y.IsLastRed (adjLeft (lastBlockFirst B hB)))
    (ih : ∀ j (hj : j < ((Y.pullLeft (adjLeft (lastBlockFirst B hB))
        (adjRight (B.max' hB))).cubeStates (B.erase (lastBlockFirst B hB))).length),
      (((((Y.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB))).cubeStates
        (B.erase (lastBlockFirst B hB)))[j].1.strandSeq p₀).color = .red ∧
      ((Y.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB))).cubeStates
        (B.erase (lastBlockFirst B hB)))[j].1.lastBlockLength = 0) ↔
        j = 2 ^ (B.card - 1) - 2 ^ (B.card - 1 - (Y.lastBlockLength - 1))))
    {j : ℕ} (hj : j < (Y.cubeStates B).length) :
    (((Y.cubeStates B)[j].1.strandSeq p₀).color = .red ∧
      (Y.cubeStates B)[j].1.lastBlockLength = 0) ↔
        j = 2 ^ B.card - 2 ^ (B.card - Y.lastBlockLength) := by
  have h2 := Finset.two_pow_card_eq hB
  have hl := length_cubeStates Y B
  have hlt := Fin.lt_def.1 (adjLeft_lastBlockFirst_lt hB)
  have hr : 0 < Y.lastBlockLength := by rw [ha.lastBlockLength_eq]; omega
  have hpow : 2 ^ (B.card - Y.lastBlockLength) ≤ 2 ^ (B.card - 1) :=
    Nat.pow_le_pow_right two_pos (by omega)
  have hpos : 0 < 2 ^ (B.card - Y.lastBlockLength) := by positivity
  rcases lt_or_ge j (2 ^ (B.card - 1)) with hlt | hge
  · have hj' : j < (Y.cubeStates (B.erase (B.max' hB))).length := by
      rwa [length_cubeStates, Finset.card_erase_max']
    rw [getElem_cubeStates_of_lt hB hj hj']
    refine iff_of_false (fun h' => ?_) (by omega)
    exact ((h.erase_max' hB).lastBlockLength_pos_of_notMem hp₀ ha
      (Fin.le_def.1 (lastBlockFirst_le_max' hB)) (Finset.notMem_erase _ _)
        (List.getElem_mem hj') h'.1).ne' h'.2
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [getElem_cubeStates_add hB hj (by
      rw [length_cubeStates, card_erase_lastBlockFirst]; omega)]
    refine (ih j _).trans ?_
    rw [show B.card - 1 - (Y.lastBlockLength - 1) = B.card - Y.lastBlockLength by omega]
    omega

/-- The step of `getElem_cubeStates_red_iff` if the last glued block is the first block. -/
lemma getElem_cubeStates_red_iff_of_val_eq_zero (h : Y.IsGluedMinuscule B) (hB : B.Nonempty)
    (hp₀ : p₀.val = 0) (ha₀ : (adjLeft (lastBlockFirst B hB)).val = 0)
    (hr : Y.lastBlockLength = 0)
    (ih : ∀ j (hj : j < (Y.cubeStates (B.erase (B.max' hB))).length),
      ((((Y.cubeStates (B.erase (B.max' hB)))[j].1.strandSeq p₀).color = .red ∧
        (Y.cubeStates (B.erase (B.max' hB)))[j].1.lastBlockLength = 0) ↔ j = 0))
    {j : ℕ} (hj : j < (Y.cubeStates B).length) :
    (((Y.cubeStates B)[j].1.strandSeq p₀).color = .red ∧
      (Y.cubeStates B)[j].1.lastBlockLength = 0) ↔
        j = 2 ^ B.card - 2 ^ (B.card - Y.lastBlockLength) := by
  have h2 := Finset.two_pow_card_eq hB
  have hl := length_cubeStates Y B
  have hpos : 0 < 2 ^ (B.card - 1) := by positivity
  rw [hr, Nat.sub_zero, Nat.sub_self]
  rcases lt_or_ge j (2 ^ (B.card - 1)) with hlt | hge
  · rw [getElem_cubeStates_of_lt hB hj (by rwa [length_cubeStates, Finset.card_erase_max'])]
    exact ih j _
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hj' : j < ((Y.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB))).cubeStates
        (B.erase (lastBlockFirst B hB))).length := by
      rw [length_cubeStates, card_erase_lastBlockFirst]; omega
    rw [getElem_cubeStates_add hB hj hj']
    refine iff_of_false (fun h' => h.val_adjLeft_ne_zero hB hp₀ ?_ ha₀) (by omega)
    exact (h.pullLeft_erase_lastBlockFirst hB).color_eq_red_of_mem_cubeStates hp₀
      (List.getElem_mem hj') h'.1

/-- If the last glued block is the first block and all crossings of the last block are glued, the
last block is empty. -/
lemma lastBlockLength_eq_zero (h : Y.IsGluedMinuscule B) (hB : B.Nonempty)
    (ha : Y.IsLastRed a) (hall : ∀ k : Fin (P.numStrands - 1), a.val ≤ k.val → k ∈ B)
    (ha₀ : (adjLeft (lastBlockFirst B hB)).val = 0) : Y.lastBlockLength = 0 := by
  rw [ha.lastBlockLength_eq]
  by_contra! hne
  have hpos := val_pos_of_forall_color_eq_black ha.2
  have hmax := Fin.le_def.1 (B.le_max' _ (hall ⟨P.numStrands - 2, by omega⟩ (by simp only; omega)))
  have hb := (h.lastBlock hB rfl rfl).2.2.2.2.2.1 a (Fin.lt_def.2 (by omega))
    (Fin.le_def.2 (by rw [val_adjRight]; simp only at hmax; omega))
  rw [ha.1] at hb
  cases hb

/-- **The state of the cube with a red first strand and an empty last block.** Let `Y` have a red
first strand, and let all crossings of its last block be glued. Then exactly one state of the cube
of `(Y, B)` has a red first strand and an empty last block: the entry `2 ^ m - 2 ^ (m - r)`, where
`m` is the number of glued crossings and `r` the number of black strands of the last block. -/
theorem getElem_cubeStates_red_iff (h : Y.IsGluedMinuscule B) (hp₀ : p₀.val = 0)
    (hred : (Y.strandSeq p₀).color = .red) (ha : Y.IsLastRed a)
    (hall : ∀ k : Fin (P.numStrands - 1), a.val ≤ k.val → k ∈ B) {j : ℕ}
    (hj : j < (Y.cubeStates B).length) :
    (((Y.cubeStates B)[j].1.strandSeq p₀).color = .red ∧
      (Y.cubeStates B)[j].1.lastBlockLength = 0) ↔
        j = 2 ^ B.card - 2 ^ (B.card - Y.lastBlockLength) := by
  induction Y, B using cubeStates.induct generalizing a j with
  | case1 Y B hB ih₀ ih₁ =>
    by_cases ha₀ : (adjLeft (lastBlockFirst B hB)).val = 0
    · have hr := h.lastBlockLength_eq_zero hB ha hall ha₀
      refine h.getElem_cubeStates_red_iff_of_val_eq_zero hB hp₀ ha₀ hr (fun j hj => ?_) hj
      have hlen := ha.lastBlockLength_eq.symm.trans hr
      simpa [hr] using ih₀ (h.erase_max' hB) hred ha (fun k hk => by omega) hj
    · obtain rfl := ha.eq
        (isLastRed_of_val_ne_zero hp₀ hred (h.color_adjLeft_lastBlockFirst hB) ha₀)
      have hq := h.color_adjRight_max' hB
      have hlt := adjLeft_lastBlockFirst_lt hB
      have ha' := ha.pullLeft_add_one hlt
      have hr : (Y.pullLeft (adjLeft (lastBlockFirst B hB))
          (adjRight (B.max' hB))).lastBlockLength = Y.lastBlockLength - 1 := by
        rw [ha'.lastBlockLength_eq, ha.lastBlockLength_eq, Nat.sub_sub _ _ 1]
      refine h.getElem_cubeStates_red_iff_of_isLastRed hB hp₀ ha (fun j hj => ?_) hj
      have := ih₁ (h.pullLeft_erase_lastBlockFirst hB)
        (by rwa [strandSeq_pullLeft_of_far hq (.inl (by omega))]) ha'
        (fun k hk => Finset.mem_erase.2 ⟨fun hk' => by
          simp only [hk', val_adjLeft] at hk; omega, hall k ((Nat.le_succ _).trans hk)⟩) hj
      rwa [hr, card_erase_lastBlockFirst] at this
  | case2 Y B hB =>
    obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hB
    have hr : Y.lastBlockLength = 0 := by
      by_contra! hne
      rw [ha.lastBlockLength_eq] at hne
      exact Finset.notMem_empty _ (hall ⟨P.numStrands - 2, by omega⟩ (by simp only; omega))
    obtain rfl : j = 0 := by simpa using hj
    simp [hr, hred]

end IsGluedMinuscule

/-! ## The far class of a minuscule state -/

namespace IsBlockMinuscule

/-- If the blocks of `Y` are minuscule words and the last block is empty, then `Y` is minuscule. -/
theorem isMinuscule_of_lastBlockLength_eq_zero (hY : Y.IsBlockMinuscule)
    (hr : Y.lastBlockLength = 0) : Y.IsMinuscule := by
  obtain ⟨ℓ, hℓ⟩ := Y.exists_val_add_one_eq two_pos
  exact hY.isMinuscule_of_color_last_eq_red le_rfl hℓ <|
    (StrandColor.eq_black_or_eq_red _).resolve_left fun hb =>
      ((lastBlockLength_pos_iff hℓ).2 hb).ne' hr

variable (hw : P.weight = 0)
include hw

/-- **The state with two red ends is minuscule.** Let the blocks of `Y` be minuscule words. A state
of the cube of `(Y, B)` with a red first strand and an empty last block is minuscule. -/
theorem isMinuscule_of_mem_cubeStates (hY : Y.IsBlockMinuscule) (h : Y.IsGluedMinuscule B)
    (hp₀ : p₀.val = 0) (he : e ∈ Y.cubeStates B) (hred : (e.1.strandSeq p₀).color = .red)
    (hr : e.1.lastBlockLength = 0) : e.1.IsMinuscule := by
  induction Y, B using cubeStates.induct generalizing e with
  | case1 Y B hB ih₀ ih₁ =>
    rw [cubeStates_of_nonempty Y hB, List.mem_append, List.mem_map] at he
    obtain he | ⟨e, he, rfl⟩ := he
    · exact ih₀ hY (h.erase_max' hB) he hred hr
    · dsimp only [Prod.map_fst, id_eq] at hred hr ⊢
      have h₁ := h.pullLeft_erase_lastBlockFirst hB
      have ha := h.isLastRed_adjLeft hB hp₀ (h₁.color_eq_red_of_mem_cubeStates hp₀ he hred)
      have hlt := IsGluedMinuscule.adjLeft_lastBlockFirst_lt hB
      have hlast : (B.max' hB).val + 2 = P.numStrands := by
        by_contra hne
        have := (B.max' hB).isLt
        refine (h₁.lastBlockLength_pos_of_notMem hp₀ (ha.pullLeft_add_one hlt)
          (k := ⟨P.numStrands - 2, by omega⟩) ?_ (fun hk => ?_) he hred).ne' hr
        · rw [Fin.lt_def, val_adjRight] at hlt
          dsimp only
          omega
        · have := Fin.le_def.1 (B.le_max' _ (Finset.mem_of_mem_erase hk))
          dsimp only at this
          omega
      obtain ⟨i, hi, -⟩ := h.exists_black _ (B.max'_mem hB)
      refine ih₁ (hY.pullLeft hw ha.1 ha.2 (i := i) ⟨hi, fun r hrq => ?_⟩ hlt) h₁ he hred hr
      rw [Fin.lt_def, val_adjRight] at hrq
      omega
  | case2 Y B hB =>
    obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hB
    rw [cubeStates_empty, List.mem_singleton] at he
    subst he
    exact hY.isMinuscule_of_lastBlockLength_eq_zero hr

/-- A minuscule state of weight zero has an empty last block. -/
lemma _root_.KLRW.KLRWObject.IsMinuscule.lastBlockLength_eq_zero (hX : X.IsMinuscule) :
    X.lastBlockLength = 0 := by
  obtain ⟨ℓ, hℓ⟩ := X.exists_val_add_one_eq two_pos
  refine Nat.eq_zero_of_not_pos fun hpos => ?_
  have hb := (lastBlockLength_pos_iff hℓ).1 hpos
  have hr := not_isRightViolated_iff.1 (hX.not_isRightViolated_of_weight_eq_zero hw) ℓ hℓ
  rw [hb] at hr
  cases hr

/-- A state of the cube of `(Y, B)` is in the far class of the minuscule state `X` if and only if
its first strand is red and its last block is empty. -/
lemma isFarReachable_iff_of_mem_cubeStates (hX : X.IsMinuscule) (hY : Y.IsBlockMinuscule)
    (h : Y.IsGluedMinuscule B) (hp₀ : p₀.val = 0) (he : e ∈ Y.cubeStates B) :
    X.IsFarReachable e.1 ↔ (e.1.strandSeq p₀).color = .red ∧ e.1.lastBlockLength = 0 := by
  refine ⟨fun hf => ?_, fun hr => hX.isFarReachable
    (hY.isMinuscule_of_mem_cubeStates hw h hp₀ he hr.1 hr.2)⟩
  have hZ := hf.isMinuscule hX
  exact ⟨hZ.1 p₀ hp₀, hZ.lastBlockLength_eq_zero hw⟩

/-- **Exactly one state of the cube is in the far class of the cup state.** Let `P` have two red
strands and weight zero, let the blocks of `Y` be minuscule words, and let `X` be a minuscule state.
Let `m` be the number of crossings of `Y` with a black right strand and `r` the number of black
strands of its last block. Then the entry `j` of the cube of `Y` is in the far class of `X` if and
only if `j = 2 ^ m - 2 ^ (m - r)`. -/
theorem isFarReachable_getElem_cubeStates_iff (hX : X.IsMinuscule) (hY : Y.IsBlockMinuscule)
    {j : ℕ} (hj : j < (Y.cubeStates Y.blackCrossings).length) :
    X.IsFarReachable (Y.cubeStates Y.blackCrossings)[j].1 ↔
      j = 2 ^ Y.blackCrossings.card - 2 ^ (Y.blackCrossings.card - Y.lastBlockLength) := by
  obtain ⟨a, ha⟩ := Y.exists_isLastRed two_pos
  rw [hY.isFarReachable_iff_of_mem_cubeStates hw hX hY.isGluedMinuscule (p₀ := ⟨0, a.pos⟩) rfl
    (List.getElem_mem hj)]
  refine hY.isGluedMinuscule.getElem_cubeStates_red_iff rfl (hY.1 _ rfl) ha (fun k hk => ?_) hj
  exact mem_blackCrossings.2 (ha.2 _ (Fin.lt_def.2 (by rw [val_adjRight]; omega)))

/-- **The degree of the state of the cube in the far class of the cup state** is the number of
black strands of the last block of `Y`. -/
theorem snd_eq_of_isFarReachable (hX : X.IsMinuscule) (hY : Y.IsBlockMinuscule)
    (he : e ∈ Y.cubeStates Y.blackCrossings) (hf : X.IsFarReachable e.1) :
    e.2 = Y.lastBlockLength := by
  obtain ⟨ℓ, -⟩ := Y.exists_val_add_one_eq two_pos
  have hr := (hY.isFarReachable_iff_of_mem_cubeStates hw hX hY.isGluedMinuscule
    (p₀ := ⟨0, ℓ.pos⟩) rfl he).1 hf
  have := hY.isGluedMinuscule.snd_add_lastBlockLength rfl he hr.1
  rwa [hr.2, add_zero] at this

end IsBlockMinuscule

end KLRW.KLRWObject
