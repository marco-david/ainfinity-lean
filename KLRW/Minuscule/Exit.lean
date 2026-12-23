/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Inversions
public import KLRW.Minuscule.FarClass

/-! # The exits of a far class

An *exit* of the far class of a state `X` is a state `Y` of the class together with a crossing of
`Y` that is not far and does not cross two red strands. Its morphism is this crossing, followed by
the far morphism from `Y` to `X`. The exits give the relations of the presentation of
`A e_X / A f A e_X` for a minuscule state `X` (`KLRW/Minuscule/Presentation.lean`).

Far crossings do not change which strands an exit crosses. The *pair* of an exit is the pair of
the positions in `X` of its two strands, and two exits with the same pair have the same morphism
up to an isomorphism of their sources.

## Main definitions

* `KLRW.KLRWObject.Exit X`: a state `Y` of the far class of `X` with a crossing of `Y` that is
  not far and does not cross two red strands.
* `KLRW.KLRWObject.Exit.morph θ e`: the morphism of an exit, from its target to `X`.
* `KLRW.farPerm X Y`: the permutation from the positions of the strands in `Y` to their positions
  in `X`, for a state `Y` of the far class of `X`.
* `KLRW.KLRWObject.Exit.pair e`: the positions in `X` of the two strands that the exit crosses.

## Main statements

* `KLRW.farPerm_eq_wordPerm`: `farPerm X Y` is the permutation of every word of far crossings from
  `Y` to `X`.
* `KLRW.KLRWObject.IsFarReachable.isFarCross_of_lt`: adjacent strands of `Y` that are in the
  opposite order in another state of the far class form a far crossing of `Y`.
* `KLRW.KLRWObject.Exit.exists_slide_of_far`, `KLRW.KLRWObject.Exit.exists_slide_of_adjacent`: far
  crossings slide through an exit, without changing its pair.
* `KLRW.KLRWObject.Exit.exists_morph_eq_morph_mul`: the morphisms of two exits with the same pair
  generate the same right ideal.

## Proof

Let `σ` be the permutation between the states of two exits with the same pair. If `σ = 1`, the
exits are equal. Otherwise `σ` reverses the order of two adjacent strands, and their crossing is
far. It slides through the first exit, by a commutation or by a braid relation without
correction, and the new `σ` has fewer inversions.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]

/-! ## The exits of a far class -/

/-- An *exit* of the far class of `X`: a state of the class with a crossing that is not far.
Crossings of two red strands are excluded, because they are zero in the KLRW algebra. -/
@[ext] structure KLRWObject.Exit (X : KLRWObject P) where
  /-- The state of the class where the exit starts. -/
  state : KLRWObject P
  /-- The crossing that is not far. -/
  crossing : Fin (P.numStrands - 1)
  /-- The state is in the far class of `X`. -/
  isFarReachable : X.IsFarReachable state
  /-- The crossing is not far. -/
  not_isFarCross : ¬ state.IsFarCross crossing
  /-- The crossing does not cross two red strands. -/
  not_bothRed : ¬ state.BothRed crossing

namespace KLRWObject.Exit

variable {X : KLRWObject P}

instance : Finite X.Exit :=
  Finite.of_injective (fun e => (e.state, e.crossing)) fun _ _ h =>
    KLRWObject.Exit.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The state to which an exit leads. -/
def target (e : X.Exit) : KLRWObject P := e.state.afterCross e.crossing

variable (θ : KLRWParams S Γ)

/-- The morphism of an exit `(Y, k)`: the crossing `k` from `Y.afterCross k` back to `Y`, followed
by the far morphism from `Y` to `X`. -/
noncomputable def morph (e : X.Exit) : KLRWAlg θ P :=
  farMorph θ X e.state * wordMorph θ e.target [.cross e.crossing]

/-- The morphism of an exit goes from the target of the exit to `X`. -/
lemma morph_mem_klrwHom (e : X.Exit) : e.morph θ ∈ klrwHom θ e.target X := by
  have h := wordMorph_mem_klrwHom θ e.target [.cross e.crossing]
  rw [strandGenSeqEnd_cons, strandGenSeqEnd_nil, StrandGenOp.apply_cross, target,
    afterCross_afterCross] at h
  exact mul_mem_klrwHom h (farMorph_mem_klrwHom θ X e.state)

end KLRWObject.Exit

/-! ## The pair of strands of an exit -/

open Classical in
/-- The permutation from the positions of the strands in `Y` to their positions in `X`, for a
state `Y` of the far class of `X`: the strand at the position `p` of `Y` is the strand at the
position `farPerm X Y p` of `X`. It is the permutation of a word of far crossings from `Y` to
`X`, which does not depend on the word (`KLRW.farPerm_eq_wordPerm`). It is `1` if there is no
such word. -/
noncomputable def farPerm (X Y : KLRWObject P) : Equiv.Perm (Fin P.numStrands) :=
  if h : X.IsFarReachable Y then wordPerm h.choose else 1

/-- The permutation `farPerm X Y` is the permutation of every word of far crossings from `Y` to
`X`. -/
lemma farPerm_eq_wordPerm {X Y : KLRWObject P} {w : List (Fin (P.numStrands - 1))}
    (hw : Y.IsFarWord w) (h : strandGenSeqEnd Y (w.map .cross) = X) :
    farPerm X Y = wordPerm w := by
  have hXY : X.IsFarReachable Y := ⟨w, hw, h⟩
  rw [farPerm, dite_eq_left hXY]
  exact hXY.choose_spec.1.wordPerm_eq hw (hXY.choose_spec.2.trans h.symm)

/-- A far crossing back to `Y` multiplies the permutation from `Y` to `X` by its swap. -/
lemma farPerm_afterCross {X Y : KLRWObject P} (h : X.IsFarReachable Y)
    {l : Fin (P.numStrands - 1)} (hl : Y.IsFarCross l) :
    farPerm X (Y.afterCross l) = farPerm X Y * adjSwap l := by
  obtain ⟨w, hw, rfl⟩ := h
  rw [farPerm_eq_wordPerm hw rfl, farPerm_eq_wordPerm (hw.append_singleton hl) (by simp)]
  simp

/-! ## Permutations and adjacent positions -/

section Perm

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} {k l : Fin (n - 1)}

/-- A permutation other than `1` reverses the order of two adjacent positions. -/
lemma exists_apply_adjRight_lt_of_ne_one (hσ : σ ≠ 1) :
    ∃ l : Fin (n - 1), σ (adjRight l) < σ (adjLeft l) := by
  by_contra! h
  have hlt (l : Fin (n - 1)) : σ (adjLeft l) < σ (adjRight l) :=
    (h l).lt_of_ne (σ.injective.ne (adjLeft_ne_adjRight l))
  refine hσ (perm_eq_one_of_strictMono_fibres (s := fun _ => ()) (fun _ => rfl)
    fun p q hpq _ => ?_)
  cases n with
  | zero => exact p.elim0
  | succ n => exact Fin.strictMono_iff_lt_succ.2 hlt hpq

/-- If `σ` reverses the order of the positions `l` and `l + 1`, then `σ * adjSwap l` has fewer
inversions. -/
lemma card_inversions_mul_adjSwap_lt (h : σ (adjRight l) < σ (adjLeft l)) :
    (inversions (σ * adjSwap l)).card < (inversions σ).card := by
  have hasc : ¬ IsLeftAscent σ⁻¹ l := by simpa [IsLeftAscent] using h.le
  have := card_inversions_adjSwap_mul_of_not hasc
  rw [← card_inversions_inv, ← card_inversions_inv σ, mul_inv_rev, adjSwap_inv]
  omega

/-- Two adjacent crossings are the two crossings of a braid. -/
lemma exists_braidCross_eq (h : l.val + 1 = k.val) :
    ∃ b : Fin (n - 2), braidCrossLeft b = l ∧ braidCrossRight b = k :=
  ⟨⟨l.val, by omega⟩, rfl, Fin.ext h⟩

/-- The swaps at two adjacent crossings `l` and `k` move the left position of `l` to the left
position of `k`. -/
lemma adjSwap_adjSwap_adjLeft (h : l.val + 1 = k.val ∨ k.val + 1 = l.val) :
    adjSwap l (adjSwap k (adjLeft l)) = adjLeft k := by
  rcases h with h | h <;> obtain ⟨b, rfl, rfl⟩ := exists_braidCross_eq h <;>
    simp [adjSwap_braid_apply]

/-- The swaps at two adjacent crossings `l` and `k` move the right position of `l` to the right
position of `k`. -/
lemma adjSwap_adjSwap_adjRight (h : l.val + 1 = k.val ∨ k.val + 1 = l.val) :
    adjSwap l (adjSwap k (adjRight l)) = adjRight k := by
  rcases h with h | h <;> obtain ⟨b, rfl, rfl⟩ := exists_braidCross_eq h <;>
    simp [adjSwap_braid_apply]

/-- Let `σ` move the positions `k` and `k + 1` to adjacent positions, in this order, and let it
reverse the order of the positions of an adjacent crossing `l`. Then `σ * adjSwap l` reverses the
order of `k` and `k + 1`. -/
lemma mul_adjSwap_adjRight_lt (h : l.val + 1 = k.val ∨ k.val + 1 = l.val)
    (hk : (σ (adjRight k)).val = (σ (adjLeft k)).val + 1)
    (hl : σ (adjRight l) < σ (adjLeft l)) :
    (σ * adjSwap l) (adjRight k) < (σ * adjSwap l) (adjLeft k) := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rcases h with h | h
  · have hr : adjRight l = adjLeft k := Fin.ext h
    have hne : σ (adjRight k) ≠ σ (adjLeft l) :=
      σ.injective.ne (Fin.ne_of_val_ne (by simp only [val_adjRight, val_adjLeft]; omega))
    rw [adjSwap_apply_of_ne l (Fin.ne_of_val_ne (by simp only [val_adjRight, val_adjLeft]; omega))
      (Fin.ne_of_val_ne (by simp only [val_adjRight]; omega)), ← hr, adjSwap_adjRight]
    rw [hr] at hl
    omega
  · have hr : adjRight k = adjLeft l := Fin.ext h
    have hne : σ (adjRight l) ≠ σ (adjLeft k) :=
      σ.injective.ne (Fin.ne_of_val_ne (by simp only [val_adjRight, val_adjLeft]; omega))
    rw [adjSwap_apply_of_ne l (p := adjLeft k)
      (Fin.ne_of_val_ne (by simp only [val_adjLeft]; omega))
      (Fin.ne_of_val_ne (by simp only [val_adjRight, val_adjLeft]; omega)), hr, adjSwap_adjLeft]
    rw [← hr] at hl
    omega

end Perm

/-! ## The strands that a far word crosses -/

namespace KLRWObject

variable {M : KLRWObject P} {k l : Fin (P.numStrands - 1)}

/-- Whether a crossing is far depends only on the two strands that it crosses. -/
lemma isFarCross_congr {M' : KLRWObject P}
    (hl : M.strandSeq (adjLeft k) = M'.strandSeq (adjLeft l))
    (hr : M.strandSeq (adjRight k) = M'.strandSeq (adjRight l)) :
    M.IsFarCross k ↔ M'.IsFarCross l := by
  simp only [IsFarCross, AtCross, hl, hr]

/-- Whether a crossing crosses two red strands depends only on the two strands. -/
lemma bothRed_congr {M' : KLRWObject P}
    (hl : M.strandSeq (adjLeft k) = M'.strandSeq (adjLeft l))
    (hr : M.strandSeq (adjRight k) = M'.strandSeq (adjRight l)) :
    M.BothRed k ↔ M'.BothRed l := by
  simp only [BothRed, hl, hr]

/-- The strands after a far crossing, position by position. -/
lemma IsFarCross.strandSeq_afterCross (h : M.IsFarCross k) (p : Fin P.numStrands) :
    (M.afterCross k).strandSeq p = M.strandSeq (adjSwap k p) :=
  congrFun (M.afterCross_strandSeq h.not_bothRed) p

/-- Two strands whose order is reversed by a word of far crossings are black, with distinct
labels that are not adjacent. -/
lemma IsFarWord.exists_black_of_wordPerm_lt {w : List (Fin (P.numStrands - 1))}
    (hw : M.IsFarWord w) {p q : Fin P.numStrands} (hpq : p < q)
    (h : wordPerm w q < wordPerm w p) :
    ∃ i j, (M.strandSeq p = .black i ∧ M.strandSeq q = .black j) ∧ i ≠ j ∧ ¬ Γ.Adj i j := by
  induction w with
  | nil => exact absurd h hpq.asymm
  | cons k w ih =>
    rcases lt_or_gt_of_ne ((wordPerm w).injective.ne hpq.ne) with hlt | hgt
    · have hk : wordPerm w p = adjLeft k ∧ wordPerm w q = adjRight k := by
        by_contra hne
        exact (adjSwap_lt_adjSwap k hlt hne).asymm h
      have hfar := hw.2
      simp only [IsFarCross, AtCross] at hfar
      rw [strandSeq_strandGenSeqEnd_map_cross hw.1.isCrossable, ← hk.1,
        ← hk.2] at hfar
      simpa using hfar
    · exact ih hw.1 hgt

/-- For two states `Y` and `Y'` of the far class of `X`, a word of far crossings leads from `Y`
to `Y'`, and its permutation is the composite of the permutations to and from `X`. -/
lemma IsFarReachable.exists_wordPerm_eq {X Y Y' : KLRWObject P} (h : X.IsFarReachable Y)
    (h' : X.IsFarReachable Y') :
    ∃ w, Y.IsFarWord w ∧ strandGenSeqEnd Y (w.map .cross) = Y' ∧
      wordPerm w = (farPerm X Y')⁻¹ * farPerm X Y := by
  obtain ⟨u, hu, hX⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  refine ⟨u'.reverse ++ u, ?_, ?_, ?_⟩
  · rw [isFarWord_append, hX]
    exact ⟨hu, hu'.reverse⟩
  · rw [List.map_append, strandGenSeqEnd_append, hX, hu'.strandGenSeqEnd_reverse]
  · rw [farPerm_eq_wordPerm hu hX, farPerm_eq_wordPerm hu' rfl, wordPerm_append,
      wordPerm_reverse]

/-- If the strands at `l` and `l + 1` of `Y` are in the opposite order in another state `Y'` of
the far class, then the crossing `l` of `Y` is far. -/
lemma IsFarReachable.isFarCross_of_lt {X Y Y' : KLRWObject P} (h : X.IsFarReachable Y)
    (h' : X.IsFarReachable Y')
    (hl : ((farPerm X Y')⁻¹ * farPerm X Y) (adjRight l) <
      ((farPerm X Y')⁻¹ * farPerm X Y) (adjLeft l)) : Y.IsFarCross l := by
  obtain ⟨w, hw, -, hσ⟩ := h.exists_wordPerm_eq h'
  exact hw.exists_black_of_wordPerm_lt (Fin.lt_def.2 (by simp)) (hσ ▸ hl)

/-- A state of the far class of `X` is determined by its permutation to `X`. -/
lemma IsFarReachable.eq_of_farPerm_eq {X Y Y' : KLRWObject P} (h : X.IsFarReachable Y)
    (h' : X.IsFarReachable Y') (hσ : farPerm X Y = farPerm X Y') : Y = Y' := by
  obtain ⟨w, hw, rfl, hw'⟩ := h.exists_wordPerm_eq h'
  ext1
  rw [strandSeq_strandGenSeqEnd_map_cross hw.isCrossable, hw', hσ]
  simp

/-! ## A red strand and a far crossing -/

section RedStrand

variable {W : KLRWObject P} {a q : Fin P.numStrands} {k : Fin (P.numStrands - 1)}

/-- The strands of a far crossing are not red. -/
lemma IsFarCross.ne_of_color_eq_red (hk : W.IsFarCross k) (ha : (W.strandSeq a).color = .red) :
    a ≠ adjLeft k ∧ a ≠ adjRight k := by
  obtain ⟨j, j', ⟨hj, hj'⟩, -⟩ := hk
  constructor <;> rintro rfl
  · simp [hj] at ha
  · simp [hj'] at ha

/-- A far crossing keeps the strands to the right of a red strand on this side. -/
lemma IsFarCross.lt_adjSwap (hk : W.IsFarCross k) (ha : (W.strandSeq a).color = .red)
    (haq : a < q) : a < adjSwap k q := by
  obtain ⟨hl, hr⟩ := hk.ne_of_color_eq_red ha
  simpa only [adjSwap_apply_of_ne k hl hr] using adjSwap_lt_adjSwap k haq fun h => hl h.1

end RedStrand

/-! ## The braid relation at a far crossing -/

/-- A braid whose outer strands are different has no correction term. -/
lemma not_braidHasCorrection_of_ne {b : Fin (P.numStrands - 2)}
    (h : M.strandSeq (braidLeft b) ≠ M.strandSeq (braidRight b)) : ¬ M.BraidHasCorrection b := by
  rintro (⟨i, j, -, h₁, -, h₂⟩ | ⟨m, i, h₁, -, h₂⟩) <;> exact h (h₁.trans h₂.symm)

/-- The object after the three crossings of a braid, for two adjacent crossings `k` and `l` in
either order. -/
lemma afterCross_braid_of_adjacent (M : KLRWObject P)
    (h : l.val + 1 = k.val ∨ k.val + 1 = l.val) :
    ((M.afterCross l).afterCross k).afterCross l =
      ((M.afterCross k).afterCross l).afterCross k := by
  rcases h with h | h <;> obtain ⟨b, rfl, rfl⟩ := exists_braidCross_eq h
  · exact M.afterCross_braid b
  · exact (M.afterCross_braid b).symm

end KLRWObject

/-- The braid relation without correction, for a braid that crosses a far pair of strands of `M`
at `k` and then another strand at an adjacent crossing `l`. -/
lemma wordMorph_braid_of_isFarCross (θ : KLRWParams S Γ) {M : KLRWObject P}
    {k l : Fin (P.numStrands - 1)} (h : l.val + 1 = k.val ∨ k.val + 1 = l.val)
    (hk : M.IsFarCross k) (hl : ¬ (M.afterCross k).BothRed l) :
    wordMorph θ ((M.afterCross k).afterCross l) [.cross l, .cross k, .cross l] =
      wordMorph θ ((M.afterCross k).afterCross l) [.cross k, .cross l, .cross k] := by
  have hs (p) : ((M.afterCross k).afterCross l).strandSeq p =
      M.strandSeq (adjSwap k (adjSwap l p)) := by
    rw [KLRWObject.afterCross_strandSeq _ hl, Function.comp_apply, hk.strandSeq_afterCross]
  have hne := hk.strandSeq_ne
  rcases h with h | h <;> obtain ⟨b, rfl, rfl⟩ := exists_braidCross_eq h
  · refine (wordMorph_braid θ (KLRWObject.not_braidHasCorrection_of_ne ?_)).symm
    simpa [hs, adjSwap_braid_apply] using hne.symm
  · refine wordMorph_braid θ (KLRWObject.not_braidHasCorrection_of_ne ?_)
    simpa [hs, adjSwap_braid_apply] using hne.symm

namespace KLRWObject.Exit

variable {X : KLRWObject P}

/-- The pair of an exit `(Y, k)`: the positions in `X` of the strands at the positions `k` and
`k + 1` of `Y`, the two strands that the exit crosses. -/
noncomputable def pair (e : X.Exit) : Fin P.numStrands × Fin P.numStrands :=
  (farPerm X e.state (adjLeft e.crossing), farPerm X e.state (adjRight e.crossing))

/-! ## Sliding a far crossing through an exit -/

/-- A far crossing `l` at distance at least two from an exit slides through it: the same strands
cross in an exit from `Y.afterCross l`. -/
lemma exists_slide_of_far (θ : KLRWParams S Γ) (e : X.Exit) {l : Fin (P.numStrands - 1)}
    (h : e.crossing.val + 1 < l.val ∨ l.val + 1 < e.crossing.val) (hl : e.state.IsFarCross l) :
    ∃ e₁ : X.Exit, e₁.state = e.state.afterCross l ∧ e₁.pair = e.pair ∧
      ∃ z, e₁.morph θ = e.morph θ * z := by
  obtain ⟨Y, k, hY, hk, hred⟩ := e
  have hL : (Y.afterCross l).strandSeq (adjLeft k) = Y.strandSeq (adjLeft k) := by
    rw [hl.strandSeq_afterCross, adjSwap_adjLeft_of_far h]
  have hR : (Y.afterCross l).strandSeq (adjRight k) = Y.strandSeq (adjRight k) := by
    rw [hl.strandSeq_afterCross, adjSwap_adjRight_of_far h]
  refine ⟨⟨Y.afterCross l, k, hY.afterCross hl, (isFarCross_congr hL hR).not.2 hk,
    (bothRed_congr hL hR).not.2 hred⟩, rfl, ?_,
    wordMorph θ ((Y.afterCross l).afterCross k) [.cross l], ?_⟩
  · simp only [pair, farPerm_afterCross hY hl, Equiv.Perm.mul_apply, adjSwap_adjLeft_of_far h,
      adjSwap_adjRight_of_far h]
  · have hN : ((Y.afterCross l).afterCross k).afterCross l = Y.afterCross k := by
      rw [afterCross_comm _ h.symm, afterCross_afterCross]
    simp only [morph, target]
    rw [← farMorph_mul_wordMorph_cross θ hY hl, mul_assoc, mul_assoc,
      wordMorph_mul_wordMorph θ _ _ (by simp), wordMorph_mul_wordMorph θ _ _ (by simpa using hN)]
    exact congrArg _ (wordMorph_cross_cross_comm θ h)

/-- The algebra part of `exists_slide_of_adjacent`: the braid relation moves the crossing `k`
past the two far crossings `l` and `k`. -/
lemma farMorph_mul_wordMorph_cross_of_adjacent (θ : KLRWParams S Γ) {Y : KLRWObject P}
    {k l : Fin (P.numStrands - 1)} (h : l.val + 1 = k.val ∨ k.val + 1 = l.val)
    (hY : X.IsFarReachable Y) (hl : Y.IsFarCross l) (hk : (Y.afterCross l).IsFarCross k)
    (hred : ¬ ((Y.afterCross l).afterCross k).BothRed l) :
    farMorph θ X ((Y.afterCross l).afterCross k) *
        wordMorph θ (((Y.afterCross l).afterCross k).afterCross l) [.cross l] =
      farMorph θ X Y * wordMorph θ (Y.afterCross k) [.cross k] *
        wordMorph θ (((Y.afterCross l).afterCross k).afterCross l) [.cross l, .cross k] := by
  have hN : (((Y.afterCross l).afterCross k).afterCross l).afterCross k =
      (Y.afterCross k).afterCross l := by
    rw [afterCross_braid_of_adjacent Y h, afterCross_afterCross]
  rw [← farMorph_mul_wordMorph_cross θ (hY.afterCross hl) hk,
    ← farMorph_mul_wordMorph_cross θ hY hl, mul_assoc, mul_assoc, mul_assoc,
    wordMorph_mul_wordMorph θ _ _ (by simp), wordMorph_mul_wordMorph θ _ _ (by simp),
    wordMorph_mul_wordMorph θ _ _ (by simp [hN])]
  exact congrArg _ (wordMorph_braid_of_isFarCross θ h hk hred)

/-- A strand that is far from both strands of an exit slides through it, by the braid relation:
first it crosses one strand of the exit at `l`, then the other one at `k`, and the exit is now at
`l`. -/
lemma exists_slide_of_adjacent (θ : KLRWParams S Γ) (e : X.Exit) {l : Fin (P.numStrands - 1)}
    (h : l.val + 1 = e.crossing.val ∨ e.crossing.val + 1 = l.val) (hl : e.state.IsFarCross l)
    (hk : (e.state.afterCross l).IsFarCross e.crossing) :
    ∃ e₂ : X.Exit, e₂.state = (e.state.afterCross l).afterCross e.crossing ∧
      e₂.pair = e.pair ∧ ∃ z, e₂.morph θ = e.morph θ * z := by
  obtain ⟨Y, k, hY, hfar, hred⟩ := e
  have hL : ((Y.afterCross l).afterCross k).strandSeq (adjLeft l) = Y.strandSeq (adjLeft k) := by
    rw [hk.strandSeq_afterCross, hl.strandSeq_afterCross, adjSwap_adjSwap_adjLeft h]
  have hR : ((Y.afterCross l).afterCross k).strandSeq (adjRight l) =
      Y.strandSeq (adjRight k) := by
    rw [hk.strandSeq_afterCross, hl.strandSeq_afterCross, adjSwap_adjSwap_adjRight h]
  have hred' := (bothRed_congr hL hR).not.2 hred
  refine ⟨⟨(Y.afterCross l).afterCross k, l, (hY.afterCross hl).afterCross hk,
    (isFarCross_congr hL hR).not.2 hfar, hred'⟩, rfl, ?_, _,
    farMorph_mul_wordMorph_cross_of_adjacent θ h hY hl hk hred'⟩
  simp only [pair, farPerm_afterCross (hY.afterCross hl) hk, farPerm_afterCross hY hl,
    Equiv.Perm.mul_apply, adjSwap_adjSwap_adjLeft h, adjSwap_adjSwap_adjRight h]

/-! ## Exits with the same pair -/

/-- The permutation between the states of two exits with the same pair moves the crossing of one
to the crossing of the other. -/
lemma inv_farPerm_mul_farPerm_apply {e e' : X.Exit} (h : e.pair = e'.pair) :
    ((farPerm X e'.state)⁻¹ * farPerm X e.state) (adjLeft e.crossing) = adjLeft e'.crossing ∧
      ((farPerm X e'.state)⁻¹ * farPerm X e.state) (adjRight e.crossing) =
        adjRight e'.crossing := by
  simpa [pair, Equiv.symm_apply_eq] using h

/-- Two exits with the same pair and the same permutation to `X` are equal. -/
lemma eq_of_pair_eq_of_farPerm_eq {e e' : X.Exit} (h : e.pair = e'.pair)
    (hσ : farPerm X e.state = farPerm X e'.state) : e = e' := by
  refine Exit.ext (e.isFarReachable.eq_of_farPerm_eq e'.isFarReachable hσ) (Fin.ext ?_)
  have hk := (inv_farPerm_mul_farPerm_apply h).1
  rw [hσ, inv_mul_cancel, Equiv.Perm.one_apply] at hk
  simpa only [val_adjLeft] using congrArg Fin.val hk

/-- If two exits with the same pair start at different states, a far crossing slides through the
first one such that its state gets closer to the state of the second one. -/
lemma exists_slide_card_inversions_lt (θ : KLRWParams S Γ) {e e' : X.Exit}
    (h : e.pair = e'.pair) (hσ : (farPerm X e'.state)⁻¹ * farPerm X e.state ≠ 1) :
    ∃ e₁ : X.Exit, e₁.pair = e.pair ∧ (∃ z, e₁.morph θ = e.morph θ * z) ∧
      (inversions ((farPerm X e'.state)⁻¹ * farPerm X e₁.state)).card <
        (inversions ((farPerm X e'.state)⁻¹ * farPerm X e.state)).card := by
  obtain ⟨l, hl⟩ := exists_apply_adjRight_lt_of_ne_one hσ
  have hfar := e.isFarReachable.isFarCross_of_lt e'.isFarReachable hl
  have hcard := card_inversions_mul_adjSwap_lt hl
  have hne : l ≠ e.crossing := fun hlk => e.not_isFarCross (hlk ▸ hfar)
  rw [mul_assoc, ← farPerm_afterCross e.isFarReachable hfar] at hcard
  by_cases hd : e.crossing.val + 1 < l.val ∨ l.val + 1 < e.crossing.val
  · obtain ⟨e₁, hs, hp, hz⟩ := e.exists_slide_of_far θ hd hfar
    exact ⟨e₁, hp, hz, hs ▸ hcard⟩
  · have hadj : l.val + 1 = e.crossing.val ∨ e.crossing.val + 1 = l.val := by omega
    have hk := inv_farPerm_mul_farPerm_apply h
    have hlt := mul_adjSwap_adjRight_lt hadj (by rw [hk.1, hk.2]; rfl) hl
    rw [mul_assoc, ← farPerm_afterCross e.isFarReachable hfar] at hlt
    have hY := e.isFarReachable.afterCross hfar
    have hfar' := hY.isFarCross_of_lt e'.isFarReachable hlt
    have hcard' := card_inversions_mul_adjSwap_lt hlt
    rw [mul_assoc, ← farPerm_afterCross hY hfar'] at hcard'
    obtain ⟨e₂, hs, hp, hz⟩ := e.exists_slide_of_adjacent θ hadj hfar hfar'
    exact ⟨e₂, hp, hz, hs ▸ hcard'.trans hcard⟩

/-- **Exits with the same pair.** If two exits of the far class of `X` cross the same pair of
strands, the morphism of one is the morphism of the other, composed with a morphism between their
targets. So the two morphisms generate the same right ideal. -/
theorem exists_morph_eq_morph_mul (θ : KLRWParams S Γ) {e e' : X.Exit} (h : e.pair = e'.pair) :
    ∃ z : KLRWAlg θ P, e'.morph θ = e.morph θ * z := by
  induction hn : (inversions ((farPerm X e'.state)⁻¹ * farPerm X e.state)).card
    using Nat.strong_induction_on generalizing e with
  | h n ih =>
    by_cases hσ : (farPerm X e'.state)⁻¹ * farPerm X e.state = 1
    · obtain rfl := eq_of_pair_eq_of_farPerm_eq h (inv_mul_eq_one.1 hσ).symm
      exact ⟨1, (mul_one _).symm⟩
    · obtain ⟨e₁, hp, ⟨z, hz⟩, hlt⟩ := exists_slide_card_inversions_lt θ h hσ
      obtain ⟨z', hz'⟩ := ih _ (hn ▸ hlt) (hp.trans h) rfl
      exact ⟨z * z', by rw [hz', hz, mul_assoc]⟩

end KLRWObject.Exit

end KLRW
