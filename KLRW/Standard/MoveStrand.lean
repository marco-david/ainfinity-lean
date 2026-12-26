/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.Heap
public import KLRW.Standard.CycleSlide
public import KLRW.Standard.Spanning

/-! # Far morphisms and a strand that moves to the right

Let `Y` be a state with a red strand at the position `a`, and let `q₀ > a` be the position of a
black strand with the label `i` that is far from all strands to its right. The diagram
`KLRW.pushRightMorph θ Y a q₀` moves this strand from the position `a` to the position `q₀`. This
file proves that the far morphisms from `Y` slide through this diagram: for every state `W` of the
far class of `Y` there is exactly one position `q` of the moving strand in `W`, and

  `farMorph θ W Y * pushRightMorph θ Y a q₀ =`
  `  pushRightMorph θ W a q * farMorph θ (W.pullLeft a q) (Y.pullLeft a q₀)`.

## Main definitions

* `KLRW.KLRWObject.IsRightFree W i q`: the strand of `W` at the position `q` is black with the label
  `i`, and it is far from all strands to its right.

## Main statements

* `KLRW.KLRWObject.IsRightFree.eq`: there is at most one such position for each label.
* `KLRW.KLRWObject.IsFarReachable.exists_isRightFree`: if a state has such a position to the right
  of a red strand, so do all states of its far class.
* `KLRW.KLRWObject.isRightFree_pullLeft_iff_of_lt`,
  `KLRW.KLRWObject.isRightFree_pullLeft_succ_iff`: the free positions of `Y.pullLeft a p`.
* `KLRW.farMorph_mul_pushRightMorph`: the far morphisms slide through the moving strand.

## Proof

Induction on the word of far crossings from `Y` to `W`. A far crossing `k` moves the free position
`q` to `adjSwap k q`. It does not involve the red strand at `a`. If it involves the moving strand,
it makes the path one step longer or shorter, and `W.pullLeft a q` does not change. Otherwise it
moves to the bottom of the path, as the crossing `k` or `k + 1`.
-/

@[expose] public section

namespace KLRW

open KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

namespace KLRWObject

variable {W Y : KLRWObject P} {i : V} {a p q : Fin P.numStrands} {k : Fin (P.numStrands - 1)}

/-! ## Free positions -/

/-- The strand of `W` at the position `q` is black with the label `i`, and it is *free to the
right*: it is far from all strands to its right, so it can move to the right end by far
crossings. -/
def IsRightFree (W : KLRWObject P) (i : V) (q : Fin P.numStrands) : Prop :=
  W.strandSeq q = .black i ∧ ∀ r, q < r → StrandData.IsFar Γ (.black i) (W.strandSeq r)

/-- The strand at a free position is black. -/
lemma IsRightFree.color_eq (h : W.IsRightFree i q) : (W.strandSeq q).color = .black := by
  rw [h.1, StrandData.color_black]

/-- Of two free positions with the same label, neither is to the right of the other. This is one
half of `IsRightFree.eq`. -/
lemma IsRightFree.le (hp : W.IsRightFree i p) (hq : W.IsRightFree i q) : q ≤ p := by
  by_contra! hpq
  obtain ⟨i', j, ⟨hi, hj⟩, hne, -⟩ := hp.2 q hpq
  exact hne (StrandData.black.inj (hi.symm.trans (hq.1.symm.trans hj)))

/-- **The free position is unique.** For each label there is at most one free position. -/
theorem IsRightFree.eq (hp : W.IsRightFree i p) (hq : W.IsRightFree i q) : p = q :=
  le_antisymm (hq.le hp) (hp.le hq)

/-- The crossing of the strand at a free position with its right neighbour is far. -/
lemma IsRightFree.isFarCross (h : W.IsRightFree i (adjLeft k)) : W.IsFarCross k := by
  have hk := h.2 (adjRight k) (Fin.lt_def.2 (by simp))
  rwa [← h.1] at hk

/-- A far crossing moves the free position with the strand. -/
lemma IsRightFree.afterCross (h : W.IsRightFree i q) (hk : W.IsFarCross k) :
    (W.afterCross k).IsRightFree i (adjSwap k q) := by
  refine ⟨by rw [hk.strandSeq_afterCross, adjSwap_adjSwap, h.1], fun r hr => ?_⟩
  rw [hk.strandSeq_afterCross]
  obtain hlt | heq | hlt := lt_trichotomy q (adjSwap k r)
  · exact h.2 _ hlt
  · exact absurd hr (by rw [heq, adjSwap_adjSwap]; exact lt_irrefl r)
  · have hkr : adjSwap k r = adjLeft k ∧ q = adjRight k := by
      by_contra hne
      exact hr.asymm (adjSwap_adjSwap k r ▸ adjSwap_lt_adjSwap k hlt hne)
    rw [← h.1, hkr.1, hkr.2]
    exact StrandData.IsFar.symm hk

/-- **Free positions in a far class.** If `Y` has a free position to the right of the red strand
at `a`, then so do all states of the far class of `Y`. -/
theorem IsFarReachable.exists_isRightFree (h : W.IsFarReachable Y)
    (ha : (Y.strandSeq a).color = .red) (haq : a < q) (hq : Y.IsRightFree i q) :
    ∃ q', a < q' ∧ W.IsRightFree i q' := by
  obtain ⟨w, hw, rfl⟩ := h
  induction w with
  | nil => exact ⟨q, haq, hq⟩
  | cons k w ih =>
    obtain ⟨q', haq', hq'⟩ := ih hw.1
    have ha' := (IsFarReachable.color_eq ⟨w, hw.1, rfl⟩ a).trans ha
    exact ⟨_, hw.2.lt_adjSwap ha' haq', hq'.afterCross hw.2⟩

/-! ### Two free positions, and the last position -/

section FarStrands

variable {Y : KLRWObject P} {i j : V} {a : ℕ} {p q ℓ : Fin P.numStrands}

/-- The strands at two free positions are far from each other. -/
lemma IsRightFree.isFar (hp : Y.IsRightFree i p) (hq : Y.IsRightFree j q) (hpq : p < q) :
    StrandData.IsFar Γ (numRed := numRed) (.black i) (.black j) :=
  hq.1 ▸ hp.2 q hpq

/-- A strand at a free position can move to the last position by far crossings. -/
lemma IsRightFree.exists_isFarReachable_last (hq : Y.IsRightFree i q)
    (hℓ : ℓ.val + 1 = P.numStrands) :
    ∃ W : KLRWObject P, W.IsFarReachable Y ∧ W.strandSeq ℓ = .black i := by
  have hqℓ : q ≤ ℓ := Fin.le_def.2 (by omega)
  have hw := (isFarWord_reverse_cycleWord_iff (W := Y) hqℓ).2 fun r hr _ => hq.1 ▸ hq.2 r hr
  exact ⟨_, ⟨_, hw, rfl⟩, (strandSeq_reverse_cycleWord_right hqℓ hw).trans hq.1⟩

variable {Y : KLRWObject P} {ℓ q : Fin P.numStrands} {i : V} in
/-- If the last strand is red, no position is free. -/
theorem not_isRightFree_of_color_last_eq_red (hℓ : ℓ.val + 1 = P.numStrands)
    (hY : (Y.strandSeq ℓ).color = .red) : ¬ Y.IsRightFree i q := fun hq => by
  obtain rfl | hlt := (show q ≤ ℓ by omega).eq_or_lt
  · simp [hq.color_eq] at hY
  · obtain ⟨i', j, ⟨-, hj⟩, -⟩ := hq.2 ℓ hlt
    simp [hj] at hY

/-! ### Free positions after a strand has moved to the left -/

/-- **Free positions to the right of the moving strand.** The strands to the right of `p` do not
change if the strand at `p` moves to the left. -/
theorem isRightFree_pullLeft_iff_of_lt (hp : (Y.strandSeq p).color = .black) (hpq : p < q) :
    (Y.pullLeft a p).IsRightFree j q ↔ Y.IsRightFree j q := by
  have hs (r) (hr : q ≤ r) : (Y.pullLeft a p).strandSeq r = Y.strandSeq r :=
    strandSeq_pullLeft_of_far hp (.inr (hpq.trans_le hr))
  rw [IsRightFree, IsRightFree, hs q le_rfl]
  exact and_congr_right fun _ => forall₂_congr fun r hr => by rw [hs r hr.le]

/-- **Free positions to the left of the moving strand.** The strand at the position `q` between `a`
and `p` is at the position `q' = q + 1` after the strand at `p` has moved to `a`. If the strand at
`p` is far from the label `j`, then `q'` is free with the label `j` if and only if `q` is. -/
theorem isRightFree_pullLeft_succ_iff {q' : Fin P.numStrands} (haq : a ≤ q.val) (hqp : q < p)
    (hq' : q'.val = q.val + 1) (hj : StrandData.IsFar Γ (.black j) (Y.strandSeq p)) :
    (Y.pullLeft a p).IsRightFree j q' ↔ Y.IsRightFree j q := by
  have hp : (Y.strandSeq p).color = .black := by
    obtain ⟨-, i, ⟨-, hi⟩, -⟩ := hj
    rw [hi, StrandData.color_black]
  have hs {r r' : Fin P.numStrands} (hqr : q ≤ r) (hrp : r < p) (hr : r'.val = r.val + 1) :
      (Y.pullLeft a p).strandSeq r' = Y.strandSeq r :=
    strandSeq_pullLeft_of_mem hp (haq.trans hqr) hrp hr
  rw [IsRightFree, IsRightFree, hs le_rfl hqp hq']
  refine and_congr_right fun _ => ⟨fun h r hr => ?_, fun h r hr => ?_⟩
  · obtain hrp | rfl | hrp := lt_trichotomy r p
    · exact hs (r' := ⟨r.val + 1, by omega⟩) hr.le hrp rfl ▸ h _ (Fin.lt_def.2 (by grind))
    · exact hj
    · exact strandSeq_pullLeft_of_far (a := a) hp (.inr hrp) ▸ h r (Fin.lt_def.2 (by grind))
  · obtain hrp | hrp := le_or_gt r p
    · rw [hs (r := ⟨r.val - 1, by omega⟩) (Fin.le_def.2 (by grind)) (Fin.lt_def.2 (by grind))
        (by grind)]
      exact h _ (Fin.lt_def.2 (by grind))
    · rw [strandSeq_pullLeft_of_far hp (.inr hrp)]
      exact h r (hqp.trans hrp)

end FarStrands

end KLRWObject

/-! ## A far crossing above the moving strand -/

variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ)

section FarCross

variable {W : KLRWObject P} {a : ℕ} {q : Fin P.numStrands} {k : Fin (P.numStrands - 1)}

/-- A far crossing away from the path of the moving strand. -/
lemma exists_isFarWord_pullLeft_of_far (hq : (W.strandSeq q).color = .black)
    (hk : W.IsFarCross k) (h : k.val + 1 < a ∨ q.val < k.val) :
    ∃ w, (W.pullLeft a q).IsFarWord w ∧
      strandGenSeqEnd (W.pullLeft a q) (w.map .cross) = (W.afterCross k).pullLeft a q ∧
      wordMorph θ W [.cross k] * pushRightMorph θ W a q =
        pushRightMorph θ (W.afterCross k) a q * wordMorph θ (W.pullLeft a q) (w.map .cross) := by
  refine ⟨[k], ⟨trivial, ?_⟩, (W.pullLeft_afterCross_of_far h).symm,
    wordMorph_cross_mul_pushRightMorph_of_far θ W h⟩
  change StrandData.IsFar Γ ((W.pullLeft a q).strandSeq _) ((W.pullLeft a q).strandSeq _)
  rwa [strandSeq_pullLeft_of_far hq (by rw [val_adjLeft]; omega),
    strandSeq_pullLeft_of_far hq (by rw [val_adjRight]; omega)]

/-- A far crossing of two strands that the moving strand has passed. -/
lemma exists_isFarWord_pullLeft_of_mem (hq : (W.strandSeq q).color = .black)
    (hk : W.IsFarCross k) (hak : a ≤ k.val) (hkq : k.val + 1 < q.val) :
    ∃ w, (W.pullLeft a q).IsFarWord w ∧
      strandGenSeqEnd (W.pullLeft a q) (w.map .cross) = (W.afterCross k).pullLeft a q ∧
      wordMorph θ W [.cross k] * pushRightMorph θ W a q =
        pushRightMorph θ (W.afterCross k) a q * wordMorph θ (W.pullLeft a q) (w.map .cross) := by
  obtain ⟨k', hk'⟩ : ∃ k' : Fin (P.numStrands - 1), k'.val = k.val + 1 :=
    ⟨⟨k.val + 1, by omega⟩, rfl⟩
  refine ⟨[k'], ⟨trivial, ?_⟩, (W.pullLeft_afterCross_of_mem hk' hak hkq).symm,
    wordMorph_cross_mul_pushRightMorph_of_isFarCross θ hq hk' hak hkq hk⟩
  obtain ⟨hl, hr⟩ := strandSeq_pullLeft_adj hq hk' hak hkq
  change StrandData.IsFar Γ ((W.pullLeft a q).strandSeq _) ((W.pullLeft a q).strandSeq _)
  rwa [hl, hr]

/-- A far crossing of the moving strand with its left neighbour makes the path shorter: the double
crossing is the identity. -/
lemma cross_mul_pushRightMorph_adjRight (hk : W.IsFarCross k) (hak : a ≤ k.val) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a (adjRight k) =
      pushRightMorph θ (W.afterCross k) a (adjLeft k) := by
  obtain ⟨i, j, hij, hne, hadj⟩ := hk.afterCross
  rw [val_adjLeft, val_adjRight, wordMorph_cross_mul_pushRightMorph_of_succ_eq θ W hak,
    wordMorph_bigon_far θ hij hne hadj, wordMorph_nil,
    idemMorph_mul_of_mem _ (pushRightMorph_mem_klrwHom θ _ _ _)]

/-- **A far crossing above the moving strand** moves to the bottom, as a word of at most one far
crossing. The moving strand ends at the position `adjSwap k q` after the crossing. -/
theorem exists_isFarWord_pullLeft (hq : (W.strandSeq q).color = .black) (hk : W.IsFarCross k)
    {a : Fin P.numStrands} (ha : (W.strandSeq a).color = .red) (haq : a < q) :
    ∃ w, (W.pullLeft a q).IsFarWord w ∧
      strandGenSeqEnd (W.pullLeft a q) (w.map .cross) = (W.afterCross k).pullLeft a (adjSwap k q) ∧
      wordMorph θ W [.cross k] * pushRightMorph θ W a q =
        pushRightMorph θ (W.afterCross k) a (adjSwap k q) *
          wordMorph θ (W.pullLeft a q) (w.map .cross) := by
  have hne := hk.ne_of_color_eq_red ha
  simp only [ne_eq, Fin.ext_iff, val_adjLeft, val_adjRight] at hne
  by_cases hl : q = adjLeft k
  · subst hl
    have hak : a.val ≤ k.val := haq.le
    have hs := W.pullLeft_afterCross_of_eq hak
    refine ⟨[], trivial, by rw [adjSwap_adjLeft]; exact hs.symm, ?_⟩
    rw [adjSwap_adjLeft, List.map_nil, wordMorph_nil, cross_mul_pushRightMorph_adjLeft θ hak]
    exact (mul_idemMorph_of_mem _ (hs ▸ pushRightMorph_mem_klrwHom θ _ _ _)).symm
  by_cases hr : q = adjRight k
  · subst hr
    have hak : a.val ≤ k.val := Nat.le_of_lt_succ haq
    have hs := pullLeft_afterCross_adjLeft (W := W) hak
    refine ⟨[], trivial, by rw [adjSwap_adjRight]; exact hs.symm, ?_⟩
    rw [adjSwap_adjRight, List.map_nil, wordMorph_nil, cross_mul_pushRightMorph_adjRight θ hk hak]
    exact (mul_idemMorph_of_mem _ (hs ▸ pushRightMorph_mem_klrwHom θ _ _ _)).symm
  rw [adjSwap_apply_of_ne k hl hr]
  simp only [Fin.ext_iff, val_adjLeft, val_adjRight] at hl hr
  by_cases h : k.val + 1 < a.val ∨ q.val < k.val
  · exact exists_isFarWord_pullLeft_of_far θ hq hk h
  · exact exists_isFarWord_pullLeft_of_mem θ hq hk (by omega) (by omega)

end FarCross

/-! ## Far morphisms above the moving strand -/

variable {W Y : KLRWObject P} {i : V} {a q q₀ : Fin P.numStrands}

/-- One more far crossing: the induction step of `KLRW.farMorph_mul_pushRightMorph`. -/
lemma farMorph_mul_pushRightMorph_afterCross {k : Fin (P.numStrands - 1)}
    (hWY : W.IsFarReachable Y) (hq : (W.strandSeq q).color = .black)
    (ha : (W.strandSeq a).color = .red) (haq : a < q) (hk : W.IsFarCross k)
    (h : (W.pullLeft a q).IsFarReachable (Y.pullLeft a q₀))
    (hmul : farMorph θ W Y * pushRightMorph θ Y a q₀ =
      pushRightMorph θ W a q * farMorph θ (W.pullLeft a q) (Y.pullLeft a q₀)) :
    ((W.afterCross k).pullLeft a (adjSwap k q)).IsFarReachable (Y.pullLeft a q₀) ∧
      farMorph θ (W.afterCross k) Y * pushRightMorph θ Y a q₀ =
        pushRightMorph θ (W.afterCross k) a (adjSwap k q) *
          farMorph θ ((W.afterCross k).pullLeft a (adjSwap k q)) (Y.pullLeft a q₀) := by
  obtain ⟨w, hw, hend, hcross⟩ := exists_isFarWord_pullLeft θ hq hk ha haq
  refine ⟨IsFarReachable.trans ⟨w, hw, hend⟩ h, ?_⟩
  rw [← wordMorph_cross_mul_farMorph hWY hk, mul_assoc, hmul, ← mul_assoc, hcross, mul_assoc,
    wordMorph_mul_farMorph θ h hw, hend]

/-- **Far morphisms slide through the moving strand.** Let `a` be the position of a red strand of
`Y`, and `q₀ > a` a free position with the label `i`. Let `W` be a state of the far class of `Y`,
and `q` its free position with the label `i`. Then `W.pullLeft a q` is in the far class of
`Y.pullLeft a q₀`, and the far morphism from `Y` to `W` after the strand that moves right to `q₀`
is the strand that moves right to `q` after the far morphism between these two states. -/
theorem farMorph_mul_pushRightMorph (h : W.IsFarReachable Y) (ha : (Y.strandSeq a).color = .red)
    (haq₀ : a < q₀) (hq₀ : Y.IsRightFree i q₀) (hq : W.IsRightFree i q) :
    (W.pullLeft a q).IsFarReachable (Y.pullLeft a q₀) ∧
      farMorph θ W Y * pushRightMorph θ Y a q₀ =
        pushRightMorph θ W a q * farMorph θ (W.pullLeft a q) (Y.pullLeft a q₀) := by
  obtain ⟨w, hw, rfl⟩ := h
  induction w generalizing q with
  | nil =>
    obtain rfl : q = q₀ := hq.eq hq₀
    refine ⟨.refl _, ?_⟩
    simp only [List.map_nil, strandGenSeqEnd_nil, farMorph_self]
    rw [idemMorph_mul_of_mem _ (pushRightMorph_mem_klrwHom θ _ _ _),
      mul_idemMorph_of_mem _ (pushRightMorph_mem_klrwHom θ _ _ _)]
  | cons k w ih =>
    have hWY : (strandGenSeqEnd Y (w.map .cross)).IsFarReachable Y := ⟨w, hw.1, rfl⟩
    obtain ⟨q', haq', hq'⟩ := hWY.exists_isRightFree ha haq₀ hq₀
    obtain rfl := hq.eq (hq'.afterCross hw.2)
    obtain ⟨h, hmul⟩ := ih hw.1 hq'
    exact farMorph_mul_pushRightMorph_afterCross θ hWY hq'.color_eq ((hWY.color_eq a).trans ha)
      haq' hw.2 h hmul

end KLRW
