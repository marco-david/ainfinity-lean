/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.MoveStrand

/-! # Two strands that move to the right

Let `W` be a state, `a ≤ p < q` positions, and let the strands at `p` and `q` be black. There are
two ways to move both strands from the left end `a`, `a + 1` of the interval to the positions `p`
and `q`: first the strand of `q` and then the strand of `p`, or in the other order. This file proves
that the two diagrams agree if the labels of the two strands are not adjacent. More generally, they
agree if no strand between `a` and `p` has the same label as the strand at `q`. If the labels are
adjacent and there is such a strand, the braid relation of the three strands has a correction term,
and the two diagrams are different in general.

Then it applies this identity to two free positions of a state `Y` (`KLRWObject.IsRightFree`). The
two strands are far from each other, so the two orders at the left end differ by one far crossing.

## Main statements

* `KLRW.KLRWObject.pullLeft_pullLeft_comm`: the sources of the two diagrams are the same state.
* `KLRW.pushRightMorph_mul_pushRightMorph_comm`: the two diagrams agree.
* `KLRW.KLRWObject.isRightFree_pullLeft_iff_of_lt`,
  `KLRW.KLRWObject.isRightFree_pullLeft_succ_iff`: the free positions of `Y.pullLeft a p`.
* `KLRW.KLRWObject.IsRightFree.exists_isFarCross_pullLeft`: for two free positions, the two orders
  at the left end differ by one far crossing.
* `KLRW.pushRightMorph_mul_pushRightMorph_mul_farMorph_comm`: the two diagrams of two free
  strands agree after far morphisms.

## Proof

Induction on `p`, starting from `a`. The path of the strand at `p + 1` is its last crossing after a
shorter path. This crossing moves through the path of the strand at `q`, where it extends the
path of the first strand again.
-/

@[expose] public section

namespace KLRW

open KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ)

/-! ## The two orders of moving two strands -/

/-- **The sources agree.** Moving the strand at `p` to `a` and then the strand at `q` to `a` gives
the same state as moving the strand at `q` to `a` and then the strand of `p`, which is now at
`p + 1`, to `a + 1`. -/
theorem KLRWObject.pullLeft_pullLeft_comm (W : KLRWObject P) {a p : ℕ} {q : Fin P.numStrands}
    (hap : a ≤ p) (hpq : p < q.val) :
    (W.pullLeft a p).pullLeft a q = (W.pullLeft a q).pullLeft (a + 1) (p + 1) := by
  induction p, hap using Nat.le_induction generalizing W with
  | base => rw [pullLeft_self, pullLeft_self]
  | succ n han ih =>
    obtain ⟨k, rfl⟩ : ∃ k : Fin (P.numStrands - 1), k.val = n := ⟨⟨n, by omega⟩, rfl⟩
    let k' : Fin (P.numStrands - 1) := ⟨k.val + 1, by omega⟩
    have h₁ := (W.afterCross k).pullLeft_afterCross_of_eq han
    have h₂ := ((W.pullLeft a q).afterCross k').pullLeft_afterCross_of_eq (k := k')
      (Nat.succ_le_succ han)
    rw [afterCross_afterCross] at h₁ h₂
    rw [h₁, ih _ (by omega), W.pullLeft_afterCross_of_mem (k' := k') rfl han hpq]
    exact h₂.symm

section TwoStrands

variable {W : KLRWObject P} {i j : V} {a : ℕ} {q : Fin P.numStrands}

/-- One more crossing: the induction step of `KLRW.pushRightMorph_mul_pushRightMorph_comm`. The
crossing `k` of the first strand moves through the path of the second strand. -/
lemma pushRightMorph_mul_pushRightMorph_comm_afterCross {k : Fin (P.numStrands - 1)}
    (hak : a ≤ k.val) (hkq : k.val + 1 < q.val) (hq : W.strandSeq q = .black j)
    (hi : W.strandSeq (adjLeft k) = .black i)
    (hij : W.strandSeq (adjRight k) = .black j → ¬ Γ.Adj i j)
    (h : pushRightMorph θ W a k.val * pushRightMorph θ (W.pullLeft a k.val) a q =
      pushRightMorph θ W a q * pushRightMorph θ (W.pullLeft a q) (a + 1) (k.val + 1)) :
    pushRightMorph θ (W.afterCross k) a (k.val + 1) *
        pushRightMorph θ ((W.afterCross k).pullLeft a (k.val + 1)) a q =
      pushRightMorph θ (W.afterCross k) a q *
        pushRightMorph θ ((W.afterCross k).pullLeft a q) (a + 1) (k.val + 1 + 1) := by
  let k' : Fin (P.numStrands - 1) := ⟨k.val + 1, by omega⟩
  have hc := wordMorph_cross_mul_pushRightMorph_of_mem θ (k' := k') (by rw [hq]; rfl) rfl hak hkq
    fun j' hj' hq' => ⟨i, hi, fun hadj => hij (hj'.trans (hq'.symm.trans hq)) ?_⟩
  · rw [W.pullLeft_afterCross_of_eq hak, ← wordMorph_cross_mul_pushRightMorph_of_eq θ W hak,
      mul_assoc, h, ← mul_assoc, hc, mul_assoc,
      W.pullLeft_afterCross_of_mem (k' := k') rfl hak hkq]
    exact congrArg _ (wordMorph_cross_mul_pushRightMorph_of_eq θ _ (Nat.succ_le_succ hak))
  · rw [StrandData.black.inj (hq.symm.trans hq')]
    exact hadj.symm

/-- **Two strands that move to the right.** Let `a ≤ p < q` be positions, and let the strands at `p`
and `q` be black with the labels `i` and `j`. If `i` and `j` are adjacent, assume that no strand at
the positions `a, …, p - 1` has the label `j`. Then the diagrams that move the two strands from the
left end to `p` and `q`, in the two orders, agree. The sources agree by
`KLRW.KLRWObject.pullLeft_pullLeft_comm`. -/
theorem pushRightMorph_mul_pushRightMorph_comm {p : Fin P.numStrands} (hap : a ≤ p.val)
    (hpq : p < q) (hp : W.strandSeq p = .black i) (hq : W.strandSeq q = .black j)
    (hij : ∀ r : Fin P.numStrands, a ≤ r.val → r < p → W.strandSeq r = .black j → ¬ Γ.Adj i j) :
    pushRightMorph θ W a p * pushRightMorph θ (W.pullLeft a p) a q =
      pushRightMorph θ W a q * pushRightMorph θ (W.pullLeft a q) (a + 1) (p.val + 1) := by
  obtain ⟨n, hn⟩ := p
  dsimp only at hap ⊢
  rw [Fin.lt_def] at hpq
  induction n, hap using Nat.le_induction generalizing W with
  | base =>
    rw [pushRightMorph_self, pullLeft_self, pushRightMorph_self,
      idemMorph_mul_of_mem _ (pushRightMorph_mem_klrwHom θ _ _ _),
      mul_idemMorph_of_mem _ (pushRightMorph_mem_klrwHom θ _ _ _)]
  | succ n han ih =>
    obtain ⟨k, rfl⟩ : ∃ k : Fin (P.numStrands - 1), k.val = n := ⟨⟨n, by omega⟩, rfl⟩
    have hs (r) : (W.afterCross k).strandSeq r = W.strandSeq (adjSwap k r) :=
      congrFun (W.afterCross_strandSeq fun hb => absurd ((congrArg _ hp).symm.trans hb.2)
        (by simp)) r
    have hfar (r : Fin P.numStrands) (hr : r.val < k.val ∨ k.val + 1 < r.val) : adjSwap k r = r :=
      adjSwap_apply_of_ne k (Fin.ne_of_val_ne (by rw [val_adjLeft]; omega))
        (Fin.ne_of_val_ne (by rw [val_adjRight]; omega))
    have hi : (W.afterCross k).strandSeq (adjLeft k) = .black i := by
      rw [hs, adjSwap_adjLeft]; exact hp
    have hq' : (W.afterCross k).strandSeq q = .black j := by rw [hs, hfar q (.inr hpq), hq]
    have h := pushRightMorph_mul_pushRightMorph_comm_afterCross θ han hpq hq' hi ?_
      (ih hq' (by omega) (Nat.lt_of_succ_lt hpq) hi fun r har hr hrj => ?_)
    · rwa [afterCross_afterCross] at h
    · rw [hs, adjSwap_adjRight]
      exact hij _ han (Fin.lt_def.2 (Nat.lt_succ_self k.val))
    · rw [hs, hfar r (.inl hr)] at hrj
      exact hij r har (Fin.lt_def.2 (Nat.lt_succ_of_lt hr)) hrj

end TwoStrands

/-! ## Free positions after a strand has moved to the left -/

namespace KLRWObject

variable {Y : KLRWObject P} {i j : V} {a : ℕ} {p q : Fin P.numStrands}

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

/-! ## Two free strands -/

/-- The strands at two free positions are far from each other. -/
lemma IsRightFree.isFar (hp : Y.IsRightFree i p) (hq : Y.IsRightFree j q) (hpq : p < q) :
    StrandData.IsFar Γ (numRed := numRed) (.black i) (.black j) :=
  hq.1 ▸ hp.2 q hpq

/-- If the strand at a free position moves to the left, the free positions to its right are
free. -/
lemma IsRightFree.pullLeft_of_lt (hp : Y.IsRightFree i p) (hq : Y.IsRightFree j q) (hpq : p < q) :
    (Y.pullLeft a p).IsRightFree j q :=
  (isRightFree_pullLeft_iff_of_lt hp.color_eq hpq).2 hq

/-- If the strand at a position `q > p` moves to the left end `a ≤ p`, the free position `p` moves
to `p + 1`. -/
lemma IsRightFree.pullLeft_succ (hp : Y.IsRightFree i p) (hap : a ≤ p.val) (hpq : p < q)
    {p' : Fin P.numStrands} (hp' : p'.val = p.val + 1) :
    (Y.pullLeft a q).IsRightFree i p' :=
  (isRightFree_pullLeft_succ_iff hap hpq hp' (hp.2 q hpq)).2 hp

/-- **The two orders at the left end.** Let `p < q` be two free positions. The states in which the
two strands are at the positions `a` and `a + 1`, in the two orders, differ by the far crossing of
these positions. -/
theorem IsRightFree.exists_isFarCross_pullLeft (hp : Y.IsRightFree i p) (hq : Y.IsRightFree j q)
    (hap : a ≤ p.val) (hpq : p < q) :
    ∃ k : Fin (P.numStrands - 1), k.val = a ∧
      ((Y.pullLeft a p).pullLeft (a + 1) q).IsFarCross k ∧
      (Y.pullLeft a q).pullLeft (a + 1) (p.val + 1) =
        ((Y.pullLeft a p).pullLeft (a + 1) q).afterCross k := by
  have hq' := hp.pullLeft_of_lt (a := a) hq hpq
  have haq : a < q.val := hap.trans_lt hpq
  refine ⟨⟨a, by omega⟩, rfl, ?_, ?_⟩
  · change StrandData.IsFar Γ (strandSeq _ _) (strandSeq _ _)
    rw [strandSeq_pullLeft_of_far hq'.color_eq (.inl (Nat.lt_succ_self a)),
      strandSeq_pullLeft_of_eq hp.color_eq hap rfl, strandSeq_pullLeft_of_eq hq'.color_eq haq rfl,
      hp.1, hq'.1]
    exact hp.isFar hq hpq
  · rw [← Y.pullLeft_pullLeft_comm hap hpq]
    exact ((Y.pullLeft a p).afterCross_pullLeft (k := ⟨a, by omega⟩) haq).symm

/-- The two orders of two free strands at the left end are in one far class. -/
theorem IsRightFree.isFarReachable_pullLeft (hp : Y.IsRightFree i p) (hq : Y.IsRightFree j q)
    (hap : a ≤ p.val) (hpq : p < q) :
    ((Y.pullLeft a p).pullLeft (a + 1) q).IsFarReachable
      ((Y.pullLeft a q).pullLeft (a + 1) (p.val + 1)) := by
  obtain ⟨k, -, hk, h⟩ := hp.exists_isFarCross_pullLeft hq hap hpq
  exact h ▸ (IsFarReachable.refl _).afterCross hk

end KLRWObject

/-- A far crossing after a far morphism is a far morphism, for all pairs of states: if they are not
in one far class, both sides are `0`. -/
lemma wordMorph_cross_mul_farMorph_of_isFarCross {W : KLRWObject P} (Z : KLRWObject P)
    {k : Fin (P.numStrands - 1)} (hk : W.IsFarCross k) :
    wordMorph θ W [.cross k] * farMorph θ W Z = farMorph θ (W.afterCross k) Z := by
  by_cases h : W.IsFarReachable Z
  · exact wordMorph_cross_mul_farMorph h hk
  · rw [farMorph_of_not_isFarReachable θ h, mul_zero, farMorph_of_not_isFarReachable θ
      fun h' => h (((IsFarReachable.refl W).afterCross hk).trans h')]

/-- **Two free strands.** Let `p < q` be two free positions of `Y`, and `a ≤ p`. The diagrams that
move the two strands from the positions `a` and `a + 1` to `p` and `q`, in the two orders, agree
after the far morphisms from any state `Z`. -/
theorem pushRightMorph_mul_pushRightMorph_mul_farMorph_comm {Y : KLRWObject P} {i j : V} {a : ℕ}
    {p q : Fin P.numStrands} (hp : Y.IsRightFree i p) (hq : Y.IsRightFree j q) (hap : a ≤ p.val)
    (hpq : p < q) (Z : KLRWObject P) :
    pushRightMorph θ Y a p * pushRightMorph θ (Y.pullLeft a p) (a + 1) q *
        farMorph θ ((Y.pullLeft a p).pullLeft (a + 1) q) Z =
      pushRightMorph θ Y a q * pushRightMorph θ (Y.pullLeft a q) (a + 1) (p.val + 1) *
        farMorph θ ((Y.pullLeft a q).pullLeft (a + 1) (p.val + 1)) Z := by
  obtain ⟨_, _, ⟨hi, hj⟩, -, hadj⟩ := hp.isFar hq hpq
  cases hi
  cases hj
  obtain ⟨k, rfl, hk, h⟩ := hp.exists_isFarCross_pullLeft hq hap hpq
  have hc := wordMorph_cross_mul_pushRightMorph_of_eq θ
    (((Y.pullLeft k.val p).pullLeft (k.val + 1) q).afterCross k) (le_refl k.val)
  rw [pushRightMorph_self, wordMorph_mul_idemMorph, afterCross_afterCross] at hc
  rw [← pushRightMorph_mul_pushRightMorph_comm θ hap hpq hp.1 hq.1 fun _ _ _ _ => hadj, h,
    ← pushRightMorph_mul_pushRightMorph θ _ (Nat.le_succ k.val) (hap.trans_lt hpq), ← hc]
  simp only [mul_assoc]
  rw [wordMorph_cross_mul_farMorph_of_isFarCross θ Z hk.afterCross, afterCross_afterCross]

end KLRW
