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

* `KLRW.pushRightMorph_mul_pushRightMorph_comm`: the two diagrams agree. Their sources are the same
  state by `KLRW.KLRWObject.pullLeft_pullLeft_comm`.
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

/-! ## Two free strands -/

namespace KLRWObject

variable {Y : KLRWObject P} {i j : V} {a : ℕ} {p q : Fin P.numStrands}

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

variable {a a' q q' : Fin P.numStrands} in
/-- **Free positions before a move.** Let the strand at the free position `q > a`, with the label
`i`, move to `a`, and let `j` be a label that is not `i` and not adjacent to it. If a position to
the right of `a + 1` is free with the label `j` after the move, then a position to the right of
`a` is free with the label `j` before it. -/
theorem IsRightFree.exists_isRightFree_of_pullLeft (hq : Y.IsRightFree i q) (haq : a < q)
    (ha' : a'.val = a.val + 1) (haq' : a' < q') (hq' : (Y.pullLeft a q).IsRightFree j q')
    (hij : i ≠ j) (hadj : ¬ Γ.Adj i j) : ∃ p, a < p ∧ Y.IsRightFree j p := by
  obtain h | h := lt_or_ge q q'
  · exact ⟨q', haq.trans h, (isRightFree_pullLeft_iff_of_lt hq.color_eq h).1 hq'⟩
  have hj : StrandData.IsFar Γ (.black j) (Y.strandSeq q) :=
    ⟨j, i, ⟨rfl, hq.1⟩, hij.symm, fun h => hadj h.symm⟩
  have hap : a < (⟨q'.val - 1, by omega⟩ : Fin P.numStrands) := Fin.lt_def.2 (by grind)
  exact ⟨_, hap, (isRightFree_pullLeft_succ_iff hap.le (Fin.lt_def.2 (by grind)) (by grind) hj).1
    hq'⟩

end KLRWObject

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
