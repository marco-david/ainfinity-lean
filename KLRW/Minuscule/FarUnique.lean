/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.Heap
public import KLRW.Minuscule.Rank

/-! # The minuscule states form one far class

The objects of a KLRW structure `P` have the same red strands and the same black content. This file
proves that all minuscule states of `P` lie in one far class. In the language of Stembridge: a
minuscule word is determined by its starting weight and its content, up to commutations. The number
of red strands and the weight of `P` are arbitrary.

## Main statements

* `KLRW.KLRWObject.IsMinuscule.strandSeq_eq_red_iff`: the red strands of two minuscule states are at
  the same positions.
* `KLRW.KLRWObject.IsMinuscule.isFarReachable`: two minuscule states of one structure are in one far
  class.

## Proof

Let `X` and `Y` be minuscule. Far crossings change `Y` into states that agree with `X` at more and
more positions, from the right to the left. Suppose that `Y` agrees with `X` to the right of the
position `p`, and that the strand of `X` at `p` is black with the label `i`. The weight of the
strands up to `p` is the same for `X` and `Y`, because the weight of all strands is. In `X` it has
the pairing `1 - 2 = -1` with the coroot of `i`. Let `q ≤ p` be the last position up to `p` at which
`Y` has the label `i`. After the strand at `q` the pairing is `-1` as well. The strands of `Y` at
the positions `q + 1, …, p` do not have the label `i`, so none of them lowers the pairing, and
hence none of them raises it: their labels are not adjacent to `i`. So the strand at `q` moves to
the position `p` by far crossings.
-/

@[expose] public section

namespace KLRW

open KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

namespace KLRWObject

variable {X Y : KLRWObject P} {p q : Fin P.numStrands} {i : V}

/-! ## The red strands -/

/-- If the red strand `m` is the first strand of `X`, and the first strand of `Y` is red, then the
red strand `m` is the first strand of `Y`. -/
lemma val_eq_zero_of_strandSeq_eq_red {m : Fin numRed}
    (hY : ∀ r : Fin P.numStrands, r.val = 0 → (Y.strandSeq r).color = .red) (hp : p.val = 0)
    (hXp : X.strandSeq p = .red m) (hYq : Y.strandSeq q = .red m) : q.val = 0 := by
  by_contra hq
  have hY0 := StrandData.eq_red_redIndex _ (hY p hp)
  generalize (Y.strandSeq p).redIndex _ = m' at hY0
  have hm := Y.red_ordered hY0 hYq (Fin.lt_def.2 (by omega))
  obtain ⟨r, hr⟩ := X.red_mem m'
  have hpr : p ≠ r := fun h => hm.ne (StrandData.red.inj (hr.symm.trans (h ▸ hXp)))
  exact hm.asymm (X.red_ordered hXp hr (Fin.lt_def.2 (by have := Fin.val_ne_of_ne hpr; omega)))

variable [DecidableRel Γ.Adj]

/-- A red strand of a minuscule state is at the same position in every other minuscule state. -/
lemma IsMinuscule.strandSeq_eq_red (hX : X.IsMinuscule) (hY : Y.IsMinuscule) {m : Fin numRed}
    (h : X.strandSeq p = .red m) : Y.strandSeq p = .red m := by
  obtain ⟨q, hq⟩ := Y.red_mem m
  have hpq := val_eq_zero_of_strandSeq_eq_red (p := p) (q := q) hY.1 (hXp := h) (hYq := hq)
  have hqp := val_eq_zero_of_strandSeq_eq_red (p := q) (q := p) hX.1 (hXp := hq) (hYq := h)
  have hp := hX.2 p (by rw [h, StrandData.color_red])
  have hq' := hY.2 q (by rw [hq, StrandData.color_red])
  rwa [show p = q from Fin.ext (by omega)]

/-- The red strands of two minuscule states are at the same positions. -/
theorem IsMinuscule.strandSeq_eq_red_iff (hX : X.IsMinuscule) (hY : Y.IsMinuscule)
    {m : Fin numRed} : X.strandSeq p = .red m ↔ Y.strandSeq p = .red m :=
  ⟨hX.strandSeq_eq_red hY, hY.strandSeq_eq_red hX⟩

/-! ## The strands up to a position where the states differ -/

omit [DecidableRel Γ.Adj] in
/-- If two states agree to the right of `p`, a function with the same sum over all strands has the
same sum over the strands up to `p`. -/
lemma sum_Iic_eq_of_forall_lt (f : StrandData V numRed → ℤ)
    (hf : ∑ r, f (X.strandSeq r) = ∑ r, f (Y.strandSeq r))
    (h : ∀ r, p < r → Y.strandSeq r = X.strandSeq r) :
    ∑ r ∈ Finset.Iic p, f (X.strandSeq r) = ∑ r ∈ Finset.Iic p, f (Y.strandSeq r) := by
  have hc : ∑ r ∈ (Finset.Iic p)ᶜ, f (X.strandSeq r) = ∑ r ∈ (Finset.Iic p)ᶜ, f (Y.strandSeq r) :=
    Finset.sum_congr rfl fun r hr => by rw [h r (by simpa using hr)]
  rw [← Finset.sum_add_sum_compl (Finset.Iic p), hc,
    ← Finset.sum_add_sum_compl (Finset.Iic p) fun r => f (Y.strandSeq r)] at hf
  exact add_right_cancel hf

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- A strand that is not black with the label `i` does not contribute the simple root of `i` to the
content. -/
lemma _root_.KLRW.StrandData.content_apply_eq_zero_of_ne {d : StrandData V numRed}
    (h : d ≠ .black i) : d.content Γ i = 0 := by
  cases d with
  | black j =>
    rw [StrandData.content_black, simpleRoot, BasisSpan.single_apply,
      ite_eq_right fun hj => h (congrArg _ hj.symm)]
  | red m => rfl

omit [DecidableRel Γ.Adj] in
/-- If two states agree to the right of `p`, and `X` has the label `i` at `p`, then `Y` has the
label `i` at a last position up to `p`. -/
lemma exists_last_strandSeq_eq_black (hp : X.strandSeq p = .black i)
    (h : ∀ r, p < r → Y.strandSeq r = X.strandSeq r) :
    ∃ q ≤ p, Y.strandSeq q = .black i ∧ ∀ r, q < r → r ≤ p → Y.strandSeq r ≠ .black i := by
  have hne : {r ∈ Finset.Iic p | Y.strandSeq r = .black i}.Nonempty := by
    by_contra! hemp
    have hsum := sum_Iic_eq_of_forall_lt (fun s => (s.content Γ i : ℤ))
      ((X.sum_content_apply i).trans (Y.sum_content_apply i).symm) h
    have hY : ∑ r ∈ Finset.Iic p, ((Y.strandSeq r).content Γ i : ℤ) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        rw [StrandData.content_apply_eq_zero_of_ne (Finset.filter_eq_empty_iff.1 hemp hr),
          Nat.cast_zero]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => Int.natCast_nonneg _).1
      (hsum.trans hY) p (Finset.mem_Iic.2 le_rfl)
    simp [hp, simpleRoot, BasisSpan.single_apply] at this
  obtain ⟨hq, hq'⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hne)
  exact ⟨_, Finset.mem_Iic.1 hq, hq', fun r hr hrp hri => hr.not_ge
    (Finset.le_max' _ r (Finset.mem_filter.2 ⟨Finset.mem_Iic.2 hrp, hri⟩))⟩

/-- In a minuscule state, the pairing after a black strand with the label `i` is `-1`. -/
lemma IsMinuscule.sum_Iic_pairing (hX : X.IsMinuscule) (hp : X.strandSeq p = .black i) :
    ∑ r ∈ Finset.Iic p, (X.strandSeq r).pairing P i = -1 := by
  rw [← Finset.Iio_insert, Finset.sum_insert (by simp), hp, StrandData.pairing_black_self]
  have := hX.pairingBefore_eq_one p i hp
  rw [pairingBefore] at this
  omega

omit [Fintype V] in
/-- A strand that is not black with the label `i` does not lower the pairing with the coroot of
`i`. -/
lemma _root_.KLRW.StrandData.pairing_nonneg_of_ne {d : StrandData V numRed}
    (h : d ≠ .black i) : 0 ≤ d.pairing P i := by
  cases d with
  | black j =>
    rw [StrandData.pairing_black, ite_eq_right fun hj => h (congrArg _ hj)]
    split_ifs <;> simp
  | red m => simp

/-- If the pairings of a minuscule state after the positions `q ≤ p` are both `-1`, and the label
`i` occurs at `q` and not at the positions `q + 1, …, p`, then the strands at these positions have
pairing `0`. -/
lemma IsMinuscule.pairing_eq_zero_of_mem_Ioc (hY : Y.IsMinuscule)
    (hq : Y.strandSeq q = .black i) (hne : ∀ r, q < r → r ≤ p → Y.strandSeq r ≠ .black i)
    (hsum : ∑ r ∈ Finset.Iic p, (Y.strandSeq r).pairing P i = -1) {r : Fin P.numStrands}
    (hqr : q < r) (hrp : r ≤ p) : (Y.strandSeq r).pairing P i = 0 := by
  have hunion : Finset.Iic q ∪ Finset.Ioc q p = Finset.Iic p := by
    ext r
    simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Iic q) (Finset.Ioc q p) :=
    Finset.disjoint_left.2 fun r h h' => (Finset.mem_Ioc.1 h').1.not_ge (Finset.mem_Iic.1 h)
  rw [← hunion, Finset.sum_union hdisj, hY.sum_Iic_pairing hq] at hsum
  refine (Finset.sum_eq_zero_iff_of_nonneg fun r hr => ?_).1 (left_eq_add.1 hsum.symm) r
    (Finset.mem_Ioc.2 ⟨hqr, hrp⟩)
  exact StrandData.pairing_nonneg_of_ne (hne r (Finset.mem_Ioc.1 hr).1 (Finset.mem_Ioc.1 hr).2)

/-- **The last strand with the label `i` is free up to `p`.** Let `X` and `Y` be minuscule states
that agree to the right of `p`, and let `X` have the label `i` at `p`. If `q ≤ p` is the last
position up to `p` at which `Y` has the label `i`, the strand of `Y` at `q` is far from the strands
at the positions `q + 1, …, p`. -/
lemma IsMinuscule.isFar_of_forall_lt (hX : X.IsMinuscule) (hY : Y.IsMinuscule)
    (hp : X.strandSeq p = .black i) (h : ∀ r, p < r → Y.strandSeq r = X.strandSeq r)
    (hq : Y.strandSeq q = .black i)
    (hne : ∀ r, q < r → r ≤ p → Y.strandSeq r ≠ .black i) {r : Fin P.numStrands}
    (hqr : q < r) (hrp : r ≤ p) : StrandData.IsFar Γ (.black i) (Y.strandSeq r) := by
  have hsum := sum_Iic_eq_of_forall_lt (fun s => s.pairing P i)
    ((X.sum_pairing i).trans (Y.sum_pairing i).symm) h
  have h0 := hY.pairing_eq_zero_of_mem_Ioc hq hne
    (hsum.symm.trans (hX.sum_Iic_pairing hp)) hqr hrp
  have hr := hne r hqr hrp
  cases hs : Y.strandSeq r with
  | black j =>
    rw [hs] at h0 hr
    refine ⟨i, j, ⟨rfl, rfl⟩, fun hij => hr (congrArg _ hij.symm), fun hadj => ?_⟩
    rw [StrandData.pairing_black_of_adj hadj.symm] at h0
    exact one_ne_zero h0
  | red m =>
    have hrl := (hY.2 r (by rw [hs, StrandData.color_red])).resolve_left (by omega)
    obtain rfl : r = p := le_antisymm hrp (Fin.le_def.2 (by omega))
    exact absurd (hp.symm.trans (hY.strandSeq_eq_red hX hs)) (by simp)

/-! ## One far class -/

/-- **The step of the induction.** If `Y` agrees with `X` to the right of `p`, a state of the far
class of `Y` agrees with `X` at `p` as well. -/
lemma IsMinuscule.exists_isFarReachable_forall_le (hX : X.IsMinuscule) (hY : Y.IsMinuscule)
    (h : ∀ r, p < r → Y.strandSeq r = X.strandSeq r) :
    ∃ W : KLRWObject P, W.IsFarReachable Y ∧ ∀ r, p ≤ r → W.strandSeq r = X.strandSeq r := by
  cases hp : X.strandSeq p with
  | red m =>
    refine ⟨Y, .refl Y, fun r hr => ?_⟩
    obtain rfl | hr := hr.eq_or_lt
    · exact (hX.strandSeq_eq_red hY hp).trans hp.symm
    · exact h r hr
  | black i =>
    obtain ⟨q, hqp, hq, hne⟩ := exists_last_strandSeq_eq_black hp h
    have hw := (isFarWord_reverse_cycleWord_iff (W := Y) hqp).2 fun r hr hrp =>
      hq ▸ hX.isFar_of_forall_lt hY hp h hq hne hr hrp
    refine ⟨_, ⟨_, hw, rfl⟩, fun r hr => ?_⟩
    obtain rfl | hr := hr.eq_or_lt
    · exact (strandSeq_reverse_cycleWord_right hqp hw).trans (hq.trans hp.symm)
    · exact (strandSeq_reverse_cycleWord_of_gt hr hw).trans (h r hr)

/-- A state of the far class of `Y` agrees with `X` at the last `n` positions. -/
lemma IsMinuscule.exists_isFarReachable_forall_le_add (hX : X.IsMinuscule) (hY : Y.IsMinuscule)
    (n : ℕ) : ∃ W : KLRWObject P, W.IsFarReachable Y ∧
      ∀ r : Fin P.numStrands, P.numStrands ≤ r.val + n → W.strandSeq r = X.strandSeq r := by
  induction n with
  | zero => exact ⟨Y, .refl Y, fun r hr => by omega⟩
  | succ n ih =>
    obtain ⟨W, hW, h⟩ := ih
    by_cases hn : n < P.numStrands
    · obtain ⟨W', hW', h'⟩ := hX.exists_isFarReachable_forall_le (hW.symm.isMinuscule hY)
        (p := ⟨P.numStrands - 1 - n, by omega⟩) fun r hr => h r (by rw [Fin.lt_def] at hr; grind)
      exact ⟨W', hW'.trans hW, fun r hr => h' r (Fin.le_def.2 (by grind))⟩
    · exact ⟨W, hW, fun r _ => h r (by omega)⟩

/-- **The minuscule states form one far class.** Between two minuscule states of one structure there
is a word of far crossings. -/
theorem IsMinuscule.isFarReachable (hX : X.IsMinuscule) (hY : Y.IsMinuscule) :
    X.IsFarReachable Y := by
  obtain ⟨W, hW, h⟩ := hX.exists_isFarReachable_forall_le_add hY P.numStrands
  obtain rfl : W = X := KLRWObject.ext (funext fun r => h r (Nat.le_add_left _ _))
  exact hW

end KLRWObject

end KLRW
