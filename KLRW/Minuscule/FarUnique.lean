/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.Heap
public import KLRW.Minuscule.Rank
public import KLRW.Minuscule.Weight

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
* `KLRW.KLRWObject.isFarReachable_of_forall_exists`: the induction of the proof, for every property
  of states that is invariant under far crossings.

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
  have hpq := val_eq_zero_of_strandSeq_eq_red (p := p) (q := q) hY.color_eq_red_of_val_eq_zero
    (hXp := h) (hYq := hq)
  have hqp := val_eq_zero_of_strandSeq_eq_red (p := q) (q := p) hX.color_eq_red_of_val_eq_zero
    (hXp := hq) (hYq := h)
  have hp := hX.val_eq_zero_or_of_color_eq_red p (by rw [h, StrandData.color_red])
  have hq' := hY.val_eq_zero_or_of_color_eq_red q (by rw [hq, StrandData.color_red])
  rwa [show p = q from Fin.ext (by omega)]

/-- The red strands of two minuscule states are at the same positions. -/
theorem IsMinuscule.strandSeq_eq_red_iff (hX : X.IsMinuscule) (hY : Y.IsMinuscule)
    {m : Fin numRed} : X.strandSeq p = .red m ↔ Y.strandSeq p = .red m :=
  ⟨hX.strandSeq_eq_red hY, hY.strandSeq_eq_red hX⟩

/-! ## The strands up to a position where the states differ -/

/-- Two functions with the same sum that agree to the right of `p` have the same sum up to `p`. -/
lemma sum_Iic_eq_of_sum_eq {n : ℕ} {p : Fin n} {f g : Fin n → ℤ} (hs : ∑ r, f r = ∑ r, g r)
    (h : ∀ r, p < r → f r = g r) : ∑ r ∈ Finset.Iic p, f r = ∑ r ∈ Finset.Iic p, g r := by
  rw [← Finset.sum_add_sum_compl (Finset.Iic p) f, ← Finset.sum_add_sum_compl (Finset.Iic p) g]
    at hs
  refine add_right_cancel (hs.trans (congrArg _ (Finset.sum_congr rfl fun r hr => ?_)))
  exact (h r (by simpa using hr)).symm

omit [DecidableRel Γ.Adj] in
/-- If two states agree to the right of `p`, a function with the same sum over all strands has the
same sum over the strands up to `p`. -/
lemma sum_Iic_eq_of_forall_lt (f : StrandData V numRed → ℤ)
    (hf : ∑ r, f (X.strandSeq r) = ∑ r, f (Y.strandSeq r))
    (h : ∀ r, p < r → Y.strandSeq r = X.strandSeq r) :
    ∑ r ∈ Finset.Iic p, f (X.strandSeq r) = ∑ r ∈ Finset.Iic p, f (Y.strandSeq r) :=
  sum_Iic_eq_of_sum_eq hf fun r hr => by rw [h r hr]

omit [DecidableRel Γ.Adj] in
/-- If two states agree to the right of `p`, and `X` has the label `i` at `p`, then `Y` has the
label `i` at some position up to `p`. -/
lemma exists_le_strandSeq_eq_black (hp : X.strandSeq p = .black i)
    (h : ∀ r, p < r → Y.strandSeq r = X.strandSeq r) : ∃ r ≤ p, Y.strandSeq r = .black i := by
  by_contra! hemp
  have hsum := sum_Iic_eq_of_forall_lt (fun s => (s.content Γ i : ℤ))
    ((X.sum_content_apply i).trans (Y.sum_content_apply i).symm) h
  rw [Finset.sum_eq_zero (s := Finset.Iic p) (f := fun r => ((Y.strandSeq r).content Γ i : ℤ))
    fun r hr => by rw [StrandData.content_apply_eq_zero_of_ne (hemp r (Finset.mem_Iic.1 hr)),
      Nat.cast_zero]] at hsum
  have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => Int.natCast_nonneg _).1 hsum p
    (Finset.mem_Iic.2 le_rfl)
  simp [hp, simpleRoot, BasisSpan.single_apply] at this

omit [DecidableRel Γ.Adj] in
/-- If two states agree to the right of `p`, and `X` has the label `i` at `p`, then `Y` has the
label `i` at a last position up to `p`. -/
lemma exists_last_strandSeq_eq_black (hp : X.strandSeq p = .black i)
    (h : ∀ r, p < r → Y.strandSeq r = X.strandSeq r) :
    ∃ q ≤ p, Y.strandSeq q = .black i ∧ ∀ r, q < r → r ≤ p → Y.strandSeq r ≠ .black i := by
  obtain ⟨r, hr, hri⟩ := exists_le_strandSeq_eq_black hp h
  have hne : {r ∈ Finset.Iic p | Y.strandSeq r = .black i}.Nonempty :=
    ⟨r, Finset.mem_filter.2 ⟨Finset.mem_Iic.2 hr, hri⟩⟩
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

/-- If the pairings of a minuscule state after the positions `q ≤ p` are both `-1`, and the label
`i` occurs at `q` and not at the positions `q + 1, …, p`, then the strands at these positions have
pairing `0`. -/
lemma IsMinuscule.pairing_eq_zero_of_mem_Ioc (hY : Y.IsMinuscule)
    (hq : Y.strandSeq q = .black i) (hne : ∀ r, q < r → r ≤ p → Y.strandSeq r ≠ .black i)
    (hsum : ∑ r ∈ Finset.Iic p, (Y.strandSeq r).pairing P i = -1) {r : Fin P.numStrands}
    (hqr : q < r) (hrp : r ≤ p) : (Y.strandSeq r).pairing P i = 0 := by
  rw [← Finset.sum_sdiff (Finset.Iic_subset_Iic.2 (hqr.le.trans hrp)), hY.sum_Iic_pairing hq,
    add_eq_right] at hsum
  refine (Finset.sum_eq_zero_iff_of_nonneg fun s hs => ?_).1 hsum r (by simp [hrp, hqr])
  simp only [Finset.mem_sdiff, Finset.mem_Iic, not_le] at hs
  exact StrandData.pairing_nonneg_of_ne (hne s hs.2 hs.1)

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
    exact StrandData.isFar_of_pairing_eq_zero hr h0
  | red m =>
    have hrl := (hY.val_eq_zero_or_of_color_eq_red r
      (by rw [hs, StrandData.color_red])).resolve_left (by omega)
    obtain rfl : r = p := le_antisymm hrp (Fin.le_def.2 (by omega))
    exact absurd (hp.symm.trans (hY.strandSeq_eq_red hX hs)) (by simp)

/-! ## The induction, for a general condition on the states -/

omit [DecidableRel Γ.Adj] in
/-- One step to the left, for states that agree to the right of `p`. It suffices that a red strand
of `X` at `p` is at `p` in `Y`, and that, if `X` has the label `i` at `p`, some strand of `Y` with
the label `i` at a position `q ≤ p` is far from the strands at the positions `q + 1, …, p`. -/
lemma exists_isFarReachable_forall_le_of_isFar (h : ∀ r, p < r → Y.strandSeq r = X.strandSeq r)
    (hred : ∀ m, X.strandSeq p = .red m → Y.strandSeq p = .red m)
    (hblack : ∀ i, X.strandSeq p = .black i → ∃ q ≤ p, Y.strandSeq q = .black i ∧
      ∀ r, q < r → r ≤ p → StrandData.IsFar Γ (.black i) (Y.strandSeq r)) :
    ∃ W : KLRWObject P, W.IsFarReachable Y ∧ ∀ r, p ≤ r → W.strandSeq r = X.strandSeq r := by
  cases hp : X.strandSeq p with
  | red m =>
    refine ⟨Y, .refl Y, fun r hr => ?_⟩
    obtain rfl | hr := hr.eq_or_lt
    · exact (hred m hp).trans hp.symm
    · exact h r hr
  | black i =>
    obtain ⟨q, hqp, hq, hfar⟩ := hblack i hp
    obtain ⟨W, hW, hm, hgt⟩ := exists_isFarReachable_strandSeq_eq (W := Y) hqp (hq ▸ hfar)
    refine ⟨W, hW, fun r hr => ?_⟩
    obtain rfl | hr := hr.eq_or_lt
    · exact hm.trans (hq.trans hp.symm)
    · exact (hgt r hr).trans (h r hr)

section Condition

variable {C : KLRWObject P → Prop} (hC : ∀ ⦃W Y⦄, W.IsFarReachable Y → C Y → C W)
variable (hstep : ∀ Y, C Y → ∀ p, (∀ r, p < r → Y.strandSeq r = X.strandSeq r) →
  ∃ W : KLRWObject P, W.IsFarReachable Y ∧ ∀ r, p ≤ r → W.strandSeq r = X.strandSeq r)

include hC hstep

omit [DecidableRel Γ.Adj] in
/-- Let the property `C` be invariant under far crossings, and let every state with `C` that agrees
with `X` to the right of a position have in its far class a state that agrees with `X` at this
position as well. Then the far class of a state with `C` contains a state that agrees with `X` at
the last `n` positions. -/
lemma exists_isFarReachable_forall_le_add_of_forall_exists (hY : C Y) (n : ℕ) :
    ∃ W : KLRWObject P, W.IsFarReachable Y ∧
      ∀ r : Fin P.numStrands, P.numStrands ≤ r.val + n → W.strandSeq r = X.strandSeq r := by
  induction n with
  | zero => exact ⟨Y, .refl Y, fun r hr => by omega⟩
  | succ n ih =>
    obtain ⟨W, hW, h⟩ := ih
    by_cases hn : n < P.numStrands
    · obtain ⟨W', hW', h'⟩ := hstep W (hC hW hY) ⟨P.numStrands - 1 - n, by omega⟩
        fun r hr => h r (by rw [Fin.lt_def] at hr; grind)
      exact ⟨W', hW'.trans hW, fun r hr => h' r (Fin.le_def.2 (by grind))⟩
    · exact ⟨W, hW, fun r _ => h r (by omega)⟩

omit [DecidableRel Γ.Adj] in
/-- Under the assumptions of `exists_isFarReachable_forall_le_add_of_forall_exists`, every state
with `C` is in the far class of `X`. -/
lemma isFarReachable_of_forall_exists (hY : C Y) : X.IsFarReachable Y := by
  obtain ⟨W, hW, h⟩ :=
    exists_isFarReachable_forall_le_add_of_forall_exists hC hstep hY P.numStrands
  obtain rfl : W = X := KLRWObject.ext (funext fun r => h r (Nat.le_add_left _ _))
  exact hW

end Condition

/-! ## One far class -/

/-- **The step of the induction.** If `Y` agrees with `X` to the right of `p`, a state of the far
class of `Y` agrees with `X` at `p` as well. -/
lemma IsMinuscule.exists_isFarReachable_forall_le (hX : X.IsMinuscule) (hY : Y.IsMinuscule)
    (h : ∀ r, p < r → Y.strandSeq r = X.strandSeq r) :
    ∃ W : KLRWObject P, W.IsFarReachable Y ∧ ∀ r, p ≤ r → W.strandSeq r = X.strandSeq r := by
  refine exists_isFarReachable_forall_le_of_isFar h (fun _ => hX.strandSeq_eq_red hY)
    fun i hp => ?_
  obtain ⟨q, hqp, hq, hne⟩ := exists_last_strandSeq_eq_black hp h
  exact ⟨q, hqp, hq, fun _ => hX.isFar_of_forall_lt hY hp h hq hne⟩

/-- A state of the far class of `Y` agrees with `X` at the last `n` positions. -/
lemma IsMinuscule.exists_isFarReachable_forall_le_add (hX : X.IsMinuscule) (hY : Y.IsMinuscule)
    (n : ℕ) : ∃ W : KLRWObject P, W.IsFarReachable Y ∧
      ∀ r : Fin P.numStrands, P.numStrands ≤ r.val + n → W.strandSeq r = X.strandSeq r :=
  exists_isFarReachable_forall_le_add_of_forall_exists (C := IsMinuscule)
    (fun _ _ hW hY => hW.symm.isMinuscule hY)
    (fun _ hY _ h => hX.exists_isFarReachable_forall_le hY h) hY n

/-- **The minuscule states form one far class.** Between two minuscule states of one structure there
is a word of far crossings. -/
theorem IsMinuscule.isFarReachable (hX : X.IsMinuscule) (hY : Y.IsMinuscule) :
    X.IsFarReachable Y :=
  isFarReachable_of_forall_exists (C := IsMinuscule) (fun _ _ hW hY => hW.symm.isMinuscule hY)
    (fun _ hY _ h => hX.exists_isFarReachable_forall_le hY h) hY

end KLRWObject

end KLRW
