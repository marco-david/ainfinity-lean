/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.BlockWeight
public import KLRW.Standard.MoveStrand
public import KLRW.Standard.ShuffleLast

/-! # A strand that moves from the last block to the block before

Let `Y` be a state whose last red strand is at the position `a`, and let `q > a` be the position of
a black strand. In the state `Y.pullLeft a q` this strand is at the position `a` and the red strand
is at `a + 1`: the strand has moved from the last block to the end of the block before. This file
computes the blocks, their weights and the pairings `KLRW.KLRWObject.blockPairingBefore` of
`Y.pullLeft a q`. It then studies the move for the states whose blocks are minuscule words, in a
structure with two red strands and weight zero.

All statements about `Y.pullLeft a q` come from two statements about the strand of `Y` at the
position `r`, which is at the position `cyclePerm a q r` of `Y.pullLeft a q`: the strands other than
the moved strand stay in their blocks, and the moved strand goes to the block before.

## Main definitions

* `KLRW.KLRWObject.IsBlockMinuscule Y`: the first strand is red, and every black strand has
  pairing `1` with the weight of the strands of its block to its left.

## Main statements

* `KLRW.KLRWObject.blockPairing_pullLeft`: the weights of the blocks after the move.
* `KLRW.KLRWObject.blockPairingBefore_pullLeft_cyclePerm`,
  `KLRW.KLRWObject.blockPairingBefore_pullLeft_self`: the pairings to the left of a position after
  the move.
* `KLRW.KLRWObject.IsBlockMinuscule.blockPairing_eq_neg_one`: the pairing of the last block with
  the label of a black strand that is far from all strands to its right.
* `KLRW.KLRWObject.IsRightFree.isBlockMinuscule_pullLeft_iff`: for two red strands and weight zero,
  the blocks of `Y.pullLeft a q` are minuscule words if and only if those of `Y` are.
* `KLRW.KLRWObject.IsBlockMinuscule.blockPairing_two_pullLeft_pullLeft_ne`: the pairing of the
  last block after two moves with labels that are equal or adjacent.
-/

@[expose] public section

namespace KLRW

/-! ## The positions after the move -/

/-- The cycle `cyclePerm a q` moves the position `q` to `a` and the positions `a, …, q - 1` one step
to the right. -/
lemma val_cyclePerm_apply_eq_ite {n : ℕ} {a q : Fin n} (haq : a ≤ q) (r : Fin n) :
    (cyclePerm a.val q.val r).val =
      if r = q then a.val else if a ≤ r ∧ r < q then r.val + 1 else r.val := by
  split_ifs with h h'
  · exact h ▸ val_cyclePerm_apply haq q.isLt
  · exact val_cyclePerm_apply_of_lt q.isLt h'.1 h'.2
  · obtain hr | hr : r < a ∨ q < r := by omega
    · rw [cyclePerm_apply_of_lt hr]
    · rw [← Equiv.Perm.inv_eq_iff_eq.1 (cyclePerm_inv_apply_of_gt (j := a.val) hr)]

/-- The cycle `cyclePerm a q` moves the position `q` to `a`. -/
lemma cyclePerm_apply_right {n : ℕ} {a q : Fin n} (haq : a ≤ q) :
    cyclePerm a.val q.val q = a :=
  Fin.ext (val_cyclePerm_apply haq q.isLt)

/-- The cycle `cyclePerm a q` preserves the order of the positions other than `q`. -/
lemma cyclePerm_lt_iff {n : ℕ} {a q r s : Fin n} (haq : a ≤ q) (hr : r ≠ q) (hs : s ≠ q) :
    cyclePerm a.val q.val r < cyclePerm a.val q.val s ↔ r < s := by
  rw [Fin.lt_def, val_cyclePerm_apply_eq_ite haq, val_cyclePerm_apply_eq_ite haq]
  split_ifs <;> omega

/-- The cycle `cyclePerm a q` moves the positions `s ≥ a` other than `q` to the right of `a`. -/
lemma lt_cyclePerm_iff {n : ℕ} {a q s : Fin n} (haq : a ≤ q) (hs : s ≠ q) :
    a < cyclePerm a.val q.val s ↔ a ≤ s := by
  rw [Fin.lt_def, val_cyclePerm_apply_eq_ite haq]
  split_ifs <;> omega

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ}

namespace KLRWObject

section Blocks

variable {P : KLRWStructure Γ numRed} {X Y : KLRWObject P} {a p p' q : Fin P.numStrands}

/-- The strand of `Y` at the position `r` is at the position `cyclePerm a q r` of
`Y.pullLeft a q`. -/
lemma strandSeq_pullLeft_cyclePerm (hq : (Y.strandSeq q).color = .black) (r : Fin P.numStrands) :
    (Y.pullLeft a q).strandSeq (cyclePerm a.val q.val r) = Y.strandSeq r := by
  simp [strandSeq_pullLeft hq]

/-! ## The blocks after the move -/

/-- The strands other than the moved strand stay in their blocks. -/
lemma redBlock_pullLeft_cyclePerm (hq : (Y.strandSeq q).color = .black) (haq : a ≤ q)
    {r : Fin P.numStrands} (hr : r ≠ q) :
    (Y.pullLeft a q).redBlock (cyclePerm a.val q.val r) = Y.redBlock r := by
  refine (Finset.card_equiv (cyclePerm a.val q.val) fun t => ?_).symm
  simp only [Finset.mem_filter, Finset.mem_Iic, strandSeq_pullLeft_cyclePerm hq]
  refine and_congr_left fun ht => ?_
  have htq : t ≠ q := fun h => by simp [h, hq] at ht
  rw [← not_lt, ← not_lt, cyclePerm_lt_iff haq hr htq]

/-- If the strand at `a` is red, the strand that moves to the position `a` goes to the block before
the block of `a`. -/
lemma redBlock_pullLeft_self_add_one (ha : (Y.strandSeq a).color = .red)
    (hq : (Y.strandSeq q).color = .black) (haq : a < q) :
    (Y.pullLeft a q).redBlock a + 1 = Y.redBlock a := by
  have hc : adjRight (⟨a.val, by omega⟩ : Fin (P.numStrands - 1)) = cyclePerm a.val q.val a :=
    Fin.ext (by rw [val_cyclePerm_apply_eq_ite haq.le]; simp [haq, haq.ne])
  have h := (Y.pullLeft a q).redBlock_adjRight ⟨a.val, by omega⟩
  rwa [hc, redBlock_pullLeft_cyclePerm hq haq.le haq.ne, strandSeq_pullLeft_cyclePerm hq, ha,
    ite_eq_left rfl, eq_comm] at h

/-- The positions to the right of the last red strand are in its block. -/
lemma redBlock_eq_of_le (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black) (hap : a ≤ p) :
    Y.redBlock p = Y.redBlock a := by
  refine congrArg Finset.card (Finset.ext fun r => ?_)
  simp only [Finset.mem_filter, Finset.mem_Iic, and_congr_left_iff]
  refine fun hr => ⟨fun _ => ?_, fun h => h.trans hap⟩
  by_contra! h
  simp [hblack r h] at hr

/-- The last red strand is in the block `numRed`. -/
lemma redBlock_eq_numRed (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black) :
    Y.redBlock a = numRed := by
  refine (congrArg Finset.card (Finset.ext fun r => ?_)).trans Y.card_red
  simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_univ, and_congr_left_iff, iff_true]
  refine fun hr => ?_
  by_contra! h
  simp [hblack r h] at hr

/-- The strand of `Y.pullLeft a q` at the position `a + 1` is the strand of `Y` at `a`. -/
lemma color_pullLeft_eq_red (ha : (Y.strandSeq a).color = .red)
    (hq : (Y.strandSeq q).color = .black) (haq : a < q) (hp : p.val = a.val + 1) :
    ((Y.pullLeft a q).strandSeq p).color = .red := by
  rwa [strandSeq_pullLeft_of_mem hq le_rfl haq hp]

/-- If the last red strand of `Y` is at the position `a`, the strands of `Y.pullLeft a q` to the
right of `a + 1` are black. -/
lemma color_pullLeft_eq_black (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black)
    (haq : a < q) (hp : a.val + 1 < p.val) :
    ((Y.pullLeft a q).strandSeq p).color = .black := by
  obtain ⟨r, rfl⟩ := (cyclePerm a.val q.val).surjective p
  rw [strandSeq_pullLeft_cyclePerm (hblack q haq)]
  refine hblack r ?_
  rw [val_cyclePerm_apply_eq_ite haq.le] at hp
  split_ifs at hp <;> omega

variable [DecidableRel Γ.Adj]

/-! ## The weights of the blocks after the move -/

/-- **The weights of the blocks after the move**: the moved strand leaves its block, and it is added
to the block before the block of the red strand at `a`. -/
theorem blockPairing_pullLeft (ha : (Y.strandSeq a).color = .red)
    (hq : (Y.strandSeq q).color = .black) (haq : a < q) (b : ℕ) (j : V) :
    (Y.pullLeft a q).blockPairing b j = Y.blockPairing b j +
      ((if Y.redBlock a = b + 1 then (Y.strandSeq q).pairing P j else 0) -
        if Y.redBlock q = b then (Y.strandSeq q).pairing P j else 0) := by
  rw [← sub_eq_iff_eq_add', blockPairing, blockPairing, Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp (cyclePerm a.val q.val), ← Finset.sum_sub_distrib,
    Finset.sum_eq_single q (fun r _ hr => ?_) (by simp)]
  · rw [strandSeq_pullLeft_cyclePerm hq, cyclePerm_apply_right haq.le,
      ← redBlock_pullLeft_self_add_one ha hq haq]
    simp only [Nat.add_right_cancel_iff]
  · rw [redBlock_pullLeft_cyclePerm hq haq.le hr, strandSeq_pullLeft_cyclePerm hq, sub_self]

/-- The last block loses the moved strand. -/
theorem blockPairing_pullLeft_redBlock (ha : (Y.strandSeq a).color = .red)
    (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black) (haq : a < q) (j : V) :
    (Y.pullLeft a q).blockPairing (Y.redBlock a) j =
      Y.blockPairing (Y.redBlock a) j - (Y.strandSeq q).pairing P j := by
  simp [blockPairing_pullLeft ha (hblack q haq) haq, redBlock_eq_of_le hblack haq.le,
    sub_eq_add_neg]

/-- The block before the last block gains the moved strand. -/
theorem blockPairing_pullLeft_redBlock_sub_one (ha : (Y.strandSeq a).color = .red)
    (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black) (haq : a < q) (j : V) :
    (Y.pullLeft a q).blockPairing (Y.redBlock a - 1) j =
      Y.blockPairing (Y.redBlock a - 1) j + (Y.strandSeq q).pairing P j := by
  have h := redBlock_pullLeft_self_add_one ha (hblack q haq) haq
  rw [blockPairing_pullLeft ha (hblack q haq) haq, redBlock_eq_of_le hblack haq.le,
    ite_eq_left (by omega), ite_eq_right (by omega), sub_zero]

/-- The weights of the other blocks do not change. -/
theorem blockPairing_pullLeft_of_ne (ha : (Y.strandSeq a).color = .red)
    (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black) (haq : a < q) {b : ℕ}
    (hb : b ≠ Y.redBlock a) (hb' : b + 1 ≠ Y.redBlock a) (j : V) :
    (Y.pullLeft a q).blockPairing b j = Y.blockPairing b j := by
  rw [blockPairing_pullLeft ha (hblack q haq) haq, redBlock_eq_of_le hblack haq.le,
    ite_eq_right hb'.symm, ite_eq_right hb.symm, sub_zero, add_zero]

/-! ## The pairings to the left of a position after the move -/

/-- **The pairings to the left of a position after the move**: a strand other than the moved strand
sees the same strands of its block to its left, except that the moved strand is no longer there. -/
theorem blockPairingBefore_pullLeft_cyclePerm (ha : (Y.strandSeq a).color = .red)
    (hq : (Y.strandSeq q).color = .black) (haq : a < q) {r : Fin P.numStrands} (hr : r ≠ q)
    (j : V) :
    (Y.pullLeft a q).blockPairingBefore (cyclePerm a.val q.val r) j = Y.blockPairingBefore r j -
      if q < r ∧ Y.redBlock q = Y.redBlock r then (Y.strandSeq q).pairing P j else 0 := by
  have hset (Z : KLRWObject P) (s : Fin P.numStrands) : Z.blockPairingBefore s j =
      ∑ t, if t < s ∧ Z.redBlock t = Z.redBlock s then (Z.strandSeq t).pairing P j else 0 := by
    rw [← Finset.sum_filter, blockPairingBefore, ← Finset.filter_filter, Finset.filter_gt_eq_Iio]
  rw [sub_eq_add_neg, ← sub_eq_iff_eq_add', hset, hset,
    ← Equiv.sum_comp (cyclePerm a.val q.val), ← Finset.sum_sub_distrib,
    Finset.sum_eq_single q (fun t _ ht => ?_) (by simp)]
  · have h := redBlock_pullLeft_self_add_one ha hq haq
    rw [cyclePerm_apply_right haq.le, ite_eq_right, zero_sub]
    rw [lt_cyclePerm_iff haq.le hr, redBlock_pullLeft_cyclePerm hq haq.le hr]
    rintro ⟨har, hb⟩
    have := Y.redBlock_monotone har
    omega
  · simp only [redBlock_pullLeft_cyclePerm hq haq.le hr, redBlock_pullLeft_cyclePerm hq haq.le ht,
      strandSeq_pullLeft_cyclePerm hq, cyclePerm_lt_iff haq.le ht hr, sub_self]

/-- To the left of `a`, the pairings do not change. -/
lemma blockPairingBefore_pullLeft_of_lt (ha : (Y.strandSeq a).color = .red)
    (hq : (Y.strandSeq q).color = .black) (haq : a < q) (hp : p < a) (j : V) :
    (Y.pullLeft a q).blockPairingBefore p j = Y.blockPairingBefore p j := by
  have h := blockPairingBefore_pullLeft_cyclePerm ha hq haq (hp.trans haq).ne j
  rwa [cyclePerm_apply_of_lt hp, ite_eq_right fun h => (hp.trans haq).asymm h.1, sub_zero] at h

/-- The pairings at the positions `a, …, q - 1` move one step to the right. -/
lemma blockPairingBefore_pullLeft_of_mem (ha : (Y.strandSeq a).color = .red)
    (hq : (Y.strandSeq q).color = .black) (hap : a ≤ p) (hpq : p < q)
    (hp' : p'.val = p.val + 1) (j : V) :
    (Y.pullLeft a q).blockPairingBefore p' j = Y.blockPairingBefore p j := by
  have h := blockPairingBefore_pullLeft_cyclePerm ha hq (hap.trans_lt hpq) hpq.ne j
  rwa [show cyclePerm a.val q.val p = p' from
      Fin.ext ((val_cyclePerm_apply_of_lt q.isLt hap hpq).trans hp'.symm),
    ite_eq_right fun h => hpq.asymm h.1, sub_zero] at h

/-- To the right of `q`, the pairings lose the moved strand. -/
lemma blockPairingBefore_pullLeft_of_gt (ha : (Y.strandSeq a).color = .red)
    (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black) (haq : a < q) (hqp : q < p) (j : V) :
    (Y.pullLeft a q).blockPairingBefore p j =
      Y.blockPairingBefore p j - (Y.strandSeq q).pairing P j := by
  have h := blockPairingBefore_pullLeft_cyclePerm ha (hblack q haq) haq hqp.ne' j
  rwa [← Equiv.Perm.inv_eq_iff_eq.1 (cyclePerm_inv_apply_of_gt (j := a.val) hqp),
    ite_eq_left ⟨hqp, by rw [redBlock_eq_of_le hblack haq.le,
      redBlock_eq_of_le hblack (haq.trans hqp).le]⟩] at h

/-- The moved strand sees the whole block before the last block. -/
theorem blockPairingBefore_pullLeft_self (ha : (Y.strandSeq a).color = .red)
    (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black) (haq : a < q) (j : V) :
    (Y.pullLeft a q).blockPairingBefore a j = Y.blockPairing (Y.redBlock a - 1) j := by
  have hq := hblack q haq
  have hb := Nat.eq_sub_of_add_eq (redBlock_pullLeft_self_add_one ha hq haq)
  have h := blockPairing_redBlock (Y := Y.pullLeft a q)
    (fun p hp => (redBlock_pullLeft_lt (U := Y) hq haq rfl ha hp).ne') j
  rw [hb, blockPairing_pullLeft_redBlock_sub_one ha hblack haq,
    strandSeq_pullLeft_of_eq hq haq.le rfl] at h
  exact (add_right_cancel h).symm

/-! ## States whose blocks are minuscule words -/

/-- The blocks of `Y` are minuscule words: the first strand is red, and every black strand, with
label `i`, has pairing `1` with the weight of the strands of its block to its left. -/
structure IsBlockMinuscule (Y : KLRWObject P) : Prop where
  /-- The first strand is red. -/
  color_eq_red_of_val_eq_zero : ∀ p : Fin P.numStrands, p.val = 0 → (Y.strandSeq p).color = .red
  /-- Every black strand has pairing `1` with the weight of its block to its left. -/
  blockPairingBefore_eq_one : ∀ p i, Y.strandSeq p = .black i → Y.blockPairingBefore p i = 1

/-- A state whose blocks are minuscule words is standard. -/
theorem IsBlockMinuscule.isStandard (hY : Y.IsBlockMinuscule) : Y.IsStandard :=
  isStandard_of_blockPairingBefore_eq_one hY.1 hY.2

/-- If the blocks of `Y` are minuscule words, so are the blocks of all states of its far class. -/
lemma IsFarReachable.isBlockMinuscule (h : X.IsFarReachable Y) (hY : Y.IsBlockMinuscule) :
    X.IsBlockMinuscule :=
  ⟨fun p hp => (h.color_eq p).trans (hY.1 p hp), h.blockPairingBefore_eq_one hY.2⟩

/-- The blocks are minuscule words for all states of a far class or for none. -/
lemma IsFarReachable.isBlockMinuscule_iff (h : X.IsFarReachable Y) :
    X.IsBlockMinuscule ↔ Y.IsBlockMinuscule :=
  ⟨h.symm.isBlockMinuscule, h.isBlockMinuscule⟩

/-- The blocks of a minuscule state are minuscule words. -/
lemma IsMinuscule.isBlockMinuscule (hY : Y.IsMinuscule) : Y.IsBlockMinuscule :=
  ⟨hY.1, fun _ _ => hY.blockPairingBefore_eq_one⟩

/-- If there are at most two red strands and all black strands are in the first block, a state
whose blocks are minuscule words is minuscule. -/
theorem IsBlockMinuscule.isMinuscule (hY : Y.IsBlockMinuscule) (hn : numRed ≤ 2)
    (h1 : ∀ p, (Y.strandSeq p).color = .black → Y.redBlock p = 1) : Y.IsMinuscule where
  color_eq_red_of_val_eq_zero := hY.1
  val_eq_zero_or_of_color_eq_red p hp := by
    by_contra! h
    have h2 := redBlock_lt_of_color_eq_red (p := ⟨0, p.pos⟩)
      (Fin.lt_def.2 (by dsimp only; omega)) hp
    have h3 := one_le_redBlock hY.1 ⟨0, p.pos⟩
    have hlt : p < ⟨p.val + 1, by omega⟩ := Fin.lt_def.2 (Nat.lt_succ_self _)
    obtain hc | hc := (Y.strandSeq ⟨p.val + 1, by omega⟩).color.eq_black_or_eq_red
    · have := Y.redBlock_monotone hlt.le
      have := h1 _ hc
      omega
    · have := redBlock_lt_of_color_eq_red hlt hc
      have := Y.redBlock_le ⟨p.val + 1, by omega⟩
      omega
  pairingBefore_eq_one p i hp := by
    have hb := h1 p (by rw [hp]; rfl)
    rw [← hY.2 p i hp, blockPairingBefore, pairingBefore, Finset.filter_true_of_mem]
    exact fun q hq => le_antisymm (Y.redBlock_monotone (Finset.mem_Iio.1 hq).le)
      (hb ▸ one_le_redBlock hY.1 q)

/-- If the last strand is the second of two red strands, a state whose blocks are minuscule words
is minuscule. -/
theorem IsBlockMinuscule.isMinuscule_of_not_isRightViolated (hY : Y.IsBlockMinuscule)
    (hn : numRed ≤ 2) (h : ¬ IsRightViolated Y) : Y.IsMinuscule := by
  refine hY.isMinuscule hn fun p hp => ?_
  have := p.isLt
  have hlast := not_isRightViolated_iff.1 h ⟨P.numStrands - 1, by omega⟩ (by dsimp only; omega)
  have hne : p ≠ ⟨P.numStrands - 1, by omega⟩ := fun h => by simp [← h, hp] at hlast
  have := redBlock_lt_of_color_eq_red
    (hne.lt_of_le (Fin.le_def.2 (by dsimp only; omega))) hlast
  have := Y.redBlock_le ⟨P.numStrands - 1, by omega⟩
  have := one_le_redBlock hY.1 p
  omega

/-! ### A black strand that is far from all strands to its right -/

omit [DecidableEq V] [Fintype V] in
/-- A strand that is far from a black strand with label `i` has pairing `0` with the simple coroot
of `i`. -/
lemma _root_.KLRW.StrandData.IsFar.pairing_eq_zero [DecidableEq V] {i : V}
    {d : StrandData V numRed} (h : StrandData.IsFar Γ (.black i) d) : d.pairing P i = 0 := by
  obtain ⟨i', j, ⟨hi, rfl⟩, hne, hadj⟩ := h
  obtain rfl := StrandData.black.inj hi
  exact StrandData.pairing_black_of_far hne.symm fun h => hadj h.symm

variable {i j : V}

/-- If the black strand at `q` with label `i` is far from all strands to its right, the pairing of
its block with the simple coroot of `i` is the pairing to the left of `q` minus `2`. -/
lemma IsRightFree.blockPairing_redBlock (hq : Y.IsRightFree i q) :
    Y.blockPairing (Y.redBlock q) i = Y.blockPairingBefore q i - 2 := by
  have hsub : insert q ((Finset.Iio q).filter fun p => Y.redBlock p = Y.redBlock q) ⊆
      Finset.univ.filter fun p => Y.redBlock p = Y.redBlock q := by
    simp [Finset.insert_subset_iff, Finset.filter_subset_filter]
  rw [blockPairing, ← Finset.sum_subset hsub fun p hp hp' => ?_, Finset.sum_insert (by simp),
    hq.1, StrandData.pairing_black_self, blockPairingBefore]
  · ring
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_Iio,
      not_or, not_and] at hp hp'
    exact (hq.2 p (by have := hp'.1; have := mt hp'.2 (not_not.2 hp); omega)).pairing_eq_zero

/-- **The last block pairs to `-1` with the label of a strand that can leave it.** If the blocks of
`Y` are minuscule words and the black strand at `q` in the last block, with label `i`, is far from
all strands to its right, the last block has pairing `-1` with the simple coroot of `i`. -/
theorem IsBlockMinuscule.blockPairing_eq_neg_one (hY : Y.IsBlockMinuscule)
    (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black) (hq : Y.IsRightFree i q)
    (haq : a < q) : Y.blockPairing (Y.redBlock a) i = -1 := by
  rw [← redBlock_eq_of_le hblack haq.le, hq.blockPairing_redBlock, hY.2 q i hq.1]
  rfl

/-- If the strand at `q` is far from all strands to its right, the move does not change the
pairings of the other black strands with the weights of their blocks to their left. -/
lemma IsRightFree.blockPairingBefore_pullLeft (hq : Y.IsRightFree i q)
    (ha : (Y.strandSeq a).color = .red) (haq : a < q) {r : Fin P.numStrands} (hr : r ≠ q)
    (hj : Y.strandSeq r = .black j) :
    (Y.pullLeft a q).blockPairingBefore (cyclePerm a.val q.val r) j =
      Y.blockPairingBefore r j := by
  rw [blockPairingBefore_pullLeft_cyclePerm ha hq.color_eq haq hr, sub_eq_self, ite_eq_right_iff]
  exact fun h => hq.1 ▸ (hj ▸ (hq.2 r h.1).symm).pairing_eq_zero

end Blocks

/-! ## Two red strands and weight zero -/

section TwoBlocks

variable {P : KLRWStructure Γ 2} {Y U : KLRWObject P} {a a' q q' ℓ : Fin P.numStrands} {i j : V}

/-- The second red strand is not the first strand. -/
lemma val_pos_of_forall_color_eq_black
    (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black) : 0 < a.val := by
  have h : Y.redBlock a ≤ _ := Finset.card_filter_le _ _
  rw [redBlock_eq_numRed hblack, Fin.card_Iic] at h
  omega

variable [DecidableRel Γ.Adj]

/-! ### The blocks stay minuscule words -/

/-- If the moved strand, with label `i`, is far from all strands to its right, then its pairings
before and after the move add up to `2`: after the move it sees the whole block `1`, which has the
opposite weight of the block `2`. -/
lemma IsRightFree.blockPairingBefore_pullLeft_self (hq : Y.IsRightFree i q) (hw : P.weight = 0)
    (h0 : ∀ p : Fin P.numStrands, p.val = 0 → (Y.strandSeq p).color = .red)
    (ha : (Y.strandSeq a).color = .red) (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black)
    (haq : a < q) : (Y.pullLeft a q).blockPairingBefore a i = 2 - Y.blockPairingBefore q i := by
  have h := hq.blockPairing_redBlock
  have h2 := blockPairing_one_add_blockPairing_two h0 hw i
  rw [redBlock_eq_of_le hblack haq.le, redBlock_eq_numRed hblack] at h
  rw [KLRWObject.blockPairingBefore_pullLeft_self ha hblack haq, redBlock_eq_numRed hblack,
    show 2 - 1 = 1 from rfl]
  omega

/-- If the moved strand is far from all strands to its right, every black strand has pairing `1`
with the weight of its block to its left after the move if and only if it has before. -/
lemma IsRightFree.blockPairingBefore_pullLeft_eq_one_iff (hq : Y.IsRightFree i q)
    (hw : P.weight = 0) (h0 : ∀ p : Fin P.numStrands, p.val = 0 → (Y.strandSeq p).color = .red)
    (ha : (Y.strandSeq a).color = .red) (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black)
    (haq : a < q) {r : Fin P.numStrands} (hr : Y.strandSeq r = .black j) :
    (Y.pullLeft a q).blockPairingBefore (cyclePerm a.val q.val r) j = 1 ↔
      Y.blockPairingBefore r j = 1 := by
  by_cases hrq : r = q
  · subst hrq
    obtain rfl := StrandData.black.inj (hr.symm.trans hq.1)
    rw [cyclePerm_apply_right haq.le, hq.blockPairingBefore_pullLeft_self hw h0 ha hblack haq]
    omega
  · rw [hq.blockPairingBefore_pullLeft ha haq hrq hr]

/-- **The move and minuscule blocks.** In a structure with two red strands and weight zero, let a
black strand of the last block of `Y` be far from all strands to its right. Then the blocks of `Y`
are minuscule words if and only if they are after this strand has moved to the end of the block
before. -/
theorem IsRightFree.isBlockMinuscule_pullLeft_iff (hq : Y.IsRightFree i q) (hw : P.weight = 0)
    (ha : (Y.strandSeq a).color = .red) (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black)
    (haq : a < q) : (Y.pullLeft a q).IsBlockMinuscule ↔ Y.IsBlockMinuscule := by
  have hc (p : Fin P.numStrands) (hp : p.val = 0) :
      (Y.pullLeft a q).strandSeq p = Y.strandSeq p :=
    strandSeq_pullLeft_of_far hq.color_eq (.inl (hp ▸ val_pos_of_forall_color_eq_black hblack))
  refine ⟨fun h => ?_, fun h => ⟨fun p hp => hc p hp ▸ h.1 p hp, fun p j hp => ?_⟩⟩
  · have h0 (p : Fin P.numStrands) (hp : p.val = 0) := hc p hp ▸ h.1 p hp
    refine ⟨h0, fun r j hr => ?_⟩
    exact (hq.blockPairingBefore_pullLeft_eq_one_iff hw h0 ha hblack haq hr).1
      (h.2 _ j (by rwa [strandSeq_pullLeft_cyclePerm hq.color_eq]))
  · obtain ⟨r, rfl⟩ := (cyclePerm a.val q.val).surjective p
    rw [strandSeq_pullLeft_cyclePerm hq.color_eq] at hp
    exact (hq.blockPairingBefore_pullLeft_eq_one_iff hw h.1 ha hblack haq hp).2 (h.2 r j hp)

/-- **The move keeps the blocks minuscule.** -/
theorem IsBlockMinuscule.pullLeft (hY : Y.IsBlockMinuscule) (hw : P.weight = 0)
    (ha : (Y.strandSeq a).color = .red) (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black)
    (hq : Y.IsRightFree i q) (haq : a < q) : (Y.pullLeft a q).IsBlockMinuscule :=
  (hq.isBlockMinuscule_pullLeft_iff hw ha hblack haq).2 hY

/-- **The reverse move keeps the blocks minuscule.** Let the last strand of `U` be black. If the
blocks are minuscule words after this strand has moved to the end of the block before, the blocks of
`U` are minuscule words. -/
theorem IsBlockMinuscule.of_pullLeft_last (hw : P.weight = 0) (hℓ : ℓ.val + 1 = P.numStrands)
    (hU : U.strandSeq ℓ = .black i) (ha : (U.strandSeq a).color = .red)
    (hblack : ∀ p, a < p → (U.strandSeq p).color = .black) (haℓ : a < ℓ)
    (h : (U.pullLeft a ℓ).IsBlockMinuscule) : U.IsBlockMinuscule :=
  (IsRightFree.isBlockMinuscule_pullLeft_iff ⟨hU, fun r hr => by omega⟩ hw ha hblack haℓ).1 h

/-! ### The pairings of the last block -/

/-- The weight of the block `2` after the move. -/
lemma blockPairing_two_pullLeft (ha : (Y.strandSeq a).color = .red)
    (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black) (haq : a < q) (j : V) :
    (Y.pullLeft a q).blockPairing 2 j =
      Y.blockPairing 2 j - (Y.strandSeq q).pairing P j := by
  have h := blockPairing_pullLeft_redBlock ha hblack haq j
  rwa [redBlock_eq_numRed hblack] at h

/-- After the move of a strand with label `i`, the block `2` has pairing `1` with the simple coroot
of `i`. -/
theorem IsBlockMinuscule.blockPairing_two_pullLeft_eq_one (hY : Y.IsBlockMinuscule)
    (ha : (Y.strandSeq a).color = .red) (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black)
    (hq : Y.IsRightFree i q) (haq : a < q) : (Y.pullLeft a q).blockPairing 2 i = 1 := by
  have h := hY.blockPairing_eq_neg_one hblack hq haq
  rw [redBlock_eq_numRed hblack] at h
  rw [blockPairing_two_pullLeft ha hblack haq, h, hq.1, StrandData.pairing_black_self]
  rfl

/-- Let the block `2` have pairing `-1` with the simple coroot of `j`. After the move of a strand
with a label `i ≠ j`, this pairing is `-1` or `-2`, so it is not `1`. -/
theorem blockPairing_two_pullLeft_ne_one (ha : (Y.strandSeq a).color = .red)
    (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black) (hq : Y.strandSeq q = .black i)
    (haq : a < q) (hj : j ≠ i) (h : Y.blockPairing 2 j = -1) :
    (Y.pullLeft a q).blockPairing 2 j ≠ 1 := by
  rw [blockPairing_two_pullLeft ha hblack haq, h, hq, StrandData.pairing_black,
    ite_eq_right hj.symm]
  split_ifs <;> decide

/-- **Two moves with labels that are not far.** Let a strand with label `i` move from the block `2`
to the block `1`, and then a strand with label `j`, where `j = i` or `i` and `j` are adjacent. Then
the block `2` has pairing `3` or `0` with the simple coroot of `i`, so neither `1` nor `-1`. -/
theorem IsBlockMinuscule.blockPairing_two_pullLeft_pullLeft_ne (hY : Y.IsBlockMinuscule)
    (ha : (Y.strandSeq a).color = .red) (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black)
    (hq : Y.IsRightFree i q) (haq : a < q) (ha' : a'.val = a.val + 1)
    (hq' : (Y.pullLeft a q).strandSeq q' = .black j) (haq' : a' < q') (hij : j = i ∨ Γ.Adj i j) :
    ((Y.pullLeft a q).pullLeft a' q').blockPairing 2 i ≠ 1 ∧
      ((Y.pullLeft a q).pullLeft a' q').blockPairing 2 i ≠ -1 := by
  rw [blockPairing_two_pullLeft (color_pullLeft_eq_red ha hq.color_eq haq ha')
    (fun p hp => color_pullLeft_eq_black hblack haq (ha' ▸ hp)) haq',
    hY.blockPairing_two_pullLeft_eq_one ha hblack hq haq, hq']
  obtain rfl | hadj := hij
  · simp
  · simp [StrandData.pairing_black_of_adj hadj.symm]

end TwoBlocks

end KLRWObject

end KLRW
