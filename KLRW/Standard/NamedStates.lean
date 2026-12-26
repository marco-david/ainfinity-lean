/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.BlockFarClass

/-! # A test for complete lists of states whose blocks are minuscule words

Let `P` have two red strands. This file defines a Boolean test for a list `Ys` of states of `P`, the
*named states*. If the test succeeds, `Ys` is a complete system of representatives of the far
classes of the states whose blocks are minuscule words: every such state is in the far class of an
entry of `Ys`, and different entries are in different far classes.

The far class of such a state is determined by the content of its last block, a function `V → ℕ`
(`KLRW.KLRWObject.IsBlockMinuscule.isFarReachable_of_blockCount_two_eq`). So the test compares only
contents, and it does not enumerate the states of `P`.

## Main definitions

* `KLRW.KLRWStructure.contentPairing P m c i`: the pairing `⟨αᵢ^∨, λₘ - ∑ⱼ cⱼ αⱼ⟩`.
* `KLRW.KLRWObject.blockCountBefore Y b n i`: the number of black strands with label `i` in the
  block `b` at the positions `< n`.
* `KLRW.checkNamedStates Ys`: the test.

## Main statements

* `KLRW.KLRWObject.blockPairingBefore_eq_contentPairing`: the pairing with the weight of the block
  of `p` to the left of `p` is a function of the content of this part of the block.
* `KLRW.exists_isFarReachable_of_checkNamedStates`: the list is complete.
* `KLRW.pairwise_not_isFarReachable_of_checkNamedStates`: the entries are in different far classes.
* `KLRW.isBlockMinuscule_getElem_of_checkNamedStates`,
  `KLRW.exists_isFarReachable_getElem_of_checkNamedStates`,
  `KLRW.eq_of_isFarReachable_getElem_of_checkNamedStates`: the same for the family `k ↦ Ys[k]`.

## Proof

The last block of a state `X` whose blocks are minuscule words is built strand by strand. The empty
content is the content of a named state. If the content of the first strands of the block is the one
of a named state, and the next strand has the label `i`, then the pairing with the coroot of `i` is
`1`, so the test says that the content with one more `i` is again the one of a named state.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-- The pairing `⟨αᵢ^∨, λₘ - ∑ⱼ cⱼ αⱼ⟩` of the simple coroot of `i` with the weight of a red strand
`m` followed by black strands with the content `c`. -/
def KLRWStructure.contentPairing [DecidableRel Γ.Adj] (P : KLRWStructure Γ numRed) (m : Fin numRed)
    (c : V → ℕ) (i : V) : ℤ :=
  (P.redStrands m i : ℕ) + ∑ j, c j * (StrandData.black j : StrandData V numRed).pairing P i

namespace KLRWObject

variable {Y : KLRWObject P} {p q : Fin P.numStrands} {m : Fin numRed}

/-! ## The content of the first strands of a block -/

/-- The number of black strands with label `i` in the block `b` of `Y` at the positions `< n`: the
coefficient of the simple root of `i` in the content of this part of the block. -/
def blockCountBefore (Y : KLRWObject P) (b n : ℕ) (i : V) : ℕ :=
  (Finset.univ.filter fun p => p.val < n ∧ Y.redBlock p = b ∧ Y.strandSeq p = .black i).card

/-- All strands of a block are at positions less than the number of strands. -/
lemma blockCountBefore_numStrands (Y : KLRWObject P) (b : ℕ) :
    Y.blockCountBefore b P.numStrands = Y.blockCount b := by
  funext i
  simp only [blockCountBefore, blockCount, Fin.is_lt, true_and]

/-- A part of a block has at most as many strands with a given label as the block. -/
lemma blockCountBefore_le_blockCount (Y : KLRWObject P) (b n : ℕ) (i : V) :
    Y.blockCountBefore b n i ≤ Y.blockCount b i :=
  Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.2)

/-- The number of strands of a block with a given label is at most the one of the structure. -/
lemma blockCount_le (Y : KLRWObject P) (b : ℕ) (i : V) : Y.blockCount b i ≤ P.blackStrands i :=
  (Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.2)).trans_eq
    (Y.card_strandSeq_eq_black i)

/-- There are no black strands of a block up to its red strand. -/
lemma blockCountBefore_redBlock_of_color_eq_red (hp : (Y.strandSeq p).color = .red) :
    Y.blockCountBefore (Y.redBlock p) (p.val + 1) = 0 := by
  refine funext fun i => Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)
  rintro q - ⟨hqp, hb, hq⟩
  obtain rfl | hlt := (Fin.le_def.2 (Nat.lt_succ_iff.1 hqp)).eq_or_lt
  · simp [hq] at hp
  · exact (redBlock_lt_of_color_eq_red hlt hp).ne hb

/-- A black strand with label `i` adds one to the content of its block. -/
lemma blockCountBefore_redBlock_add_one {i : V} (hp : Y.strandSeq p = .black i) :
    Y.blockCountBefore (Y.redBlock p) (p.val + 1) =
      Y.blockCountBefore (Y.redBlock p) p + Pi.single i 1 := by
  funext j
  have hsum : (∑ q, if q = p then (if j = i then 1 else 0) else 0) = if j = i then 1 else 0 := by
    simp
  simp only [blockCountBefore, Finset.card_filter, Pi.add_apply, Pi.single_apply]
  rw [← hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain rfl | hqp := eq_or_ne q p
  · simp [hp, eq_comm]
  · simp [hqp, hqp.le_iff_lt]

/-- If `p` is a black strand of the block of the red strand `m`, this red strand is to the left of
`p`. -/
lemma lt_of_redBlock_eq_add_one (hq : Y.strandSeq q = .red m)
    (hp : (Y.strandSeq p).color = .black) (hb : Y.redBlock p = m + 1) : q < p := by
  by_contra! h
  obtain rfl | h := h.eq_or_lt
  · simp [hq] at hp
  · have := redBlock_lt_of_color_eq_red h (by rw [hq]; rfl)
    exact this.ne (hb.trans (redBlock_of_strandSeq_eq_red hq).symm)

/-! ## The pairing as a function of the content -/

variable [DecidableRel Γ.Adj]

/-- The pairing of a strand of the block of the red strand `m`, as a sum over the red strand and
all labels of black strands. -/
lemma pairing_strandSeq_eq_ite_add_sum (hp : Y.strandSeq p = .red m)
    (hq : Y.redBlock q = m + 1) (i : V) :
    (Y.strandSeq q).pairing P i = (if q = p then ((P.redStrands m i : ℕ) : ℤ) else 0) +
      ∑ j, if Y.strandSeq q = .black j then
        (StrandData.black j : StrandData V numRed).pairing P i else 0 := by
  cases hs : Y.strandSeq q with
  | black k =>
    have hqp : q ≠ p := by rintro rfl; simp [hs] at hp
    simp [hqp]
  | red m' =>
    obtain rfl : m' = m := Fin.ext (by have := redBlock_of_strandSeq_eq_red hs; omega)
    simp [Y.eq_of_strandSeq_eq_red hs hp]

/-- **The pairing is a function of the content.** For a black strand at `p` in the block of the red
strand `m`, the pairing with the weight of the block to the left of `p` is the pairing for the
content of the strands of the block to the left of `p`. -/
theorem blockPairingBefore_eq_contentPairing (hp : (Y.strandSeq p).color = .black)
    (hb : Y.redBlock p = m + 1) (i : V) :
    Y.blockPairingBefore p i = P.contentPairing m (Y.blockCountBefore (m + 1) p) i := by
  obtain ⟨q, hq⟩ := Y.red_mem m
  have hmem : q ∈ (Finset.Iio p).filter fun r => Y.redBlock r = m + 1 := by
    simp [lt_of_redBlock_eq_add_one hq hp hb, redBlock_of_strandSeq_eq_red hq]
  rw [blockPairingBefore, hb, Finset.sum_congr rfl fun r hr =>
    pairing_strandSeq_eq_ite_add_sum hq (Finset.mem_filter.1 hr).2 i, Finset.sum_add_distrib,
    Finset.sum_ite_eq', ite_eq_left hmem, Finset.sum_comm, KLRWStructure.contentPairing]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter, blockCountBefore]
  congr 3
  ext r
  simp

/-- It is decidable whether the blocks of a state are minuscule words. -/
instance (Y : KLRWObject P) : Decidable Y.IsBlockMinuscule :=
  decidable_of_iff ((∀ p : Fin P.numStrands, p.val = 0 → (Y.strandSeq p).color = .red) ∧
      ∀ p i, Y.strandSeq p = .black i → Y.blockPairingBefore p i = 1)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

end KLRWObject

/-! ## The test -/

section TwoBlocks

variable [DecidableRel Γ.Adj] {P : KLRWStructure Γ 2} {Ys : List (KLRWObject P)}

/-- **The test for a list of named states**, for two red strands. The content of a state is the
content of its last block. The test checks that
1. the blocks of every entry are minuscule words;
2. the contents of the entries are pairwise different;
3. the zero content is the content of an entry;
4. if `c` is the content of an entry, `P` has more than `c i` strands with label `i`, and the
   pairing of the coroot of `i` with the weight `λ - ∑ⱼ cⱼ αⱼ` is `1`, where `λ` is the second red
   label, then `c` with one more `i` is the content of an entry.

The conditions are sufficient, not necessary: 3 and 4 ask for contents that may not belong to a
state whose blocks are minuscule words. -/
def checkNamedStates (Ys : List (KLRWObject P)) : Bool :=
  (Ys.all fun Y => decide Y.IsBlockMinuscule) &&
  decide (Ys.map (·.blockCount 2)).Nodup &&
  (Ys.any fun Y => decide (Y.blockCount 2 = 0)) &&
  Ys.all fun Y => decide (∀ i, Y.blockCount 2 i < P.blackStrands i →
    P.contentPairing 1 (Y.blockCount 2) i = 1 →
      ∃ Y' ∈ Ys, Y'.blockCount 2 = Y.blockCount 2 + Pi.single i 1)

/-- The four conditions of the test, as propositions. -/
lemma checkNamedStates_iff : checkNamedStates Ys = true ↔
    (∀ Y ∈ Ys, Y.IsBlockMinuscule) ∧ (Ys.map (·.blockCount 2)).Nodup ∧
    (∃ Y ∈ Ys, Y.blockCount 2 = 0) ∧
    ∀ Y ∈ Ys, ∀ i, Y.blockCount 2 i < P.blackStrands i →
      P.contentPairing 1 (Y.blockCount 2) i = 1 →
        ∃ Y' ∈ Ys, Y'.blockCount 2 = Y.blockCount 2 + Pi.single i 1 := by
  simp only [checkNamedStates, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, and_assoc]

/-- The blocks of the named states are minuscule words. -/
lemma isBlockMinuscule_of_checkNamedStates (h : checkNamedStates Ys = true) {Y : KLRWObject P}
    (hY : Y ∈ Ys) : Y.IsBlockMinuscule :=
  (checkNamedStates_iff.1 h).1 Y hY

/-- **The step of the induction.** If the content of the last block of `X` to the left of `p` is the
content of a named state, so is the content up to `p`. -/
lemma exists_blockCount_eq_add_one_of_checkNamedStates (h : checkNamedStates Ys = true)
    {X : KLRWObject P} (hX : X.IsBlockMinuscule) {p : Fin P.numStrands}
    (hp : (X.strandSeq p).color = .black) (hb : X.redBlock p = 2)
    (ih : ∃ Y ∈ Ys, Y.blockCount 2 = X.blockCountBefore 2 p) :
    ∃ Y ∈ Ys, Y.blockCount 2 = X.blockCountBefore 2 (p.val + 1) := by
  obtain ⟨Y, hY, hc⟩ := ih
  cases hi : X.strandSeq p with
  | red m => simp [hi] at hp
  | black i =>
    have hsucc := KLRWObject.blockCountBefore_redBlock_add_one hi
    have hle := (X.blockCountBefore_le_blockCount 2 (p.val + 1) i).trans (X.blockCount_le 2 i)
    rw [hb] at hsucc
    rw [hsucc, ← hc] at hle ⊢
    refine (checkNamedStates_iff.1 h).2.2.2 Y hY i (by simpa using hle) ?_
    rw [hc, ← hX.2 p i hi]
    exact (KLRWObject.blockPairingBefore_eq_contentPairing (m := 1) hp hb i).symm

/-- If the blocks of `X` are minuscule words, the content of the last block of `X` to the left of
any position after the second red strand is the content of a named state. -/
lemma exists_blockCount_eq_blockCountBefore_of_checkNamedStates (h : checkNamedStates Ys = true)
    {X : KLRWObject P} (hX : X.IsBlockMinuscule) {a : Fin P.numStrands}
    (ha : X.strandSeq a = .red 1) {n : ℕ} (hn : a.val + 1 ≤ n) (hnP : n ≤ P.numStrands) :
    ∃ Y ∈ Ys, Y.blockCount 2 = X.blockCountBefore 2 n := by
  have hb : X.redBlock a = 2 := KLRWObject.redBlock_of_strandSeq_eq_red ha
  induction n, hn using Nat.le_induction with
  | base =>
    have h0 := KLRWObject.blockCountBefore_redBlock_of_color_eq_red (Y := X) (by rw [ha]; rfl)
    rw [hb] at h0
    exact h0 ▸ (checkNamedStates_iff.1 h).2.2.1
  | succ n hn ih =>
    have hlt : a < ⟨n, hnP⟩ := Fin.lt_def.2 hn
    have hbn : X.redBlock ⟨n, hnP⟩ = 2 :=
      (X.redBlock_le _).antisymm (hb.symm.trans_le (X.redBlock_monotone hlt.le))
    refine exists_blockCount_eq_add_one_of_checkNamedStates h hX (p := ⟨n, hnP⟩) ?_ hbn
      (ih (by omega))
    refine (StrandColor.eq_black_or_eq_red _).resolve_right fun hr => ?_
    exact (KLRWObject.redBlock_lt_of_color_eq_red hlt hr).ne (hb.trans hbn.symm)

/-- **The named states are complete**: if the test succeeds, every state whose blocks are minuscule
words is in the far class of a named state. -/
theorem exists_isFarReachable_of_checkNamedStates (h : checkNamedStates Ys = true)
    (X : KLRWObject P) (hX : X.IsBlockMinuscule) : ∃ Y ∈ Ys, X.IsFarReachable Y := by
  obtain ⟨a, ha⟩ := X.red_mem 1
  obtain ⟨Y, hY, hc⟩ :=
    exists_blockCount_eq_blockCountBefore_of_checkNamedStates h hX ha a.isLt le_rfl
  rw [X.blockCountBefore_numStrands] at hc
  exact ⟨Y, hY, hX.isFarReachable_of_blockCount_two_eq (isBlockMinuscule_of_checkNamedStates h hY)
    fun i => (congrFun hc i).symm⟩

/-- **The named states are different**: if the test succeeds, different entries of the list are in
different far classes. -/
theorem pairwise_not_isFarReachable_of_checkNamedStates (h : checkNamedStates Ys = true) :
    Ys.Pairwise fun Y Y' => ¬ Y.IsFarReachable Y' :=
  (List.pairwise_map.1 (checkNamedStates_iff.1 h).2.1).imp fun hne hY =>
    hne (congrFun hY.blockCount_eq 2)

/-! ## The named states as a family -/

/-- The blocks of the `k`-th named state are minuscule words. -/
theorem isBlockMinuscule_getElem_of_checkNamedStates (h : checkNamedStates Ys = true)
    (k : Fin Ys.length) : (Ys[k]).IsBlockMinuscule :=
  isBlockMinuscule_of_checkNamedStates h (List.getElem_mem k.isLt)

/-- Every state whose blocks are minuscule words is in the far class of the `k`-th named state, for
some `k`. -/
theorem exists_isFarReachable_getElem_of_checkNamedStates (h : checkNamedStates Ys = true)
    (X : KLRWObject P) (hX : X.IsBlockMinuscule) :
    ∃ k : Fin Ys.length, X.IsFarReachable Ys[k] := by
  obtain ⟨Y, hY, hXY⟩ := exists_isFarReachable_of_checkNamedStates h X hX
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
  exact ⟨⟨k, hk⟩, hXY⟩

/-- Named states with different indices are in different far classes. -/
theorem eq_of_isFarReachable_getElem_of_checkNamedStates (h : checkNamedStates Ys = true)
    {k l : Fin Ys.length} (hkl : (Ys[k]).IsFarReachable Ys[l]) : k = l := by
  have hne := List.pairwise_iff_getElem.1 (pairwise_not_isFarReachable_of_checkNamedStates h)
  obtain hlt | rfl | hlt := lt_trichotomy k l
  · exact absurd hkl (hne k l k.isLt l.isLt hlt)
  · rfl
  · exact absurd hkl.symm (hne l k l.isLt k.isLt hlt)

omit [DecidableRel Γ.Adj] in
/-- The last block of a state is empty if and only if its content is zero. -/
lemma KLRWObject.lastBlockLength_eq_zero_iff {Y : KLRWObject P} :
    Y.lastBlockLength = 0 ↔ Y.blockCount 2 = 0 := by
  simp [Y.lastBlockLength_eq_sum_blockCount, funext_iff]

/-- At most one named state has an empty last block. -/
theorem eq_of_lastBlockLength_getElem_eq_zero_of_checkNamedStates (h : checkNamedStates Ys = true)
    {k l : Fin Ys.length} (hk : (Ys[k]).lastBlockLength = 0) (hl : (Ys[l]).lastBlockLength = 0) :
    k = l := by
  rw [KLRWObject.lastBlockLength_eq_zero_iff] at hk hl
  refine Fin.ext (((checkNamedStates_iff.1 h).2.1.getElem_inj_iff (hi := by simp)
    (hj := by simp)).1 ?_)
  simpa only [List.getElem_map] using! hk.trans hl.symm

end TwoBlocks

end KLRW
