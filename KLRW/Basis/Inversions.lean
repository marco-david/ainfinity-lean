/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.ReducedWord

/-! # Inversions and reduced words

A crossing word is reduced exactly when its length is the number of inversions of its
permutation: a crossing on top of a word adds an inversion if it crosses two strands that have
not crossed yet, and removes one otherwise.

## Main definitions

* `KLRW.inversions π`: the pairs of positions `p < q` whose order the permutation `π` reverses.

## Main results

* `KLRW.card_inversions_inv`: a permutation and its inverse have the same number of inversions.
* `KLRW.card_inversions_adjSwap_mul`: a crossing that is a left ascent adds one inversion.
* `KLRW.isReducedWord_iff_card_inversions`: a word is reduced if and only if its length is the
  number of inversions of its permutation.
* `KLRW.IsReducedWord.reverse`: the reverse of a reduced word is reduced; its permutation is the
  inverse (`KLRW.wordPerm_reverse`).
* `KLRW.isCrossable_iff_of_isReducedWord`: a reduced word never crosses two red strands if and
  only if its permutation inverts no two red strands.
* `KLRW.KLRWObject.isCrossable_of_strandSeq_eq`: a reduced word between two objects crosses no two
  red strands.
* `KLRW.isReducedWord_append_iff`: `u ++ u'` is reduced if and only if `u` and `u'` are, and the
  inversions of their permutations add up.
-/

@[expose] public section

namespace KLRW

variable {n : ℕ}

/-! ## Inversions -/

/-- The inversions of a permutation `π` of the positions: the pairs of positions `p < q` whose
order `π` reverses. For the permutation of a crossing word, these are the pairs of strands that
end in the opposite order. -/
def inversions (π : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun x => x.1 < x.2 ∧ π x.2 < π x.1

lemma mem_inversions {π : Equiv.Perm (Fin n)} {x : Fin n × Fin n} :
    x ∈ inversions π ↔ x.1 < x.2 ∧ π x.2 < π x.1 := by
  simp [inversions]

@[simp] lemma inversions_one : inversions (1 : Equiv.Perm (Fin n)) = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun _ _ h => lt_asymm h.1 h.2

lemma card_inversions_inv_le (π : Equiv.Perm (Fin n)) :
    (inversions π⁻¹).card ≤ (inversions π).card := by
  refine Finset.card_le_card_of_injOn (fun x => (π⁻¹ x.2, π⁻¹ x.1)) (fun x hx => ?_)
    fun x _ y _ h => ?_
  · rw [Finset.mem_coe, mem_inversions] at hx ⊢
    simpa using And.intro hx.2 hx.1
  · simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.2 h.1

/-- A permutation and its inverse have the same number of inversions. -/
lemma card_inversions_inv (π : Equiv.Perm (Fin n)) :
    (inversions π⁻¹).card = (inversions π).card :=
  le_antisymm (card_inversions_inv_le π) (by simpa using card_inversions_inv_le π⁻¹)

@[simp] lemma adjSwap_inv (k : Fin (n - 1)) : (adjSwap k)⁻¹ = adjSwap k :=
  Equiv.swap_inv _ _

@[simp] lemma adjSwap_mul_self (k : Fin (n - 1)) : adjSwap k * adjSwap k = 1 :=
  Equiv.swap_mul_self _ _

/-- The strands that `π` brings to the positions of a left ascent are in their original order. -/
lemma IsLeftAscent.lt_of_val_eq {π : Equiv.Perm (Fin n)} {k : Fin (n - 1)}
    (hasc : IsLeftAscent π k) {p q : Fin n} (hp : (π p).val = k.val)
    (hq : (π q).val = k.val + 1) : p.val < q.val := by
  rw [Equiv.Perm.eq_inv_iff_eq.mpr (Fin.ext hp : π p = adjLeft k),
    Equiv.Perm.eq_inv_iff_eq.mpr (Fin.ext hq : π q = adjRight k)]
  exact hasc

/-- A crossing that is a left ascent of `π` adds the inversion of the two strands it crosses. -/
lemma inversions_adjSwap_mul {π : Equiv.Perm (Fin n)} {k : Fin (n - 1)}
    (hasc : IsLeftAscent π k) :
    inversions (adjSwap k * π) = insert (π⁻¹ (adjLeft k), π⁻¹ (adjRight k)) (inversions π) := by
  ext ⟨p, q⟩
  have h₁ := hasc.lt_of_val_eq (p := p) (q := q)
  have h₂ := hasc.lt_of_val_eq (p := q) (q := p)
  have h₃ : p.val = q.val ↔ (π p).val = (π q).val := by
    rw [Fin.val_inj, Fin.val_inj, π.injective.eq_iff]
  simp only [mem_inversions, Finset.mem_insert, Prod.mk.injEq, Equiv.Perm.mul_apply,
    Equiv.Perm.eq_inv_iff_eq, Fin.lt_def, Fin.ext_iff, adjSwap_val, val_adjLeft, val_adjRight]
  split_ifs <;> omega

lemma pair_notMem_inversions (π : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    (π⁻¹ (adjLeft k), π⁻¹ (adjRight k)) ∉ inversions π := by
  intro h
  have h' := (mem_inversions.mp h).2
  simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, Fin.lt_def, val_adjLeft,
    val_adjRight] at h'
  omega

/-- A crossing that is a left ascent adds one inversion. -/
lemma card_inversions_adjSwap_mul {π : Equiv.Perm (Fin n)} {k : Fin (n - 1)}
    (hasc : IsLeftAscent π k) :
    (inversions (adjSwap k * π)).card = (inversions π).card + 1 := by
  rw [inversions_adjSwap_mul hasc, Finset.card_insert_of_notMem (pair_notMem_inversions π k)]

/-- If `k` is not a left ascent of `π`, it is one of `s_k ∘ π`. -/
lemma isLeftAscent_adjSwap_mul {π : Equiv.Perm (Fin n)} {k : Fin (n - 1)}
    (h : ¬ IsLeftAscent π k) : IsLeftAscent (adjSwap k * π) k := by
  rw [IsLeftAscent, mul_inv_rev, adjSwap_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    adjSwap_adjLeft, adjSwap_adjRight]
  exact lt_of_le_of_ne (not_lt.mp h) (π⁻¹.injective.ne (adjLeft_ne_adjRight k).symm)

/-- A crossing that is not a left ascent removes one inversion. -/
lemma card_inversions_adjSwap_mul_of_not {π : Equiv.Perm (Fin n)} {k : Fin (n - 1)}
    (h : ¬ IsLeftAscent π k) :
    (inversions (adjSwap k * π)).card + 1 = (inversions π).card := by
  rw [← card_inversions_adjSwap_mul (isLeftAscent_adjSwap_mul h), ← mul_assoc, adjSwap_mul_self,
    one_mul]

/-! ## Reduced words -/

/-- A crossing word has at least as many crossings as its permutation has inversions. -/
lemma card_inversions_wordPerm_le (w : List (Fin (n - 1))) :
    (inversions (wordPerm w)).card ≤ w.length := by
  induction w with
  | nil => simp
  | cons k w ih =>
    rw [wordPerm_cons, List.length_cons]
    by_cases h : IsLeftAscent (wordPerm w) k
    · rw [card_inversions_adjSwap_mul h]
      omega
    · have := card_inversions_adjSwap_mul_of_not h
      omega

/-- **Reduced words and inversions.** A crossing word is reduced if and only if its length is the
number of inversions of its permutation. -/
theorem isReducedWord_iff_card_inversions {w : List (Fin (n - 1))} :
    IsReducedWord w ↔ (inversions (wordPerm w)).card = w.length := by
  induction w with
  | nil => simp
  | cons k w ih =>
    rw [isReducedWord_cons, wordPerm_cons, List.length_cons, ih]
    by_cases h : IsLeftAscent (wordPerm w) k
    · rw [card_inversions_adjSwap_mul h]
      simp [h]
    · have := card_inversions_adjSwap_mul_of_not h
      have := card_inversions_wordPerm_le w
      simp only [h, and_false, false_iff]
      omega

/-- The permutation of the reversed word is the inverse permutation. -/
@[simp] lemma wordPerm_reverse (w : List (Fin (n - 1))) :
    wordPerm w.reverse = (wordPerm w)⁻¹ := by
  induction w with
  | nil => simp
  | cons k w ih => simp [ih]

/-- **The reverse of a reduced word is reduced.** -/
theorem IsReducedWord.reverse {w : List (Fin (n - 1))} (hw : IsReducedWord w) :
    IsReducedWord w.reverse := by
  rw [isReducedWord_iff_card_inversions] at hw ⊢
  rw [wordPerm_reverse, card_inversions_inv, hw, List.length_reverse]

lemma isReducedWord_reverse_iff {w : List (Fin (n - 1))} :
    IsReducedWord w.reverse ↔ IsReducedWord w :=
  ⟨fun h => by simpa using h.reverse, IsReducedWord.reverse⟩

/-- The bottom part of a reduced word is reduced. -/
lemma IsReducedWord.of_append_right {u u' : List (Fin (n - 1))} (h : IsReducedWord (u ++ u')) :
    IsReducedWord u' := by
  induction u with
  | nil => exact h
  | cons k u ih => exact ih h.1

/-- The top part of a reduced word is reduced. -/
lemma IsReducedWord.of_append_left {u u' : List (Fin (n - 1))} (h : IsReducedWord (u ++ u')) :
    IsReducedWord u := by
  rw [← isReducedWord_reverse_iff, List.reverse_append] at h
  exact isReducedWord_reverse_iff.mp h.of_append_right

/-- **A criterion for a concatenation to be reduced.** `u ++ u'` is reduced if and only if `u`
and `u'` are reduced and the inversions of the permutation of `u ++ u'` are as many as those of
the permutations of `u` and `u'` together. -/
theorem isReducedWord_append_iff {u u' : List (Fin (n - 1))} :
    IsReducedWord (u ++ u') ↔ IsReducedWord u ∧ IsReducedWord u' ∧
      (inversions (wordPerm u * wordPerm u')).card =
        (inversions (wordPerm u)).card + (inversions (wordPerm u')).card := by
  refine ⟨fun h => ⟨h.of_append_left, h.of_append_right, ?_⟩, fun ⟨hu, hu', h⟩ => ?_⟩
  · rw [isReducedWord_iff_card_inversions.mp h.of_append_left,
      isReducedWord_iff_card_inversions.mp h.of_append_right, ← List.length_append,
      ← wordPerm_append]
    exact isReducedWord_iff_card_inversions.mp h
  · rw [isReducedWord_iff_card_inversions, wordPerm_append, h, List.length_append,
      isReducedWord_iff_card_inversions.mp hu, isReducedWord_iff_card_inversions.mp hu']

/-! ## The reversed cycle word -/

section ReverseCycle

/-- The permutation of the reversed cycle word is the inverse of the cycle. -/
lemma wordPerm_reverse_cycleWord (s m : ℕ) :
    wordPerm (cycleWord s m : List (Fin (n - 1))).reverse = (cyclePerm s m)⁻¹ := by
  rw [wordPerm_reverse, wordPerm_cycleWord]

variable {s m p : Fin n}

/-- The reversed cycle word moves the position `s` to the position `m`. -/
lemma wordPerm_reverse_cycleWord_left (hsm : s ≤ m) :
    wordPerm (cycleWord s m).reverse s = m := by
  rw [wordPerm_reverse_cycleWord, cyclePerm_inv_apply_of_eq hsm m.isLt rfl]

/-- The reversed cycle word moves the positions `s + 1, …, m` one step to the left. -/
lemma val_wordPerm_reverse_cycleWord (hsp : s < p) (hpm : p ≤ m) :
    (wordPerm (cycleWord s m).reverse p).val + 1 = p.val := by
  rw [Fin.lt_def] at hsp
  rw [Fin.le_def] at hpm
  rw [wordPerm_reverse_cycleWord, val_cyclePerm_inv_apply_of_ne m.isLt (by omega) hpm,
    ite_eq_right (by omega)]
  omega

/-- The reversed cycle word fixes the positions to the right of `m`. -/
lemma wordPerm_reverse_cycleWord_of_lt (hmp : m < p) :
    wordPerm (cycleWord s m).reverse p = p := by
  rw [wordPerm_reverse_cycleWord, cyclePerm_inv_apply_of_gt hmp]

end ReverseCycle

/-! ## Crossable words -/

section Crossable

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-- **A reduced word is crossable if and only if its permutation inverts no two red strands.**
The crossings of a reduced word cross exactly the pairs of strands that its permutation inverts,
each once. -/
theorem isCrossable_iff_of_isReducedWord {X : KLRWObject P} {w : List (Fin (P.numStrands - 1))}
    (hw : IsReducedWord w) :
    X.IsCrossable w ↔ ∀ x ∈ inversions (wordPerm w),
      ¬ ((X.strandSeq x.1).color = .red ∧ (X.strandSeq x.2).color = .red) := by
  induction w with
  | nil => simp
  | cons k w ih =>
    rw [KLRWObject.isCrossable_cons, wordPerm_cons, inversions_adjSwap_mul hw.2,
      Finset.forall_mem_insert, ← ih hw.1]
    refine ⟨fun ⟨hc, hb⟩ => ⟨?_, hc⟩, fun ⟨hb, hc⟩ => ⟨hc, ?_⟩⟩ <;>
      simpa only [KLRWObject.BothRed, strandSeq_strandGenSeqEnd_map_cross hc,
        Function.comp_apply] using hb

/-- A reduced word whose permutation takes the strands of `X` to those of `Y` never crosses two red
strands, because these are in the same order in `X` and `Y`. -/
lemma KLRWObject.isCrossable_of_strandSeq_eq {X Y : KLRWObject P}
    {w : List (Fin (P.numStrands - 1))}
    (hw : IsReducedWord w) (h : Y.strandSeq = X.strandSeq ∘ ⇑(wordPerm w)⁻¹) :
    X.IsCrossable w := by
  rw [isCrossable_iff_of_isReducedWord hw]
  rintro ⟨p, q⟩ hx ⟨hp, hq⟩
  rw [mem_inversions] at hx
  have hY (r) : Y.strandSeq (wordPerm w r) = X.strandSeq r := by simp [h]
  have hp' := StrandData.eq_red_redIndex _ hp
  have hq' := StrandData.eq_red_redIndex _ hq
  exact (X.red_ordered hp' hq' hx.1).asymm
    (Y.red_ordered ((hY q).trans hq') ((hY p).trans hp') hx.2)

/-- Two reduced words with the same permutation are crossable together. -/
lemma isCrossable_iff_of_wordPerm_eq {X : KLRWObject P} {w v : List (Fin (P.numStrands - 1))}
    (hw : IsReducedWord w) (hv : IsReducedWord v) (h : wordPerm w = wordPerm v) :
    X.IsCrossable w ↔ X.IsCrossable v := by
  rw [isCrossable_iff_of_isReducedWord hw, isCrossable_iff_of_isReducedWord hv, h]

/-- The reverse of a reduced word that never crosses two red strands of `X` never crosses two
red strands of the object where it ends. -/
lemma isCrossable_reverse_of_isReducedWord {X : KLRWObject P} {u : List (Fin (P.numStrands - 1))}
    (hu : IsReducedWord u) (hc : X.IsCrossable u) :
    (strandGenSeqEnd X (u.map .cross)).IsCrossable u.reverse := by
  rw [isCrossable_iff_of_isReducedWord hu.reverse, wordPerm_reverse,
    strandSeq_strandGenSeqEnd_map_cross hc]
  intro x hx hred
  rw [mem_inversions] at hx
  refine (isCrossable_iff_of_isReducedWord hu).1 hc ((wordPerm u)⁻¹ x.2, (wordPerm u)⁻¹ x.1) ?_
    ⟨hred.2, hred.1⟩
  rw [mem_inversions]
  simpa using ⟨hx.2, hx.1⟩

/-- If `u` never crosses two red strands of `X`, its reverse never crosses two red strands of the
object where `u` ends. -/
lemma KLRWObject.IsCrossable.reverse {X : KLRWObject P} {u : List (Fin (P.numStrands - 1))}
    (hc : X.IsCrossable u) : (strandGenSeqEnd X (u.map .cross)).IsCrossable u.reverse := by
  induction u with
  | nil => trivial
  | cons k u ih =>
    rw [List.reverse_cons, isCrossable_append]
    exact ⟨⟨trivial, by simpa [bothRed_afterCross_iff] using hc.2⟩, by simpa using ih hc.1⟩

end Crossable

end KLRW
