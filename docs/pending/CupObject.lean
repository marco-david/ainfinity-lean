/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.CupModule
public import KLRW.Minuscule.Check
public import KLRW.Minuscule.Rank

/-! # Cup objects are minuscule states

**Not part of the build.** This file imports `KLRW.CupModule`, which is on the branch `L_lambda`
and not in `master`. When that branch is merged, move this file to
`KLRW/Minuscule/CupObject.lean` and add it to `KLRW.lean` (`docs/plan-type-e.md`, §8.6). It was
last checked on a merge of `L_lambda` into the branch of this work; nothing checks it since.

A cup object of a dominant weight `λ` (`KLRW.IsCupObject` in `KLRW/CupModule.lean`) is an object
with two red strands at its ends whose black strands spell a complete minuscule word for `λ`. A
minuscule state (`KLRW.KLRWObject.IsMinuscule` in `KLRW/Minuscule/Basic.lean`) is an object whose
first strand is red, whose red strands are at its two ends, and in which every black strand pairs
to `1` with the weight of the strands before it. This file compares the two notions.

## Main statements

* `KLRW.KLRWObject.exists_eq_ofWord_of_not_isViolated`: an object with two red strands that is
  not violated is the object `∪_w` of a word `w`.
* `KLRW.KLRWObject.isMinuscule_iff_isMinusculeWord`: an object with two red strands is a
  minuscule state if and only if it is not violated and its black word is a minuscule word for
  the label of its first red strand.
* `KLRW.IsCupObject.isMinuscule`: every cup object is a minuscule state.
* `KLRW.IsCupObject.weight_eq_zero`: the structure of a cup object of a minuscule weight `λ`,
  with the red strands `λ` and `λ*`, has weight zero.
* `KLRW.isCupObject_iff_isMinuscule`: in a structure of weight zero with two red strands, the
  cup objects of the label of the first red strand are exactly the minuscule states.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {P : KLRWStructure Γ 2} {X : KLRWObject P} {lam : DominantWeight Γ}

/-! ### Minuscule words by position -/

/-- A word is minuscule for `μ` if and only if each letter `i` is read at a weight with `i`-th
Dynkin label `1`: the weight reached from `μ` along the letters before it. -/
lemma isMinusculeWord_iff_forall_getElem {μ : WeightSpan Γ ℤ} {w : List V} :
    IsMinusculeWord μ w ↔ ∀ k (hk : k < w.length), μ.lowerAlong (w.take k) w[k] = 1 := by
  induction w generalizing μ with
  | nil => simp
  | cons i w ih =>
    rw [isMinusculeWord_cons, ih]
    refine ⟨fun h k hk => ?_, fun h => ⟨?_, fun k hk => ?_⟩⟩
    · cases k with
      | zero => simpa using h.1
      | succ k => simpa using h.2 k (by simpa using hk)
    · simpa using h 0 (Nat.succ_pos _)
    · simpa using h (k + 1) (Nat.succ_lt_succ hk)

/-! ### The weight of a structure with two red strands -/

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- The content of a word with coefficients in `ℕ`, viewed in the root lattice, is its content
with coefficients in `ℤ`. -/
@[simp] lemma toInt_wordContent (w : List V) :
    ((wordContent Γ w : RootSpan Γ ℕ) : RootSpan Γ ℤ) = wordContent Γ w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [wordContent_cons, wordContent_cons, BasisSpan.toInt_add, ih]
    congr 1
    ext j
    simp [BasisSpan.toInt_apply, BasisSpan.single_apply]

/-- With two red strands, the weight of the structure is the weight reached from the first red
label along the black word of an object, plus the second red label. -/
lemma KLRWObject.weight_eq_lowerAlong_blackWord_add (X : KLRWObject P) :
    P.weight = (P.redStrands 0 : WeightSpan Γ ℤ).lowerAlong (blackWord X.strandSeq) +
      (P.redStrands 1 : WeightSpan Γ ℤ) := by
  rw [KLRWStructure.weight, weightOf, ← X.content_eq, content_eq_wordContent_blackWord,
    toInt_wordContent, Fin.sum_univ_two, BasisSpan.lowerAlong, sub_add_eq_add_sub]

namespace KLRWObject

/-! ### Objects that are not violated -/

omit [DecidableRel Γ.Adj] in
/-- If an object with two red strands is not violated, then its first strand is the red strand
`0` and its last strand is the red strand `1`. -/
lemma strandSeq_ends_of_not_isViolated (hX : ¬ IsViolated X) :
    X.strandSeq ⟨0, by simp⟩ = .red 0 ∧
      X.strandSeq ⟨P.blackStrands.height + 1, by simp⟩ = .red 1 := by
  rw [IsViolated, not_or] at hX
  rcases h0 : X.strandSeq ⟨0, by simp⟩ with i | m
  · exact absurd ⟨by simp, by rw [h0]; rfl⟩ hX.2
  rcases h1 : X.strandSeq ⟨P.blackStrands.height + 1, by simp⟩ with i | m'
  · exact absurd ⟨by simp, (congrArg StrandData.color h1 :)⟩ hX.1
  have hlt := X.red_ordered h0 h1 (by simp [Fin.lt_def])
  rw [StrandData.red.injEq, StrandData.red.injEq]
  omega

omit [DecidableRel Γ.Adj] in
/-- If an object with two red strands is not violated, then the strands between its two ends are
black. -/
lemma exists_strandSeq_eq_black_of_not_isViolated (hX : ¬ IsViolated X)
    (k : Fin P.blackStrands.height) : ∃ i, X.strandSeq ⟨k + 1, by simp⟩ = .black i := by
  obtain ⟨h0, h1⟩ := strandSeq_ends_of_not_isViolated hX
  rcases h : X.strandSeq ⟨k + 1, by simp⟩ with i | m
  · exact ⟨i, rfl⟩
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · exact absurd (X.eq_of_strandSeq_eq_red h h0) (by simp)
    · exact absurd (X.eq_of_strandSeq_eq_red h h1) (by simp [k.isLt.ne])

omit [DecidableRel Γ.Adj] in
/-- An object with two red strands that is not violated is the object `∪_w` of a word `w`. -/
lemma exists_eq_ofWord_of_not_isViolated (hX : ¬ IsViolated X) :
    ∃ (w : List V) (hw : wordContent Γ w = P.blackStrands), X = ofWord w hw := by
  obtain ⟨h0, h1⟩ := strandSeq_ends_of_not_isViolated hX
  choose f hf using exists_strandSeq_eq_black_of_not_isViolated hX
  have hlen : P.numStrands = (cupStrands (List.ofFn f)).length := by simp
  have hs : X.strandSeq = fun p => (cupStrands (List.ofFn f))[p.val]'(hlen ▸ p.isLt) := by
    ext1 ⟨p, hp⟩
    rcases p with _ | p
    · exact h0
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_of_succ_lt_succ hp) with h | rfl
      · simpa [cupStrands, List.getElem_append, h] using hf ⟨p, h⟩
      · simpa [cupStrands] using h1
  refine ⟨List.ofFn f, .trans ?_ X.content_eq, KLRWObject.ext hs⟩
  rw [content_eq_wordContent_blackWord, hs, blackWord_cupStrands _ hlen]

/-! ### The pairings of the object of a word -/

section OfWord

variable {w : List V} (hw : wordContent Γ w = P.blackStrands)

omit [DecidableRel Γ.Adj] in
/-- The strand of `∪_w` after the first `k + 1` strands is black, with label the letter `k` of
`w`. -/
lemma strandSeq_ofWord_succ {k : ℕ} (hk : k < w.length) (hp : k + 1 < P.numStrands) :
    (ofWord w hw).strandSeq ⟨k + 1, hp⟩ = .black w[k] := by
  simp [ofWord, cupStrands, hk]

/-- The pairing of the simple coroots with the weight to the left of a strand of `∪_w` other than
the first is the weight reached from the first red label along the letters before the strand. -/
lemma pairingBefore_ofWord_succ {k : ℕ} (hk : k ≤ w.length) (hp : k + 1 < P.numStrands)
    (j : V) : (ofWord w hw).pairingBefore ⟨k + 1, hp⟩ j =
      (P.redStrands 0 : WeightSpan Γ ℤ).lowerAlong (w.take k) j := by
  induction k with
  | zero =>
    rw [pairingBefore_succ, pairingBefore_of_val_eq_zero _ rfl, zero_add, List.take_zero,
      BasisSpan.lowerAlong_nil]
    rfl
  | succ k ih =>
    rw [pairingBefore_succ, ih (by omega), strandSeq_ofWord_succ hw hk, StrandData.pairing_black,
      List.take_add_one, List.getElem?_eq_getElem hk, BasisSpan.lowerAlong_append]
    simp only [Option.toList_some, BasisSpan.lowerAlong_cons, BasisSpan.lowerAlong_nil,
      BasisSpan.sub_apply, BasisSpan.toWeight_simpleRoot_apply, eq_comm (a := j), Γ.adj_comm j]
    split_ifs <;> rfl

omit [DecidableRel Γ.Adj] in
/-- The red strands of `∪_w` are its first and its last strand. -/
lemma color_strandSeq_ofWord_eq_red_iff (p : Fin P.numStrands) :
    ((ofWord w hw).strandSeq p).color = .red ↔ p.val = 0 ∨ p.val + 1 = P.numStrands := by
  have hlen := (numStrands_eq_length_cupStrands hw).trans (length_cupStrands w)
  obtain ⟨_ | k, hp⟩ := p
  · simp [ofWord, cupStrands]
  · rcases Nat.lt_or_ge k w.length with hk | hk
    · rw [strandSeq_ofWord_succ hw hk]
      simp only [StrandData.color_black, reduceCtorEq, false_iff, false_or]
      omega
    · obtain rfl : k = w.length := by omega
      simp [ofWord, cupStrands, hlen]

/-- The object `∪_w` is a minuscule state if and only if `w` is a minuscule word for the label of
the first red strand. -/
lemma isMinuscule_ofWord_iff : (ofWord w hw).IsMinuscule ↔
    IsMinusculeWord (P.redStrands 0 : WeightSpan Γ ℤ) w := by
  have hlen := (numStrands_eq_length_cupStrands hw).trans (length_cupStrands w)
  rw [isMinusculeWord_iff_forall_getElem]
  refine ⟨fun h k hk => ?_, fun h => ⟨fun p hp =>
    (color_strandSeq_ofWord_eq_red_iff hw p).2 (.inl hp),
    fun p => (color_strandSeq_ofWord_eq_red_iff hw p).1, ?_⟩⟩
  · rw [← pairingBefore_ofWord_succ hw hk.le (by omega)]
    exact h.pairingBefore_eq_one _ _ (strandSeq_ofWord_succ hw hk _)
  · rintro ⟨_ | k, hp⟩ i hi
    · exact absurd hi (by simp [ofWord, cupStrands])
    · have hk : k < w.length := by
        by_contra hk
        have := (color_strandSeq_ofWord_eq_red_iff hw ⟨k + 1, hp⟩).2
          (.inr (by simp only; omega))
        simp [hi] at this
      rw [strandSeq_ofWord_succ hw hk, StrandData.black.injEq] at hi
      rw [pairingBefore_ofWord_succ hw hk.le, ← hi, h k hk]

end OfWord

end KLRWObject

/-! ### Cup objects and minuscule states -/

/-- An object with two red strands is a minuscule state if and only if it is not violated and
its black word is a minuscule word for the label of its first red strand. -/
theorem KLRWObject.isMinuscule_iff_isMinusculeWord (X : KLRWObject P) :
    X.IsMinuscule ↔ ¬ IsViolated X ∧
      IsMinusculeWord ((P.redStrands 0 : DominantWeight Γ) : WeightSpan Γ ℤ)
        (blackWord X.strandSeq) := by
  have hv' (h : X.IsMinuscule) := h.not_isViolated (h.not_isRightViolated (by decide))
  refine ⟨fun h => ⟨hv' h, ?_⟩, fun ⟨hv, h⟩ => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := exists_eq_ofWord_of_not_isViolated (hv' h)
    rwa [blackWord_ofWord, ← isMinuscule_ofWord_iff hw]
  · obtain ⟨w, hw, rfl⟩ := exists_eq_ofWord_of_not_isViolated hv
    rwa [blackWord_ofWord, ← isMinuscule_ofWord_iff hw] at h

/-- **Every cup object is a minuscule state.** -/
theorem IsCupObject.isMinuscule (hP : P.redStrands 0 = lam) (hX : IsCupObject lam X) :
    X.IsMinuscule := by
  subst hP
  exact X.isMinuscule_iff_isMinusculeWord.2 ⟨hX.1, hX.2.isMinusculeWord⟩

variable [LinearOrder V] in
/-- The structure of a cup object of a minuscule dominant weight `λ`, with the red strands `λ`
and `λ*`, has weight zero. -/
theorem IsCupObject.weight_eq_zero (hΓ : Γ.cartanMatrix.det ≠ 0)
    (hlam : IsMinuscule (lam : WeightSpan Γ ℤ)) (hP : P.redStrands = ![lam, lam.dual])
    (hX : IsCupObject lam X) : P.weight = 0 := by
  rw [X.weight_eq_lowerAlong_blackWord_add, hP, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, BasisSpan.toInt_dual hΓ hlam hX.2, add_neg_cancel]

/-- In a structure of weight zero with two red strands, the cup objects of the label of the
first red strand are exactly the minuscule states. -/
theorem isCupObject_iff_isMinuscule (hP : P.redStrands 0 = lam) (hw : P.weight = 0) :
    IsCupObject lam X ↔ X.IsMinuscule := by
  refine ⟨fun hX => hX.isMinuscule hP, fun hX => ?_⟩
  subst hP
  obtain ⟨hv, hword⟩ := X.isMinuscule_iff_isMinusculeWord.1 hX
  refine ⟨hv, hword, fun i hi => ?_⟩
  have h := DFunLike.congr_fun X.weight_eq_lowerAlong_blackWord_add i
  rw [hw, BasisSpan.add_apply, hi, BasisSpan.toInt_apply, BasisSpan.zero_apply] at h
  omega

end KLRW
