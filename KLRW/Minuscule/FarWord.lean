/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.Basic
public import KLRW.Basis.Basic
public import KLRW.Basis.ReducedWord
public import KLRW.Minuscule.Permutation
public import KLRW.BaseChange

/-! # Words of far crossings

A crossing is *far* if it crosses two black strands with distinct labels that are not adjacent
(`KLRW.KLRWObject.IsFarCross`). This file shows that a word of far crossings is determined, as an
element of the KLRW algebra, by the objects where it starts and ends, and that it is invertible.

## Main statements

* `KLRW.KLRWObject.isFarWord_append`, `KLRW.KLRWObject.IsFarWord.reverse`: concatenations and
  reverses of words of far crossings.
* `KLRW.KLRWObject.IsFarWord.exists_black_of_wordPerm_lt`: two strands whose order is reversed by a
  word of far crossings are far.
* `KLRW.KLRWObject.IsFarWord.wordPerm_eq`: two words of far crossings with the same endpoints
  have the same permutation.
* `KLRW.wordAction_map_cross_of_isFarWord`: in the polynomial representation, a word of far
  crossings permutes the variables by its permutation.
* `KLRW.wordMorph_map_cross_eq_of_isFarWord`: two words of far crossings with the same endpoints
  are equal in the KLRW algebra.
* `KLRW.wordMorph_reverse_mul_wordMorph_of_isFarWord`: the reverse of a word of far crossings is
  its inverse.

## Proof

A far crossing exchanges two different strands, so a word of far crossings never changes the
order of two equal strands. A permutation of the positions that keeps the order of equal strands
is determined by the sequences of strands at its two ends (`KLRW.perm_eq_of_comp_inv_eq`). Hence
two words of far crossings with the same endpoints have the same permutation, and so the same
operator in the polynomial representation, where a far crossing only swaps two variables.

Over a domain with nondegenerate parameters the polynomial representation is faithful
(`KLRW.polyRepHom_injOn_klrwHom`). This applies to the universal parameters over `ℤ[r, t, u]`,
and all parameters are specializations of the universal ones.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ)

/-! ## Concatenation, reversal and the permutation of a far word -/

namespace KLRWObject

variable {M : KLRWObject P}

/-- A concatenation of words is far if and only if its parts are. -/
lemma isFarWord_append (M : KLRWObject P) (w w' : List (Fin (P.numStrands - 1))) :
    M.IsFarWord (w ++ w') ↔
      M.IsFarWord w' ∧ (strandGenSeqEnd M (w'.map .cross)).IsFarWord w := by
  induction w with
  | nil => simp
  | cons k w ih =>
    rw [List.cons_append, isFarWord_cons, isFarWord_cons, ih, List.map_append,
      strandGenSeqEnd_append, and_assoc]

/-- The reverse of a word of far crossings leads back to the starting object. -/
lemma IsFarWord.strandGenSeqEnd_reverse {w : List (Fin (P.numStrands - 1))}
    (hw : M.IsFarWord w) :
    strandGenSeqEnd (strandGenSeqEnd M (w.map .cross)) (w.reverse.map .cross) = M := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    rw [List.reverse_cons, List.map_append, strandGenSeqEnd_append]
    simpa [afterCross_afterCross] using ih hw.1

/-- The reverse of a word of far crossings is a word of far crossings. -/
lemma IsFarWord.reverse {w : List (Fin (P.numStrands - 1))} (hw : M.IsFarWord w) :
    (strandGenSeqEnd M (w.map .cross)).IsFarWord w.reverse := by
  induction w with
  | nil => trivial
  | cons k w ih =>
    rw [List.reverse_cons, isFarWord_append]
    refine ⟨⟨trivial, hw.2.afterCross⟩, ?_⟩
    simpa [afterCross_afterCross] using ih hw.1

/-- A word of far crossings never crosses two red strands. -/
lemma IsFarWord.isCrossable {w : List (Fin (P.numStrands - 1))} (hw : M.IsFarWord w) :
    M.IsCrossable w := by
  induction w with
  | nil => trivial
  | cons k w ih => exact ⟨ih hw.1, hw.2.not_bothRed⟩

/-- A word of far crossings moves the strand at `p` to the position `wordPerm w p`. -/
lemma IsFarWord.strandSeq_wordPerm {X : KLRWObject P} {w : List (Fin (P.numStrands - 1))}
    (hw : X.IsFarWord w) (p : Fin P.numStrands) :
    (strandGenSeqEnd X (w.map .cross)).strandSeq (wordPerm w p) = X.strandSeq p := by
  simp [strandSeq_strandGenSeqEnd_map_cross hw.isCrossable]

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

/-- A word of far crossings keeps the order of any two equal strands. -/
lemma IsFarWord.wordPerm_lt {w : List (Fin (P.numStrands - 1))} (hw : M.IsFarWord w)
    {p q : Fin P.numStrands} (hpq : p < q) (h : M.strandSeq p = M.strandSeq q) :
    wordPerm w p < wordPerm w q := by
  by_contra hle
  obtain ⟨i, j, ⟨hp, hq⟩, hne, -⟩ := hw.exists_black_of_wordPerm_lt hpq
    ((not_lt.1 hle).lt_of_ne ((wordPerm w).injective.ne hpq.ne'))
  exact hne (StrandData.black.inj (hp.symm.trans (h.trans hq)))

/-- Two words of far crossings with the same endpoints have the same permutation. -/
theorem IsFarWord.wordPerm_eq {w w' : List (Fin (P.numStrands - 1))} (hw : M.IsFarWord w)
    (hw' : M.IsFarWord w')
    (h : strandGenSeqEnd M (w.map .cross) = strandGenSeqEnd M (w'.map .cross)) :
    wordPerm w = wordPerm w' := by
  refine perm_eq_of_comp_inv_eq (s := M.strandSeq) (fun _ _ => hw.wordPerm_lt)
    (fun _ _ => hw'.wordPerm_lt) ?_
  rw [← strandSeq_strandGenSeqEnd_map_cross hw.isCrossable, h,
    strandSeq_strandGenSeqEnd_map_cross hw'.isCrossable]

end KLRWObject

/-! ## Far words in the polynomial representation -/

section PolynomialRep

open MvPolynomial

variable {V : Type*} [LinearOrder V] [Fintype V] {Γ : SimpleGraph V}
variable {P : KLRWStructure Γ numRed} (θ : KLRWParams S Γ) {M : KLRWObject P}

/-- A far crossing acts in the polynomial representation by swapping two variables. -/
lemma opAction_cross_of_isFarCross {k : Fin (P.numStrands - 1)} (h : M.IsFarCross k) :
    opAction θ M (.cross k) = (rename (adjSwap k)).toLinearMap := by
  refine LinearMap.ext fun f => ?_
  rw [opAction_cross, crossOp_of_ne h.strandSeq_ne]
  obtain ⟨i, j, ⟨hi, hj⟩, -, hadj⟩ := h
  rw [hi, hj, crossFactor_black_black_of_not fun h => hadj h.1, one_mul]
  rfl

/-- A word of far crossings acts in the polynomial representation by permuting the variables by
its permutation. -/
lemma wordAction_map_cross_of_isFarWord {w : List (Fin (P.numStrands - 1))}
    (hw : M.IsFarWord w) :
    wordAction θ M (w.map .cross) = (rename (wordPerm w)).toLinearMap := by
  induction w with
  | nil => exact LinearMap.ext fun f => (rename_id_apply f).symm
  | cons k w ih =>
    rw [List.map_cons, wordAction_cons, ih hw.1, opAction_cross_of_isFarCross θ hw.2]
    exact LinearMap.ext fun f => rename_rename _ _ f

variable {θ} in
/-- With a linear order on the labels: over a domain with nondegenerate parameters, two words of
far crossings with the same endpoints are equal, because their operators are. -/
lemma wordMorph_map_cross_eq_of_isFarWord_of_linearOrder [IsDomain S] (hθ : θ.IsNondegenerate)
    {w w' : List (Fin (P.numStrands - 1))} (hw : M.IsFarWord w) (hw' : M.IsFarWord w')
    (h : strandGenSeqEnd M (w.map .cross) = strandGenSeqEnd M (w'.map .cross)) :
    wordMorph θ M (w.map .cross) = wordMorph θ M (w'.map .cross) := by
  refine polyRepHom_injOn_klrwHom hθ M _ (wordMorph_mem_klrwHom θ M _)
    (h ▸ wordMorph_mem_klrwHom θ M _) ?_
  rw [polyRepHom_wordMorph θ rfl, polyRepHom_wordMorph θ h.symm,
    wordAction_map_cross_of_isFarWord θ hw, wordAction_map_cross_of_isFarWord θ hw',
    hw.wordPerm_eq hw' h]

end PolynomialRep

/-! ## Far words in the KLRW algebra -/

variable {M : KLRWObject P}

/-- **Words of far crossings are determined by their endpoints.** Two words of far crossings
from `M` that lead to the same object are equal in the KLRW algebra, for every commutative ring
and all parameters. -/
theorem wordMorph_map_cross_eq_of_isFarWord {w w' : List (Fin (P.numStrands - 1))}
    (hw : M.IsFarWord w) (hw' : M.IsFarWord w')
    (h : strandGenSeqEnd M (w.map .cross) = strandGenSeqEnd M (w'.map .cross)) :
    wordMorph θ M (w.map .cross) = wordMorph θ M (w'.map .cross) := by
  obtain ⟨f, rfl⟩ := exists_map_univParams θ
  rw [← KLRWAlg.baseChange_wordMorph, ← KLRWAlg.baseChange_wordMorph]
  let := linearOrderOfFintype V
  exact congrArg _ (wordMorph_map_cross_eq_of_isFarWord_of_linearOrder
    (univParams_isNondegenerate Γ ℤ) hw hw' h)

/-- A word of far crossings is invertible: its reverse is its inverse. -/
theorem wordMorph_reverse_mul_wordMorph_of_isFarWord {w : List (Fin (P.numStrands - 1))}
    (hw : M.IsFarWord w) :
    wordMorph θ (strandGenSeqEnd M (w.map .cross)) (w.reverse.map .cross) *
      wordMorph θ M (w.map .cross) = idemMorph θ M := by
  rw [wordMorph_mul_wordMorph θ M _ rfl, ← List.map_append, ← wordMorph_nil]
  refine wordMorph_map_cross_eq_of_isFarWord θ (w' := [])
    ((M.isFarWord_append _ _).2 ⟨hw, hw.reverse⟩) trivial ?_
  rw [List.map_append, strandGenSeqEnd_append, hw.strandGenSeqEnd_reverse]
  rfl

end KLRW
