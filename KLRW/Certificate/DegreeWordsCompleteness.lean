/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Algebra
public import KLRW.Certificate.DegreeWords
public import KLRW.ForMathlib.GradedBasis
public import KLRW.ForMathlib.List
public import KLRW.Straightening.Completeness
public import KLRW.Straightening.Grading

/-! # The enumeration of the words of a given degree is complete

The list `KLRW.Certificate.degreeWords` contains every element of degree `d` of the basis
`KLRW.Straightening.normalFormBasis` of the morphisms between two states, so its words span the
morphisms of degree `d`.

## Main statements

* `normalFormGens_mem_degreeWords`: **the enumeration is complete**. Every element of degree `d` of
  `KLRW.Straightening.normalFormBasis` is a word of `degreeWords`.
* `mem_span_degreeWords`: so the morphisms of degree `d` are spanned by the words of
  `degreeWords`.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening KLRWAlg

/-! ## The enumeration of the words of a given degree -/

/-- The list that repeats each entry `p` of `ps` exactly `f p` times is one of the lists of
`dotLists`. -/
lemma flatMap_replicate_mem_dotLists (f : ℕ → ℕ) : ∀ ps : List ℕ,
    (ps.flatMap fun p => List.replicate (f p) p) ∈
      dotLists ps (ps.flatMap fun p => List.replicate (f p) p).length
  | [] => List.mem_singleton_self _
  | p :: ps => by
    simp only [dotLists, List.flatMap_cons, List.length_append, List.length_replicate,
      List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨f p, by omega, _, ?_, rfl⟩
    rw [Nat.add_sub_cancel_left]
    exact flatMap_replicate_mem_dotLists f ps

section Words

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {P : KLRWStructure Γ numRed}

omit [Fintype V] in
/-- The degree of a word of crossings after dots. -/
lemma gensDegree_map_cross_append_map_dot [DecidableRel Γ.Adj] (st : List (StrandData V numRed))
    (u ds : List ℕ) : gensDegree P st (u.map .cross ++ ds.map .dot) =
      gensDegree P st (u.map .cross) + 2 * ds.length := by
  induction u with
  | nil =>
    induction ds with
    | nil => rfl
    | cons p ds ih =>
      simp only [List.map_nil, List.nil_append, gensDegree, List.map_cons, RawGen.degree,
        List.length_cons] at ih ⊢
      rw [ih]
      push_cast
      ring
  | cons k u ih =>
    simp only [List.map_cons, List.cons_append, gensDegree, ih, endState_append,
      endState_map_dot]
    ring

/-- The word of an element of `normalFormBasis θ X Y` goes from `X` to `Y`. -/
lemma isFromTo_normalFormGens {S : Type*} [CommRing S] (X Y : KLRWObject P)
    (i : normalIndexSet Y X) : RawElt.isFromTo X.toList Y.toList
      [((1 : S), ⟨X.toList, normalFormGens i.1⟩)] = true := by
  have h := strandGenSeqEnd_normalWord_wordPerm_reverse Y X i.2.1 i.2.2.1 i.2.2.2.1
  rw [wordPerm_reverse] at h
  refine RawElt.isFromTo_singleton.2 ⟨rfl, (runGens_toList_eq_some_iff _ _ _).2 ⟨_,
    toOps?_append_of_eq (toOps?_map_cross _) (toOps?_map_dot _), ?_⟩⟩
  rw [strandGenSeqEnd_append, strandGenSeqEnd_map_dot, h.2]

variable (X Y : KLRWObject P)

/-- The crossings of an element of `normalFormBasis` are a word of `basisWords`. -/
lemma map_val_normalWord_inv_mem_basisWords
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))} (hi : i ∈ normalIndexSet Y X) :
    (normalWord (wordPerm i.2)⁻¹).map (·.val) ∈ basisWords X.toList Y.toList := by
  have h := strandGenSeqEnd_normalWord_wordPerm_reverse Y X hi.1 hi.2.1 hi.2.2.1
  rw [wordPerm_reverse] at h
  exact (mem_basisWords_toList_iff X Y _).2 ⟨_, rfl, isNormalWord_normalWord _, h⟩

/-- An index of the basis has no dots at the red positions. -/
lemma dots_eq_zero_of_isRedAt {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))}
    (hi : i ∈ normalIndexSet Y X) {p : ℕ} (hp : p ∈ (List.range P.numStrands).reverse)
    (hr : (!isRedAt X.toList p) = false) :
    (if h : p < P.numStrands then i.1 ⟨p, h⟩ else 0) = 0 := by
  have hlt : p < P.numStrands := by simpa using hp
  simp only [Bool.not_eq_false', isRedAt_toList _ _ hlt, decide_eq_true_eq] at hr
  simpa [hlt] using hi.2.2.2 ⟨p, hlt⟩ hr

/-- The dots of an element of `normalFormBasis` are one of the lists of `dotLists`. -/
lemma map_val_dots_mem_dotLists {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))}
    (hi : i ∈ normalIndexSet Y X) {ds : List ℕ}
    (hds : ds = (((List.finRange P.numStrands).flatMap fun p =>
      List.replicate (i.1 p) p).reverse).map (·.val)) :
    ds ∈ dotLists (blackPositions X.toList).reverse ds.length := by
  let f : ℕ → ℕ := fun p => if h : p < P.numStrands then i.1 ⟨p, h⟩ else 0
  suffices he : ds = (blackPositions X.toList).reverse.flatMap fun p => List.replicate (f p) p by
    rw [he]
    exact flatMap_replicate_mem_dotLists f _
  rw [blackPositions, ← List.filter_reverse, KLRWObject.length_toList,
    List.flatMap_replicate_filter (f := f) fun p hp hr => dots_eq_zero_of_isRedAt X Y hi hp hr, hds,
    ← List.map_coe_finRange_eq_range, List.reverse_flatMap, List.map_flatMap,
    ← List.map_reverse, List.flatMap_map]
  simp [f]

/-- **The enumeration of the words of a given degree is complete.** Every element of
`normalFormBasis` is one of the words of its degree in `degreeWords`. -/
theorem normalFormGens_mem_degreeWords [DecidableRel Γ.Adj]
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))} (hi : i ∈ normalIndexSet Y X) :
    normalFormGens i ∈
      degreeWords P X.toList Y.toList (gensDegree P X.toList (normalFormGens i)) := by
  refine List.mem_flatMap.2 ⟨_, map_val_normalWord_inv_mem_basisWords X Y hi, ?_⟩
  rw [normalFormGens, gensDegree_map_cross_append_map_dot, add_sub_cancel_left]
  dsimp only
  rw [ite_eq_left ⟨by positivity, by omega⟩, Int.mul_ediv_cancel_left _ two_ne_zero,
    Int.toNat_natCast]
  exact List.mem_map_of_mem (map_val_dots_mem_dotLists X Y hi rfl)

/-- An element of `normalFormBasis` is homogeneous, of the degree of its word. -/
lemma coe_normalFormBasis_mem_grading [DecidableRel Γ.Adj] {S : Type*} [CommRing S]
    (θ : KLRWParams S Γ) (i : normalIndexSet Y X) :
    (normalFormBasis θ X Y i : KLRWAlg θ P) ∈
      grading θ P (gensDegree P X.toList (normalFormGens i.1)) := by
  rw [← interp_normalFormGens]
  exact RawWord.interp_mem_grading θ ⟨X.toList, normalFormGens i.1⟩

/-- **The morphisms of degree `d` are spanned by the words of `degreeWords`.** -/
theorem mem_span_degreeWords [DecidableRel Γ.Adj] {S : Type*} [CommRing S] {θ : KLRWParams S Γ}
    {x : KLRWAlg θ P} (hx : x ∈ klrwHom θ X Y) {d : ℤ} (hd : x ∈ grading θ P d) :
    x ∈ Submodule.span S ((fun i : normalIndexSet Y X => (normalFormBasis θ X Y i : KLRWAlg θ P)) ''
      {i | normalFormGens i.1 ∈ degreeWords P X.toList Y.toList d}) := by
  refine Submodule.span_mono (Set.image_mono fun i hi => ?_)
    (Submodule.mem_span_of_mem_graded (grading θ P) (coe_normalFormBasis_mem_grading X Y θ) hd
      ((normalFormBasis θ X Y).coe_mem_span_range ⟨x, hx⟩))
  rw [Set.mem_ofPred_eq] at hi ⊢
  rw [← hi]
  exact normalFormGens_mem_degreeWords X Y i.2

end Words

end KLRW.Certificate
