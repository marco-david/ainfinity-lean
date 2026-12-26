/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ZeroParams.Cube

/-! # The cube of a state is rigid at parameters zero

The cube of a state `Y` (`KLRW/ZeroParams/Cube.lean`) is graded: the edge that returns the
strand `b` to its place has the degree of the crossings of `b` with the strands of its block to its
left. At parameters zero, the summands of the cube are rigid for its differential, over every
commutative ring and for every state `Y` (`KLRW.isRigid_cubeMatrix`). The proof is structural: the
morphisms from a vertex `Y_U` with `U ≠ ∅` to the cube form an exact complex, so homotopies can be
constructed degree by degree (`KLRW.isRigid_of_isExactBelow`).

Hence corrections of the cube over a polynomial ring of parameters are unique up to gauge
equivalence, to every order (`KLRW.exists_gauge_of_map_eq_cubeMatrix`). This replaces the
verification of rigidity for each state. The existence of corrections is not addressed.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {X Y : KLRWObject P}

/-! ## The degree of a permutation diagram -/

/-- The degree of a reduced word of crossings is the sum of the degrees of the crossings of the
pairs of strands that its permutation inverts. -/
lemma strandGenSeqDegree_map_cross_eq_sum {w : List (Fin (P.numStrands - 1))} (hw : IsReducedWord w)
    (hc : X.IsCrossable w) : strandGenSeqDegree X (w.map .cross) =
      ∑ x ∈ inversions (wordPerm w), crossDegree P (X.strandSeq x.1) (X.strandSeq x.2) := by
  induction w with
  | nil => simp
  | cons k w ih =>
    rw [List.map_cons, strandGenSeqDegree_cons, ih hw.1 hc.1, wordPerm_cons,
      inversions_adjSwap_mul hw.2, Finset.sum_insert (pair_notMem_inversions _ k),
      StrandGenOp.degree_cross, strandSeq_strandGenSeqEnd_map_cross hc.1]
    rfl

/-- A permutation diagram is homogeneous. -/
lemma permMorph_mem_grading {π : Equiv.Perm (Fin P.numStrands)} (h : X.KeepsRed π) :
    permMorph θ X π ∈ KLRWAlg.grading θ P
      (∑ x ∈ inversions π, crossDegree P (X.strandSeq x.1) (X.strandSeq x.2)) := by
  have hc := (isCrossable_iff_of_isReducedWord (X := X) (isReducedWord_normalWord π)).2
    (by rwa [wordPerm_normalWord])
  have h := strandGenSeqDegree_map_cross_eq_sum (isReducedWord_normalWord π) hc
  rw [wordPerm_normalWord] at h
  exact h ▸ KLRWAlg.wordMorph_mem_grading θ X _

/-! ## The grading shifts of the cube -/

/-- The degree of the crossings of the strand `b` with the strands of its block to its left. -/
def KLRWObject.returnDegree (Y : KLRWObject P) (b : Fin P.numStrands) : ℤ :=
  ∑ v with v < b ∧ Y.redBlock v = Y.redBlock b, crossDegree P (Y.strandSeq b) (Y.strandSeq v)

/-- The grading shift of the vertex `T` of the cube of `Y`: the degree of the crossings that return
all strands of `T` to their places in `Y`. -/
def KLRWObject.cubeShift (Y : KLRWObject P) (T : Finset Y.BlackPos) : ℤ :=
  ∑ b ∈ T, Y.returnDegree b.1

omit [DecidableRel Γ.Adj] in
/-- The strands that cross when `b` returns to its place. -/
lemma KLRWObject.inversions_movePerm_mul_inv {T : Finset (Fin P.numStrands)} {b : Fin P.numStrands}
    (hb : b ∉ T) : inversions (Y.movePerm T * (Y.movePerm (insert b T))⁻¹) =
      ({v | v < b ∧ Y.redBlock v = Y.redBlock b} : Finset _).image fun v =>
        (Y.movePerm (insert b T) b, Y.movePerm (insert b T) v) := by
  ext ⟨p, q⟩
  obtain ⟨u, rfl⟩ := (Y.movePerm (insert b T)).surjective p
  obtain ⟨v, rfl⟩ := (Y.movePerm (insert b T)).surjective q
  have h := movePerm_insert_lt_iff (Y := Y) (u := u) (v := v) hb
  simp only [mem_inversions, Finset.mem_image, Finset.mem_filter_univ, Prod.mk.injEq,
    EmbeddingLike.apply_eq_iff_eq]
  refine Iff.trans (by simp) (h.trans ⟨?_, ?_⟩)
  · rintro ⟨rfl, hv⟩
    exact ⟨v, hv, rfl, rfl⟩
  · rintro ⟨_, hv, rfl, rfl⟩
    exact ⟨rfl, hv⟩

/-- The edge that returns the strand `b` has the degree `KLRW.KLRWObject.returnDegree Y b`. -/
lemma cubeEdge_mem_grading {b : Y.BlackPos} {T : Finset Y.BlackPos} (hb : b ∉ T) :
    cubeEdge θ b T ∈ KLRWAlg.grading θ P (Y.returnDegree b.1) := by
  have h := permMorph_mem_grading (θ := θ) (KLRWObject.keepsRed_of_comp_eq
    ((KLRWObject.cubeObj_comp_cubePerm_mul T (Y.cubePerm (insert b T))⁻¹).trans
      (KLRWObject.strandSeq_cubeObj _).symm))
  rw [cubeEdge]
  convert h using 2
  rw [KLRWObject.cubePerm, KLRWObject.cubePerm, KLRWObject.blackSet_insert,
    KLRWObject.inversions_movePerm_mul_inv (KLRWObject.val_mem_blackSet.not.2 hb),
    Finset.sum_image fun v _ v' _ h => (Equiv.injective _) (congrArg Prod.snd h),
    ← KLRWObject.blackSet_insert, ← KLRWObject.cubePerm]
  simp only [strandSeq_cubeObj_cubePerm, KLRWObject.returnDegree]

/-- The degree of the edge from `T ∪ {b}` to `T` is the difference of the grading shifts. -/
lemma cubeEdge_mem_grading_cubeShift {b : Y.BlackPos} {T : Finset Y.BlackPos} (hb : b ∉ T) :
    cubeEdge θ b T ∈ KLRWAlg.grading θ P (Y.cubeShift (insert b T) - Y.cubeShift T) := by
  rw [KLRWObject.cubeShift, KLRWObject.cubeShift, Finset.sum_insert hb, add_sub_cancel_right]
  exact cubeEdge_mem_grading hb

/-- The matrix of the cube is a graded endomorphism of homological degree `-1`: it lowers the
homological degree by `1`, so it lies in `KLRW.gradedEnd` for the index `k = 1`. -/
lemma cubeMatrix_mem_gradedEnd : cubeMatrix θ Y ∈ gradedEnd (KLRWAlg.grading θ P)
    (fun T => idemMorph θ (Y.cubeObj T)) Finset.card Y.cubeShift 1 := by
  refine fun T U => ?_
  have hmem : cubeMatrix θ Y T U ∈ klrwHom θ (Y.cubeObj U) (Y.cubeObj T) :=
    cubeMatrix_apply_mem fun b _ hU => hU ▸ cubeEdge_mem_klrwHom b T
  exact ⟨cubeMatrix_apply_eq_zero, idemMorph_mul_of_mem _ hmem, mul_idemMorph_of_mem _ hmem,
    cubeMatrix_apply_mem fun b hb hU => hU ▸ cubeEdge_mem_grading_cubeShift hb⟩

/-- **The cube of a state is rigid at parameters zero.** For every state `Y`, over every commutative
ring, the first cohomology group of the graded endomorphisms of the cube of `Y` vanishes. -/
theorem isRigid_cubeMatrix (hθ : θ.IsZero) : IsRigid (KLRWAlg.grading θ P)
    (fun T => idemMorph θ (Y.cubeObj T)) Finset.card Y.cubeShift (cubeMatrix θ Y) :=
  isRigid_of_isExactBelow (fun _ => isIdempotentElem_idemMorph _)
    (fun _ => KLRWAlg.idemMorph_mem_grading θ _) cubeMatrix_mem_gradedEnd
    (cubeMatrix_mul_cubeMatrix hθ) fun _ hU =>
      isExactBelow_cubeMatrix hθ (Finset.card_ne_zero.1 hU)

open MvPolynomial in
/-- **The corrections of the cube are unique up to gauge equivalence**, to every order. Let the
parameters `θ` be polynomials without constant terms. If two graded differentials `D` and `D'` on
the summands of the cube of `Y` agree with the matrix of the cube at the origin, then for every `N`
there is a gauge transformation `1 + H` that carries `D` to `D'` modulo the `N`-th power of the
ideal of the variables, with `H = 0` at the origin. -/
theorem exists_gauge_of_map_eq_cubeMatrix {k σ : Type*} [CommRing k]
    {θ : KLRWParams (MvPolynomial σ k) Γ} (hθ : (θ.map constantCoeff).IsZero)
    {D D' : Matrix (Finset Y.BlackPos) (Finset Y.BlackPos) (KLRWAlg θ P)}
    (hD : D ∈ gradedEnd (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T)) Finset.card
      Y.cubeShift 1)
    (hD' : D' ∈ gradedEnd (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T)) Finset.card
      Y.cubeShift 1)
    (hDD : D * D = 0) (hDD' : D' * D' = 0)
    (h0 : D.map (KLRWAlg.baseChange constantCoeff θ) = cubeMatrix _ Y)
    (h0' : D'.map (KLRWAlg.baseChange constantCoeff θ) = cubeMatrix _ Y) (N : ℕ) :
    ∃ H ∈ gradedEnd (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T)) Finset.card
        Y.cubeShift 0,
      H.map (KLRWAlg.baseChange constantCoeff θ) = 0 ∧
      ∀ T U, (D' * (1 + H) - (1 + H) * D) T U ∈
        (idealOfVars σ k ^ N) • (⊤ : Submodule (MvPolynomial σ k) (KLRWAlg θ P)) :=
  exists_gauge_of_isRigid (fun _ => isIdempotentElem_idemMorph _)
    (fun _ => KLRWAlg.idemMorph_mem_grading θ _) hD hD' hDD hDD' (h0'.trans h0.symm)
    (by simpa [h0] using isRigid_cubeMatrix hθ) N

end KLRW
