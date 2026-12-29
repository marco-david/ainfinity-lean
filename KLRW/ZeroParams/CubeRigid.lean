/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Deformation.Polynomial
public import KLRW.Grading.PermDiagram
public import KLRW.ZeroParams.Cube

/-! # The cube of a state is rigid at parameters zero

The cube of a state `Y` (`KLRW/ZeroParams/Cube.lean`) is graded: the edge that returns the
strand `b` to its place has the degree of the crossings of `b` with the strands of its block to its
left. At parameters zero, the summands of the cube are rigid for its differential, over every
commutative ring and for every state `Y` (`KLRW.isRigid_cubeMatrix`). For `U ≠ ∅` the maps
of right modules from `e_{Y_U} A` to the cube form an exact complex, so homotopies can be
constructed degree by degree (`KLRW.isRigid_of_isExactBelow`).

Hence corrections of the cube over a polynomial ring of parameters are unique up to gauge
equivalence, modulo every power of the ideal of the variables
(`KLRW.exists_gauge_of_map_eq_cubeMatrix`). The existence of corrections is in
`KLRW/ZeroParams/CubeDeformation.lean`. The envelope certificates of `KLRW/Certificate/` are not
covered: no theorem identifies them with this cube or with its reflection.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {Y : KLRWObject P}

/-! ## The grading shifts of the cube -/

/-- The degree of the crossings of the strand `b` with the strands of its block to its left. -/
def KLRWObject.returnDegree (Y : KLRWObject P) (b : Fin P.numStrands) : ℤ :=
  ∑ v with v < b ∧ Y.redBlock v = Y.redBlock b, crossDegree P (Y.strandSeq b) (Y.strandSeq v)

/-- The grading shift of the vertex `T` of the cube of `Y`: the degree of the crossings that return
all strands of `T` to their places in `Y`. -/
def KLRWObject.cubeShift (Y : KLRWObject P) (T : Finset Y.BlackPos) : ℤ :=
  ∑ b ∈ T, Y.returnDegree b.1

/-- The edge that returns the strand `b` has the degree `KLRW.KLRWObject.returnDegree Y b`. -/
lemma cubeEdge_mem_grading {b : Y.BlackPos} {T : Finset Y.BlackPos} (hb : b ∉ T) :
    cubeEdge θ b T ∈ KLRWAlg.grading θ P (Y.returnDegree b.1) := by
  have h := permMorph_mem_grading (θ := θ) (X := Y.cubeObj (insert b T))
    (Y.cubePerm T * (Y.cubePerm (insert b T))⁻¹)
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
ring, the first cohomology group of the graded endomorphisms of the right module `⊕_T e_{Y_T} A`,
with the differential of the cube of `Y`, vanishes. -/
theorem isRigid_cubeMatrix (hθ : θ.IsZero) : IsRigid (KLRWAlg.grading θ P)
    (fun T => idemMorph θ (Y.cubeObj T)) Finset.card Y.cubeShift (cubeMatrix θ Y) :=
  isRigid_of_isExactBelow (fun _ => isIdempotentElem_idemMorph _)
    (fun _ => KLRWAlg.idemMorph_mem_grading θ _) cubeMatrix_mem_gradedEnd
    (cubeMatrix_mul_cubeMatrix hθ) fun _ hU =>
      isExactBelow_cubeMatrix hθ (Finset.card_ne_zero.1 hU)

open MvPolynomial in
/-- **The corrections of the cube are unique up to gauge equivalence**, modulo every power of the
ideal of the variables. Let the parameters `θ` be polynomials without constant terms. If two graded
differentials `D` and `D'` on the summands of the cube of `Y` agree with the matrix of the cube at
the origin, then for every `N` there is a gauge transformation `1 + H` that carries `D` to `D'`
modulo the `N`-th power of the ideal of the variables, with `H = 0` at the origin. -/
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
