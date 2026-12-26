/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Deformation.RigidOfExact
public import KLRW.Exactness.DiagonalCube
public import KLRW.ZeroParams.CanReturn

/-! # The cube of a state at parameters zero

The *cube* of a state `Y` has a vertex for every set `T` of black strands of `Y`: the state `Y_T` in
which the strands of `T` have moved to the left end of their blocks, in reversed order (so to the
left of the red strand of the block, if it has one; `KLRW.KLRWObject.cubeObj`). The edge from
`T ∪ {b}` to `T` is the diagram without dots that returns the strand `b` to its place
(`KLRW.cubeEdge`). With the Koszul signs, the edges form a matrix (`KLRW.cubeMatrix`) with entries
in the KLRW algebra `A`.

At parameters zero this is a differential on the right module `⊕_T e_{Y_T} A`, with the convention
of `KLRW/Deformation/GradedEnd.lean`: the component from `T ∪ {b}` to `T` is the multiplication by
an element of `e_{Y_T} A e_{Y_{T ∪ {b}}}` on the left. The differential of the left modules
`A e_{Y_T}` has the reflected entries (`KLRW.KLRWAlg.flip`), which multiply on the right.

The cube is not claimed to be a resolution. What holds is that for `U ≠ ∅` the maps of right modules
from `e_{Y_U} A` to it, that is, the elements of `e_{Y_T} A e_{Y_U}` for all `T`, form an exact
complex. Indeed, by the product formula for permutation diagrams, the edges are diagonal in the
bases of permutation diagrams, with entries zero and one that depend on the strand `b` but not on
`T` (`KLRW.cubeEdge_mul_permMorph`), and by the counting argument `KLRW.KLRWObject.exists_canReturn`
some entry is one. No assumption on the labels of `Y` is needed.

The cube of `KLRW/FreeStrand/Cube.lean` (`KLRW.KLRWObject.cubeStates`, `KLRW.HasCubeMaps`) is
described by its vertices and leading maps only. No theorem connects it, or the certificates, to
`KLRW.cubeMatrix`.

## Main statements

* `KLRW.cubeMatrix_mul_cubeMatrix`: the matrix of the cube squares to zero.
* `KLRW.isExactBelow_cubeMatrix`: the maps of right modules from `e_{Y_U} A` with `U ≠ ∅` to the
  cube form an exact complex.
-/

@[expose] public section

namespace KLRW

open MvPolynomial (koszulSign)

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ)

/-! ## The vertices and the edges -/

namespace KLRWObject

variable (Y : KLRWObject P)

/-- The positions of the black strands of `Y`. -/
def BlackPos : Type := {p : Fin P.numStrands // (Y.strandSeq p).color = .black}

instance : LinearOrder Y.BlackPos :=
  inferInstanceAs (LinearOrder {p : Fin P.numStrands // (Y.strandSeq p).color = .black})

instance : Fintype Y.BlackPos :=
  inferInstanceAs (Fintype {p : Fin P.numStrands // (Y.strandSeq p).color = .black})

variable {Y} in
/-- The position in `Y` of a black strand. -/
def BlackPos.toFin : Y.BlackPos ↪ Fin P.numStrands :=
  ⟨Subtype.val, Subtype.val_injective⟩

variable {Y} in
/-- The positions in `Y` of a set of black strands. -/
def blackSet (T : Finset Y.BlackPos) : Finset (Fin P.numStrands) :=
  T.map BlackPos.toFin

variable {Y} in
@[simp] lemma val_mem_blackSet {T : Finset Y.BlackPos} {b : Y.BlackPos} :
    b.1 ∈ blackSet T ↔ b ∈ T :=
  Finset.mem_map' _

variable {Y} in
lemma color_of_mem_blackSet {T : Finset Y.BlackPos} {p : Fin P.numStrands} (h : p ∈ blackSet T) :
    (Y.strandSeq p).color = .black := by
  obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 h
  exact p.2

variable {Y} in
lemma blackSet_insert (b : Y.BlackPos) (T : Finset Y.BlackPos) :
    blackSet (insert b T) = insert b.1 (blackSet T) :=
  Finset.map_insert BlackPos.toFin b T

/-- The permutation from `Y` to the vertex `T` of its cube: the strands of `T` move to the left end
of their blocks, in reversed order. -/
noncomputable def cubePerm (T : Finset Y.BlackPos) : Equiv.Perm (Fin P.numStrands) :=
  Y.movePerm (blackSet T)

/-- The state at the vertex `T` of the cube of `Y`. -/
noncomputable def cubeObj (T : Finset Y.BlackPos) : KLRWObject P :=
  permEnd Y (Y.cubePerm T)

variable {Y}

lemma strandSeq_cubeObj (T : Finset Y.BlackPos) :
    (Y.cubeObj T).strandSeq = Y.strandSeq ∘ ⇑(Y.cubePerm T)⁻¹ :=
  strandSeq_permEnd (keepsRed_movePerm fun _ => color_of_mem_blackSet)

lemma cubeObj_comp_cubePerm_mul (T : Finset Y.BlackPos) (ρ : Equiv.Perm (Fin P.numStrands)) :
    (Y.cubeObj T).strandSeq ∘ ⇑(Y.cubePerm T * ρ) = Y.strandSeq ∘ ρ := by
  ext p
  simp [strandSeq_cubeObj]

@[simp] lemma cubePerm_empty : Y.cubePerm ∅ = 1 :=
  Y.movePerm_empty

@[simp] lemma cubeObj_empty : Y.cubeObj ∅ = Y := by
  simp [cubeObj, permEnd]

end KLRWObject

variable {θ} {Y Z : KLRWObject P}

variable (θ) in
/-- The edge from the vertex `T ∪ {b}` to the vertex `T` of the cube of `Y`: the strand `b` returns
to its place in `Y`. -/
noncomputable def cubeEdge (b : Y.BlackPos) (T : Finset Y.BlackPos) : KLRWAlg θ P :=
  permMorph θ (Y.cubeObj (insert b T)) (Y.cubePerm T * (Y.cubePerm (insert b T))⁻¹)

lemma cubeEdge_mem_klrwHom (b : Y.BlackPos) (T : Finset Y.BlackPos) :
    cubeEdge θ b T ∈ klrwHom θ (Y.cubeObj (insert b T)) (Y.cubeObj T) := by
  have h : permEnd (Y.cubeObj (insert b T)) (Y.cubePerm T * (Y.cubePerm (insert b T))⁻¹) =
      Y.cubeObj T := permEnd_eq_of_comp_eq (by
    rw [KLRWObject.cubeObj_comp_cubePerm_mul, KLRWObject.strandSeq_cubeObj])
  exact h ▸ permMorph_mem_klrwHom

open Classical in
/-- **The edges are diagonal at parameters zero.** After a permutation diagram, the edge returns the
strand `b` if only orthogonal strands cross twice, and is zero otherwise. The condition does not
depend on `T`. -/
theorem cubeEdge_mul_permMorph (hθ : θ.IsZero) {ρ : Equiv.Perm (Fin P.numStrands)}
    (hρ : Y.strandSeq ∘ ρ = Z.strandSeq) {b : Y.BlackPos} {T : Finset Y.BlackPos} (hb : b ∉ T) :
    cubeEdge θ b T * permMorph θ Z (Y.cubePerm (insert b T) * ρ) =
      if Y.CanReturn ρ⁻¹ b.1 then permMorph θ Z (Y.cubePerm T * ρ) else 0 := by
  have hend : permEnd Z (Y.cubePerm (insert b T) * ρ) = Y.cubeObj (insert b T) :=
    permEnd_eq_of_comp_eq ((KLRWObject.cubeObj_comp_cubePerm_mul _ _).trans hρ)
  have h := permMorph_mul_permMorph (X := Z) hθ (Y.cubePerm T * (Y.cubePerm (insert b T))⁻¹)
    (Y.cubePerm (insert b T) * ρ)
  rw [hend, mul_assoc, inv_mul_cancel_left] at h
  refine h.trans (if_congr ?_ rfl rfl)
  rw [KLRWObject.cubePerm, KLRWObject.cubePerm, KLRWObject.blackSet_insert]
  exact KLRWObject.isReducedPair_movePerm_iff hρ (KLRWObject.val_mem_blackSet.not.2 hb)

/-- Two strands return in either order, and the result is one permutation diagram. -/
lemma cubeEdge_mul_cubeEdge (hθ : θ.IsZero) {b c : Y.BlackPos} {T : Finset Y.BlackPos}
    (hb : b ∉ T) :
    cubeEdge θ b T * cubeEdge θ c (insert b T) =
      permMorph θ (Y.cubeObj (insert c (insert b T)))
        (Y.cubePerm T * (Y.cubePerm (insert c (insert b T)))⁻¹) := by
  classical
  rw [cubeEdge.eq_def θ c, cubeEdge_mul_permMorph hθ (KLRWObject.strandSeq_cubeObj _).symm hb,
    ite_eq_left]
  intro v hv hblock
  rw [inv_inv]
  exact .inl ((KLRWObject.movePerm_lt_movePerm_iff hv).2 ⟨hblock, by
    simp [KLRWObject.blackSet_insert]⟩)

/-! ## The columns of the cube -/

/-- The permutations from `Z` to a permutation of `Y` correspond to the permutations from `Z` to
`Y`. -/
def permIndexEquiv (Z : KLRWObject P) {W : KLRWObject P} {σ : Equiv.Perm (Fin P.numStrands)}
    (h : W.strandSeq ∘ σ = Y.strandSeq) : permIndexSet Z Y ≃ permIndexSet Z W where
  toFun i := ⟨(i.1.1, σ * i.1.2), by rw [← i.2.1, ← h]; rfl, i.2.2⟩
  invFun i := ⟨(i.1.1, σ⁻¹ * i.1.2), by rw [← i.2.1, ← h]; ext p; simp, i.2.2⟩
  left_inv i := by simp
  right_inv i := by simp

lemma cubeObj_comp_cubePerm (T : Finset Y.BlackPos) :
    (Y.cubeObj T).strandSeq ∘ Y.cubePerm T = Y.strandSeq := by
  simpa using KLRWObject.cubeObj_comp_cubePerm_mul T 1

lemma strandSeq_cubeObj_cubePerm (T : Finset Y.BlackPos) (p : Fin P.numStrands) :
    (Y.cubeObj T).strandSeq (Y.cubePerm T p) = Y.strandSeq p :=
  congrFun (cubeObj_comp_cubePerm T) p

variable (θ Y Z) in
/-- The basis of the morphisms from `Z` to the vertex `T` of the cube of `Y`, indexed by the
permutations from `Z` to `Y`, for all vertices. -/
noncomputable def cubeBasis (T : Finset Y.BlackPos) :
    Module.Basis (permIndexSet Z Y) S (klrwHom θ Z (Y.cubeObj T)) :=
  (permBasis θ Z (Y.cubeObj T)).reindex (permIndexEquiv Z (cubeObj_comp_cubePerm T)).symm

lemma coe_cubeBasis (T : Finset Y.BlackPos) (i : permIndexSet Z Y) :
    (cubeBasis θ Y Z T i : KLRWAlg θ P) =
      permMorph θ Z (Y.cubePerm T * i.1.2) * wordMorph θ Z (dotsWord i.1.1) := by
  rw [cubeBasis, Module.Basis.reindex_apply, coe_permBasis]
  rfl

variable (θ Y Z) in
/-- The multiplication by an edge of the cube on the morphisms from `Z`. -/
noncomputable def cubeEdgeHom (b : Y.BlackPos) (T : Finset Y.BlackPos) :
    klrwHom θ Z (Y.cubeObj (insert b T)) →ₗ[S] klrwHom θ Z (Y.cubeObj T) :=
  (LinearMap.mulLeft S (cubeEdge θ b T)).restrict fun _ hx =>
    mul_mem_klrwHom hx (cubeEdge_mem_klrwHom b T)

@[simp] lemma coe_cubeEdgeHom (b : Y.BlackPos) (T : Finset Y.BlackPos)
    (x : klrwHom θ Z (Y.cubeObj (insert b T))) :
    (cubeEdgeHom θ Y Z b T x : KLRWAlg θ P) = cubeEdge θ b T * x :=
  rfl

open Classical in
/-- The edges of the cube are diagonal in the bases `KLRW.cubeBasis`. -/
lemma cubeEdgeHom_cubeBasis (hθ : θ.IsZero) {b : Y.BlackPos} {T : Finset Y.BlackPos} (hb : b ∉ T)
    (i : permIndexSet Z Y) :
    cubeEdgeHom θ Y Z b T (cubeBasis θ Y Z (insert b T) i) =
      if Y.CanReturn i.1.2⁻¹ b.1 then cubeBasis θ Y Z T i else 0 := by
  refine Subtype.ext ?_
  rw [apply_ite Subtype.val, coe_cubeEdgeHom, coe_cubeBasis, coe_cubeBasis, ← mul_assoc,
    cubeEdge_mul_permMorph hθ i.2.1 hb, ite_mul, zero_mul]
  rfl

/-- For every permutation from a vertex `U ≠ ∅` to `Y`, some black strand can return. -/
lemma exists_canReturn_of_permIndexSet {U : Finset Y.BlackPos} (hU : U.Nonempty)
    (i : permIndexSet (Y.cubeObj U) Y) : ∃ b : Y.BlackPos, Y.CanReturn i.1.2⁻¹ b.1 := by
  obtain ⟨b, hb, hr⟩ := KLRWObject.exists_canReturn (Y := Y)
    (fun _ => KLRWObject.color_of_mem_blackSet) (hU.map (f := KLRWObject.BlackPos.toFin))
    (funext (strandSeq_inv_apply_of_comp_eq i.2.1))
  exact ⟨⟨b, hb⟩, hr⟩

/-- **The columns of the cube are exact** at parameters zero: the elements of `e_{Y_T} A e_{Y_U}`,
for all `T`, form an exact complex if `U ≠ ∅`. -/
theorem exists_cubeDifferential_cubeEdgeHom_eq (hθ : θ.IsZero) {U : Finset Y.BlackPos}
    (hU : U.Nonempty) {ξ : ∀ T, klrwHom θ (Y.cubeObj U) (Y.cubeObj T)}
    (hξ : cubeDifferential (cubeEdgeHom θ Y (Y.cubeObj U)) ξ = 0) :
    ∃ η : ∀ T, klrwHom θ (Y.cubeObj U) (Y.cubeObj T),
      cubeDifferential (cubeEdgeHom θ Y (Y.cubeObj U)) η = ξ := by
  classical
  exact exists_cubeDifferential_eq_of_diagonal (cubeBasis θ Y (Y.cubeObj U))
    (ε := fun i b => Y.CanReturn i.1.2⁻¹ b.1) (fun b T hb => cubeEdgeHom_cubeBasis hθ hb)
    (exists_canReturn_of_permIndexSet hU) hξ

/-! ## The matrix of the cube -/

variable (θ Y) in
/-- The matrix of the differential of the cube of `Y`: the component from the vertex `T ∪ {b}` to
the vertex `T` is the edge `KLRW.cubeEdge θ b T` with the Koszul sign. -/
noncomputable def cubeMatrix : Matrix (Finset Y.BlackPos) (Finset Y.BlackPos) (KLRWAlg θ P) :=
  .of fun T U => ∑ b ∈ Tᶜ, if insert b T = U then koszulSign b T • cubeEdge θ b T else 0

/-- The entry of the matrix of the cube at an edge. -/
lemma cubeMatrix_apply_insert {b : Y.BlackPos} {T : Finset Y.BlackPos} (hb : b ∉ T) :
    cubeMatrix θ Y T (insert b T) = koszulSign b T • cubeEdge θ b T := by
  refine (Finset.sum_eq_single_of_mem b (Finset.mem_compl.2 hb) fun c hc hcb => ?_).trans
    (ite_eq_left rfl)
  exact ite_eq_right fun h => hcb ((Finset.insert_inj (Finset.mem_compl.1 hc)).1 h)

/-- An entry of the matrix of the cube lies in every submodule that contains the edge. -/
lemma cubeMatrix_apply_mem {N : Submodule S (KLRWAlg θ P)} {T U : Finset Y.BlackPos}
    (h : ∀ b ∉ T, insert b T = U → cubeEdge θ b T ∈ N) : cubeMatrix θ Y T U ∈ N :=
  sum_mem fun b hb => by
    split_ifs with hU
    exacts [zsmul_mem (h b (Finset.mem_compl.1 hb) hU) _, zero_mem _]

/-- The entries of the matrix of the cube lower the number of moved strands by one. -/
lemma cubeMatrix_apply_eq_zero {T U : Finset Y.BlackPos} (h : U.card ≠ T.card + 1) :
    cubeMatrix θ Y T U = 0 :=
  Finset.sum_eq_zero fun b hb => ite_eq_right fun hU : insert b T = U =>
    h (hU ▸ Finset.card_insert_of_notMem (Finset.mem_compl.1 hb))

/-- The product with the matrix of the cube is the total differential. -/
lemma sum_cubeMatrix_mul (ξ : Finset Y.BlackPos → KLRWAlg θ P) (T : Finset Y.BlackPos) :
    ∑ U, cubeMatrix θ Y T U * ξ U =
      ∑ b ∈ Tᶜ, koszulSign b T • (cubeEdge θ b T * ξ (insert b T)) := by
  simp only [cubeMatrix, Matrix.of_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [mul_assoc]

/-- The total differential of the morphisms from `Z` is the product with the matrix of the cube. -/
lemma coe_cubeDifferential_cubeEdgeHom (ξ : ∀ T, klrwHom θ Z (Y.cubeObj T))
    (T : Finset Y.BlackPos) : (cubeDifferential (cubeEdgeHom θ Y Z) ξ T : KLRWAlg θ P) =
      (cubeMatrix θ Y).mulVec (fun T => (ξ T : KLRWAlg θ P)) T := by
  refine Eq.trans ?_ (sum_cubeMatrix_mul _ T).symm
  simp [cubeDifferential]

/-- The matrix of the cube is a differential, at parameters zero. -/
theorem cubeMatrix_mul_cubeMatrix (hθ : θ.IsZero) : cubeMatrix θ Y * cubeMatrix θ Y = 0 := by
  ext T W
  rw [Matrix.mul_apply, sum_cubeMatrix_mul]
  simp only [cubeMatrix, Matrix.of_apply, Finset.mul_sum, Finset.smul_sum, Finset.compl_insert]
  refine Finset.sum_sum_erase_eq_zero_of_antisymm _ _ fun b hb c hc hbc => ?_
  rw [Finset.mem_compl] at hb hc
  rw [Finset.insert_comm]
  split_ifs
  · simp only [mul_smul_comm, smul_smul]
    rw [cubeEdge_mul_cubeEdge hθ hb, cubeEdge_mul_cubeEdge hθ hc, Finset.insert_comm,
      MvPolynomial.koszulSign_mul_koszulSign hb hc hbc, neg_smul]
  · simp

/-- **The column complexes of the cube are exact below every vertex `U ≠ ∅`**, at parameters zero:
the maps of right modules from `e_{Y_U} A` to the cube form a complex that is exact one degree below
`U`. -/
theorem isExactBelow_cubeMatrix (hθ : θ.IsZero) {U : Finset Y.BlackPos} (hU : U.Nonempty) :
    IsExactBelow (fun T => idemMorph θ (Y.cubeObj T)) Finset.card (cubeMatrix θ Y) U := by
  intro ξ hξ _ hD
  let ξ' (T) : klrwHom θ (Y.cubeObj U) (Y.cubeObj T) :=
    ⟨ξ T, (mem_klrwHom_iff _).2 (by rw [(hξ T).1, (hξ T).2])⟩
  obtain ⟨η, hη⟩ := exists_cubeDifferential_cubeEdgeHom_eq hθ hU (ξ := ξ') <| funext fun T =>
    Subtype.ext ((coe_cubeDifferential_cubeEdgeHom ξ' T).trans (congrFun hD T))
  exact ⟨fun T => η T, funext fun T => (coe_cubeDifferential_cubeEdgeHom η T).symm.trans
    (congrArg Subtype.val (congrFun hη T))⟩

end KLRW
