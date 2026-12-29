/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Deformation.Existence
public import KLRW.Grading.TotalPermDiagram
public import KLRW.ZeroParams.CubeRigid

/-! # The corrected differential of the cube of a state exists and is unique

At parameters zero, the cube of a state `Y` (`KLRW/ZeroParams/Cube.lean`) is a differential on the
right module `⊕_T e_{Y_T} A`. For other parameters its square is in general not zero. This file
shows, for every graph and every state, that it can be corrected by terms of positive order in the
parameters to a differential, and that the corrected differential is unique up to gauge equivalence.

The reason is that for every vertex `U ≠ ∅` the whole complex of the maps of right modules from
`e_{Y_U} A` to the cube is exact at parameters zero, not only in the degree below `U`. As the vertex
`∅` has homological degree `0`, all cohomology groups of the graded endomorphisms in positive
degrees vanish (`KLRW.exists_eq_commutator_cubeMatrix`). The first one contains the obstructions to
uniqueness (`KLRW.isRigid_cubeMatrix`), the second one the obstructions to existence
(`KLRW.isUnobstructed_cubeMatrix`).

## Main statements

* `KLRW.exists_mul_self_mem_of_isZero`: a corrected differential to every order, for all polynomial
  parameters without constant terms.
* `KLRW.exists_differential_map_eq_cubeMatrix`: a corrected differential, for homogeneous parameters
  in variables of positive degrees.
* `KLRW.exists_isCorrectedCube`, `KLRW.IsCorrectedCube.isConj`: for the universal parameters, a
  corrected differential that is homogeneous for the total degree exists, and two of them are
  conjugate.
* `KLRW.exists_differential_sub_cubeMatrix_mem`: for all parameters in all commutative rings `S`,
  there is a graded differential that agrees with the matrix of the cube modulo the ideal of `S`
  that the parameters generate.

It is not claimed that the corrected differential is a resolution, at any parameters.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {Y : KLRWObject P}

/-! ## The cohomology of the graded endomorphisms -/

/-- **The column complexes of the cube are exact in all degrees**, at parameters zero, for every
vertex `U ≠ ∅`. -/
theorem isExactAtDepth_cubeMatrix (hθ : θ.IsZero) {U : Finset Y.BlackPos} (hU : U.Nonempty)
    (k : ℕ) :
    IsExactAtDepth (fun T => idemMorph θ (Y.cubeObj T)) Finset.card (cubeMatrix θ Y) U k := by
  intro ξ hξ _ hD
  let ξ' (T) : klrwHom θ (Y.cubeObj U) (Y.cubeObj T) :=
    ⟨ξ T, (mem_klrwHom_iff _).2 (by rw [(hξ T).1, (hξ T).2])⟩
  obtain ⟨η, hη⟩ := exists_cubeDifferential_cubeEdgeHom_eq hθ hU (ξ := ξ') <| funext fun T =>
    Subtype.ext ((coe_cubeDifferential_cubeEdgeHom ξ' T).trans (congrFun hD T))
  exact ⟨fun T => η T, funext fun T => (coe_cubeDifferential_cubeEdgeHom η T).symm.trans
    (congrArg Subtype.val (congrFun hη T))⟩

variable [DecidableRel Γ.Adj]

/-- **The cohomology of the graded endomorphisms of the cube vanishes in positive degrees**, at
parameters zero: a graded endomorphism `x` of homological degree `-(k + 1)` with
`D * x = -c * x * D`, where `D` is the matrix of the cube, is of the form `D * h - c * h * D`. For
the cohomology group in the degree `k + 1` the sign is `c = (-1) ^ k`. -/
theorem exists_eq_commutator_cubeMatrix (hθ : θ.IsZero) {k : ℕ} {c : ℤ}
    {x : Matrix (Finset Y.BlackPos) (Finset Y.BlackPos) (KLRWAlg θ P)}
    (hx : x ∈ gradedEnd (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T)) Finset.card
      Y.cubeShift (k + 1))
    (hDx : cubeMatrix θ Y * x = -(c • (x * cubeMatrix θ Y))) :
    ∃ h ∈ gradedEnd (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T)) Finset.card
      Y.cubeShift k, x = cubeMatrix θ Y * h - c • (h * cubeMatrix θ Y) :=
  exists_eq_commutator_of_isExactAtDepth (fun _ => isIdempotentElem_idemMorph _)
    (fun _ => KLRWAlg.idemMorph_mem_grading θ _) cubeMatrix_mem_gradedEnd
    (cubeMatrix_mul_cubeMatrix hθ)
    (fun _ hU => isExactAtDepth_cubeMatrix hθ (Finset.card_pos.1 (by omega)) _) hx hDx

/-- **The cube of a state is unobstructed at parameters zero.** For every state `Y`, over every
commutative ring, the second cohomology group of the graded endomorphisms of the right module
`⊕_T e_{Y_T} A`, with the differential of the cube of `Y`, vanishes. -/
theorem isUnobstructed_cubeMatrix (hθ : θ.IsZero) : IsUnobstructed (KLRWAlg.grading θ P)
    (fun T => idemMorph θ (Y.cubeObj T)) Finset.card Y.cubeShift (cubeMatrix θ Y) :=
  isUnobstructed_of_isExactAtDepth (fun _ => isIdempotentElem_idemMorph _)
    (fun _ => KLRWAlg.idemMorph_mem_grading θ _) cubeMatrix_mem_gradedEnd
    (cubeMatrix_mul_cubeMatrix hθ)
    fun _ hU => isExactAtDepth_cubeMatrix hθ (Finset.card_pos.1 (by omega)) _

/-! ## The cube under base change, and its total degree -/

omit [DecidableRel Γ.Adj] in
/-- Base change carries the matrix of the cube to the matrix of the cube. -/
@[simp] lemma map_baseChange_cubeMatrix {T : Type*} [CommRing T] (f : S →+* T) :
    (cubeMatrix θ Y).map (KLRWAlg.baseChange f θ) = cubeMatrix (θ.map f) Y := by
  ext T U
  simp only [Matrix.map_apply, cubeMatrix, Matrix.of_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [map_zsmul, cubeEdge, cubeEdge, permMorph, permMorph, KLRWAlg.baseChange_wordMorph]
  · exact map_zero _

namespace KLRWObject

/-- The degree, for the weights `w` of the generators, of the crossings of the strand `b` with the
strands of its block to its left. For the `q`-grading this is `KLRW.KLRWObject.returnDegree`. -/
def totalReturnDegree (w : GeneratorWeights V) (Y : KLRWObject P) (b : Fin P.numStrands) : ℤ :=
  ∑ v with v < b ∧ Y.redBlock v = Y.redBlock b,
    w.crossDegree P (Y.strandSeq b) (Y.strandSeq v)

/-- The shift of the vertex `T` of the cube of `Y` for the total degree: the degree, for the
weights `w` of the generators, of the crossings that return all strands of `T` to their places. -/
def totalCubeShift (w : GeneratorWeights V) (Y : KLRWObject P) (T : Finset Y.BlackPos) : ℤ :=
  ∑ b ∈ T, Y.totalReturnDegree w b.1

end KLRWObject

section TotalDegree

variable {τ : Type*} [SetLike τ S] {ℛ : ℤ → τ} [SetLike.GradedMonoid ℛ] {w : GeneratorWeights V}

/-- The edge that returns the strand `b` is homogeneous for the total degree. -/
lemma cubeEdge_mem_totalGrading {b : Y.BlackPos} {T : Finset Y.BlackPos} (hb : b ∉ T) :
    cubeEdge θ b T ∈ KLRWAlg.totalGrading ℛ w θ P
      (Y.totalCubeShift w (insert b T) - Y.totalCubeShift w T) := by
  have h := permMorph_mem_totalGrading (ℛ := ℛ) (θ := θ) w (X := Y.cubeObj (insert b T))
    (Y.cubePerm T * (Y.cubePerm (insert b T))⁻¹)
  rw [KLRWObject.totalCubeShift, KLRWObject.totalCubeShift, Finset.sum_insert hb,
    add_sub_cancel_right, cubeEdge]
  convert h using 2
  rw [KLRWObject.cubePerm, KLRWObject.cubePerm, KLRWObject.blackSet_insert,
    KLRWObject.inversions_movePerm_mul_inv (KLRWObject.val_mem_blackSet.not.2 hb),
    Finset.sum_image fun v _ v' _ h => (Equiv.injective _) (congrArg Prod.snd h),
    ← KLRWObject.blackSet_insert, ← KLRWObject.cubePerm]
  simp only [strandSeq_cubeObj_cubePerm, KLRWObject.totalReturnDegree]

/-- The entries of the matrix of the cube are homogeneous for the total degree. -/
lemma cubeMatrix_apply_mem_totalGrading (T U : Finset Y.BlackPos) :
    cubeMatrix θ Y T U ∈ KLRWAlg.totalGrading ℛ w θ P
      (Y.totalCubeShift w U - Y.totalCubeShift w T) :=
  sum_mem fun b hb => by
    split_ifs with hU
    exacts [zsmul_mem (hU ▸ cubeEdge_mem_totalGrading (Finset.mem_compl.1 hb)) _, zero_mem _]

end TotalDegree

/-! ## Existence and uniqueness of the corrected differential -/

open MvPolynomial

section Polynomial

variable {k σ : Type*} [CommRing k] {θ : KLRWParams (MvPolynomial σ k) Γ}

/-- **The cube has a corrected differential to every order.** Let the parameters `θ` be polynomials
without constant terms. For every state `Y` and every `N` there is a graded endomorphism `D` of the
summands of the cube of `Y`, of homological degree `-1`, that agrees with the matrix of the cube at
the origin and whose square is zero modulo the `N`-th power of the ideal of the variables. -/
theorem exists_mul_self_mem_of_isZero (hθ : (θ.map constantCoeff).IsZero) (Y : KLRWObject P)
    (N : ℕ) :
    ∃ D ∈ gradedEnd (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T)) Finset.card
        Y.cubeShift 1,
      D.map (KLRWAlg.baseChange constantCoeff θ) = cubeMatrix (θ.map constantCoeff) Y ∧
      ∀ T U, (D * D) T U ∈
        (idealOfVars σ k ^ N) • (⊤ : Submodule (MvPolynomial σ k) (KLRWAlg θ P)) :=
  exists_mul_self_mem_of_isUnobstructed (fun _ => isIdempotentElem_idemMorph _)
    (fun _ => KLRWAlg.idemMorph_mem_grading θ _) (by simpa using cubeMatrix_mem_gradedEnd)
    (cubeMatrix_mul_cubeMatrix hθ) (by simpa using isUnobstructed_cubeMatrix hθ) N

variable {v : σ → ℤ} {w : GeneratorWeights V}

attribute [local instance] weightedGradedAlgebra

/-- **The cube has a corrected differential.** Let the variables have positive degrees, and let the
parameters `θ` be polynomials without constant terms that are homogeneous for weights `w` of the
generators. For every state `Y` there is a graded differential `D` on the summands of the cube of
`Y`, homogeneous for the total degree, that agrees with the matrix of the cube at the origin. -/
theorem exists_differential_map_eq_cubeMatrix (hv : ∀ i, 0 < v i)
    (hθ : θ.IsHomogeneous (weightedHomogeneousSubmodule k v) w)
    (h0 : (θ.map constantCoeff).IsZero) (Y : KLRWObject P) :
    ∃ D ∈ gradedEnd (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T)) Finset.card
        Y.cubeShift 1,
      (∀ T U, D T U ∈ KLRWAlg.totalGrading (weightedHomogeneousSubmodule k v) w θ P
        (Y.totalCubeShift w U - Y.totalCubeShift w T)) ∧
      D.map (KLRWAlg.baseChange constantCoeff θ) = cubeMatrix (θ.map constantCoeff) Y ∧
      D * D = 0 := by
  rw [← map_baseChange_cubeMatrix]
  exact exists_mul_self_eq_zero_of_isUnobstructed hv hθ (fun _ => isIdempotentElem_idemMorph _)
    (fun _ => KLRWAlg.idemMorph_mem_grading θ _) (fun _ => KLRWAlg.idemMorph_mem_totalGrading _)
    cubeMatrix_mem_gradedEnd cubeMatrix_apply_mem_totalGrading
    (by simpa using cubeMatrix_mul_cubeMatrix h0) (by simpa using isUnobstructed_cubeMatrix h0)

/-- **The homogeneous corrected differentials of the cube are conjugate.** Under the hypotheses of
`KLRW.exists_differential_map_eq_cubeMatrix`, for two graded differentials `D` and `D'` on the
summands of the cube of `Y` that are homogeneous for the total degree and agree with the matrix of
the cube at the origin, there is a graded and homogeneous `H` that vanishes at the origin such that
`1 + H` is invertible and `D' * (1 + H) = (1 + H) * D`. -/
theorem exists_gauge_eq_of_map_eq_cubeMatrix (hv : ∀ i, 0 < v i)
    (hθ : θ.IsHomogeneous (weightedHomogeneousSubmodule k v) w)
    (h0 : (θ.map constantCoeff).IsZero) {s' : Finset Y.BlackPos → ℤ}
    {D D' : Matrix (Finset Y.BlackPos) (Finset Y.BlackPos) (KLRWAlg θ P)}
    (hD : D ∈ gradedEnd (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T)) Finset.card
      Y.cubeShift 1)
    (hD' : D' ∈ gradedEnd (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T)) Finset.card
      Y.cubeShift 1)
    (hDt : ∀ T U, D T U ∈
      KLRWAlg.totalGrading (weightedHomogeneousSubmodule k v) w θ P (s' U - s' T))
    (hDt' : ∀ T U, D' T U ∈
      KLRWAlg.totalGrading (weightedHomogeneousSubmodule k v) w θ P (s' U - s' T))
    (hDD : D * D = 0) (hDD' : D' * D' = 0)
    (hD0 : D.map (KLRWAlg.baseChange constantCoeff θ) = cubeMatrix _ Y)
    (hD0' : D'.map (KLRWAlg.baseChange constantCoeff θ) = cubeMatrix _ Y) :
    ∃ H ∈ gradedEnd (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T)) Finset.card
        Y.cubeShift 0,
      (∀ T U, H T U ∈
        KLRWAlg.totalGrading (weightedHomogeneousSubmodule k v) w θ P (s' U - s' T)) ∧
      H.map (KLRWAlg.baseChange constantCoeff θ) = 0 ∧ IsUnit (1 + H) ∧
      D' * (1 + H) = (1 + H) * D :=
  exists_gauge_eq_of_isRigid hv hθ (fun _ => isIdempotentElem_idemMorph _)
    (fun _ => KLRWAlg.idemMorph_mem_grading θ _) (fun _ => KLRWAlg.idemMorph_mem_totalGrading _)
    hD hD' hDt hDt' hDD hDD' (hD0'.trans hD0.symm) (by simpa [hD0] using isRigid_cubeMatrix h0)

end Polynomial

section Universal

attribute [local instance] weightedGradedAlgebra

variable (k : Type*) [CommRing k]

omit [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] in
lemma isZero_univParams_map_constantCoeff :
    ((univParams k Γ).map constantCoeff).IsZero := by
  rw [univParams_map_constantCoeff]
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- A corrected differential of the cube of `Y` over the polynomial ring of the universal
parameters: a graded differential on the summands of the cube that is homogeneous for the total
degree in which all parameters have degree `1`, and that is the matrix of the cube at the origin. -/
structure IsCorrectedCube (Y : KLRWObject P)
    (D : Matrix (Finset Y.BlackPos) (Finset Y.BlackPos) (KLRWAlgUniv k P)) : Prop where
  /-- `D` is graded for the `q`-grading and lowers the homological degree by one. -/
  mem_gradedEnd : D ∈ gradedEnd (KLRWAlg.grading (univParams k Γ) P)
    (fun T => idemMorph _ (Y.cubeObj T)) Finset.card Y.cubeShift 1
  /-- `D` is homogeneous for the total degree. -/
  mem_totalGrading (T U : Finset Y.BlackPos) : D T U ∈
    KLRWAlg.totalGrading (weightedHomogeneousSubmodule k (GeneratorWeights.unit V).paramDegree)
      (GeneratorWeights.unit V) (univParams k Γ) P
      (Y.totalCubeShift (.unit V) U - Y.totalCubeShift (.unit V) T)
  /-- At the origin, `D` is the matrix of the cube. -/
  map_baseChange : D.map (KLRWAlg.baseChange constantCoeff (univParams k Γ)) = cubeMatrix _ Y
  /-- `D` is a differential. -/
  mul_self : D * D = 0

/-- **The corrected differential of the cube exists**, for the universal parameters, for every graph
and every state. -/
theorem exists_isCorrectedCube (Y : KLRWObject P) : ∃ D, IsCorrectedCube k Y D := by
  obtain ⟨D, h1, h2, h3, h4⟩ := exists_differential_map_eq_cubeMatrix
    (fun x => by rw [GeneratorWeights.paramDegree_unit]; exact one_pos)
    (univParams_isHomogeneous (.unit V)) (isZero_univParams_map_constantCoeff k) Y
  exact ⟨D, h1, h2, h3, h4⟩

variable {k}

/-- **The corrected differential of the cube is unique up to conjugation**, for the universal
parameters. -/
theorem IsCorrectedCube.isConj {Y : KLRWObject P}
    {D D' : Matrix (Finset Y.BlackPos) (Finset Y.BlackPos) (KLRWAlgUniv k P)}
    (hD : IsCorrectedCube k Y D) (hD' : IsCorrectedCube k Y D') : IsConj D D' := by
  obtain ⟨H, -, -, -, hu, h⟩ := exists_gauge_eq_of_map_eq_cubeMatrix
    (fun x => by rw [GeneratorWeights.paramDegree_unit]; exact one_pos)
    (univParams_isHomogeneous (.unit V)) (isZero_univParams_map_constantCoeff k)
    hD.mem_gradedEnd hD'.mem_gradedEnd hD.mem_totalGrading hD'.mem_totalGrading hD.mul_self
    hD'.mul_self hD.map_baseChange hD'.map_baseChange
  exact ⟨hu.unit, h.symm⟩

end Universal

/-! ## Specialization to all parameters -/

omit [DecidableRel Γ.Adj] in
/-- Base change along `f` maps `J • A` to `K • A`, if `f` maps the ideal `J` into `K`. -/
lemma KLRWAlg.baseChange_mem_smul_top {T : Type*} [CommRing T] {f : S →+* T} {J : Ideal S}
    {K : Ideal T} (hJ : J ≤ K.comap f) {x : KLRWAlg θ P}
    (hx : x ∈ J • (⊤ : Submodule S (KLRWAlg θ P))) :
    KLRWAlg.baseChange f θ x ∈ K • (⊤ : Submodule T (KLRWAlg (θ.map f) P)) := by
  induction hx using Submodule.smul_induction_on' with
  | smul r hr y _ =>
    rw [KLRWAlg.baseChange_smul]
    exact Submodule.smul_mem_smul (hJ hr) trivial
  | add y _ z _ hy hz => exact map_add (KLRWAlg.baseChange f θ) y z ▸ add_mem hy hz

/-- **The cube has a corrected differential for all parameters.** For every commutative ring `S`,
all parameters `θ` in `S` and every state `Y`, there is a graded differential `D` on the summands of
the cube of `Y` that agrees with the matrix of the cube modulo the ideal of `S` that the parameters
generate. It is the specialization of a corrected differential for the universal parameters. (If a
parameter is a unit, the last statement is empty.) -/
theorem exists_differential_sub_cubeMatrix_mem (θ : KLRWParams S Γ) (Y : KLRWObject P) :
    ∃ D ∈ gradedEnd (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T)) Finset.card
        Y.cubeShift 1,
      D * D = 0 ∧ ∀ T U, (D - cubeMatrix θ Y) T U ∈
        Ideal.span (Set.range (ParamIndex.eval θ)) • (⊤ : Submodule S (KLRWAlg θ P)) := by
  obtain ⟨f, rfl, hf⟩ : ∃ f : MvPolynomial (ParamIndex Γ) ℤ →+* S,
      (univParams ℤ Γ).map f = θ ∧ ∀ x, f (X x) = ParamIndex.eval θ x :=
    ⟨eval₂Hom (Int.castRingHom S) (ParamIndex.eval θ),
      by ext <;> simp [univParams, ParamIndex.eval], by simp⟩
  obtain ⟨D, hD⟩ := exists_isCorrectedCube ℤ Y
  refine ⟨D.map (KLRWAlg.baseChange f _), by simpa using map_baseChange_mem_gradedEnd hD.1,
    by rw [← Matrix.map_mul, hD.mul_self, Matrix.map_zero _ (map_zero _)], fun T U => ?_⟩
  have h : D - cubeMatrix _ Y ∈ idealOfVars (ParamIndex Γ) ℤ •
      (⊤ : Submodule (MvPolynomial (ParamIndex Γ) ℤ) (Matrix _ _ (KLRWAlgUniv ℤ P))) := by
    rw [← map_baseChange_constantCoeff_eq_zero_iff, Matrix.map_sub _ (map_sub _),
      hD.map_baseChange, map_baseChange_cubeMatrix, sub_self]
  rw [← map_baseChange_cubeMatrix, ← Matrix.map_sub _ (map_sub _), Matrix.map_apply]
  refine KLRWAlg.baseChange_mem_smul_top (Ideal.span_le.2 ?_)
    (Submodule.mem_smul_top_matrix_iff.1 h T U)
  rintro _ ⟨x, rfl⟩
  exact Ideal.subset_span ⟨x, (hf x).symm⟩

end KLRW
