/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Grading.TotalFlip
public import KLRW.ZeroParams.CubeDeformation
public import KLRW.ZeroParams.DualCube

/-! # The corrected differential of the reflected cube

The stable envelopes of the certificates in `KLRW/Certificate/` have the shape of the reflected
cubes of `KLRW/ZeroParams/DualCube.lean` (this is a computation outside Lean). This file transfers
the results of `KLRW/ZeroParams/CubeDeformation.lean` to them: the reflected cube of a state is
unobstructed at parameters zero, it has a corrected differential for homogeneous parameters in
variables of positive degrees, and two of them are conjugate.

## Main statements

* `KLRW.IsUnobstructed.flipMatrix`: the reflection preserves unobstructedness.
* `KLRW.exists_differential_map_eq_flipMatrix_cubeMatrix`,
  `KLRW.exists_gauge_eq_of_map_eq_flipMatrix_cubeMatrix`: existence and uniqueness of the corrected
  differential of the reflected cube.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {ι : Type*}

/-! ## The reflection and base change -/

/-- The reflection commutes with base change. -/
lemma KLRWAlg.unop_flip_baseChange {T : Type*} [CommRing T] (f : S →+* T) (x : KLRWAlg θ P) :
    (KLRWAlg.flip (θ.map f) (KLRWAlg.baseChange f θ x)).unop =
      KLRWAlg.baseChange f θ (KLRWAlg.flip θ x).unop := by
  obtain ⟨x, rfl⟩ := (klrwRel θ P).mk'_surjective x
  rw [KLRWAlg.baseChange_mk', KLRWAlg.flip_mk', KLRWAlg.flip_mk']
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    simp only [Algebra.algebraMap_eq_smul_one, FreeAlgebra.map_smul, map_smul, map_one,
      MulOpposite.unop_smul, MulOpposite.unop_one, KLRWAlg.baseChange_smul]
  | grade1 g =>
    rw [FreeAlgebra.map_ι, KLRWFreeAlg.flip_ι, KLRWFreeAlg.flip_ι]
    exact (congrArg (klrwRel (θ.map f) P).mk' (FreeAlgebra.map_ι f g.flip)).symm
  | mul a b ha hb => simp only [map_mul, MulOpposite.unop_mul, ha, hb]
  | add a b ha hb => simp only [map_add, MulOpposite.unop_add, ha, hb]

/-- The reflection of matrices commutes with base change. -/
lemma flipMatrix_map_baseChange {T : Type*} [CommRing T] (f : S →+* T)
    (x : Matrix ι ι (KLRWAlg θ P)) : flipMatrix (x.map (KLRWAlg.baseChange f θ)) =
      (flipMatrix x).map (KLRWAlg.baseChange f θ) :=
  Matrix.ext fun b a => KLRWAlg.unop_flip_baseChange f (x a b)

variable [DecidableRel Γ.Adj] {X : ι → KLRWObject P} {deg deg' : ι → ℕ} {s : ι → ℤ} {n : ℕ}

/-- **The reflection preserves unobstructedness.** -/
theorem IsUnobstructed.flipMatrix [Fintype ι] (hdeg : ∀ a, deg a + deg' a = n)
    {D : Matrix ι ι (KLRWAlg θ P)}
    (h : IsUnobstructed (KLRWAlg.grading θ P) (fun a => idemMorph θ (X a)) deg s D) :
    IsUnobstructed (KLRWAlg.grading θ P) (fun a => idemMorph θ (X a)) deg' (-s)
      (flipMatrix D) := by
  intro y hy hDy
  have hz := flipMatrix_mem_gradedEnd (fun a => (add_comm _ _).trans (hdeg a)) hy
  rw [neg_neg] at hz
  obtain ⟨c, hc, hyc⟩ := h _ hz (by
    have := congrArg KLRW.flipMatrix hDy
    rw [flipMatrix_sub, flipMatrix_mul, flipMatrix_mul, flipMatrix_flipMatrix, flipMatrix_zero,
      sub_eq_zero] at this
    exact sub_eq_zero.2 this.symm)
  refine ⟨KLRW.flipMatrix c, flipMatrix_mem_gradedEnd hdeg hc, ?_⟩
  rw [← flipMatrix_flipMatrix y, hyc, flipMatrix_add, flipMatrix_mul, flipMatrix_mul, add_comm]

/-! ## The reflected cube -/

variable {Y : KLRWObject P}

/-- **The reflected cube of a state is unobstructed at parameters zero.** -/
theorem isUnobstructed_flipMatrix_cubeMatrix (hθ : θ.IsZero) :
    IsUnobstructed (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T))
      (fun T => Tᶜ.card) (-Y.cubeShift) (flipMatrix (cubeMatrix θ Y)) :=
  (isUnobstructed_cubeMatrix hθ).flipMatrix fun T => T.card_add_card_compl

open MvPolynomial

variable {k σ : Type*} [CommRing k] {θ : KLRWParams (MvPolynomial σ k) Γ} {v : σ → ℤ}
  {w : GeneratorWeights V}

attribute [local instance] weightedGradedAlgebra

/-- **The reflected cube has a corrected differential**: the statement of
`KLRW.exists_differential_map_eq_cubeMatrix` for the reflected cube. -/
theorem exists_differential_map_eq_flipMatrix_cubeMatrix (hv : ∀ i, 0 < v i)
    (hθ : θ.IsHomogeneous (weightedHomogeneousSubmodule k v) w)
    (h0 : (θ.map constantCoeff).IsZero) (Y : KLRWObject P) :
    ∃ D ∈ gradedEnd (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T))
        (fun T => Tᶜ.card) (-Y.cubeShift) 1,
      (∀ T U, D T U ∈ KLRWAlg.totalGrading (weightedHomogeneousSubmodule k v) w θ P
        ((-Y.totalCubeShift w) U - (-Y.totalCubeShift w) T)) ∧
      D.map (KLRWAlg.baseChange constantCoeff θ) =
        flipMatrix (cubeMatrix (θ.map constantCoeff) Y) ∧ D * D = 0 := by
  obtain ⟨D, hD, hDt, hD0, hDD⟩ := exists_differential_map_eq_cubeMatrix hv hθ h0 Y
  refine ⟨flipMatrix D, flipMatrix_mem_gradedEnd (fun T => T.card_add_card_compl) hD,
    fun T U => ?_, by rw [← flipMatrix_map_baseChange, hD0],
    by rw [← flipMatrix_mul, hDD, flipMatrix_zero]⟩
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]
  exact KLRWAlg.unop_flip_mem_totalGrading (hDt U T)

/-- **The homogeneous corrected differentials of the reflected cube are conjugate**: the statement
of `KLRW.exists_gauge_eq_of_map_eq_cubeMatrix` for the reflected cube. -/
theorem exists_gauge_eq_of_map_eq_flipMatrix_cubeMatrix (hv : ∀ i, 0 < v i)
    (hθ : θ.IsHomogeneous (weightedHomogeneousSubmodule k v) w)
    (h0 : (θ.map constantCoeff).IsZero) {s' : Finset Y.BlackPos → ℤ}
    {D D' : Matrix (Finset Y.BlackPos) (Finset Y.BlackPos) (KLRWAlg θ P)}
    (hD : D ∈ gradedEnd (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T))
      (fun T => Tᶜ.card) (-Y.cubeShift) 1)
    (hD' : D' ∈ gradedEnd (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T))
      (fun T => Tᶜ.card) (-Y.cubeShift) 1)
    (hDt : ∀ T U, D T U ∈
      KLRWAlg.totalGrading (weightedHomogeneousSubmodule k v) w θ P (s' U - s' T))
    (hDt' : ∀ T U, D' T U ∈
      KLRWAlg.totalGrading (weightedHomogeneousSubmodule k v) w θ P (s' U - s' T))
    (hDD : D * D = 0) (hDD' : D' * D' = 0)
    (hD0 : D.map (KLRWAlg.baseChange constantCoeff θ) = flipMatrix (cubeMatrix _ Y))
    (hD0' : D'.map (KLRWAlg.baseChange constantCoeff θ) = flipMatrix (cubeMatrix _ Y)) :
    ∃ H ∈ gradedEnd (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T))
        (fun T => Tᶜ.card) (-Y.cubeShift) 0,
      (∀ T U, H T U ∈
        KLRWAlg.totalGrading (weightedHomogeneousSubmodule k v) w θ P (s' U - s' T)) ∧
      H.map (KLRWAlg.baseChange constantCoeff θ) = 0 ∧ IsUnit (1 + H) ∧
      D' * (1 + H) = (1 + H) * D :=
  exists_gauge_eq_of_isRigid hv hθ (fun _ => isIdempotentElem_idemMorph _)
    (fun _ => KLRWAlg.idemMorph_mem_grading θ _) (fun _ => KLRWAlg.idemMorph_mem_totalGrading _)
    hD hD' hDt hDt' hDD hDD' (hD0'.trans hD0.symm)
    (by simpa [hD0] using isRigid_flipMatrix_cubeMatrix h0)

end KLRW
