/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.LeftModuleBaseChange
public import KLRW.FreeStrand.Cube
public import KLRW.Standard.MoveTerm

/-! # Base change of cubes and of the maps between standard modules

The conditions that make a complex the cube of a state (`KLRW/FreeStrand/Cube.lean`) are equations
between diagrams, so they survive every change of the coefficients. The same holds for the elements
`KLRW.moveElt` of the differential between standard modules. So a cube whose components were checked
over `ℤ` is a resolution of a standard module over every commutative ring, for the images of the
parameters, if these are units.

## Main statements

* `KLRW.IsCubeShape.map_baseChange`, `KLRW.HasCubeMaps.map_baseChange`: base change of a cube.
* `KLRW.baseChange_moveElt`: base change of the elements `KLRW.moveElt`.
-/

@[expose] public section

namespace KLRW

open CategoryTheory KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S S' : Type*} [CommRing S] [CommRing S'] (φ : S →+* S') {θ : KLRWParams S Γ}
variable {P : KLRWStructure Γ numRed} {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ}
variable {lo k : ℕ} {Y : KLRWObject P} {B : Finset (Fin (P.numStrands - 1))}

/-- **Base change of the shape of a cube.** -/
theorem IsCubeShape.map_baseChange (h : IsCubeShape T rank lo k Y B) :
    IsCubeShape (T.map (KLRWCat.baseChange φ θ)) rank lo k Y B where
  injOn := h.injOn
  exists_rank := h.exists_rank
  obj_eq := h.obj_eq
  deg_eq := h.deg_eq
  idem_eq a h₁ h₂ := IdempotentSumComplex.map_idem_eq_id _ (h.idem_eq a h₁ h₂)

/-- **Base change of the leading maps of a cube.** -/
theorem HasCubeMaps.map_baseChange (h : HasCubeMaps T rank lo Y B) :
    HasCubeMaps (T.map (KLRWCat.baseChange φ θ)) rank lo Y B := by
  induction h with
  | nil lo Y => exact .nil lo Y
  | cone lo Y B hB _ _ hc ih₀ ih₁ =>
    refine .cone lo Y B hB ih₀ ih₁ fun v w hv hw => ?_
    rw [leftComponent_map_baseChange, hc v w hv hw, pullLeftMorph, pullLeftMorph,
      KLRWAlg.baseChange_wordMorph]

/-- Base change maps the far morphisms to the far morphisms. -/
@[simp] lemma baseChange_farMorph (X Y : KLRWObject P) :
    KLRWAlg.baseChange φ θ (farMorph θ X Y) = farMorph (θ.map φ) X Y := by
  by_cases h : X.IsFarReachable Y
  · obtain ⟨w, hw, hwX⟩ := h
    rw [farMorph_eq_wordMorph θ hw hwX, farMorph_eq_wordMorph (θ.map φ) hw hwX,
      KLRWAlg.baseChange_wordMorph]
  · rw [farMorph_of_not_isFarReachable θ h, farMorph_of_not_isFarReachable (θ.map φ) h, map_zero]

/-- Base change maps the terms of the elements `KLRW.moveElt` to these terms. -/
lemma baseChange_moveTerm (Y : KLRWObject P) (i : V) (Y₂ : KLRWObject P) :
    KLRWAlg.baseChange φ θ (moveTerm θ Y i Y₂) = moveTerm (θ.map φ) Y i Y₂ := by
  simp only [moveTerm, map_sum, apply_ite (KLRWAlg.baseChange φ θ), map_mul, map_zero,
    baseChange_farMorph, pushRightMorph_eq_wordMorph, KLRWAlg.baseChange_wordMorph]

/-- **Base change of the differential between standard modules**: base change maps the elements
`KLRW.moveElt` to the elements `KLRW.moveElt` for the images of the parameters. -/
@[simp] theorem baseChange_moveElt [LinearOrder V] (Y Y₂ : KLRWObject P) :
    KLRWAlg.baseChange φ θ (moveElt θ Y Y₂) = moveElt (θ.map φ) Y Y₂ := by
  simp only [moveElt, map_sum, map_zsmul, baseChange_moveTerm]

end KLRW
