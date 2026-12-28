/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.ModuleComplex

/-! # Exactness of the complex of left modules, object by object

`KLRW/Exactness/ModuleComplex.lean` proves that the complex of projective left modules of a complex
`T` of formal direct summands is exact in a positive degree if the complexes of morphisms from all
objects into `T` are. This file proves the converse, so exactness of the complex of modules can be
refuted at one object.

## Main statements

* `KLRW.isExactInDegree_of_forall_mem`: if every cycle of `P_n` is a boundary, then the complex of
  morphisms from every object is exact in degree `n`.
* `KLRW.leftChainComplex_exactAt_succ_iff`: the complex of left modules is exact in degree `n + 1`
  if and only if the complexes of morphisms from all objects are.
* `KLRW.isExactInDegree_succ_of_projectiveResolution`: if the complex of left modules is the complex
  of a projective resolution, the complexes of morphisms are exact in all positive degrees.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

section Converse

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {T : IdempotentSumComplex (KLRWCat θ P)}

/-- If every cycle of `P_n` is the boundary of an element of `P_{n+1}`, then the complex of
morphisms from every object `Y` is exact in degree `n`. -/
theorem isExactInDegree_of_forall_mem {n : ℕ}
    (h : ∀ x ∈ leftModule T n, leftD T x = 0 → ∃ w ∈ leftModule T (n + 1), leftD T w = x)
    (Y : KLRWObject P) : T.IsExactInDegree S (KLRWCat.of θ Y) n := by
  intro z hn hz hD
  have h0 : ofHomFrom T Y (0 : T.HomFrom (KLRWCat.of θ Y)) = 0 :=
    funext fun _ => unop_flip_zero
  obtain ⟨w, hw, hwz⟩ := h (ofHomFrom T Y z) (ofHomFrom_mem_leftModule hn hz)
    (by rw [← ofHomFrom_homD, hD, h0])
  refine ⟨toHomFrom T Y w, fun a ha => toHomFrom_apply_eq_zero (hw.2 a ha),
    homIdem_toHomFrom hw.1, ?_⟩
  rw [← toHomFrom_leftD, hwz, toHomFrom_ofHomFrom]

/-- If the complex of projective left modules is exact in degree `n + 1`, every cycle of `P_{n+1}`
is the boundary of an element of `P_{n+2}`. -/
theorem exists_leftD_eq_of_exactAt_succ {n : ℕ} (h : (leftChainComplex T).ExactAt (n + 1))
    {x : T.ι → KLRWAlg θ P} (hx : x ∈ leftModule T (n + 1)) (hd : leftD T x = 0) :
    ∃ w ∈ leftModule T (n + 2), leftD T w = x := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g, leftChainComplex_d] at h
  obtain ⟨w, hw⟩ := h ⟨x, hx⟩ (Subtype.ext hd)
  exact ⟨w.1, w.2, congrArg Subtype.val hw⟩

/-- **Exactness in degree `n + 1`, object by object.** The complex of projective left modules of `T`
is exact in degree `n + 1` if and only if, for every object `Y`, the complex of morphisms from `Y`
into `T` is. -/
theorem leftChainComplex_exactAt_succ_iff {n : ℕ} : (leftChainComplex T).ExactAt (n + 1) ↔
    ∀ Y : KLRWObject P, T.IsExactInDegree S (KLRWCat.of θ Y) (n + 1) :=
  ⟨fun h => isExactInDegree_of_forall_mem fun _ => exists_leftD_eq_of_exactAt_succ h,
    leftChainComplex_exactAt_succ T⟩

end Converse

section Resolution

universe v u

variable {V : Type v} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type u} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {T : IdempotentSumComplex (KLRWCat θ P)}

/-- If the complex of projective left modules of `T` is the complex of a projective resolution, of
any module, then the complexes of morphisms from all objects are exact in positive degrees. -/
theorem isExactInDegree_succ_of_projectiveResolution {M : ModuleCat.{max u v} (KLRWAlg θ P)}
    (R : ProjectiveResolution M) (hR : R.complex = leftChainComplex T) (n : ℕ)
    (Y : KLRWObject P) : T.IsExactInDegree S (KLRWCat.of θ Y) (n + 1) :=
  leftChainComplex_exactAt_succ_iff.1 (hR ▸ R.complex_exactAt_succ n) Y

end Resolution

end KLRW
