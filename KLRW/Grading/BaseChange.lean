/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.BaseChange
public import KLRW.Grading.Basic
public import Mathlib.RingTheory.GradedAlgebra.RingHom

/-! # Base change preserves the `q`-grading

The base change `KLRWAlg.baseChange f θ : KLRWAlg θ P →+* KLRWAlg (θ.map f) P` along a ring
homomorphism `f : S →+* T` fixes the generators, so it preserves the `q`-degree.

## Main results

* `FreeAlgebra.map_mem_weightedHomogeneousSubmodule`: change of coefficients of a free algebra
  sends weighted homogeneous elements of degree `n` to weighted homogeneous elements of degree `n`.
* `KLRW.KLRWAlg.baseChange_mem_grading`: the same for the KLRW algebra.
* `KLRW.KLRWAlg.baseChangeGraded`: base change as a graded ring homomorphism.
* `KLRW.KLRWAlg.coe_decompose_baseChange`: base change commutes with taking homogeneous
  components.
-/

@[expose] public section

namespace FreeAlgebra

variable {R S X M : Type*} [CommSemiring R] [CommSemiring S] [AddMonoid M] (f : R →+* S)
  {deg : X → M}

/-- Change of coefficients sends a product of generators to the same product of generators. -/
lemma map_prod_map_ι (l : List X) : map f (l.map (ι R)).prod = (l.map (ι S)).prod := by
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun x _ => map_ι f x)

/-- Change of coefficients preserves weighted homogeneous elements and their degrees. -/
lemma map_mem_weightedHomogeneousSubmodule {n : M} {x : FreeAlgebra R X}
    (hx : x ∈ weightedHomogeneousSubmodule R deg n) :
    map f x ∈ weightedHomogeneousSubmodule S deg n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    rw [map_prod_map_ι]
    exact prod_map_ι_mem_weightedHomogeneousSubmodule l
  | zero => simp only [_root_.map_zero, zero_mem]
  | add x y _ _ hx hy => simpa only [_root_.map_add] using add_mem hx hy
  | smul c x _ hx => simpa only [map_smul] using Submodule.smul_mem _ (f c) hx

end FreeAlgebra

namespace KLRW

open DirectSum FreeAlgebra

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {numRed : ℕ} {P : KLRWStructure Γ numRed} {S T : Type*} [CommRing S] [CommRing T]
  (f : S →+* T)

namespace KLRWAlg

variable {f} {θ : KLRWParams S Γ}

/-- Base change preserves homogeneous elements and their degrees. -/
theorem baseChange_mem_grading {a : KLRWAlg θ P} {n : ℤ} (ha : a ∈ grading θ P n) :
    baseChange f θ a ∈ grading (θ.map f) P n := by
  obtain ⟨x, hx, rfl⟩ := mem_grading_iff.1 ha
  rw [baseChange_mk']
  exact mk'_mem_grading (map_mem_weightedHomogeneousSubmodule f hx)

variable (f θ)

/-- Base change `KLRWAlg.baseChange f θ` as a graded ring homomorphism: it preserves the
`q`-degree of every homogeneous element. -/
def baseChangeGraded : grading θ P →+*ᵍ grading (θ.map f) P where
  toRingHom := baseChange f θ
  map_mem := baseChange_mem_grading

/-- Base change commutes with taking homogeneous components: the component of degree `n` of the
base change of `a` is the base change of the component of degree `n` of `a`. -/
theorem coe_decompose_baseChange (a : KLRWAlg θ P) (n : ℤ) :
    (decompose (grading (θ.map f) P) (baseChange f θ a) n : KLRWAlg (θ.map f) P) =
      baseChange f θ (decompose (grading θ P) a n) :=
  ((baseChangeGraded f θ).map_directSumDecompose (𝒜 := grading θ P)).symm

end KLRWAlg

end KLRW
