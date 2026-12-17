/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.BaseChange
public import KLRW.Grading.Basic

/-! # Base change preserves the `q`-grading

The base change `KLRWAlg.baseChange f θ : KLRWAlg θ P →+* KLRWAlg (θ.map f) P` along a ring
homomorphism `f : S →+* T` fixes the generators, so it preserves the `q`-degree.

## Main results

* `FreeAlgebra.map_mem_weightedHomogeneousSubmodule`: change of coefficients of a free algebra
  sends weighted homogeneous elements of degree `n` to weighted homogeneous elements of degree `n`.
* `KLRW.KLRWAlg.baseChange_mem_grading`: the same for the KLRW algebra.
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

/-- Base change commutes with taking homogeneous components: the component of degree `n` of the
base change of `a` is the base change of the component of degree `n` of `a`. -/
theorem coe_decompose_baseChange (a : KLRWAlg θ P) (n : ℤ) :
    (decompose (grading (θ.map f) P) (baseChange f θ a) n : KLRWAlg (θ.map f) P) =
      baseChange f θ (decompose (grading θ P) a n) := by
  induction a using Decomposition.inductionOn (grading θ P) with
  | zero => simp
  | @homogeneous i m =>
    obtain rfl | h := eq_or_ne i n
    · rw [decompose_of_mem_same _ m.2, decompose_of_mem_same _ (baseChange_mem_grading m.2)]
    · rw [decompose_of_mem_ne _ m.2 h, decompose_of_mem_ne _ (baseChange_mem_grading m.2) h,
        map_zero]
  | add a b ha hb =>
    rw [map_add, decompose_add, decompose_add, DirectSum.add_apply, DirectSum.add_apply,
      Submodule.coe_add, Submodule.coe_add, ha, hb, map_add]

end KLRWAlg

end KLRW
