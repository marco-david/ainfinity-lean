/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.FreeAlgebra
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.Algebra.Operations

/-! # Weighted homogeneous elements of a free algebra

Let `deg : X → M` assign a degree in an additive monoid `M` to every generator of the free
algebra `FreeAlgebra R X`. A product of generators has the sum of their degrees as its degree, and
`FreeAlgebra.weightedHomogeneousSubmodule R deg n` is the span of the products of degree `n`.

These submodules contain `1` in degree `0` and are closed under multiplication
(`FreeAlgebra.weightedHomogeneousSubmodule.gradedMonoid`). That they decompose the free algebra,
and any quotient of it by relations between homogeneous elements of the same degree, is in
`KLRW/ForMathlib/FreeAlgebraQuotientGrading.lean`. Multiplying the generators by scalars preserves
the homogeneous elements and their degrees
(`FreeAlgebra.lift_smul_ι_mem_weightedHomogeneousSubmodule`), and so does change of coefficients
(`FreeAlgebra.map_mem_weightedHomogeneousSubmodule`, for the map of
`KLRW/ForMathlib/FreeAlgebra.lean`).

The name follows `MvPolynomial.weightedHomogeneousSubmodule`.
-/

@[expose] public section

namespace FreeAlgebra

variable (R : Type*) [CommSemiring R] {X : Type*} {M : Type*} [AddMonoid M] (deg : X → M)

/-- The elements of the free algebra that are homogeneous of degree `n`, when the generator `x`
has degree `deg x`: the span of the products of generators whose degrees add up to `n`. -/
def weightedHomogeneousSubmodule (n : M) : Submodule R (FreeAlgebra R X) :=
  Submodule.span R {a | ∃ l : List X, (l.map deg).sum = n ∧ (l.map (ι R)).prod = a}

variable {R deg}

/-- A product of generators is homogeneous of degree the sum of their degrees. -/
lemma prod_map_ι_mem_weightedHomogeneousSubmodule (l : List X) :
    (l.map (ι R)).prod ∈ weightedHomogeneousSubmodule R deg (l.map deg).sum :=
  Submodule.subset_span ⟨l, rfl, rfl⟩

lemma ι_mem_weightedHomogeneousSubmodule (x : X) :
    ι R x ∈ weightedHomogeneousSubmodule R deg (deg x) := by
  simpa using prod_map_ι_mem_weightedHomogeneousSubmodule (R := R) (deg := deg) [x]

lemma one_mem_weightedHomogeneousSubmodule :
    (1 : FreeAlgebra R X) ∈ weightedHomogeneousSubmodule R deg 0 := by
  simpa using prod_map_ι_mem_weightedHomogeneousSubmodule (R := R) (deg := deg) []

/-- The product of homogeneous elements of degrees `m` and `n` is homogeneous of degree
`m + n`. -/
lemma mul_mem_weightedHomogeneousSubmodule {m n : M} {a b : FreeAlgebra R X}
    (ha : a ∈ weightedHomogeneousSubmodule R deg m)
    (hb : b ∈ weightedHomogeneousSubmodule R deg n) :
    a * b ∈ weightedHomogeneousSubmodule R deg (m + n) := by
  have h := Submodule.mul_mem_mul ha hb
  rw [weightedHomogeneousSubmodule, weightedHomogeneousSubmodule, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨l₁, rfl, rfl⟩, _, ⟨l₂, rfl, rfl⟩, rfl⟩
  exact ⟨l₁ ++ l₂, by simp, by simp⟩

/-- A semilinear map sends the homogeneous elements of degree `n` into a submodule `p` if it does so
for the products of generators of degree `n`. -/
lemma map_mem_of_forall_prod_mem {S N : Type*} [CommSemiring S] [AddCommMonoid N] [Module S N]
    {σ : R →+* S} (φ : FreeAlgebra R X →ₛₗ[σ] N) {p : Submodule S N} {n : M}
    (h : ∀ l : List X, (l.map deg).sum = n → φ (l.map (ι R)).prod ∈ p) {x : FreeAlgebra R X}
    (hx : x ∈ weightedHomogeneousSubmodule R deg n) : φ x ∈ p := by
  refine (Submodule.span_le (p := p.comap φ)).2 ?_ hx
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

/-- A homogeneous element of degree `m` is homogeneous of degree `n` if `m = n`. -/
lemma mem_weightedHomogeneousSubmodule_of_eq {m n : M} {a : FreeAlgebra R X}
    (ha : a ∈ weightedHomogeneousSubmodule R deg m) (h : m = n) :
    a ∈ weightedHomogeneousSubmodule R deg n :=
  h ▸ ha

/-- The weighted homogeneous submodules contain `1` in degree `0` and are closed under
multiplication. -/
instance weightedHomogeneousSubmodule.gradedMonoid :
    SetLike.GradedMonoid (weightedHomogeneousSubmodule R deg) where
  one_mem := one_mem_weightedHomogeneousSubmodule
  mul_mem _ _ _ _ := mul_mem_weightedHomogeneousSubmodule

/-- Every element of the free algebra is a sum of homogeneous elements. -/
lemma mem_iSup_weightedHomogeneousSubmodule (a : FreeAlgebra R X) :
    a ∈ ⨆ n, weightedHomogeneousSubmodule R deg n := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem 0 one_mem_weightedHomogeneousSubmodule)
  | grade1 x => exact Submodule.mem_iSup_of_mem _ (ι_mem_weightedHomogeneousSubmodule x)
  | mul a b ha hb =>
    refine Submodule.iSup_induction _ (motive := fun a => a * b ∈ _) ha (fun m a ha => ?_)
      (by simp) fun a₁ a₂ h₁ h₂ => by simpa [add_mul] using add_mem h₁ h₂
    refine Submodule.iSup_induction _ (motive := fun b => a * b ∈ _) hb (fun n b hb => ?_)
      (by simp) fun b₁ b₂ h₁ h₂ => by simpa [mul_add] using add_mem h₁ h₂
    exact Submodule.mem_iSup_of_mem _ (mul_mem_weightedHomogeneousSubmodule ha hb)
  | add a b ha hb => exact add_mem ha hb

/-- The free algebra is spanned by its homogeneous elements. -/
lemma iSup_weightedHomogeneousSubmodule :
    ⨆ n, weightedHomogeneousSubmodule R deg n = ⊤ :=
  top_unique fun a _ => mem_iSup_weightedHomogeneousSubmodule a

/-! ## Multiples of the generators -/

/-- A product of multiples of generators is homogeneous of degree the sum of their degrees. -/
lemma prod_map_smul_ι_mem_weightedHomogeneousSubmodule (c : X → R) (l : List X) :
    (l.map fun g => c g • ι R g).prod ∈
      weightedHomogeneousSubmodule R deg (l.map deg).sum := by
  induction l with
  | nil => simpa using one_mem_weightedHomogeneousSubmodule
  | cons g l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact mul_mem_weightedHomogeneousSubmodule
      (Submodule.smul_mem _ _ (ι_mem_weightedHomogeneousSubmodule g)) ih

/-- Multiplying the generators of a free algebra by scalars preserves weighted homogeneous
elements and their degrees. -/
lemma lift_smul_ι_mem_weightedHomogeneousSubmodule (c : X → R) {n : M} {x : FreeAlgebra R X}
    (hx : x ∈ weightedHomogeneousSubmodule R deg n) :
    lift R (fun g => c g • ι R g) x ∈
      weightedHomogeneousSubmodule R deg n := by
  refine map_mem_of_forall_prod_mem (lift R fun g => c g • ι R g).toLinearMap ?_ hx
  rintro l rfl
  rw [AlgHom.toLinearMap_apply, map_list_prod, List.map_map]
  simpa only [Function.comp_def, lift_ι_apply] using
    prod_map_smul_ι_mem_weightedHomogeneousSubmodule c l

end FreeAlgebra

/-! ## Change of coefficients -/

namespace FreeAlgebra

variable {R S X M : Type*} [CommSemiring R] [CommSemiring S] [AddMonoid M] (f : R →+* S)
  {deg : X → M}

/-- Change of coefficients preserves weighted homogeneous elements and their degrees. -/
lemma map_mem_weightedHomogeneousSubmodule {n : M} {x : FreeAlgebra R X}
    (hx : x ∈ weightedHomogeneousSubmodule R deg n) :
    map f x ∈ weightedHomogeneousSubmodule S deg n :=
  map_mem_of_forall_prod_mem { map f with map_smul' := map_smul f } (fun l hl =>
    hl ▸ map_prod_map_ι f l ▸ prod_map_ι_mem_weightedHomogeneousSubmodule l) hx

end FreeAlgebra
