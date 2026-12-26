/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs

/-! # Extension of linear maps along a semilinear map of bases

Let `φ : M → M'` be a map that is semilinear over a ring homomorphism `f : R →+* S` and carries a
basis of `M` to a basis of `M'`. Then linear maps on `M` extend uniquely to linear maps on `M'`.
The kernel and the image of such a map are studied in `KLRW/ForMathlib/SemilinearBasis.lean`.

## Main statements

* `Module.Basis.exists_linearMap_apply_eq`: the extension.
* `Module.Basis.linearMap_ext_of_apply_eq`, `Module.Basis.linearMap_apply_eq_of_apply_eq`: its
  uniqueness, for maps and pointwise.
-/

@[expose] public section

namespace Module.Basis

variable {ι R S M M' N N' : Type*} [Semiring R] [Semiring S] {f : R →+* S}
variable [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module S M']
variable [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module S N']

/-- **Extension of scalars of a linear map, on bases.** Let `φ : M → M'` be semilinear over
`f : R →+* S` and carry a basis of `M` to a basis of `M'`. For an `R`-linear map `u : M → N` and
a semilinear map `ψ : N → N'` there is an `S`-linear map `u' : M' → N'` with
`u' ∘ φ = ψ ∘ u`. -/
theorem exists_linearMap_apply_eq (b : Basis ι R M) (b' : Basis ι S M') {φ : M →ₛₗ[f] M'}
    (hφ : ∀ i, φ (b i) = b' i) (u : M →ₗ[R] N) (ψ : N →ₛₗ[f] N') :
    ∃ u' : M' →ₗ[S] N', ∀ x, u' (φ x) = ψ (u x) := by
  refine ⟨b'.constr ℕ fun i => ψ (u (b i)), fun x => ?_⟩
  have key : ((b'.constr ℕ fun i => ψ (u (b i))).comp φ : M →ₛₗ[f] N') = ψ.comp u :=
    b.ext fun i => by simp [hφ]
  exact LinearMap.congr_fun key x

/-- Two linear maps on `M'` that agree on the image of a semilinear map `φ : M → M'` which
carries a basis of `M` to a basis of `M'` are equal. -/
theorem linearMap_ext_of_apply_eq (b : Basis ι R M) (b' : Basis ι S M') {φ : M →ₛₗ[f] M'}
    (hφ : ∀ i, φ (b i) = b' i) {u' v' : M' →ₗ[S] N'} (h : ∀ x, u' (φ x) = v' (φ x)) :
    u' = v' :=
  b'.ext fun i => by rw [← hφ]; exact h (b i)

/-- The pointwise form of `Module.Basis.linearMap_ext_of_apply_eq`. -/
theorem linearMap_apply_eq_of_apply_eq (b : Basis ι R M) (b' : Basis ι S M') {φ : M →ₛₗ[f] M'}
    (hφ : ∀ i, φ (b i) = b' i) (u' v' : M' →ₗ[S] N') (h : ∀ x, u' (φ x) = v' (φ x)) (y : M') :
    u' y = v' y :=
  LinearMap.congr_fun (b.linearMap_ext_of_apply_eq b' hφ h) y

end Module.Basis
