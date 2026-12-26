/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-! # Gradings and coactions of the monoid of degrees

Let `M` be a monoid and let `A[M]` be the monoid algebra. A grading of a semiring `A` by `M` gives
a homomorphism `A → A[M]`, the *coaction*, that sends an element `a` of degree `n` to
`single n a`. Conversely, additive submonoids `𝒜 n` that span `A` form a grading if there is an
additive map `A → A[M]` with this property: the coefficient at `n` is the component of degree `n`.

## Main definitions

* `GradedRing.coaction ℛ`: the coaction of a graded semiring.

## Main statements

* `DirectSum.isInternal_of_coaction`: additive submonoids that span `A` and have a coaction are its
  internal direct sum.
-/

@[expose] public section

noncomputable section

open AddMonoidAlgebra DirectSum

/-- The coaction of the degrees on a graded ring: an element `c` of degree `i` is sent to
`single i c`. -/
def GradedRing.coaction {M R τ : Type*} [DecidableEq M] [AddMonoid M] [Semiring R] [SetLike τ R]
    [AddSubmonoidClass τ R] (ℛ : M → τ) [GradedRing ℛ] : R →+* AddMonoidAlgebra R M :=
  (DirectSum.toSemiring (fun i => (singleAddHom i).comp (AddSubmonoidClass.subtype (ℛ i))) rfl
    fun _ _ => (single_mul_single _ _ _ _).symm).comp
    (decomposeRingEquiv ℛ).toRingHom

lemma GradedRing.coaction_of_mem {M R τ : Type*} [DecidableEq M] [AddMonoid M] [Semiring R]
    [SetLike τ R] [AddSubmonoidClass τ R] (ℛ : M → τ) [GradedRing ℛ] {i : M} {c : R}
    (hc : c ∈ ℛ i) : coaction ℛ c = single i c := by
  change DirectSum.toAddMonoid _ (decompose ℛ c) = _
  rw [decompose_of_mem ℛ hc, DirectSum.toAddMonoid_of]
  rfl

namespace DirectSum

variable {A M τ : Type*} [DecidableEq M] [Semiring A] [SetLike τ A] [AddSubmonoidClass τ A]
  {𝒜 : M → τ} {φ : A →+ AddMonoidAlgebra A M}

/-- The coefficients of a coaction recover the summands of a sum of homogeneous elements. -/
lemma coeff_coaction_coeAddMonoidHom (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a = single n a)
    (f : ⨁ i, 𝒜 i) (m : M) : (φ (DirectSum.coeAddMonoidHom 𝒜 f)).coeff m = f m := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rw [coeAddMonoidHom_of, coe_of_apply, hφ i x x.2, coeff_single, Finsupp.single_apply]
    split_ifs <;> rfl
  | add f g hf hg => simp [hf, hg]

/-- Additive submonoids that span `A` are its internal direct sum if an additive map `A → A[M]`
sends every `a ∈ 𝒜 n` to `single n a`. -/
theorem isInternal_of_coaction (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a = single n a)
    (h : ∀ a, a ∈ AddMonoidHom.mrange (DirectSum.coeAddMonoidHom 𝒜)) :
    DirectSum.IsInternal 𝒜 :=
  ⟨fun f g hfg => DFinsupp.ext fun m => Subtype.ext <| by
    rw [← coeff_coaction_coeAddMonoidHom hφ, hfg, coeff_coaction_coeAddMonoidHom hφ], h⟩

end DirectSum
