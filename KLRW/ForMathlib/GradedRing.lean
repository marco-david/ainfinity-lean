/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.RingTheory.GradedAlgebra.RingHom

/-! # Gradings of rings from ring homomorphisms into the direct sum

Mathlib grades the tensor, exterior and Clifford algebras by `GradedAlgebra.ofAlgHom`: the
decomposition is an algebra homomorphism `A →ₐ[R] ⨁ i, 𝒜 i`, which comes from the universal
property of `A`. This file has the version for a ring homomorphism `A →+* ⨁ i, 𝒜 i`, whose
components are additive submonoids or subgroups instead of submodules over a ring in degree `0`.
It also has the tools to write down such homomorphisms when the scalars of `A` are graded. Nothing
here is specific to KLRW algebras, and the file is a candidate for Mathlib.

## Main definitions

* `GradedRing.ofRingHom`: a ring homomorphism `A →+* ⨁ i, 𝒜 i` that is inverse to the canonical
  map makes `A` a graded ring.
* `GradedRingHom.toDirectSum f`: the ring homomorphism `A →+* ⨁ i, ℬ i` that sends `a ∈ 𝒜 i` to
  `f a` in degree `i`, for a graded ring homomorphism `f : 𝒜 →+*ᵍ ℬ`. The ring `A` is graded by
  `𝒜`, but the components `ℬ i` need not decompose their ring.

## Main statements

* `DirectSum.of_eq_of_coe_eq`: elements of two components with the same underlying element agree in
  the direct sum if the two degrees agree or the element is zero.
* `GradedRingHom.commute_toDirectSum`: if the values of `f` are central, then so are those of
  `f.toDirectSum`.
-/

@[expose] public section

open DirectSum Graded

variable {ι A B σ τ : Type*} [DecidableEq ι]

/-- Elements of the components of degrees `i` and `j` with the same underlying element agree in the
direct sum if `i = j` or if the element is zero. -/
lemma DirectSum.of_eq_of_coe_eq [AddCommMonoid A] [SetLike σ A] [AddSubmonoidClass σ A]
    {𝒜 : ι → σ} {i j : ι} {x : 𝒜 i} {y : 𝒜 j} (hxy : (x : A) = y) (h : i = j ∨ (x : A) = 0) :
    of (fun i => 𝒜 i) i x = of (fun i => 𝒜 i) j y := by
  obtain rfl | hx := h
  · rw [Subtype.ext hxy]
  · rw [ZeroMemClass.coe_eq_zero.1 hx, ZeroMemClass.coe_eq_zero.1 (hxy.symm.trans hx), map_zero,
      map_zero]

variable [AddMonoid ι] [Semiring A] [SetLike σ A] [AddSubmonoidClass σ A]

/-- A helper to construct a `GradedRing` when the `SetLike.GradedMonoid` structure is already
available: a ring homomorphism into the direct sum of the components that is inverse to the
canonical map is a decomposition. This is `GradedAlgebra.ofAlgHom` for components that are only
closed under addition.

See note [reducible non-instances]. -/
abbrev GradedRing.ofRingHom (𝒜 : ι → σ) [SetLike.GradedMonoid 𝒜] (decompose : A →+* ⨁ i, 𝒜 i)
    (right_inv : (DirectSum.coeRingHom 𝒜).comp decompose = RingHom.id A)
    (left_inv : ∀ i (x : 𝒜 i), decompose (x : A) = DirectSum.of (fun i => ↥(𝒜 i)) i x) :
    GradedRing 𝒜 where
  decompose' := decompose
  left_inv := RingHom.congr_fun right_inv
  right_inv := by
    suffices decompose.comp (DirectSum.coeRingHom 𝒜) = RingHom.id _ from RingHom.congr_fun this
    ext i x : 2
    exact (decompose.congr_arg <| DirectSum.coeRingHom_of _ _ _).trans (left_inv i x)

namespace GradedRingHom

variable [Semiring B] [SetLike τ B] [AddSubmonoidClass τ B] {𝒜 : ι → σ} {ℬ : ι → τ}
  [GradedRing 𝒜] [SetLike.GradedMonoid ℬ] (f : 𝒜 →+*ᵍ ℬ)

/-- The ring homomorphism from a graded ring into the direct sum of the components `ℬ i` that a
graded ring homomorphism `f` induces: it sends an element `a` of degree `i` to `f a` in degree
`i`. The components `ℬ i` need not be independent, nor span the target of `f`. -/
def toDirectSum : A →+* ⨁ i, ℬ i :=
  (DirectSum.toSemiring (fun i => (of (fun i => ℬ i) i).comp (f.gradedAddHom i))
    (of_eq_of_coe_eq (map_one f) (.inl rfl)) fun a b =>
      (of_eq_of_coe_eq (map_mul f (a : A) b) (.inl rfl)).trans (of_mul_of _ _).symm).comp
    (decomposeRingEquiv 𝒜).toRingHom

lemma toDirectSum_of_mem {i : ι} {a : A} (ha : a ∈ 𝒜 i) :
    f.toDirectSum a = of (fun i => ℬ i) i ⟨f a, map_mem f ha⟩ := by
  change DirectSum.toAddMonoid _ (decompose 𝒜 a) = _
  rw [decompose_of_mem 𝒜 ha, DirectSum.toAddMonoid_of]
  rfl

/-- The sum of the components of `f.toDirectSum a` is `f a`. -/
@[simp]
lemma coeRingHom_toDirectSum (a : A) : DirectSum.coeRingHom ℬ (f.toDirectSum a) = f a := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous a => rw [toDirectSum_of_mem f a.2, coeRingHom_of]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

end GradedRingHom

/-- If the values of a graded ring homomorphism `f` are central and the degrees commute, then the
values of `f.toDirectSum` are central. -/
lemma GradedRingHom.commute_toDirectSum {ι : Type*} [DecidableEq ι] [AddCommMonoid ι] [Semiring B]
    [SetLike τ B] [AddSubmonoidClass τ B] {𝒜 : ι → σ} {ℬ : ι → τ} [GradedRing 𝒜]
    [SetLike.GradedMonoid ℬ] (f : 𝒜 →+*ᵍ ℬ) (hf : ∀ a b, Commute (f a) b) (a : A)
    (x : ⨁ i, ℬ i) : Commute (f.toDirectSum a) x := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | homogeneous a =>
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => exact hx.add_right hy
    | of j y =>
      rw [toDirectSum_of_mem f a.2, Commute, SemiconjBy, of_mul_of, of_mul_of]
      exact of_eq_of_coe_eq (hf a y) (.inl (add_comm _ _))
