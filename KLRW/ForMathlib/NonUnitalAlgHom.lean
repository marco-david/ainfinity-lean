/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.RingTheory.Congruence.Hom

/-! # Non-unital homomorphisms of algebras: sums, corners and quotients

Three general constructions of homomorphisms of algebras that need not preserve the unit. They do
not mention anything specific to KLRW algebras and are candidates for Mathlib.

* `NonUnitalAlgHom.sumOfOrthogonal f`: the sum of homomorphisms `f i` whose values multiply to zero
  for different indices. It is again a homomorphism.
* `AlgHom.mulIdempotent f c`: for an idempotent `c` that commutes with the values of a homomorphism
  `f : A →ₐ[R] B`, the map `x ↦ c * f x`. It sends `1` to `c`, so it is a unital homomorphism to the
  corner `c * B * c`.
* `RingCon.liftNonUnital c f`: a non-unital homomorphism that is constant on the classes of a ring
  congruence, as a homomorphism from the quotient. Mathlib has the unital version, `RingCon.liftₐ`.
-/

@[expose] public section

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- The sum of homomorphisms `f i` whose values multiply to zero for different indices. -/
def NonUnitalAlgHom.sumOfOrthogonal {ι : Type*} [Fintype ι] (f : ι → A →ₙₐ[R] B)
    (h : ∀ i j, i ≠ j → ∀ x y, f i x * f j y = 0) : A →ₙₐ[R] B where
  toFun x := ∑ i, f i x
  map_smul' r x := by simp [Finset.smul_sum]
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_mul' x y := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_eq_single i fun j hj => h i j hj.symm x y, map_mul]

@[simp] lemma NonUnitalAlgHom.sumOfOrthogonal_apply {ι : Type*} [Fintype ι] (f : ι → A →ₙₐ[R] B)
    (h : ∀ i j, i ≠ j → ∀ x y, f i x * f j y = 0) (x : A) :
    NonUnitalAlgHom.sumOfOrthogonal f h x = ∑ i, f i x := rfl

/-- For an idempotent `c` that commutes with the values of a homomorphism `f` of algebras, the
homomorphism `x ↦ c * f x`. It sends `1` to `c`. -/
def AlgHom.mulIdempotent (f : A →ₐ[R] B) (c : B) (hc : IsIdempotentElem c)
    (h : ∀ x, Commute c (f x)) : A →ₙₐ[R] B where
  toFun x := c * f x
  map_smul' r x := by simp
  map_zero' := by simp
  map_add' x y := by simp [mul_add]
  map_mul' x y := by rw [(h x).symm.mul_mul_mul_comm, hc.eq, map_mul]

@[simp] lemma AlgHom.mulIdempotent_apply (f : A →ₐ[R] B) (c : B) (hc : IsIdempotentElem c)
    (h : ∀ x, Commute c (f x)) (x : A) : f.mulIdempotent c hc h x = c * f x := rfl

/-- The homomorphism on the quotient of an algebra by a ring congruence that is induced by a
homomorphism `f` constant on the classes. Here `f` need not preserve the unit. -/
def RingCon.liftNonUnital (c : RingCon A) (f : A →ₙₐ[R] B)
    (h : ∀ x y, c x y → f x = f y) : c.Quotient →ₙₐ[R] B where
  toFun := Quotient.lift f h
  map_smul' r := Quotient.ind fun x => map_smul f r x
  map_zero' := map_zero f
  map_add' := Quotient.ind₂ fun x y => map_add f x y
  map_mul' := Quotient.ind₂ fun x y => map_mul f x y

@[simp] lemma RingCon.liftNonUnital_coe (c : RingCon A) (f : A →ₙₐ[R] B)
    (h : ∀ x y, c x y → f x = f y) (x : A) : c.liftNonUnital f h (x : c.Quotient) = f x := rfl
