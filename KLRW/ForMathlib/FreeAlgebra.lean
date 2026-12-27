/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Algebra.FreeAlgebra

/-! # Change of coefficients of a free algebra

A ring homomorphism `f : R →+* S` induces a ring homomorphism from the free algebra on `X` over `R`
to the free algebra on `X` over `S`. This does not mention anything specific to KLRW algebras and is
a candidate for Mathlib.

## Main definitions

* `FreeAlgebra.map f`: the ring homomorphism `FreeAlgebra R X →+* FreeAlgebra S X` that applies
  `f : R →+* S` to the coefficients and fixes the generators. It is semilinear over `f`
  (`FreeAlgebra.map_smul`).

## Main statements

* `FreeAlgebra.ringHom_ext`: ring homomorphisms out of the free algebra agree if they agree on
  scalars and on the generators.
* `FreeAlgebra.map_id`, `FreeAlgebra.map_comp`: functoriality in the ring homomorphism.
-/

@[expose] public section

namespace FreeAlgebra

variable {R S T X : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T] (f : R →+* S)

/-- The change of coefficients of the free algebra on `X` along `f : R →+* S`: the ring
homomorphism `FreeAlgebra R X →+* FreeAlgebra S X` that applies `f` to the coefficients and fixes
the generators. It is the lift of the generators to `FreeAlgebra S X`, regarded as an `R`-algebra
through `f`. -/
def map : FreeAlgebra R X →+* FreeAlgebra S X :=
  letI : Algebra R (FreeAlgebra S X) := Algebra.compHom _ f
  (lift R (ι S)).toRingHom

@[simp] lemma map_ι (x : X) : map f (ι R x) = ι S x :=
  letI : Algebra R (FreeAlgebra S X) := Algebra.compHom _ f
  lift_ι_apply (ι S) x

@[simp] lemma map_algebraMap (c : R) :
    map f (algebraMap R (FreeAlgebra R X) c) = algebraMap S (FreeAlgebra S X) (f c) :=
  letI : Algebra R (FreeAlgebra S X) := Algebra.compHom _ f
  (lift R (ι S)).commutes c

/-- Change of coefficients is `f`-semilinear. -/
@[simp] lemma map_smul (c : R) (x : FreeAlgebra R X) : map f (c • x) = f c • map f x := by
  rw [Algebra.smul_def, _root_.map_mul, map_algebraMap, ← Algebra.smul_def]

/-- Two ring homomorphisms out of the free algebra agree if they agree on scalars and on the
generators. -/
lemma ringHom_ext {A : Type*} [Semiring A] {F G : FreeAlgebra R X →+* A}
    (h₀ : ∀ c, F (algebraMap R _ c) = G (algebraMap R _ c)) (h₁ : ∀ x, F (ι R x) = G (ι R x)) :
    F = G := by
  ext x
  induction x using FreeAlgebra.induction with
  | grade0 c => exact h₀ c
  | grade1 x => exact h₁ x
  | mul a b ha hb => rw [_root_.map_mul, _root_.map_mul, ha, hb]
  | add a b ha hb => rw [_root_.map_add, _root_.map_add, ha, hb]

@[simp] lemma map_id : map (X := X) (RingHom.id R) = RingHom.id _ :=
  ringHom_ext (fun c => by simp) (fun x => by simp)

lemma map_comp (g : S →+* T) : map (X := X) (g.comp f) = (map g).comp (map f) :=
  ringHom_ext (fun c => by simp) (fun x => by simp)

/-- Change of coefficients sends a product of generators to the same product of generators. -/
lemma map_prod_map_ι (l : List X) : map f (l.map (ι R)).prod = (l.map (ι S)).prod := by
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun x _ => map_ι f x)

end FreeAlgebra
