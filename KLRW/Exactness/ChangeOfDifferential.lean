/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.IntervalResolution

/-! # Changing the differential of a complex

Let `T` be an `IdempotentSumComplex` in the KLRW category, with algebra `A = KLRWAlg θ P`. This
file changes its differential and keeps the summands, their objects, degrees and idempotents. A
differential is described by its matrix of left components (`IsLeftDifferential`), and a matrix with
these properties gives a new complex (`withLeftComponents`). Whether an interval of a rank function
is a resolution (`IsResolutionOn`) only depends on the components inside the interval.

The counterpart for the objects is `KLRW/Exactness/ChangeOfObjects.lean`.

## Main definitions

* `KLRW.IsLeftDifferential`: a matrix of elements of `A` is the matrix of left components of a
  differential on the summands of `T`.
* `KLRW.withLeftComponents`: the complex with the summands of `T` and the given left components.

## Main statements

* `KLRW.isResolutionOn_withLeftComponents_iff`: `IsResolutionOn` only depends on the components
  inside the interval.
* `KLRW.IsLeftDifferential.of_withLeftComponents`: which matrices are differentials on the summands
  of a complex does not depend on its differential.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable (T : IdempotentSumComplex (KLRWCat θ P))

/-! ### Changing the differential -/

/-- The matrix `c` of elements of `A` is the matrix of left components of a differential on the
summands of `T`: its entries are morphisms between the objects of the summands that lower the degree
by one and are compatible with the idempotents, and its square is zero. -/
structure IsLeftDifferential (c : T.ι → T.ι → KLRWAlg θ P) : Prop where
  /-- The entry at `(a, b)` is a morphism from the object of `b` to the object of `a`. -/
  mem : ∀ a b, c a b ∈ klrwHom θ (T.obj b).toKLRWObject (T.obj a).toKLRWObject
  /-- The differential lowers the degree by one. -/
  eq_zero : ∀ a b, T.deg a ≠ T.deg b + 1 → c a b = 0
  /-- The entries are compatible with the idempotents of the rows. -/
  idem_mul : ∀ a b, leftIdem T a * c a b = c a b
  /-- The entries are compatible with the idempotents of the columns. -/
  mul_idem : ∀ a b, c a b * leftIdem T b = c a b
  /-- The square of the matrix is zero. -/
  sum_mul : ∀ a b, ∑ i, c a i * c i b = 0

/-- The left components of `T` are the left components of a differential. -/
lemma isLeftDifferential_leftComponent : IsLeftDifferential T (leftComponent T) where
  mem := leftComponent_mem_klrwHom T
  eq_zero _ _ h := leftComponent_eq_zero T h
  idem_mul := leftIdem_mul_leftComponent T
  mul_idem := leftComponent_mul_leftIdem T
  sum_mul := sum_leftComponent_mul_leftComponent T

/-- The complex with the summands of `T` (the same objects, degrees and idempotents) and the
differential with left components `c`. The component from `a` to `b` is the reflection of
`c a b`. -/
@[reducible]
noncomputable def withLeftComponents (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c) :
    IdempotentSumComplex (KLRWCat θ P) where
  ι := T.ι
  deg := T.deg
  obj := T.obj
  idem := T.idem
  idem_idem := T.idem_idem
  d a b := ⟨(KLRWAlg.flip θ (c a b)).unop, KLRWAlg.unop_flip_mem_klrwHom θ (hc.mem a b)⟩
  d_eq_zero a b h := KLRWCat.hom_ext <| by
    simp only [hc.eq_zero a b h, map_zero, MulOpposite.unop_zero, KLRWCat.zero_val]
  idem_comp_d a b := KLRWCat.hom_ext <| by
    have h := congrArg (fun x => (KLRWAlg.flip θ x).unop) (hc.idem_mul a b)
    simp only [unop_flip_mul, leftIdem, KLRWAlg.unop_flip_unop_flip] at h
    exact h
  d_comp_idem a b := KLRWCat.hom_ext <| by
    have h := congrArg (fun x => (KLRWAlg.flip θ x).unop) (hc.mul_idem a b)
    simp only [unop_flip_mul, leftIdem, KLRWAlg.unop_flip_unop_flip] at h
    exact h
  sum_d_comp_d a b := KLRWCat.hom_ext <| by
    simp only [KLRWCat.sum_val, KLRWCat.comp_val, ← unop_flip_mul, ← Finset.unop_sum, ← map_sum,
      hc.sum_mul, map_zero, MulOpposite.unop_zero, KLRWCat.zero_val]

variable {T} {c : T.ι → T.ι → KLRWAlg θ P} (hc : IsLeftDifferential T c)

@[simp]
lemma leftComponent_withLeftComponents (a b : T.ι) :
    leftComponent (withLeftComponents T c hc) a b = c a b :=
  KLRWAlg.unop_flip_unop_flip θ (c a b)

@[simp]
lemma leftIdem_withLeftComponents (a : T.ι) :
    leftIdem (withLeftComponents T c hc) a = leftIdem T a := rfl

/-- Which matrices are differentials on the summands of `T` does not depend on the differential of
`T`. -/
lemma IsLeftDifferential.of_withLeftComponents {c' : T.ι → T.ι → KLRWAlg θ P}
    (hc' : IsLeftDifferential (withLeftComponents T c hc) c') : IsLeftDifferential T c' :=
  ⟨hc'.mem, hc'.eq_zero, hc'.idem_mul, hc'.mul_idem, hc'.sum_mul⟩

variable {rank : T.ι → ℕ} {lo hi n k : ℕ} {x : T.ι → KLRWAlg θ P}
variable {N : Submodule (KLRWAlg θ P) (T.ι → KLRWAlg θ P)}

/-- The terms of the subquotient complexes do not depend on the differential. -/
lemma leftModuleOn_withLeftComponents :
    leftModuleOn (withLeftComponents T c hc) rank lo hi n = leftModuleOn T rank lo hi n := rfl

/-- On the tuples of an interval, the differential of the interval only depends on the components
inside the interval. -/
lemma leftDOn_withLeftComponents
    (h : ∀ a b, lo ≤ rank a → rank a < hi → lo ≤ rank b → rank b < hi →
      c a b = leftComponent T a b)
    (hx : x ∈ leftModuleOn T rank lo hi n) :
    leftDOn (withLeftComponents T c hc) rank lo hi x = leftDOn T rank lo hi x := by
  refine sub_eq_zero.1 (funext fun b => ?_)
  rw [leftDOn_apply, leftDOn_apply, ← map_sub]
  refine congrFun (rankProj_eq_zero fun b hb hb' => ?_) b
  rw [Pi.sub_apply, sub_eq_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : lo ≤ rank a ∧ rank a < hi
  · rw [leftComponent_withLeftComponents, h a b ha.1 ha.2 hb hb']
  · rw [apply_eq_zero_of_mem_leftModuleOn hx ha, zero_mul, zero_mul]

/-- **Dependence on the components.** Whether an interval is a resolution only depends on the
components inside the interval. -/
theorem isResolutionOn_withLeftComponents_iff
    (h : ∀ a b, lo ≤ rank a → rank a < hi → lo ≤ rank b → rank b < hi →
      c a b = leftComponent T a b) :
    IsResolutionOn (withLeftComponents T c hc) rank lo hi k N ↔
      IsResolutionOn T rank lo hi k N := by
  have hd {n x} (hx : x ∈ leftModuleOn T rank lo hi n) := leftDOn_withLeftComponents hc h hx
  refine ⟨fun H => ?_, fun H => ?_⟩
  · exact H.comap_of_forall_mem (T' := T) (f := LinearMap.id) (g := LinearMap.id) H.le_deg
      (fun _ _ hx => hx) (fun _ _ hx => hx) (fun _ _ _ => rfl) (fun _ _ hx => (hd hx).symm)
      fun _ _ hx => hd hx
  · exact H.comap_of_forall_mem (T' := withLeftComponents T c hc) (f := LinearMap.id)
      (g := LinearMap.id) H.le_deg (fun _ _ hx => hx) (fun _ _ hx => hx) (fun _ _ _ => rfl)
      (fun _ _ hx => hd hx) fun _ _ hx => (hd hx).symm

end KLRW
