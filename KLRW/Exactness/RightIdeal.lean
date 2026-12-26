/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.WordSpan
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-! # Right ideals of the KLRW algebra, and morphisms that span modulo a right ideal

A submodule of the KLRW algebra `A` that is stable under right multiplication by the idempotents
of the objects and by the generators is a right ideal, because the words in the generators span
`A`. It follows that a family of morphisms `φ i : Y i ⟶ X` spans `e_X A` modulo a right ideal `B`,
if the sum of `B` and its span contains `e_X` and the products of the `φ i` with the generators.

## Main statements

* `KLRW.mul_mem_of_forall_mul_wordMorph_mem`: the criterion for a right ideal.
* `KLRW.idemMorph_mul_mem_span_sup`: `e_X A` is spanned by the `φ i` modulo `B`.
* `KLRW.exists_mem_mul_idemMorph_eq`: a morphism to `X` from an object that is none of the `Y i`
  comes from `B`.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

/-! ### Right ideals of the KLRW algebra -/

/-- A submodule of the KLRW algebra that is stable under right multiplication by the idempotents
`e_M` and by the generators is stable under right multiplication by every word. -/
lemma mul_wordMorph_mem_of_forall_mul_wordMorph_mem {K : Submodule S (KLRWAlg θ P)}
    (hid : ∀ x ∈ K, ∀ M : KLRWObject P, x * idemMorph θ M ∈ K)
    (hgen : ∀ x ∈ K, ∀ (M : KLRWObject P) (op : StrandGenOp P), x * wordMorph θ M [op] ∈ K)
    {x : KLRWAlg θ P} (hx : x ∈ K) (M : KLRWObject P) (ops : List (StrandGenOp P)) :
    x * wordMorph θ M ops ∈ K := by
  induction ops generalizing x with
  | nil => exact hid x hx M
  | cons op ops ih =>
    rw [wordMorph_cons, ← mul_assoc]
    exact ih (hgen x hx _ op)

/-- Two morphisms of the KLRW category that do not fit together multiply to zero. -/
lemma mul_eq_zero_of_mem_klrwHom_of_ne {M N N' X : KLRWObject P} {x y : KLRWAlg θ P}
    (hx : x ∈ klrwHom θ N' X) (hy : y ∈ klrwHom θ M N) (h : N' ≠ N) : x * y = 0 := by
  rw [← mul_idemMorph_of_mem x hx, ← idemMorph_mul_of_mem y hy, mul_assoc,
    ← mul_assoc (idemMorph θ N'), completeOrthogonalIdempotents_idemMorph.ortho h, zero_mul,
    mul_zero]

/-- A submodule of the KLRW algebra that is stable under right multiplication by the idempotents
`e_M` and by the generators is stable under right multiplication by every element. -/
theorem mul_mem_of_forall_mul_wordMorph_mem {K : Submodule S (KLRWAlg θ P)}
    (hid : ∀ x ∈ K, ∀ M : KLRWObject P, x * idemMorph θ M ∈ K)
    (hgen : ∀ x ∈ K, ∀ (M : KLRWObject P) (op : StrandGenOp P), x * wordMorph θ M [op] ∈ K)
    {x : KLRWAlg θ P} (hx : x ∈ K) (y : KLRWAlg θ P) : x * y ∈ K := by
  suffices h : (⊤ : Submodule S (KLRWAlg θ P)) ≤ K.comap (LinearMap.mulLeft S x) from
    h (Submodule.mem_top (x := y))
  rw [← span_wordMorph_eq_top, Submodule.span_le]
  rintro _ ⟨M, ops, rfl⟩
  exact mul_wordMorph_mem_of_forall_mul_wordMorph_mem hid hgen hx M ops

/-- The span of a set that is stable under right multiplication is stable under right
multiplication. -/
lemma mul_mem_span_of_forall_mul_mem {D : Set (KLRWAlg θ P)} (hD : ∀ x ∈ D, ∀ y, x * y ∈ D)
    {x : KLRWAlg θ P} (hx : x ∈ Submodule.span S D) (y : KLRWAlg θ P) :
    x * y ∈ Submodule.span S D := by
  suffices h : Submodule.span S D ≤ (Submodule.span S D).comap (LinearMap.mulRight S y) from h hx
  exact Submodule.span_le.2 fun d hd => Submodule.subset_span (hD d hd y)

/-- The span of a subset of a two-sided ideal lies in the ideal. -/
lemma mem_twoSidedIdeal_of_mem_span {D : Set (KLRWAlg θ P)} {I : TwoSidedIdeal (KLRWAlg θ P)}
    (hD : ∀ x ∈ D, x ∈ I) {x : KLRWAlg θ P} (hx : x ∈ Submodule.span S D) : x ∈ I := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hD x hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx => exact Algebra.smul_def c x ▸ I.mul_mem_left _ _ hx

/-- An element of `U + B`, where `B` lies in a two-sided ideal `I`, is an element of `U` modulo
`I`. -/
lemma exists_sub_mem_of_mem_sup {U B : Submodule S (KLRWAlg θ P)}
    {I : TwoSidedIdeal (KLRWAlg θ P)} (hB : ∀ b ∈ B, b ∈ I) {x : KLRWAlg θ P} (hx : x ∈ U ⊔ B) :
    ∃ u ∈ U, x - u ∈ I := by
  obtain ⟨u, hu, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  exact ⟨u, hu, by simpa only [add_sub_cancel_left] using hB b hb⟩

/-- The product of a morphism with an idempotent `e_M` is the morphism or zero, so it lies in
every submodule that contains the morphism. -/
lemma mul_idemMorph_mem_of_mem_klrwHom {K : Submodule S (KLRWAlg θ P)} {N X : KLRWObject P}
    {x : KLRWAlg θ P} (hx : x ∈ klrwHom θ N X) (hK : x ∈ K) (M : KLRWObject P) :
    x * idemMorph θ M ∈ K := by
  obtain rfl | h := eq_or_ne N M
  · rwa [mul_idemMorph_of_mem x hx]
  · rw [mul_eq_zero_of_mem_klrwHom_of_ne hx idemMorph_mem_klrwHom h]
    exact zero_mem _

/-! ### Morphisms that span modulo a right ideal -/

section RightIdeal

variable {ι' : Type*} {X : KLRWObject P} {Y : ι' → KLRWObject P} {φ : ι' → KLRWAlg θ P}
variable {B : Submodule S (KLRWAlg θ P)}

/-- A combination of morphisms `φ i` from objects `Y i`, restricted to an object that is none of
the `Y i`, is zero. -/
lemma mul_idemMorph_eq_zero_of_mem_span (hφ : ∀ i, φ i ∈ klrwHom θ (Y i) X) {Z : KLRWObject P}
    (hZ : ∀ i, Y i ≠ Z) {u : KLRWAlg θ P} (hu : u ∈ Submodule.span S (Set.range φ)) :
    u * idemMorph θ Z = 0 := by
  suffices h : Submodule.span S (Set.range φ) ≤
      LinearMap.ker (LinearMap.mulRight S (idemMorph θ Z)) from h hu
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact mul_eq_zero_of_mem_klrwHom_of_ne (hφ i) idemMorph_mem_klrwHom (hZ i)

/-- The sum of the span of a family `φ` and a right ideal `B` is stable under right
multiplication by an element `z` if the products `φ i * z` lie in it. -/
lemma mul_mem_span_sup (hB : ∀ b ∈ B, ∀ y, b * y ∈ B) {z : KLRWAlg θ P}
    (h : ∀ i, φ i * z ∈ Submodule.span S (Set.range φ) ⊔ B) {x : KLRWAlg θ P}
    (hx : x ∈ Submodule.span S (Set.range φ) ⊔ B) :
    x * z ∈ Submodule.span S (Set.range φ) ⊔ B := by
  suffices hle : Submodule.span S (Set.range φ) ⊔ B ≤
      (Submodule.span S (Set.range φ) ⊔ B).comap (LinearMap.mulRight S z) from hle hx
  refine sup_le (Submodule.span_le.2 ?_) fun b hb => Submodule.mem_sup_right (hB b hb z)
  rintro _ ⟨i, rfl⟩
  exact h i

variable (hφ : ∀ i, φ i ∈ klrwHom θ (Y i) X) (hB : ∀ b ∈ B, ∀ y, b * y ∈ B)
  (hX : idemMorph θ X ∈ Submodule.span S (Set.range φ) ⊔ B)
  (hgen : ∀ (i : ι') (M : KLRWObject P) (op : StrandGenOp P),
    φ i * wordMorph θ M [op] ∈ Submodule.span S (Set.range φ) ⊔ B)

include hφ hB hX hgen in
/-- **The morphisms span modulo a right ideal.** Let `B` be a right ideal such that the sum of
`B` and the span of the morphisms `φ i` to `X` contains `e_X` and the products of the `φ i` with
the generators. Then every element of `e_X A` is a combination of the `φ i` plus an element of
`B`. -/
theorem idemMorph_mul_mem_span_sup (x : KLRWAlg θ P) :
    idemMorph θ X * x ∈ Submodule.span S (Set.range φ) ⊔ B :=
  mul_mem_of_forall_mul_wordMorph_mem
    (fun _ hy M => mul_mem_span_sup hB (fun i => mul_idemMorph_mem_of_mem_klrwHom (hφ i)
      (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i))) M) hy)
    (fun _ hy M op => mul_mem_span_sup hB (fun i => hgen i M op) hy) hX x

include hφ hB hX hgen in
/-- In the situation of `idemMorph_mul_mem_span_sup`, a morphism to `X` from an object that is
not the source of one of the `φ i` is an element of `B`, restricted to this object. -/
theorem exists_mem_mul_idemMorph_eq {Z : KLRWObject P} (hZ : ∀ i, Y i ≠ Z) {x : KLRWAlg θ P}
    (hx : x ∈ klrwHom θ Z X) : ∃ b ∈ B, b * idemMorph θ Z = x := by
  obtain ⟨u, hu, b, hb, h⟩ := Submodule.mem_sup.1 (idemMorph_mul_mem_span_sup hφ hB hX hgen x)
  refine ⟨b, hb, ?_⟩
  rw [← (mem_klrwHom_iff x).1 hx, ← h, add_mul, mul_idemMorph_eq_zero_of_mem_span hφ hZ hu,
    zero_add]

end RightIdeal

end KLRW
