/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.IntervalResolution
public import KLRW.Exactness.ModuleComplex

/-! # Replacing the objects of a complex by isomorphic objects

Let `T` be an `IdempotentSumComplex` in the KLRW category, with algebra `A = KLRWAlg θ P`. Write
`O_a` for the object of the summand `a`, `ĝ_a` for its left idempotent (`leftIdem`) and `d̂_ab` for
the left components of the differential (`leftComponent`). Let `X_a` be further objects, with
mutually inverse isomorphisms given by elements `p_a ∈ e_{X_a} A e_{O_a}` and
`q_a ∈ e_{O_a} A e_{X_a}` (`IsObjectChange`). Then the objects `X_a`, the left idempotents
`p_a ĝ_a q_a` and the left components `p_a d̂_ab q_b` form a complex (`withObjects`) with the same
summands and degrees.

Right multiplication by the `q_a` is an isomorphism from the complex of projective left modules of
`T` to that of the new complex, and right multiplication by the `p_a` is its inverse. Both maps
commute with the differentials on all tuples, not only on the projective modules, and they are
inverse to each other on the projective modules. Hence one of the complexes is a resolution if and
only if the other one is, also on the intervals of a rank function (`IsResolutionOn`).

## Main definitions

* `KLRW.IsObjectChange`: the elements `p` and `q` are mutually inverse isomorphisms between the
  objects of the summands of `T` and the objects `X`.
* `KLRW.withObjects`: the complex with the objects `X`.
* `KLRW.tupleMulRight`: the right multiplication of a tuple by a tuple, component by component.
* `KLRW.leftModuleEquivWithObjects`: the isomorphism of the projective left modules of the two
  complexes, right multiplication by `q`.

## Main statements

* `KLRW.leftD_withObjects_tupleMulRight`, `KLRW.leftD_tupleMulRight`: right multiplication by `q`
  and by `p` commutes with the differentials.
* `KLRW.comap_range_leftDRestrict_withObjects`: the isomorphism of the projective modules identifies
  the boundaries of the two complexes.
* `KLRW.isTriangular_withObjects_iff`: the new complex is triangular if and only if `T` is.
* `KLRW.IsResolutionOn.comap`: transfer of resolutions along a chain map with a section.
* `KLRW.isResolutionOn_withObjects_iff`: an interval of the new complex is a resolution if and only
  if the interval of `T` is.
* `KLRW.exists_leftD_eq_of_withObjects`: exactness of the new complex implies exactness of `T`.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

/-! ### Right multiplication of tuples -/

section TupleMulRight

variable {ι A : Type*} [Semiring A]

/-- The right multiplication of the tuples `ι → A` by a tuple `r`, component by component. It is
linear for the left module structure. -/
def tupleMulRight (r : ι → A) : (ι → A) →ₗ[A] (ι → A) where
  toFun x a := x a * r a
  map_add' x y := funext fun a => add_mul (x a) (y a) (r a)
  map_smul' c x := funext fun a => mul_assoc c (x a) (r a)

@[simp]
lemma tupleMulRight_apply (r x : ι → A) (a : ι) : tupleMulRight r x a = x a * r a := rfl

/-- Right multiplication commutes with the projection onto an interval. -/
lemma rankProj_tupleMulRight (rank : ι → ℕ) (lo hi : ℕ) (r x : ι → A) :
    rankProj rank lo hi (tupleMulRight r x) = tupleMulRight r (rankProj rank lo hi x) :=
  funext fun a => by simp only [rankProj_apply, tupleMulRight_apply, ite_mul, zero_mul]

end TupleMulRight

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable (T : IdempotentSumComplex (KLRWCat θ P))

/-! ### Changing the objects -/

/-- The elements `p a` and `q a` are mutually inverse isomorphisms between the object `O_a` of the
summand `a` of `T` and the object `X a`: `p a ∈ e_{X a} A e_{O_a}`, `q a ∈ e_{O_a} A e_{X a}`,
`p a * q a = e_{X a}` and `q a * p a = e_{O_a}`. -/
structure IsObjectChange (X : T.ι → KLRWObject P) (p q : T.ι → KLRWAlg θ P) : Prop where
  /-- The element `p a` is a morphism from `O_a` to `X a`. -/
  left_mem : ∀ a, p a ∈ klrwHom θ (T.obj a).toKLRWObject (X a)
  /-- The element `q a` is a morphism from `X a` to `O_a`. -/
  right_mem : ∀ a, q a ∈ klrwHom θ (X a) (T.obj a).toKLRWObject
  /-- The product `p a * q a` is the idempotent of `X a`. -/
  left_mul_right : ∀ a, p a * q a = idemMorph θ (X a)
  /-- The product `q a * p a` is the idempotent of `O_a`. -/
  right_mul_left : ∀ a, q a * p a = idemMorph θ (T.obj a).toKLRWObject

variable {T} {X : T.ι → KLRWObject P} {p q : T.ι → KLRWAlg θ P}

namespace IsObjectChange

variable (h : IsObjectChange T X p q) {a b c : T.ι} {x y : KLRWAlg θ P}
include h

/-- The conjugate of a morphism between objects of `T` is a morphism between the new objects. -/
lemma conj_mem (hx : x ∈ klrwHom θ (T.obj b).toKLRWObject (T.obj a).toKLRWObject) :
    p a * x * q b ∈ klrwHom θ (X b) (X a) :=
  mul_mem_klrwHom (h.right_mem b) (mul_mem_klrwHom hx (h.left_mem a))

@[deprecated (since := "2026-12-28")]
alias mul_mul_mem := conj_mem

/-- The product `q a * p a` cancels on the left of a morphism to `O_a`. -/
lemma right_mul_left_mul {Y : KLRWObject P} (hx : x ∈ klrwHom θ Y (T.obj a).toKLRWObject) :
    q a * (p a * x) = x := by
  rw [← mul_assoc, h.right_mul_left, idemMorph_mul_of_mem x hx]

/-- The product `q b * p b` cancels on the right of a morphism from `O_b`. -/
lemma mul_right_mul_left {Y : KLRWObject P} (hx : x ∈ klrwHom θ (T.obj b).toKLRWObject Y) :
    x * q b * p b = x := by
  rw [mul_assoc, h.right_mul_left, mul_idemMorph_of_mem x hx]

/-- Conjugation is compatible with products. -/
lemma conj_mul_conj
    (hy : y ∈ klrwHom θ (T.obj c).toKLRWObject (T.obj b).toKLRWObject) :
    p a * x * q b * (p b * y * q c) = p a * (x * y) * q c := by
  simp only [← mul_assoc]
  rw [mul_assoc _ (q b), mul_assoc _ (q b * p b), h.right_mul_left, idemMorph_mul_of_mem y hy]

@[deprecated (since := "2026-12-28")]
alias mul_mul_mul_mul_mul := conj_mul_conj

/-- The conjugate of a morphism between objects of `T` is zero only if the morphism is. -/
lemma conj_eq_zero_iff
    (hx : x ∈ klrwHom θ (T.obj b).toKLRWObject (T.obj a).toKLRWObject) :
    p a * x * q b = 0 ↔ x = 0 := by
  refine ⟨fun h0 => ?_, fun h0 => by rw [h0, mul_zero, zero_mul]⟩
  rw [← h.right_mul_left_mul hx, ← h.mul_right_mul_left (mul_mem_klrwHom hx (h.left_mem a)),
    h0, zero_mul, mul_zero]

@[deprecated (since := "2026-12-28")]
alias mul_mul_eq_zero_iff := conj_eq_zero_iff

end IsObjectChange

variable (T X p q) in
/-- The complex with the summands and degrees of `T`, in which the object of the summand `a` is
replaced by the isomorphic object `X a`. The left idempotents are `p a * leftIdem T a * q a` and the
left components are `p a * leftComponent T a b * q b`; the idempotents and components of the complex
are the reflections of these elements. -/
@[reducible]
noncomputable def withObjects (h : IsObjectChange T X p q) :
    IdempotentSumComplex (KLRWCat θ P) where
  ι := T.ι
  deg := T.deg
  obj a := KLRWCat.of θ (X a)
  idem a := ⟨(KLRWAlg.flip θ (p a * leftIdem T a * q a)).unop,
    KLRWAlg.unop_flip_mem_klrwHom θ (h.conj_mem (leftIdem_mem_klrwHom T a))⟩
  idem_idem a := KLRWCat.hom_ext <| by
    simp only [KLRWCat.comp_val, ← unop_flip_mul,
      h.conj_mul_conj (leftIdem_mem_klrwHom T a), leftIdem_mul_leftIdem]
  d a b := ⟨(KLRWAlg.flip θ (p a * leftComponent T a b * q b)).unop,
    KLRWAlg.unop_flip_mem_klrwHom θ (h.conj_mem (leftComponent_mem_klrwHom T a b))⟩
  d_eq_zero a b hab := KLRWCat.hom_ext <| by
    simp only [leftComponent_eq_zero T hab, mul_zero, zero_mul, map_zero, MulOpposite.unop_zero,
      KLRWCat.zero_val]
  idem_comp_d a b := KLRWCat.hom_ext <| by
    simp only [KLRWCat.comp_val, ← unop_flip_mul,
      h.conj_mul_conj (leftComponent_mem_klrwHom T a b), leftIdem_mul_leftComponent]
  d_comp_idem a b := KLRWCat.hom_ext <| by
    simp only [KLRWCat.comp_val, ← unop_flip_mul,
      h.conj_mul_conj (leftIdem_mem_klrwHom T b), leftComponent_mul_leftIdem]
  sum_d_comp_d a c := KLRWCat.hom_ext <| by
    simp only [KLRWCat.sum_val, KLRWCat.comp_val, ← unop_flip_mul, ← Finset.unop_sum, ← map_sum,
      h.conj_mul_conj (leftComponent_mem_klrwHom T _ c), ← Finset.mul_sum, ← Finset.sum_mul,
      sum_leftComponent_mul_leftComponent, mul_zero, zero_mul, map_zero, MulOpposite.unop_zero,
      KLRWCat.zero_val]

variable (h : IsObjectChange T X p q)

/-- The object of the summand `a` of the new complex is `X a`. -/
lemma toKLRWObject_obj_withObjects (a : T.ι) :
    ((withObjects T X p q h).obj a).toKLRWObject = X a := rfl

@[simp]
lemma leftIdem_withObjects (a : T.ι) :
    leftIdem (withObjects T X p q h) a = p a * leftIdem T a * q a :=
  KLRWAlg.unop_flip_unop_flip θ _

@[simp]
lemma leftComponent_withObjects (a b : T.ι) :
    leftComponent (withObjects T X p q h) a b = p a * leftComponent T a b * q b :=
  KLRWAlg.unop_flip_unop_flip θ _

variable {rank : T.ι → ℕ} {lo hi n k : ℕ} {x : T.ι → KLRWAlg θ P}
variable {N : Submodule (KLRWAlg θ P) (T.ι → KLRWAlg θ P)}

/-- The differential of the new complex is triangular if and only if that of `T` is. -/
theorem isTriangular_withObjects_iff :
    IsTriangular (withObjects T X p q h) rank ↔ IsTriangular T rank :=
  forall₃_congr fun a b _ => by
    rw [leftComponent_withObjects, h.conj_eq_zero_iff (leftComponent_mem_klrwHom T a b)]

/-! ### The isomorphism of the projective modules -/

/-- Right multiplication by `q` maps the module `P_n` of `T` to that of the new complex. -/
lemma tupleMulRight_mem_leftModule_withObjects (hx : x ∈ leftModule T n) :
    tupleMulRight q x ∈ leftModule (withObjects T X p q h) n := by
  refine ⟨fun a => ?_, fun a ha => by rw [tupleMulRight_apply, hx.2 a ha, zero_mul]⟩
  rw [leftIdem_withObjects, tupleMulRight_apply, mul_assoc, ← mul_assoc (q a),
    h.right_mul_left_mul (leftIdem_mem_klrwHom T a), ← mul_assoc, hx.1 a]

/-- Right multiplication by `p` maps the module `P_n` of the new complex to that of `T`. -/
lemma tupleMulRight_mem_leftModule (hx : x ∈ leftModule (withObjects T X p q h) n) :
    tupleMulRight p x ∈ leftModule T n := by
  refine ⟨fun a => ?_, fun a ha => by rw [tupleMulRight_apply, hx.2 a ha, zero_mul]⟩
  have hp := h.mul_right_mul_left (mul_mem_klrwHom (leftIdem_mem_klrwHom T a) (h.left_mem a))
  rw [tupleMulRight_apply, ← hx.1 a, leftIdem_withObjects, mul_assoc (x a), hp, mul_assoc,
    mul_assoc (p a), leftIdem_mul_leftIdem]

include h in
/-- On the module `P_n` of `T`, right multiplication by `q` and then by `p` is the identity. -/
lemma tupleMulRight_tupleMulRight_of_mem_leftModule (hx : x ∈ leftModule T n) :
    tupleMulRight p (tupleMulRight q x) = x :=
  funext fun a => by
    rw [tupleMulRight_apply, tupleMulRight_apply, mul_assoc, h.right_mul_left,
      mul_idemMorph_of_mul_leftIdem (hx.1 a)]

/-- On the module `P_n` of the new complex, right multiplication by `p` and then by `q` is the
identity. -/
lemma tupleMulRight_tupleMulRight_of_mem_leftModule_withObjects
    (hx : x ∈ leftModule (withObjects T X p q h) n) :
    tupleMulRight q (tupleMulRight p x) = x :=
  funext fun a => by
    rw [tupleMulRight_apply, tupleMulRight_apply, mul_assoc, h.left_mul_right]
    exact mul_idemMorph_of_mul_leftIdem (hx.1 a)

/-- Right multiplication by `q` maps the terms on an interval of `T` to those of the new
complex. -/
lemma tupleMulRight_mem_leftModuleOn_withObjects (hx : x ∈ leftModuleOn T rank lo hi n) :
    tupleMulRight q x ∈ leftModuleOn (withObjects T X p q h) rank lo hi n :=
  ⟨tupleMulRight_mem_leftModule_withObjects h hx.1, fun a ha => by
    rw [tupleMulRight_apply, apply_eq_zero_of_mem_leftModuleOn hx ha, zero_mul]; rfl⟩

/-- Right multiplication by `p` maps the terms on an interval of the new complex to those of
`T`. -/
lemma tupleMulRight_mem_leftModuleOn
    (hx : x ∈ leftModuleOn (withObjects T X p q h) rank lo hi n) :
    tupleMulRight p x ∈ leftModuleOn T rank lo hi n :=
  ⟨tupleMulRight_mem_leftModule h hx.1, fun a ha => by
    rw [tupleMulRight_apply, apply_eq_zero_of_mem_leftModuleOn hx ha, zero_mul]; rfl⟩

/-! ### Compatibility with the differentials -/

/-- Right multiplication by `q` commutes with the differentials, on all tuples. -/
theorem leftD_withObjects_tupleMulRight (x : T.ι → KLRWAlg θ P) :
    leftD (withObjects T X p q h) (tupleMulRight q x) = tupleMulRight q (leftD T x) := by
  ext b
  simp only [leftD_apply, tupleMulRight_apply, Finset.sum_mul, leftComponent_withObjects]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc, ← mul_assoc (q a), h.right_mul_left_mul (leftComponent_mem_klrwHom T a b),
    mul_assoc]

/-- Right multiplication by `p` commutes with the differentials, on all tuples. -/
theorem leftD_tupleMulRight (x : T.ι → KLRWAlg θ P) :
    leftD T (tupleMulRight p x) = tupleMulRight p (leftD (withObjects T X p q h) x) := by
  ext b
  simp only [leftD_apply, tupleMulRight_apply, Finset.sum_mul, leftComponent_withObjects]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc (x a) _ (p b), h.mul_right_mul_left
    (mul_mem_klrwHom (leftComponent_mem_klrwHom T a b) (h.left_mem a)), mul_assoc]

/-- **The isomorphism of the projective modules** of `T` and of the complex with the new objects:
right multiplication by the isomorphisms `q`. Its inverse is right multiplication by `p`. -/
noncomputable def leftModuleEquivWithObjects (n : ℕ) :
    leftModule T n ≃ₗ[KLRWAlg θ P] leftModule (withObjects T X p q h) n :=
  { (tupleMulRight q).restrict fun _ hx => tupleMulRight_mem_leftModule_withObjects h hx with
    invFun := (tupleMulRight p).restrict fun _ hx => tupleMulRight_mem_leftModule h hx
    left_inv := fun x => Subtype.ext (tupleMulRight_tupleMulRight_of_mem_leftModule h x.2)
    right_inv := fun x =>
      Subtype.ext (tupleMulRight_tupleMulRight_of_mem_leftModule_withObjects h x.2) }

/-- The isomorphism multiplies the component at `a` by `q a` on the right. -/
lemma coe_leftModuleEquivWithObjects_apply {n : ℕ} (h : IsObjectChange T X p q)
    (x : leftModule T n) (a : T.ι) :
    (leftModuleEquivWithObjects h n x).1 a = x.1 a * q a := rfl

/-- The isomorphisms of the projective modules commute with the differentials. -/
lemma leftDRestrict_comp_leftModuleEquivWithObjects (n : ℕ) :
    leftDRestrict (withObjects T X p q h) n ∘ₗ (leftModuleEquivWithObjects h (n + 1)).toLinearMap =
      (leftModuleEquivWithObjects h n).toLinearMap ∘ₗ leftDRestrict T n :=
  LinearMap.ext fun x => Subtype.ext (leftD_withObjects_tupleMulRight h x.1)

/-- The boundaries of `T` are the tuples that are sent to boundaries of the complex with the new
objects. -/
lemma comap_range_leftDRestrict_withObjects (n : ℕ) :
    (LinearMap.range (leftDRestrict (withObjects T X p q h) n)).comap
      (leftModuleEquivWithObjects h n).toLinearMap = LinearMap.range (leftDRestrict T n) := by
  rw [← LinearEquiv.range_comp (leftModuleEquivWithObjects h (n + 1)),
    leftDRestrict_comp_leftModuleEquivWithObjects, LinearMap.range_comp]
  exact Submodule.comap_map_eq_of_injective (leftModuleEquivWithObjects h n).injective _

/-- Right multiplication by `q` commutes with the differentials of an interval, on all tuples. -/
lemma leftDOn_withObjects_tupleMulRight (x : T.ι → KLRWAlg θ P) :
    leftDOn (withObjects T X p q h) rank lo hi (tupleMulRight q x) =
      tupleMulRight q (leftDOn T rank lo hi x) := by
  rw [leftDOn_apply, leftD_withObjects_tupleMulRight, rankProj_tupleMulRight, leftDOn_apply]

/-- Right multiplication by `p` commutes with the differentials of an interval, on all tuples. -/
lemma leftDOn_tupleMulRight (x : T.ι → KLRWAlg θ P) :
    leftDOn T rank lo hi (tupleMulRight p x) =
      tupleMulRight p (leftDOn (withObjects T X p q h) rank lo hi x) := by
  rw [leftDOn_apply, leftD_tupleMulRight h, rankProj_tupleMulRight, leftDOn_apply]

/-! ### Transfer of resolutions -/

/-- **Transfer along a chain map with a section.** Let `f` and `g` be linear maps between the tuples
of two complexes that preserve the terms on an interval and commute with the differentials, with
`f (g x) = x` on the terms of the second complex. If the interval of the first complex is a
resolution with boundaries `N`, then the interval of the second complex is a resolution, whose
boundaries are the tuples that `g` maps to `N`. -/
theorem IsResolutionOn.comap {T' : IdempotentSumComplex (KLRWCat θ P)} {rank' : T'.ι → ℕ}
    (H : IsResolutionOn T rank lo hi k N)
    {f : (T.ι → KLRWAlg θ P) →ₗ[KLRWAlg θ P] (T'.ι → KLRWAlg θ P)}
    {g : (T'.ι → KLRWAlg θ P) →ₗ[KLRWAlg θ P] (T.ι → KLRWAlg θ P)}
    (hdeg : ∀ a, lo ≤ rank' a → rank' a < hi → k ≤ T'.deg a)
    (hf : ∀ n, ∀ x ∈ leftModuleOn T rank lo hi n, f x ∈ leftModuleOn T' rank' lo hi n)
    (hg : ∀ n, ∀ x ∈ leftModuleOn T' rank' lo hi n, g x ∈ leftModuleOn T rank lo hi n)
    (hfg : ∀ n, ∀ x ∈ leftModuleOn T' rank' lo hi n, f (g x) = x)
    (hfd : ∀ x, leftDOn T' rank' lo hi (f x) = f (leftDOn T rank lo hi x))
    (hgd : ∀ x, leftDOn T rank lo hi (g x) = g (leftDOn T' rank' lo hi x)) :
    IsResolutionOn T' rank' lo hi k (N.comap g) :=
  H.comap_of_forall_mem hdeg hf hg hfg (fun _ x _ => hfd x) fun _ x _ => hgd x

/-- **Transfer to the new complex.** If an interval of `T` is a resolution with boundaries `N`, then
the interval of the new complex is a resolution, whose boundaries are the tuples that right
multiplication by `p` maps to `N`. -/
theorem IsResolutionOn.withObjects (H : IsResolutionOn T rank lo hi k N) :
    IsResolutionOn (withObjects T X p q h) rank lo hi k (N.comap (tupleMulRight p)) :=
  H.comap (T' := KLRW.withObjects T X p q h) H.le_deg
    (fun _ _ hx => tupleMulRight_mem_leftModuleOn_withObjects h hx)
    (fun _ _ hx => tupleMulRight_mem_leftModuleOn h hx)
    (fun _ _ hx => tupleMulRight_tupleMulRight_of_mem_leftModule_withObjects h hx.1)
    (leftDOn_withObjects_tupleMulRight h) (leftDOn_tupleMulRight h)

/-- **Transfer from the new complex.** If an interval of the new complex is a resolution with
boundaries `N`, then the interval of `T` is a resolution, whose boundaries are the tuples that right
multiplication by `q` maps to `N`. -/
theorem IsResolutionOn.of_withObjects
    (H : IsResolutionOn (KLRW.withObjects T X p q h) rank lo hi k N) :
    IsResolutionOn T rank lo hi k (N.comap (tupleMulRight q)) :=
  H.comap (T := KLRW.withObjects T X p q h) H.le_deg
    (fun _ _ hx => tupleMulRight_mem_leftModuleOn h hx)
    (fun _ _ hx => tupleMulRight_mem_leftModuleOn_withObjects h hx)
    (fun _ _ hx => tupleMulRight_tupleMulRight_of_mem_leftModule h hx.1)
    (leftDOn_tupleMulRight h) (leftDOn_withObjects_tupleMulRight h)

/-- **Change of objects.** An interval of the new complex is a resolution if and only if the
interval of `T` is, where the boundaries correspond under right multiplication by `p`. -/
theorem isResolutionOn_withObjects_iff :
    IsResolutionOn (withObjects T X p q h) rank lo hi k (N.comap (tupleMulRight p)) ↔
      IsResolutionOn T rank lo hi k N :=
  ⟨fun H => (H.of_withObjects h).congr fun x hx => by
    rw [Submodule.mem_comap, Submodule.mem_comap,
      tupleMulRight_tupleMulRight_of_mem_leftModule h hx.1], fun H => H.withObjects h⟩

/-- **Transfer of exactness.** If every cycle of degree `n + 1` of the new complex is a boundary,
then the same holds for `T`. This is the hypothesis of `leftProjectiveResolutionOfSurjective`. -/
theorem exists_leftD_eq_of_withObjects
    (H : ∀ x ∈ leftModule (withObjects T X p q h) (n + 1), leftD (withObjects T X p q h) x = 0 →
      ∃ w ∈ leftModule (withObjects T X p q h) (n + 2), leftD (withObjects T X p q h) w = x) :
    ∀ x ∈ leftModule T (n + 1), leftD T x = 0 → ∃ w ∈ leftModule T (n + 2), leftD T w = x := by
  intro x hx hd
  obtain ⟨w, hw, hwx⟩ := H _ (tupleMulRight_mem_leftModule_withObjects h hx)
    (by rw [leftD_withObjects_tupleMulRight, hd, map_zero])
  exact ⟨_, tupleMulRight_mem_leftModule h hw, by
    rw [leftD_tupleMulRight h, hwx, tupleMulRight_tupleMulRight_of_mem_leftModule h hx]⟩

end KLRW
