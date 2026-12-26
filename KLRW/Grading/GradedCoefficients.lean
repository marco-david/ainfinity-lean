/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-! # Quotients of a free algebra over a graded ring of coefficients

Let `R` be a commutative ring with a grading `ℛ : M → τ`, and let `deg : X → M` assign degrees to
the generators of `FreeAlgebra R X`. The *total degree* of a product `c • (x₁ * ... * xₗ)` with
`c ∈ ℛ i` is `i + deg x₁ + ... + deg xₗ`. This file shows that a quotient of the free algebra by
relations between elements that are homogeneous of the same total degree is a graded ring.

This differs from `KLRW/Grading/Quotient.lean`, where the coefficients have degree `0`: here the
components are additive subgroups, not `R`-submodules, and the relations may contain coefficients
of non-zero degree.

## Main definitions

* `FreeAlgebra.totalHomogeneous ℛ deg n`: the elements of the free algebra of total degree `n`.
* `FreeAlgebra.IsTotalHomogeneousRelPair ℛ deg c x y`: `x` and `y` are homogeneous, of the same
  total degree unless `x` is zero modulo the congruence `c`.
* `FreeAlgebra.quotientTotalGrading ℛ deg r n`: their image in the quotient by the relations `r`.
* `FreeAlgebra.quotientTotalGradedRing`: the quotient is a graded ring with these components.

## Implementation notes

As in `KLRW/Grading/Quotient.lean`, the decomposition is detected by a coaction
`(ringConGen r).Quotient →+* AddMonoidAlgebra _ M`, which sends the class of an element `a` of
total degree `n` to `single n a`. On the coefficients it is the coaction of the graded ring `R`
(`GradedRing.coaction`).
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

namespace FreeAlgebra

variable {R X M τ : Type*} [CommRing R] [AddCommMonoid M] [SetLike τ R]
  (ℛ : M → τ) (deg : X → M)

/-- The elements of total degree `n` of the free algebra over a graded ring: the sums of
products `c • (x₁ * ... * xₗ)`, where the degrees of `c` and of the generators `xⱼ` add up to
`n`. -/
def totalHomogeneous (n : M) : AddSubgroup (FreeAlgebra R X) :=
  .closure {a | ∃ i, ∃ c ∈ ℛ i, ∃ l : List X,
    i + (l.map deg).sum = n ∧ c • (l.map (ι R)).prod = a}

variable {ℛ deg}

lemma smul_prod_mem_totalHomogeneous {i : M} {c : R} (hc : c ∈ ℛ i) (l : List X) :
    c • (l.map (ι R)).prod ∈ totalHomogeneous ℛ deg (i + (l.map deg).sum) :=
  AddSubgroup.subset_closure ⟨i, c, hc, l, rfl, rfl⟩

lemma mem_totalHomogeneous_of_eq {m n : M} {a : FreeAlgebra R X}
    (ha : a ∈ totalHomogeneous ℛ deg m) (h : m = n) : a ∈ totalHomogeneous ℛ deg n :=
  h ▸ ha

lemma one_mem_totalHomogeneous [SetLike.GradedOne ℛ] :
    (1 : FreeAlgebra R X) ∈ totalHomogeneous ℛ deg 0 := by
  simpa using smul_prod_mem_totalHomogeneous (deg := deg) (SetLike.one_mem_graded ℛ) []

lemma ι_mem_totalHomogeneous [SetLike.GradedOne ℛ] (x : X) :
    ι R x ∈ totalHomogeneous ℛ deg (deg x) := by
  simpa using smul_prod_mem_totalHomogeneous (deg := deg) (SetLike.one_mem_graded ℛ) [x]

lemma mul_mem_totalHomogeneous [SetLike.GradedMul ℛ] {m n : M} {a b : FreeAlgebra R X}
    (ha : a ∈ totalHomogeneous ℛ deg m) (hb : b ∈ totalHomogeneous ℛ deg n) :
    a * b ∈ totalHomogeneous ℛ deg (m + n) := by
  induction ha using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i, c, hc, l, rfl, rfl⟩ := ha
    induction hb using AddSubgroup.closure_induction with
    | mem b hb =>
      obtain ⟨j, d, hd, l', rfl, rfl⟩ := hb
      rw [smul_mul_smul_comm, ← List.prod_append, ← List.map_append]
      refine mem_totalHomogeneous_of_eq
        (smul_prod_mem_totalHomogeneous (SetLike.mul_mem_graded hc hd) _) ?_
      rw [List.map_append, List.sum_append, add_add_add_comm]
    | zero => simp
    | add a b _ _ ha hb => simpa only [mul_add] using add_mem ha hb
    | neg a _ h => simpa only [mul_neg] using neg_mem h
  | zero => simp
  | add a b _ _ ha hb => simpa only [add_mul] using add_mem ha hb
  | neg a _ h => simpa only [neg_mul] using neg_mem h

lemma smul_mem_totalHomogeneous [SetLike.GradedMul ℛ] {i n : M} {c : R}
    {a : FreeAlgebra R X} (hc : c ∈ ℛ i) (ha : a ∈ totalHomogeneous ℛ deg n) :
    c • a ∈ totalHomogeneous ℛ deg (i + n) := by
  rw [← one_mul a, ← smul_mul_assoc]
  refine mul_mem_totalHomogeneous ?_ ha
  simpa using smul_prod_mem_totalHomogeneous (deg := deg) hc []

variable (ℛ deg) in
/-- The pair `(x, y)` is a homogeneous relation for the congruence `c` and the total degree: `x`
and `y` are homogeneous, of the same total degree unless `x` is zero modulo `c`. -/
def IsTotalHomogeneousRelPair (c : RingCon (FreeAlgebra R X)) (x y : FreeAlgebra R X) : Prop :=
  ∃ m n, x ∈ totalHomogeneous ℛ deg m ∧ y ∈ totalHomogeneous ℛ deg n ∧ (m = n ∨ c.mk' x = 0)

/-- Homogeneous elements of the same total degree form a homogeneous relation. -/
lemma IsTotalHomogeneousRelPair.of_mem {c : RingCon (FreeAlgebra R X)} {x y : FreeAlgebra R X}
    {m n : M} (hx : x ∈ totalHomogeneous ℛ deg m) (hy : y ∈ totalHomogeneous ℛ deg n)
    (h : m = n) : IsTotalHomogeneousRelPair ℛ deg c x y :=
  ⟨m, n, hx, hy, .inl h⟩

/-! ## The coaction -/

variable [DecidableEq M] [AddSubmonoidClass τ R] [GradedRing ℛ]
  {r : FreeAlgebra R X → FreeAlgebra R X → Prop}

variable (ℛ r) in
/-- The coaction on the coefficients, with values in the monoid algebra over the quotient. -/
def coefficientCoaction : R →+* AddMonoidAlgebra (ringConGen r).Quotient M :=
  (mapRingHom M (algebraMap R (ringConGen r).Quotient)).comp (GradedRing.coaction ℛ)

omit [AddSubmonoidClass τ R] [GradedRing ℛ] [DecidableEq M] in
/-- The scalars of the monoid algebra over an algebra are central. -/
lemma commute_mapRingHom_algebraMap {Q : Type*} [Ring Q] [Algebra R Q] (c : AddMonoidAlgebra R M)
    (x : AddMonoidAlgebra Q M) : Commute (mapRingHom M (algebraMap R Q) c) x := by
  induction c using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add]; exact hc.add_left hd
  | single i c =>
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => exact hx.add_right hy
    | single j y =>
      rw [mapRingHom_single, Commute, SemiconjBy, single_mul_single, single_mul_single,
        add_comm, Algebra.commutes]

variable (ℛ deg r) in
/-- The coaction on the free algebra, with values in the monoid algebra over the quotient: it
sends an element `a` of total degree `n` to `single n a`. -/
def totalCoaction : FreeAlgebra R X →+* AddMonoidAlgebra (ringConGen r).Quotient M :=
  letI := (coefficientCoaction ℛ r).toAlgebra' fun _ _ => commute_mapRingHom_algebraMap _ _
  (lift R fun x => single (deg x) ((ringConGen r).mk' (ι R x)) :
    FreeAlgebra R X →ₐ[R] AddMonoidAlgebra (ringConGen r).Quotient M).toRingHom

lemma totalCoaction_ι (x : X) :
    totalCoaction ℛ deg r (ι R x) = single (deg x) ((ringConGen r).mk' (ι R x)) :=
  letI := (coefficientCoaction ℛ r).toAlgebra' fun _ _ => commute_mapRingHom_algebraMap _ _
  lift_ι_apply _ x

lemma totalCoaction_algebraMap {i : M} {c : R} (hc : c ∈ ℛ i) :
    totalCoaction ℛ deg r (algebraMap R _ c) = single i (algebraMap R _ c) := by
  let := (coefficientCoaction ℛ r).toAlgebra' fun _ _ => commute_mapRingHom_algebraMap _ _
  refine ((lift R _).commutes c).trans ?_
  change mapRingHom M _ (GradedRing.coaction ℛ c) = _
  rw [GradedRing.coaction_of_mem ℛ hc, mapRingHom_single]

lemma totalCoaction_of_mem {n : M} {a : FreeAlgebra R X}
    (ha : a ∈ totalHomogeneous ℛ deg n) :
    totalCoaction ℛ deg r a = single n ((ringConGen r).mk' a) := by
  induction ha using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i, c, hc, l, rfl, rfl⟩ := ha
    have hl : totalCoaction ℛ deg r (l.map (ι R)).prod =
        single (l.map deg).sum ((ringConGen r).mk' (l.map (ι R)).prod) := by
      induction l with
      | nil => simp [AddMonoidAlgebra.one_def]
      | cons x l ih => simp [ih, totalCoaction_ι]
    rw [Algebra.smul_def, map_mul, hl, totalCoaction_algebraMap hc, single_mul_single, map_mul]
    rfl
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | neg a _ ha => simp [ha]

/-! ## The grading of the quotient -/

omit [AddSubmonoidClass τ R] [DecidableEq M] [GradedRing ℛ] in
variable (ℛ deg r) in
/-- The component of total degree `n` of the quotient of the free algebra by the relations `r`:
the image of the elements of total degree `n`. -/
def quotientTotalGrading (n : M) : AddSubgroup (ringConGen r).Quotient :=
  (totalHomogeneous ℛ deg n).map (ringConGen r).mk'.toAddMonoidHom

omit [AddSubmonoidClass τ R] [DecidableEq M] [GradedRing ℛ] in
lemma mk'_mem_quotientTotalGrading {n : M} {a : FreeAlgebra R X}
    (ha : a ∈ totalHomogeneous ℛ deg n) :
    (ringConGen r).mk' a ∈ quotientTotalGrading ℛ deg r n :=
  AddSubgroup.mem_map_of_mem _ ha

instance quotientTotalGrading.gradedMonoid :
    SetLike.GradedMonoid (quotientTotalGrading ℛ deg r) where
  one_mem := mk'_mem_quotientTotalGrading one_mem_totalHomogeneous
  mul_mem := by
    rintro m n _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact mk'_mem_quotientTotalGrading (mul_mem_totalHomogeneous ha hb)

/-- Every element of the quotient is a sum of elements that have a total degree. -/
lemma mk'_mem_rangeS_coeRingHom (a : FreeAlgebra R X) :
    (ringConGen r).mk' a ∈ (DirectSum.coeRingHom (quotientTotalGrading ℛ deg r)).rangeS := by
  have hc {n : M} {b : FreeAlgebra R X} (hb : b ∈ totalHomogeneous ℛ deg n) :
      (ringConGen r).mk' b ∈ (DirectSum.coeRingHom (quotientTotalGrading ℛ deg r)).rangeS :=
    ⟨DirectSum.of _ n ⟨_, mk'_mem_quotientTotalGrading hb⟩, DirectSum.coeRingHom_of ..⟩
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    induction c using DirectSum.Decomposition.inductionOn ℛ with
    | zero => simp
    | homogeneous c =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact hc (smul_mem_totalHomogeneous c.2 one_mem_totalHomogeneous)
    | add c d hc hd => rw [map_add, map_add]; exact add_mem hc hd
  | grade1 x => exact hc (ι_mem_totalHomogeneous x)
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

variable (hr : ∀ x y, r x y → IsTotalHomogeneousRelPair ℛ deg (ringConGen r) x y)
include hr

/-- Related elements have the same image under the coaction. -/
lemma totalCoaction_eq_of_rel {x y : FreeAlgebra R X} (h : r x y) :
    totalCoaction ℛ deg r x = totalCoaction ℛ deg r y := by
  have hxy : (ringConGen r).mk' x = (ringConGen r).mk' y :=
    (RingCon.eq _).2 (RingConGen.Rel.of x y h)
  obtain ⟨m, n, hx, hy, rfl | h0⟩ := hr x y h
  · rw [totalCoaction_of_mem hx, totalCoaction_of_mem hy, hxy]
  · rw [totalCoaction_of_mem hx, totalCoaction_of_mem hy, ← hxy, h0, single_zero, single_zero]

/-- The coefficients of the coaction recover the summands of a sum of homogeneous elements. -/
lemma coeff_lift_totalCoaction (f : ⨁ i, quotientTotalGrading ℛ deg r i) (m : M) :
    ((ringConGen r).lift (totalCoaction ℛ deg r)
      (RingCon.ringConGen_le.2 fun _ _ h => totalCoaction_eq_of_rel hr h)
      (DirectSum.coeAddMonoidHom (quotientTotalGrading ℛ deg r) f)).coeff m = f m := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    obtain ⟨_, a, ha, rfl⟩ := x
    rw [DirectSum.coeAddMonoidHom_of, DirectSum.coe_of_apply]
    change (totalCoaction ℛ deg r a).coeff m = _
    rw [totalCoaction_of_mem ha, coeff_single, Finsupp.single_apply]
    split_ifs <;> rfl
  | add f g hf hg => simp [hf, hg]

variable (ℛ deg r) in
/-- The quotient of the free algebra over a graded ring by relations `r` between homogeneous
elements is a graded ring, for the total degree. The hypothesis `hr` asks that related elements
be homogeneous, of the same total degree unless they vanish in the quotient. -/
abbrev quotientTotalGradedRing : GradedRing (quotientTotalGrading ℛ deg r) where
  __ := quotientTotalGrading.gradedMonoid
  __ := IsInternal.chooseDecomposition _
    ⟨fun f g h => DFinsupp.ext fun m => Subtype.ext <| by
      rw [← coeff_lift_totalCoaction hr, h, coeff_lift_totalCoaction hr],
    fun q => (ringConGen r).mk'_surjective.forall.2 mk'_mem_rangeS_coeRingHom q⟩

end FreeAlgebra
