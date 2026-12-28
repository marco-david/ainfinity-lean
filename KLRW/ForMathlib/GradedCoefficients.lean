/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.FreeAlgebra
public import KLRW.ForMathlib.GradedRing
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.RingTheory.Congruence.Hom

/-! # Quotients of a free algebra over a graded ring of coefficients

Let `R` be a commutative ring with a grading `ℛ : M → τ`, and let `deg : X → M` assign degrees to
the generators of `FreeAlgebra R X`. The *total degree* of a product `c • (x₁ * ... * xₗ)` with
`c ∈ ℛ i` is `i + deg x₁ + ... + deg xₗ`. This file shows that a quotient of the free algebra by
relations between elements that are homogeneous of the same total degree is a graded ring.

In `KLRW/ForMathlib/FreeAlgebraQuotientGrading.lean` the coefficients have degree `0`, the
components are `R`-submodules, and the degrees need not commute. Here the relations may contain
coefficients of non-zero degree, the components are only additive subgroups, and the degrees
commute, because the coefficients are central. Neither file is a special case of the other.

## Main definitions

* `FreeAlgebra.totalHomogeneous ℛ deg n`: the elements of the free algebra of total degree `n`.
* `FreeAlgebra.IsTotalHomogeneousRelPair ℛ deg c x y`: `x` and `y` are homogeneous, of the same
  total degree unless `x` is zero modulo the congruence `c`.
* `FreeAlgebra.quotientTotalGrading ℛ deg r n`: their image in the quotient by the relations `r`.
* `FreeAlgebra.quotientTotalGradedRing`: the quotient is a graded ring with these components.

## Implementation notes

As for Mathlib's gradings of the tensor and exterior algebras, the decomposition comes from the
universal property. The direct sum `⨁ n, quotientTotalGrading ℛ deg r n` is an algebra over `R`
through the map that sends `c ∈ ℛ i` to its class in degree `i`
(`FreeAlgebra.coefficientToDirectSum`). Hence there is a ring homomorphism
`FreeAlgebra.totalToDirectSum` from the free algebra that sends an element of total degree `n` to
its class in degree `n`. Related elements have the same image, so it descends to the quotient
(`FreeAlgebra.quotientTotalDecompose`), and `GradedRing.ofRingHom` turns it into the grading. It is
only a ring homomorphism because the scalars of non-zero degree do not preserve the components.
-/

@[expose] public section

noncomputable section

open DirectSum Graded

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

lemma prod_map_ι_mem_totalHomogeneous [SetLike.GradedOne ℛ] (l : List X) :
    (l.map (ι R)).prod ∈ totalHomogeneous ℛ deg (l.map deg).sum := by
  simpa using smul_prod_mem_totalHomogeneous (deg := deg) (SetLike.one_mem_graded ℛ) l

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

/-! ## The components of the quotient -/

variable {r : FreeAlgebra R X → FreeAlgebra R X → Prop}

variable (ℛ deg r) in
/-- The component of total degree `n` of the quotient of the free algebra by the relations `r`:
the image of the elements of total degree `n`. -/
def quotientTotalGrading (n : M) : AddSubgroup (ringConGen r).Quotient :=
  (totalHomogeneous ℛ deg n).map (ringConGen r).mk'.toAddMonoidHom

lemma mk'_mem_quotientTotalGrading {n : M} {a : FreeAlgebra R X}
    (ha : a ∈ totalHomogeneous ℛ deg n) :
    (ringConGen r).mk' a ∈ quotientTotalGrading ℛ deg r n :=
  AddSubgroup.mem_map_of_mem _ ha

instance quotientTotalGrading.gradedMonoid [SetLike.GradedMonoid ℛ] :
    SetLike.GradedMonoid (quotientTotalGrading ℛ deg r) where
  one_mem := mk'_mem_quotientTotalGrading one_mem_totalHomogeneous
  mul_mem := by
    rintro m n _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact mk'_mem_quotientTotalGrading (mul_mem_totalHomogeneous ha hb)

/-! ## The map into the direct sum of the components -/

section ToDirectSum

variable (ℛ deg r) in
/-- The structure map `R → (ringConGen r).Quotient` as a homomorphism of graded rings. -/
def coefficientGradedRingHom [SetLike.GradedOne ℛ] : ℛ →+*ᵍ quotientTotalGrading ℛ deg r where
  __ := algebraMap R (ringConGen r).Quotient
  map_mem {i c} hc := by
    have h := smul_prod_mem_totalHomogeneous (deg := deg) hc []
    simp only [List.map_nil, List.sum_nil, List.prod_nil, add_zero,
      ← Algebra.algebraMap_eq_smul_one] at h
    exact mk'_mem_quotientTotalGrading h

variable [DecidableEq M] [AddSubmonoidClass τ R] [GradedRing ℛ]

variable (ℛ deg r) in
/-- The map from the coefficients to the direct sum of the components of the quotient that sends
`c ∈ ℛ i` to its class in degree `i`. -/
def coefficientToDirectSum : R →+* ⨁ n, quotientTotalGrading ℛ deg r n :=
  (coefficientGradedRingHom ℛ deg r).toDirectSum

variable (ℛ deg r) in
/-- The direct sum of the components of the quotient as an algebra over the coefficients, where
`c ∈ ℛ i` acts through its class in degree `i`. -/
abbrev directSumAlgebra : Algebra R (⨁ n, quotientTotalGrading ℛ deg r n) :=
  (coefficientToDirectSum ℛ deg r).toAlgebra'
    (GradedRingHom.commute_toDirectSum _ Algebra.commutes)

variable (ℛ deg r) in
/-- The ring homomorphism from the free algebra to the direct sum of the components of the quotient
that sends a generator `x` to its class in degree `deg x` and a coefficient `c ∈ ℛ i` to its class
in degree `i`. -/
def totalToDirectSum : FreeAlgebra R X →+* ⨁ n, quotientTotalGrading ℛ deg r n :=
  letI := directSumAlgebra ℛ deg r
  (lift R fun x => of (fun n => quotientTotalGrading ℛ deg r n) (deg x)
    ⟨(ringConGen r).mk' (ι R x), mk'_mem_quotientTotalGrading (ι_mem_totalHomogeneous x)⟩ :
    FreeAlgebra R X →ₐ[R] ⨁ n, quotientTotalGrading ℛ deg r n).toRingHom

lemma totalToDirectSum_ι (x : X) :
    totalToDirectSum ℛ deg r (ι R x) = of (fun n => quotientTotalGrading ℛ deg r n) (deg x)
      ⟨(ringConGen r).mk' (ι R x), mk'_mem_quotientTotalGrading (ι_mem_totalHomogeneous x)⟩ :=
  letI := directSumAlgebra ℛ deg r
  lift_ι_apply _ x

lemma totalToDirectSum_algebraMap (c : R) :
    totalToDirectSum ℛ deg r (algebraMap R _ c) = coefficientToDirectSum ℛ deg r c :=
  letI := directSumAlgebra ℛ deg r
  (lift R _).commutes c

/-- The sum of the components of the image of an element of the free algebra is its class. -/
lemma coeRingHom_comp_totalToDirectSum :
    (DirectSum.coeRingHom (quotientTotalGrading ℛ deg r)).comp (totalToDirectSum ℛ deg r) =
      (ringConGen r).mk' := by
  refine ringHom_ext (fun c => ?_) fun x => ?_
  · rw [RingHom.comp_apply, totalToDirectSum_algebraMap]
    exact GradedRingHom.coeRingHom_toDirectSum _ c
  · rw [RingHom.comp_apply, totalToDirectSum_ι, coeRingHom_of]

lemma totalToDirectSum_prod_map_ι (l : List X) :
    totalToDirectSum ℛ deg r (l.map (ι R)).prod =
      of (fun n => quotientTotalGrading ℛ deg r n) (l.map deg).sum
        ⟨(ringConGen r).mk' (l.map (ι R)).prod,
          mk'_mem_quotientTotalGrading (prod_map_ι_mem_totalHomogeneous l)⟩ := by
  induction l with
  | nil => exact map_one _
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih]
    rw [totalToDirectSum_ι, of_mul_of]
    exact of_eq_of_coe_eq (map_mul (ringConGen r).mk' _ _).symm (.inl rfl)

/-- The map into the direct sum sends an element of total degree `n` to its class in degree
`n`. -/
lemma totalToDirectSum_of_mem {n : M} {a : FreeAlgebra R X}
    (ha : a ∈ totalHomogeneous ℛ deg n) :
    totalToDirectSum ℛ deg r a =
      of (fun n => quotientTotalGrading ℛ deg r n) n ⟨_, mk'_mem_quotientTotalGrading ha⟩ := by
  induction ha using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i, c, hc, l, rfl, rfl⟩ := ha
    simp only [Algebra.smul_def, map_mul, totalToDirectSum_prod_map_ι, totalToDirectSum_algebraMap]
    rw [coefficientToDirectSum, GradedRingHom.toDirectSum_of_mem _ hc, of_mul_of]
    exact of_eq_of_coe_eq (map_mul (ringConGen r).mk' _ _).symm (.inl rfl)
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add a b _ _ ha hb => rw [map_add, ha, hb, ← map_add]; rfl
  | neg a _ ha => rw [map_neg, ha, ← map_neg]; rfl

end ToDirectSum

/-! ## The grading of the quotient -/

variable [DecidableEq M] [AddSubmonoidClass τ R] [GradedRing ℛ]
  (hr : ∀ x y, r x y → IsTotalHomogeneousRelPair ℛ deg (ringConGen r) x y)
include hr

/-- Related elements have the same image in the direct sum. -/
lemma totalToDirectSum_eq_of_rel {x y : FreeAlgebra R X} (h : r x y) :
    totalToDirectSum ℛ deg r x = totalToDirectSum ℛ deg r y := by
  obtain ⟨m, n, hx, hy, hmn⟩ := hr x y h
  rw [totalToDirectSum_of_mem hx, totalToDirectSum_of_mem hy]
  exact of_eq_of_coe_eq ((RingCon.eq _).2 (RingConGen.Rel.of x y h)) hmn

variable (ℛ deg r) in
/-- The decomposition of the quotient of the free algebra by the relations `r` into its components
for the total degree: the ring homomorphism that sends the class of a generator `x` to itself, in
degree `deg x`, and the class of a coefficient `c ∈ ℛ i` to itself, in degree `i`. -/
def quotientTotalDecompose : (ringConGen r).Quotient →+* ⨁ n, quotientTotalGrading ℛ deg r n :=
  (ringConGen r).lift (totalToDirectSum ℛ deg r)
    (RingCon.ringConGen_le.2 fun _ _ h => totalToDirectSum_eq_of_rel hr h)

/-- The decomposition sends an element of total degree `n` to itself, in degree `n`. -/
lemma quotientTotalDecompose_coe (n : M) (q : quotientTotalGrading ℛ deg r n) :
    quotientTotalDecompose ℛ deg r hr q = of (fun n => quotientTotalGrading ℛ deg r n) n q := by
  obtain ⟨_, a, ha, rfl⟩ := q
  exact totalToDirectSum_of_mem ha

/-- The sum of the components of an element of the quotient is the element. -/
lemma coeRingHom_comp_quotientTotalDecompose :
    (DirectSum.coeRingHom (quotientTotalGrading ℛ deg r)).comp (quotientTotalDecompose ℛ deg r hr) =
      RingHom.id (ringConGen r).Quotient :=
  RingCon.Quotient.hom_ext coeRingHom_comp_totalToDirectSum

variable (ℛ deg r) in
/-- The quotient of the free algebra over a graded ring by relations `r` between homogeneous
elements is a graded ring, for the total degree. The hypothesis `hr` asks that related elements
be homogeneous, of the same total degree unless they vanish in the quotient. -/
abbrev quotientTotalGradedRing : GradedRing (quotientTotalGrading ℛ deg r) :=
  GradedRing.ofRingHom _ (quotientTotalDecompose ℛ deg r hr)
    (coeRingHom_comp_quotientTotalDecompose hr) (quotientTotalDecompose_coe hr)

/-- The quotient is the direct sum of the components for the total degree. -/
theorem isInternal_quotientTotalGrading :
    DirectSum.IsInternal (quotientTotalGrading ℛ deg r) :=
  letI := quotientTotalGradedRing ℛ deg r hr
  Decomposition.isInternal _

omit hr [AddSubmonoidClass τ R] [GradedRing ℛ] in
/-- The class of an element of total degree `n` has only a component of degree `n`, whichever
decomposition of the quotient is used. -/
lemma decompose_quotientTotalGrading_mk' [Decomposition (quotientTotalGrading ℛ deg r)] {n : M}
    {a : FreeAlgebra R X} (ha : a ∈ totalHomogeneous ℛ deg n) :
    decompose (quotientTotalGrading ℛ deg r) ((ringConGen r).mk' a) =
      of (fun n => quotientTotalGrading ℛ deg r n) n ⟨_, mk'_mem_quotientTotalGrading ha⟩ :=
  decompose_of_mem _ _

/-- Every decomposition of the quotient into its components is
`FreeAlgebra.quotientTotalDecompose`. -/
theorem decompose_quotientTotalGrading_apply [Decomposition (quotientTotalGrading ℛ deg r)]
    (q : (ringConGen r).Quotient) :
    decompose (quotientTotalGrading ℛ deg r) q = quotientTotalDecompose ℛ deg r hr q :=
  (Equiv.eq_symm_apply _).1
    (RingHom.congr_fun (coeRingHom_comp_quotientTotalDecompose hr) q).symm

end FreeAlgebra
