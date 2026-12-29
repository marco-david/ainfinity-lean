/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Deformation.Existence
public import KLRW.Exactness.ExactAt
public import KLRW.Exactness.ExactAtIff
public import KLRW.Exactness.SpanningFamily
public import KLRW.Minuscule.CupModuleDegree

/-! # Resolutions of the cup module are rigid and unobstructed at unit parameters

Let `X` be a minuscule state, let the parameters be units, and let `T` be a graded complex of formal
direct summands that resolves the cup module `L = A e_X / A f A e_X`, with one summand `a₀` of
degree `0`, at `X`. The complex may be a minimal resolution, or the iterated cone of the cubes of
all classes of states. The cohomology of its graded endomorphisms in the degree `k ≥ 1` is the group
`Ext^k(L, L)` in the internal degree `0`.

This file shows that it vanishes if no summand of the homological degree `k` has the same shift as
`a₀`. The reason is that `L` is concentrated in the internal degree `0`
(`KLRW/Minuscule/CupModuleDegree.lean`). This property, `KLRW.IsCupModuleInDegreeZero`, and the
exactness are the hypotheses of the theorems; unit parameters are not needed beyond them. For the
shifts of a linear resolution, or more generally if the shift of a summand is at least its
homological degree and that of `a₀` is `0`, the condition on the shifts holds for all `k ≥ 1`. So
such a complex has no first order deformations and no obstructions *at unit parameters*, and the
theorems of `KLRW/Deformation/` apply to it, with a point with unit coordinates in place of the
origin. At the origin, the parameters zero, the differential of a cone is in general neither rigid
nor unobstructed.

## Main statements

* `KLRW.isExactAt_of_projectiveResolution`: a complex whose complex of left modules is a projective
  resolution of a module that `f` kills is exact at every object, in the sense of
  `KLRW.IsExactAt`.
* `KLRW.isGradedExactAtDepth_dMatrix`: the complexes of the homogeneous morphisms from the summands
  are exact in the degrees that occur in the cohomology.
* `KLRW.exists_eq_commutator_dMatrix`: the vanishing of the cohomology.
* `KLRW.isRigid_dMatrix`, `KLRW.isUnobstructed_dMatrix`: the degrees `1` and `2`.
-/

public section

universe u v w

namespace KLRW

open CategoryTheory CategoryTheory.IdempotentSumComplex

/-! ## Exactness at all objects from a projective resolution -/

section Resolution

variable {V : Type v} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type u} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {T : IdempotentSumComplex (KLRWCat θ P)}

/-- In a projective resolution of `M`, the products of the elements of degree `0` with an element
`a` of the ring that kills `M` are boundaries. -/
lemma _root_.CategoryTheory.ProjectiveResolution.exists_d_eq_smul {A : Type*} [Ring A]
    {M : ModuleCat.{w} A} (R : ProjectiveResolution M) {a : A} (ha : ∀ m : M, a • m = 0)
    (x : R.complex.X 0) : ∃ w, R.complex.d 1 0 w = a • x :=
  (ShortComplex.moduleCat_exact_iff _).1 R.exact₀ (a • x)
    ((map_smul (R.π.f 0).hom a x).trans (ha _))

/-- **Exactness at all objects from a projective resolution.** If the complex of projective left
modules of `T` is the complex of a projective resolution of a module that the violated idempotent
kills, then the complexes of morphisms from all objects are exact in positive degrees, and from the
violated objects also in degree `0`. -/
theorem isExactAt_of_projectiveResolution {M : ModuleCat.{max u v} (KLRWAlg θ P)}
    (R : ProjectiveResolution M) (hR : R.complex = leftChainComplex T)
    (hM : ∀ m : M, violatedIdem θ P • m = 0) (Y : KLRWObject P) : IsExactAt T Y := by
  refine ⟨fun n => isExactInDegree_succ_of_projectiveResolution R hR n Y, fun hY => ?_⟩
  have hYf : idemMorph θ Y * violatedIdem θ P = idemMorph θ Y :=
    idemMorph_mul_violatedIdem_of_isViolated hY
  have h : ∀ x : (leftChainComplex T).X 0, ∃ w, (leftChainComplex T).d 1 0 w = idemMorph θ Y • x :=
    hR ▸ R.exists_d_eq_smul fun m => by rw [← hYf, mul_smul, hM, smul_zero]
  intro z hn hz hD
  obtain ⟨w, hw⟩ := h ⟨ofHomFrom T Y z, ofHomFrom_mem_leftModule hn hz⟩
  rw [leftChainComplex_d] at hw
  have hw' : leftD T w.1 = idemMorph θ Y • ofHomFrom T Y z := congrArg Subtype.val hw
  refine exists_homD_eq_of_homD_eq hn (v := toHomFrom T Y w.1) ?_
  have hz' : idemMorph θ Y • ofHomFrom T Y z = ofHomFrom T Y z := funext fun a =>
    idemMorph_mul_of_mem _ (KLRWAlg.unop_flip_mem_klrwHom θ (z a).property)
  rw [← toHomFrom_leftD, hw', hz', toHomFrom_ofHomFrom]

end Resolution

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {T : IdempotentSumComplex (KLRWCat θ P)} {a₀ : T.ι}

/-! ## The ideal of the violated idempotent consists of boundaries -/

/-- If the complex of morphisms from `Z` is exact in degree `0`, every morphism from `Z` to the
object of `a₀`, the only summand of degree `0`, is a boundary. -/
lemma mem_boundarySpan_of_isExactInDegree_zero (h₀ : ∀ a, T.deg a = 0 ↔ a = a₀)
    (hid : T.idem a₀ = 𝟙 _) {Z : KLRWObject P} (hZ : T.IsExactInDegree S (KLRWCat.of θ Z) 0)
    {x : KLRWAlg θ P} (hx : x ∈ klrwHom θ Z (T.obj a₀).toKLRWObject) : x ∈ boundarySpan T a₀ := by
  classical
  let f : KLRWCat.of θ Z ⟶ T.obj a₀ := ⟨x, hx⟩
  let z : T.HomFrom (KLRWCat.of θ Z) := Pi.single (M := fun a => KLRWCat.of θ Z ⟶ T.obj a) a₀ f
  have hz (a) (ha : a ≠ a₀) : z a = 0 := Pi.single_eq_of_ne ha _
  have hz₀ : z a₀ = f := Pi.single_eq_same _ _
  obtain ⟨w, -, -, hw⟩ := isExactInDegree_zero_iff.1 hZ z
    (fun a ha => hz a fun h => ha ((h₀ a).2 h)) (funext fun a => by
      by_cases h : a = a₀
      · subst h
        rw [homIdem_apply, hid, Category.comp_id]
      · rw [homIdem_apply, hz a h, Limits.zero_comp])
  have h := congrArg (·.val) ((congrFun hw a₀).trans hz₀)
  rw [homD_apply, KLRWCat.sum_val] at h
  rw [show x = _ from h.symm]
  exact sum_mem fun a _ => Submodule.subset_span ⟨a, (w a).val, KLRWCat.comp_val _ _⟩

/-- If the complexes of morphisms from the violated states are exact in degree `0`, the elements of
`e_X A` in the two-sided ideal of the violated idempotent are boundaries, for the object `X` of
`a₀`. -/
lemma idemMorph_mul_mem_boundarySpan (h₀ : ∀ a, T.deg a = 0 ↔ a = a₀) (hid : T.idem a₀ = 𝟙 _)
    (hex : ∀ Z : KLRWObject P, IsViolated Z → T.IsExactInDegree S (KLRWCat.of θ Z) 0)
    {x : KLRWAlg θ P} (hx : x ∈ TwoSidedIdeal.span {violatedIdem θ P}) :
    idemMorph θ (T.obj a₀).toKLRWObject * x ∈ boundarySpan T a₀ := by
  rw [TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, y, rfl, rfl⟩ : ∃ a b y, y = violatedIdem θ P ∧ a * y * b = x := by
      obtain ⟨_, ⟨a, -, y, hy, rfl⟩, b, -, rfl⟩ := hx
      exact ⟨a, b, y, hy, rfl⟩
    rw [← mul_assoc, ← mul_assoc, violatedIdem, Finset.mul_sum]
    exact mul_mem_boundarySpan (sum_mem fun Z hZ => mem_boundarySpan_of_isExactInDegree_zero h₀ hid
      (hex Z (Finset.mem_filter.1 hZ).2) (idemMorph_mul_mul_idemMorph_mem_klrwHom Z _ a)) b
  | zero => simp only [mul_zero, zero_mem]
  | add x y _ _ hx hy => simpa only [mul_add] using add_mem hx hy
  | neg x _ hx => simpa only [mul_neg] using neg_mem hx

/-! ## Graded exactness of the columns -/

/-- The product of the matrix of the differential with the column of a family of morphisms is the
column of its boundary. -/
lemma dMatrix_mulVec {Y : KLRWCat θ P} (w : T.HomFrom Y) :
    (dMatrix T).mulVec (fun b => (w b).val) = fun b => (T.homD S Y w b).val := by
  funext b
  rw [homD_apply, KLRWCat.sum_val]
  exact Finset.sum_congr rfl fun a _ => (KLRWCat.comp_val _ _).symm

/-- A morphism from `Z` to the object of `a₀`, the only summand of degree `0`, that is a boundary is
the image of a column under the matrix of the differential. -/
lemma exists_dMatrix_mulVec_eq_of_mem_boundarySpan (h₀ : ∀ a, T.deg a = 0 ↔ a = a₀)
    {ξ : T.ι → KLRWAlg θ P} (hξ : ∀ b, b ≠ a₀ → ξ b = 0) {Z : KLRWObject P}
    (hZ : ξ a₀ * idemMorph θ Z = ξ a₀) (h : ξ a₀ ∈ boundarySpan T a₀) :
    ∃ η, (dMatrix T).mulVec η = ξ := by
  obtain ⟨v, hv⟩ := exists_homD_val_eq_mul_idemMorph Z h
  refine ⟨_, (dMatrix_mulVec (T.homRestrict S _ 1 v)).trans (funext fun b => ?_)⟩
  rw [homD_homRestrict_succ]
  by_cases hb : b = a₀
  · rw [homRestrict_apply, ite_eq_left ((h₀ b).2 hb), hb, hv, hZ]
  · rw [homRestrict_apply_of_ne _ (mt (h₀ b).1 hb), hξ b hb]
    rfl

/-- A cycle of positive degree in the columns is a boundary, if the complexes of morphisms are
exact in this degree. -/
lemma exists_dMatrix_mulVec_eq_of_isExactInDegree {Y : KLRWCat θ P} {n : ℕ}
    (hex : T.IsExactInDegree S Y n) {ξ : T.ι → KLRWAlg θ P}
    (hξ : ∀ b, ξ b ∈ klrwHom θ Y.toKLRWObject (T.obj b).toKLRWObject)
    (hidem : ∀ b, (T.idem b).val * ξ b = ξ b) (hn : ∀ b, T.deg b ≠ n → ξ b = 0)
    (hD : (dMatrix T).mulVec ξ = 0) : ∃ η, (dMatrix T).mulVec η = ξ := by
  let z : T.HomFrom Y := fun b => ⟨ξ b, hξ b⟩
  obtain ⟨w, -, -, hw⟩ := hex z (fun b hb => KLRWCat.hom_ext (hn b hb))
    (funext fun b => KLRWCat.hom_ext ((KLRWCat.comp_val _ _).trans (hidem b)))
    (funext fun b => KLRWCat.hom_ext (congrFun ((dMatrix_mulVec z).symm.trans hD) b))
  exact ⟨_, (dMatrix_mulVec w).trans (hw ▸ rfl)⟩

variable [DecidableRel Γ.Adj] {s : T.ι → ℤ}
variable (hL : IsCupModuleInDegreeZero θ (T.obj a₀).toKLRWObject) (h₀ : ∀ a, T.deg a = 0 ↔ a = a₀)
  (hid : T.idem a₀ = 𝟙 _) (hex : ∀ Y : KLRWObject P, IsExactAt T Y)

include hL h₀ hid hex

/-- **The columns are exact for homogeneous families.** Let `T` be a graded complex that is exact in
positive degrees at all states and in degree `0` at the violated states, whose only summand `a₀` of
degree `0` is a state whose cup module is concentrated in degree `0`. Then the complex of the
morphisms from the summand `a` is exact in the degree `deg a - k`, for the homogeneous families that
occur in graded endomorphisms, except possibly if `deg a = k` and `a` has the same shift as `a₀`. -/
theorem isGradedExactAtDepth_dMatrix {a : T.ι} {k : ℕ} (hs : T.deg a = k → s a ≠ s a₀) :
    IsGradedExactAtDepth (KLRWAlg.grading θ P) (fun a => (T.idem a).val) T.deg s (dMatrix T) a
      k := by
  intro ξ hξ hdeg hD
  have hY (b) : ξ b * idemMorph θ (T.obj a).toKLRWObject = ξ b := by
    rw [← (hξ b).2.1, mul_assoc, mul_idemMorph_of_mem _ (T.idem a).property]
  have hX' (b) : idemMorph θ (T.obj b).toKLRWObject * ξ b = ξ b := by
    rw [← (hξ b).1, ← mul_assoc, idemMorph_mul_of_mem _ (T.idem b).property]
  obtain hk | hk | hk := lt_trichotomy (T.deg a) k
  · exact ⟨0, by rw [Matrix.mulVec_zero]; exact funext fun b => (hdeg b (by omega)).symm⟩
  · refine exists_dMatrix_mulVec_eq_of_mem_boundarySpan h₀
      (fun b hb => hdeg b fun h => hb ((h₀ b).1 (by omega))) (hY a₀) ?_
    rw [← hX' a₀]
    exact idemMorph_mul_mem_boundarySpan h₀ hid (fun Z => (hex Z).2)
      (hL _ (sub_ne_zero.2 (hs hk)) _ (hξ a₀).2.2 (hX' a₀))
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hk
    exact exists_dMatrix_mulVec_eq_of_isExactInDegree ((hex (T.obj a).toKLRWObject).1 n)
      (fun b => (mem_klrwHom_iff _).2 (by rw [hX', hY])) (fun b => (hξ b).1)
      (fun b hb => hdeg b (by omega)) hD

variable (hT : IsGradedComplex T s)
include hT

/-- **The cohomology of the graded endomorphisms of a resolution of the cup module.** Let `T` be a
graded complex that is exact in positive degrees at all states and in degree `0` at the violated
states, whose only summand `a₀` of degree `0` is a state whose cup module is concentrated in degree
`0`. If no summand of the homological degree `k + 1` has the same shift as `a₀`, the cohomology of
the graded endomorphisms in the degree `k + 1` vanishes: every graded endomorphism `x` of
homological degree `-(k + 1)` with `D * x = -c * x * D` is of the form `D * h - c * h * D`. For the
cohomology group the sign is `c = (-1) ^ k`. -/
theorem exists_eq_commutator_dMatrix {k : ℕ} (hs : ∀ a, T.deg a = k + 1 → s a ≠ s a₀) {c : ℤ}
    {x : Matrix T.ι T.ι (KLRWAlg θ P)}
    (hx : x ∈ gradedEnd (KLRWAlg.grading θ P) (fun a => (T.idem a).val) T.deg s (k + 1))
    (hDx : dMatrix T * x = -(c • (x * dMatrix T))) :
    ∃ h ∈ gradedEnd (KLRWAlg.grading θ P) (fun a => (T.idem a).val) T.deg s k,
      x = dMatrix T * h - c • (h * dMatrix T) :=
  exists_eq_commutator_of_isGradedExactAtDepth
    (fun a => (KLRWCat.comp_val _ _).symm.trans (congrArg (·.val) (T.idem_idem a)))
    hT.idem_mem_grading hT.dMatrix_mem_gradedEnd (dMatrix_mul_dMatrix T)
    (fun a _ => isGradedExactAtDepth_dMatrix hL h₀ hid hex (hs a)) hx hDx

/-- **A resolution of the cup module is rigid**: the first cohomology group of the graded
endomorphisms vanishes, if no summand of degree `1` has the same shift as `a₀`. -/
theorem isRigid_dMatrix (hs : ∀ a, T.deg a = 1 → s a ≠ s a₀) :
    IsRigid (KLRWAlg.grading θ P) (fun a => (T.idem a).val) T.deg s (dMatrix T) :=
  fun x hx hDx => by
    simpa using exists_eq_commutator_dMatrix (c := 1) hL h₀ hid hex hT hs hx
      (by simpa using eq_neg_of_add_eq_zero_left hDx)

/-- **A resolution of the cup module is unobstructed**: the second cohomology group of the
graded endomorphisms vanishes, if no summand of degree `2` has the same shift as `a₀`. -/
theorem isUnobstructed_dMatrix (hs : ∀ a, T.deg a = 2 → s a ≠ s a₀) :
    IsUnobstructed (KLRWAlg.grading θ P) (fun a => (T.idem a).val) T.deg s (dMatrix T) :=
  fun y hy hDy => by
    simpa using exists_eq_commutator_dMatrix (c := -1) hL h₀ hid hex hT hs hy
      (by simpa using sub_eq_zero.1 hDy)

end KLRW
