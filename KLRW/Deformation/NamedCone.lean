/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Deformation.CupComplexDeformation
public import KLRW.FreeStrand.NamedCone

/-! # The iterated cone over the named states is rigid and unobstructed at unit parameters

Let `P` have two red strands and weight zero, let the parameters be units, and let `T` be an
iterated cone of resolutions of the standard modules of named states (`KLRW.IsNamedCone`), for
example of the stable envelopes. If the named state `Y k₀` is minuscule and is the only one with a
red last strand, then `T` resolves its cup module. This file checks the hypotheses of
`KLRW/Deformation/CupComplex.lean` for `T`: if `T` is graded, the first and the second cohomology
group of its graded endomorphisms vanish, provided that no summand of degree `1`, respectively `2`,
has the shift of the first summand of the block of `k₀`.

That the cone is graded is a hypothesis, which holds for the cones that are given by a certificate.

## Main statements

* `KLRW.IsNamedCone.isExactAt`: the exactness at all objects.
* `KLRW.IsNamedCone.deg_eq_zero_iff`: there is one summand of degree `0`.
* `KLRW.IsNamedCone.isRigid_dMatrix`, `KLRW.IsNamedCone.isUnobstructed_dMatrix`.
-/

public section

universe u u'

namespace KLRW

open CategoryTheory KLRWObject

/-- The violated idempotent `f` acts by zero on the submodules of `A / A f A`. -/
lemma violatedIdem_smul_eq_zero {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
    {numRed : ℕ} {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
    (N : Submodule (KLRWAlg θ P)
      (KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)) (m : N) :
    violatedIdem θ P • m = 0 := by
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ m.1
  refine Subtype.ext ?_
  rw [Submodule.coe_smul, ← hy, ← Submodule.Quotient.mk_smul, ZeroMemClass.coe_zero,
    Submodule.Quotient.mk_eq_zero, TwoSidedIdeal.mem_asIdeal, smul_eq_mul]
  exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span rfl)

namespace IsNamedCone

variable {V : Type u} [DecidableEq V] [Fintype V] [LinearOrder V] {Γ : SimpleGraph V}
variable [DecidableRel Γ.Adj] {S : Type u'} [CommRing S] {θ : KLRWParams S Γ}
variable {P : KLRWStructure Γ 2} {κ : Type*} {T : IdempotentSumComplex (KLRWCat θ P)}
variable {rank : T.ι → ℕ} {Y : κ → KLRWObject P} {lo hi : κ → ℕ} {v : κ → T.ι} {k₀ : κ}
variable (hT : IsNamedCone T rank Y lo hi v) (hw : P.weight = 0)
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
variable (h₀ : ∀ l, (Y l).lastBlockLength = 0 → l = k₀) (hk₀ : (Y k₀).lastBlockLength = 0)

include hT h₀

include hw hr ht hu in
/-- **The iterated cone is exact at every object**: in positive degrees, and at the violated states
also in degree `0`. -/
theorem isExactAt (Z : KLRWObject P) : IsExactAt T Z :=
  isExactAt_of_projectiveResolution (hT.projectiveResolution hw hr ht hu h₀) rfl
    (violatedIdem_smul_eq_zero _) Z

include hk₀ in
/-- The iterated cone has one summand of degree `0`, the first summand of the block of `k₀`. -/
lemma deg_eq_zero_iff (a : T.ι) : T.deg a = 0 ↔ a = v k₀ := by
  refine ⟨fun ha => ?_, fun ha => by rw [ha, hT.deg_eq, hk₀]⟩
  obtain ⟨k, hk, hk'⟩ := hT.exists_mem a
  have h := (hT.isResolutionOn_block k).le_deg a hk hk'
  obtain rfl := h₀ k (by omega)
  exact hT.eq_of_deg_eq k a hk hk' (ha.trans hk₀.symm)

variable {s : T.ι → ℤ} (hX : (Y k₀).IsMinuscule)
  (hTs : IsGradedComplex T s)
include hw hr ht hu hk₀ hX hTs

/-- **The iterated cone is rigid at unit parameters**: the first cohomology group of its graded
endomorphisms vanishes. -/
theorem isRigid_dMatrix (hs : ∀ a, T.deg a = 1 → s a ≠ s (v k₀)) :
    IsRigid (KLRWAlg.grading θ P) (fun a => (T.idem a).val) T.deg s (dMatrix T) :=
  KLRW.isRigid_dMatrix (by rw [hT.obj_eq]; exact hX.isCupModuleInDegreeZero hr ht hu)
    (hT.deg_eq_zero_iff h₀ hk₀) (hT.idem_eq k₀) (hT.isExactAt hw hr ht hu h₀) hTs hs

/-- **The iterated cone is unobstructed at unit parameters**: the second cohomology group of its
graded endomorphisms vanishes. -/
theorem isUnobstructed_dMatrix (hs : ∀ a, T.deg a = 2 → s a ≠ s (v k₀)) :
    IsUnobstructed (KLRWAlg.grading θ P) (fun a => (T.idem a).val) T.deg s (dMatrix T) :=
  KLRW.isUnobstructed_dMatrix (by rw [hT.obj_eq]; exact hX.isCupModuleInDegreeZero hr ht hu)
    (hT.deg_eq_zero_iff h₀ hk₀) (hT.idem_eq k₀) (hT.isExactAt hw hr ht hu h₀) hTs hs

end IsNamedCone

end KLRW
