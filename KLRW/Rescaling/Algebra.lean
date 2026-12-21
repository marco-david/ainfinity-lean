/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Grading.Basic
public import KLRW.Rescaling.Basic

/-! # The rescaling isomorphism of KLRW algebras

A rescaling `ρ` that is compatible with the parameters `θ` and `θ'`
(`KLRWRescaling.IsCompatible`, see `KLRW/Rescaling/Basic.lean`) gives a homomorphism of
`S`-algebras `KLRWAlg θ P →ₐ[S] KLRWAlg θ' P` that multiplies every generator by its scalar. If
the scalars are units, with inverses given by a rescaling `ρ'` (`KLRWRescaling.IsInverse`), it
is an isomorphism, with inverse the rescaling by `ρ'`.

The isomorphism fixes the idempotents, so it maps the morphisms from `X` to `Y` onto the morphisms
from `X` to `Y`, and the two-sided ideal of the violated idempotent onto the two-sided ideal of the
violated idempotent. It preserves the `q`-grading, since it maps each generator to a multiple of
itself.

## Main definitions

* `KLRW.KLRWRescaling.algHom ρ hρ : KLRWAlg θ P →ₐ[S] KLRWAlg θ' P`: the rescaling, for
  `hρ : ρ.IsCompatible θ θ'`.
* `KLRW.KLRWRescaling.algEquiv ρ hρ hinv : KLRWAlg θ P ≃ₐ[S] KLRWAlg θ' P`: the rescaling as an
  isomorphism, for `hinv : ρ.IsInverse ρ'`.

## Main statements

* `KLRW.KLRWRescaling.algHom_wordMorph`: a word is mapped to its multiple by the product of the
  scalars of its generators.
* `KLRW.KLRWRescaling.algHom_idemMorph`: the idempotents are fixed.
* `KLRW.KLRWRescaling.map_algEquiv_klrwHom`: the morphisms from `X` to `Y` are mapped onto the
  morphisms from `X` to `Y`.
* `KLRW.KLRWRescaling.algHom_violatedIdem`,
  `KLRW.KLRWRescaling.algEquiv_mem_span_violatedIdem_iff`: the violated idempotent and its
  two-sided ideal are preserved.
* `KLRW.KLRWRescaling.algEquiv_mem_grading_iff`: the `q`-grading is preserved.
-/

@[expose] public section

namespace KLRW

open FreeAlgebra (ι)

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
  {P : KLRWStructure Γ numRed} {S : Type*} [CommRing S] {θ θ' : KLRWParams S Γ}

/-- A crossing of two red strands is zero in the KLRW algebra. -/
lemma mk'_ι_cross_eq_zero {M : KLRWObject P} {k : Fin (P.numStrands - 1)} (h : M.BothRed k) :
    (klrwRel θ P).mk' (ι S ⟨M, .cross k⟩) = 0 := by
  rw [← generator_mul_idemMorph]
  exact wordMorph_cross_two_red θ h

namespace KLRWRescaling

variable (ρ : KLRWRescaling S Γ)

/-! ## The homomorphism -/

/-- The rescaling of the KLRW algebra: the homomorphism of `S`-algebras
`KLRWAlg θ P →ₐ[S] KLRWAlg θ' P` that multiplies every generator by its scalar, for a rescaling
`ρ` compatible with `θ` and `θ'`. -/
noncomputable def algHom (hρ : ρ.IsCompatible θ θ') : KLRWAlg θ P →ₐ[S] KLRWAlg θ' P :=
  (klrwRel θ P).liftₐ (((klrwRel θ' P).mkₐ S).comp ρ.freeMap) fun _ _ h =>
    (klrwRel θ' P).eq.mpr (ρ.klrwRel_freeMap hρ h)

variable {ρ} (hρ : ρ.IsCompatible θ θ')

@[simp] lemma algHom_mk' (x : KLRWFreeAlg S P) :
    ρ.algHom hρ ((klrwRel θ P).mk' x) = (klrwRel θ' P).mk' (ρ.freeMap x) :=
  rfl

/-- The rescaling multiplies a word by the product of the scalars of its generators. -/
@[simp] lemma algHom_wordMorph (M : KLRWObject P) (ops : List (StrandGenOp P)) :
    ρ.algHom hρ (wordMorph θ M ops) = ρ.seqScale M ops • wordMorph θ' M ops := by
  rw [wordMorph, algHom_mk', freeMap_strandGenSeq, klrwRel_mk'_smul, wordMorph]

/-- The rescaling fixes the idempotents. -/
@[simp] lemma algHom_idemMorph (X : KLRWObject P) :
    ρ.algHom hρ (idemMorph θ X) = idemMorph θ' X := by
  rw [← wordMorph_nil, algHom_wordMorph, seqScale_nil, one_smul, wordMorph_nil]

/-- The rescaling maps the morphisms from `X` to `Y` to morphisms from `X` to `Y`. -/
lemma algHom_mem_klrwHom {X Y : KLRWObject P} {a : KLRWAlg θ P} (ha : a ∈ klrwHom θ X Y) :
    ρ.algHom hρ a ∈ klrwHom θ' X Y := by
  rw [mem_klrwHom_iff] at ha ⊢
  rw [← algHom_idemMorph hρ, ← algHom_idemMorph hρ, ← map_mul, ← map_mul, ha]

/-- The rescaling maps the violated idempotent to the violated idempotent. -/
@[simp] lemma algHom_violatedIdem : ρ.algHom hρ (violatedIdem θ P) = violatedIdem θ' P := by
  simp only [violatedIdem, map_sum, algHom_idemMorph]

/-- The rescaling maps the two-sided ideal of the violated idempotent into the two-sided ideal of
the violated idempotent. -/
lemma algHom_mem_span_violatedIdem {x : KLRWAlg θ P}
    (hx : x ∈ TwoSidedIdeal.span {violatedIdem θ P}) :
    ρ.algHom hρ x ∈ TwoSidedIdeal.span {violatedIdem θ' P} := by
  have h := TwoSidedIdeal.apply_mem_span_image_of_mem_span (ρ.algHom hρ) hx
  rwa [Set.image_singleton, algHom_violatedIdem] at h

/-! ## The grading -/

section Grading

/-- A product of multiples of generators is homogeneous of degree the sum of their degrees. -/
lemma _root_.FreeAlgebra.prod_map_smul_ι_mem_weightedHomogeneousSubmodule {R X M : Type*}
    [CommSemiring R] [AddMonoid M] {deg : X → M} (c : X → R) (l : List X) :
    (l.map fun g => c g • FreeAlgebra.ι R g).prod ∈
      FreeAlgebra.weightedHomogeneousSubmodule R deg (l.map deg).sum := by
  induction l with
  | nil => simpa using FreeAlgebra.one_mem_weightedHomogeneousSubmodule
  | cons g l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact FreeAlgebra.mul_mem_weightedHomogeneousSubmodule
      (Submodule.smul_mem _ _ (FreeAlgebra.ι_mem_weightedHomogeneousSubmodule g)) ih

/-- Multiplying the generators of a free algebra by scalars preserves weighted homogeneous
elements and their degrees. -/
lemma _root_.FreeAlgebra.lift_smul_ι_mem_weightedHomogeneousSubmodule {R X M : Type*}
    [CommSemiring R] [AddMonoid M] {deg : X → M} (c : X → R) {n : M} {x : FreeAlgebra R X}
    (hx : x ∈ FreeAlgebra.weightedHomogeneousSubmodule R deg n) :
    FreeAlgebra.lift R (fun g => c g • FreeAlgebra.ι R g) x ∈
      FreeAlgebra.weightedHomogeneousSubmodule R deg n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    rw [map_list_prod, List.map_map]
    simpa only [Function.comp_def, FreeAlgebra.lift_ι_apply] using
      FreeAlgebra.prod_map_smul_ι_mem_weightedHomogeneousSubmodule c l
  | zero => simp only [map_zero, zero_mem]
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx

variable [DecidableRel Γ.Adj]

/-- The rescaling preserves homogeneous elements and their degrees. -/
theorem algHom_mem_grading {a : KLRWAlg θ P} {n : ℤ} (ha : a ∈ KLRWAlg.grading θ P n) :
    ρ.algHom hρ a ∈ KLRWAlg.grading θ' P n := by
  obtain ⟨x, hx, rfl⟩ := KLRWAlg.mem_grading_iff.1 ha
  exact KLRWAlg.mk'_mem_grading (FreeAlgebra.lift_smul_ι_mem_weightedHomogeneousSubmodule _ hx)

end Grading

/-! ## The isomorphism -/

section Inverse

variable {ρ' : KLRWRescaling S Γ} (hinv : ρ.IsInverse ρ')
include hinv

/-- The product of the scalars of a generator for `ρ` and for an inverse `ρ'` acts as the
identity on the generator in the KLRW algebra. (It is `1`, except for a crossing of two red
strands, which is zero in the KLRW algebra.) -/
lemma opScale_mul_opScale_smul_mk' (M : KLRWObject P) (op : StrandGenOp P) :
    (ρ.opScale M op * ρ'.opScale M op) • (klrwRel θ P).mk' (ι S ⟨M, op⟩) =
      (klrwRel θ P).mk' (ι S ⟨M, op⟩) := by
  cases op with
  | dot p =>
    rcases h : M.strandSeq p with i | m <;> simp [h, hinv.dot_mul]
  | cross k =>
    by_cases h : M.BothRed k
    · rw [mk'_ι_cross_eq_zero h]
      exact smul_zero (A := KLRWAlg θ P) (ρ.opScale M (.cross k) * ρ'.opScale M (.cross k))
    · rcases ha : M.strandSeq (adjLeft k) with i | m <;>
        rcases hb : M.strandSeq (adjRight k) with j | m' <;>
        simp_all [KLRWObject.BothRed, ← mul_pow, hinv.cross_mul, hinv.red_mul]
  | idem => simp

/-- The rescaling by an inverse undoes the rescaling. -/
theorem algHom_comp_algHom :
    (ρ'.algHom (hρ.symm hinv)).comp (ρ.algHom hρ) = AlgHom.id S (KLRWAlg θ P) := by
  ext g
  change (klrwRel θ P).mk' (ρ'.freeMap (ρ.freeMap (ι S g))) = (klrwRel θ P).mk' (ι S g)
  rw [freeMap_ι, map_smul, freeMap_ι, smul_smul, klrwRel_mk'_smul]
  exact opScale_mul_opScale_smul_mk' hinv g.domain g.op

/-- The rescaling by an inverse undoes the rescaling, elementwise. -/
@[simp] lemma algHom_algHom (a : KLRWAlg θ P) :
    ρ'.algHom (hρ.symm hinv) (ρ.algHom hρ a) = a :=
  DFunLike.congr_fun (algHom_comp_algHom hρ hinv) a

/-- The rescaling of the KLRW algebra as an isomorphism of `S`-algebras
`KLRWAlg θ P ≃ₐ[S] KLRWAlg θ' P`, for a rescaling `ρ` compatible with `θ` and `θ'` whose scalars
have inverses `ρ'`. Its inverse is the rescaling by `ρ'`. -/
noncomputable def algEquiv : KLRWAlg θ P ≃ₐ[S] KLRWAlg θ' P :=
  AlgEquiv.ofAlgHom (ρ.algHom hρ) (ρ'.algHom (hρ.symm hinv))
    (algHom_comp_algHom (hρ.symm hinv) hinv.symm) (algHom_comp_algHom hρ hinv)

@[simp] lemma algEquiv_apply (a : KLRWAlg θ P) : algEquiv hρ hinv a = ρ.algHom hρ a := rfl

@[simp] lemma algEquiv_symm_apply (a : KLRWAlg θ' P) :
    (algEquiv hρ hinv).symm a = ρ'.algHom (hρ.symm hinv) a := rfl

/-- The rescaling maps the morphisms from `X` to `Y` onto the morphisms from `X` to `Y`. -/
theorem map_algEquiv_klrwHom (X Y : KLRWObject P) :
    (klrwHom θ X Y).map (algEquiv hρ hinv).toLinearMap = klrwHom θ' X Y := by
  refine le_antisymm ?_ fun b hb => ⟨(algEquiv hρ hinv).symm b, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact algHom_mem_klrwHom hρ ha
  · exact algHom_mem_klrwHom (hρ.symm hinv) hb
  · exact (algEquiv hρ hinv).apply_symm_apply b

/-- The rescaling maps the two-sided ideal of the violated idempotent onto the two-sided ideal of
the violated idempotent. -/
theorem algEquiv_mem_span_violatedIdem_iff {a : KLRWAlg θ P} :
    algEquiv hρ hinv a ∈ TwoSidedIdeal.span {violatedIdem θ' P} ↔
      a ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  refine ⟨fun h => ?_, algHom_mem_span_violatedIdem hρ⟩
  rw [← (algEquiv hρ hinv).symm_apply_apply a]
  exact algHom_mem_span_violatedIdem (hρ.symm hinv) h

/-- The rescaling preserves the `q`-grading: an element is homogeneous of degree `n` if and only
if its rescaling is. -/
theorem algEquiv_mem_grading_iff [DecidableRel Γ.Adj] {a : KLRWAlg θ P} {n : ℤ} :
    algEquiv hρ hinv a ∈ KLRWAlg.grading θ' P n ↔ a ∈ KLRWAlg.grading θ P n := by
  refine ⟨fun h => ?_, algHom_mem_grading hρ⟩
  rw [← (algEquiv hρ hinv).symm_apply_apply a]
  exact algHom_mem_grading (hρ.symm hinv) h

end Inverse

end KLRWRescaling

end KLRW
