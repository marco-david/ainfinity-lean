/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.Minimal
public import KLRW.ForMathlib.ProjectiveResolutionExt
public import KLRW.SlOmega1.Resolution

/-! # The resolution of the cup module for `sl_{n+2}` and `ω₁` is minimal

The projective resolution `P_• → L` of the cup module `L = A e_X / A f A e_X` of
`KLRW/SlOmega1/Resolution.lean` is minimal, for all `n`: every `A`-linear map `P_k → L` vanishes
on the boundaries, so the complex `Hom_A(P_•, L)` has zero differential and `Ext^k_A(L, L)` is
`Hom_A(P_k, L)`.

The reason is that every morphism from an object other than the cup object `X` to `X` lies in
`A f A`, as the complex of the morphisms from such an object is contractible, and that the
differential has no component between two summands at the cup object.

## Main statements

* `KLRW.SlOmega1.isExactInDegree_zero_cupComplex_of_ne`: exactness in degree zero at the objects
  other than the cup object.
* `KLRW.SlOmega1.cupResolution_d_comp_eq_zero`, `KLRW.SlOmega1.projectiveResolution_d_comp_eq_zero`:
  the differential of the resolution followed by any morphism to `L` is zero.
* `KLRW.SlOmega1.cupResolution_extMk_bijective`,
  `KLRW.SlOmega1.projectiveResolution_extMk_bijective`: `Ext^k_A(L, L)` is `Hom_A(P_k, L)`.
-/

@[expose] public section

namespace KLRW.SlOmega1

open MvPolynomial CategoryTheory

variable {n : ℕ} {S : Type*} [CommRing S] (θ : KLRWParams S (SimpleGraph.pathGraph (n + 1)))
variable (c : Fin (n + 2) → S) (hc : ∑ e, C (c e) * edgePoly θ e = 0)

local notation "𝕀" => TwoSidedIdeal.span {violatedIdem θ (structureA n)}

local notation "𝕃" => Submodule.span (KLRWAlg θ (structureA n))
  {(Submodule.Quotient.mk (idemMorph θ (cupObject n)) :
    KLRWAlg θ (structureA n) ⧸
      TwoSidedIdeal.asIdeal (TwoSidedIdeal.span {violatedIdem θ (structureA n)}))}

/-- The complex of the morphisms from an object other than the cup object is exact in degree
zero. -/
theorem isExactInDegree_zero_cupComplex_of_ne (hcu : ∀ e, IsUnit (c e))
    {Y : KLRWObject (structureA n)} (hY : Y ≠ cupObject n) :
    (cupComplex θ c hc).IsExactInDegree S (KLRWCat.of θ Y) 0 :=
  (hasContractingHomotopy_cupComplex θ c hc hcu hY).isExactInDegree 0

/-- The object of a summand is the cup object exactly if its set of edges is empty. -/
lemma repState_eq_cupObject_iff (a : CupIndex n) : repState a.1.1 = cupObject n ↔ a.1.1 = ∅ := by
  rw [← reversedEdges_eq_empty_iff, reversedEdges_repState_cupIndex]

/-- The differential has no component between two summands at the cup object. -/
lemma cupDiff_eq_zero_of_eq_empty {a b : CupIndex n} (ha : a.1.1 = ∅) (hb : b.1.1 = ∅) :
    cupDiff θ c a b = 0 := by
  rw [cupDiff, cupScalar_eq_zero c, zero_smul]
  rw [ha, hb]
  omega

/-- The reflected components `d̂_ab` of the differential satisfy `d̂_ab y e_X ∈ A f A` for all
`y ∈ A`, for the cup object `X`. -/
theorem leftComponent_cupComplex_mul_mul_idemMorph_mem (hcu : ∀ e, IsUnit (c e))
    (a b : CupIndex n) (y : KLRWAlg θ (structureA n)) :
    leftComponent (cupComplex θ c hc) a b * y * idemMorph θ (cupObject n) ∈ 𝕀 := by
  rw [← repState_empty]
  refine leftComponent_mul_mul_idemMorph_mem (T := cupComplex θ c hc)
    (a₀ := ⟨(∅, 0), Nat.zero_le _⟩)
    (fun a b ha _ => cupDiff_val_mem_span_violatedIdem θ c a b ha) rfl rfl ?_ y
  by_cases ha : a.1.1 = ∅
  · by_cases hb : b.1.1 = ∅
    · refine .inr (.inr ?_)
      rw [cupComplex_d, cupDiff_eq_zero_of_eq_empty θ c ha hb]
      exact zero_mem _
    · exact .inr (.inl (isExactInDegree_zero_cupComplex_of_ne θ c hc hcu
        (mt (repState_eq_cupObject_iff b).1 hb)))
  · exact .inl (isExactInDegree_zero_cupComplex_of_ne θ c hc hcu
      (mt (repState_eq_cupObject_iff a).1 ha))

/-- **Minimality of the resolution.** The differential of the complex of the projective
resolution `cupResolution` of the cup module `L`, followed by any morphism to `L`, is zero: the
cochain complex `Hom_A(P_•, L)` has zero differential. -/
theorem cupResolution_d_comp_eq_zero (hcu : ∀ e, IsUnit (c e)) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) (i j : ℕ)
    (f : (cupResolution θ c hc hcu ht hu).complex.X j ⟶
      ModuleCat.of (KLRWAlg θ (structureA n)) 𝕃) :
    (cupResolution θ c hc hcu ht hu).complex.d i j ≫ f = 0 :=
  leftChainComplex_d_comp_eq_zero
    (leftComponent_cupComplex_mul_mul_idemMorph_mem θ c hc hcu) i j f

/-- **`Ext^k_A(L, L)` is `Hom_A(P_k, L)`.** Every morphism from the term of degree `k` of the
projective resolution `cupResolution` of the cup module `L` to `L` is a cocycle, and its class
(`ProjectiveResolution.extMk`) is a bijection onto `Ext^k_A(L, L)`. -/
theorem cupResolution_extMk_bijective (hcu : ∀ e, IsUnit (c e)) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) (k : ℕ) :
    Function.Bijective fun f : (cupResolution θ c hc hcu ht hu).complex.X k ⟶
        ModuleCat.of (KLRWAlg θ (structureA n)) 𝕃 =>
      (cupResolution θ c hc hcu ht hu).extMk f (k + 1) rfl
        (cupResolution_d_comp_eq_zero θ c hc hcu ht hu _ _ f) :=
  ProjectiveResolution.extMk_bijective_of_d_comp_eq_zero _
    (cupResolution_d_comp_eq_zero θ c hc hcu ht hu) k

/-- **Minimality of the resolution**, for the explicit coefficients of the differential. -/
theorem projectiveResolution_d_comp_eq_zero (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) (i j : ℕ)
    (f : (projectiveResolution θ ht hu).complex.X j ⟶
      ModuleCat.of (KLRWAlg θ (structureA n)) 𝕃) :
    (projectiveResolution θ ht hu).complex.d i j ≫ f = 0 :=
  cupResolution_d_comp_eq_zero θ _ _ _ ht hu i j f

/-- **`Ext^k_A(L, L)` is `Hom_A(P_k, L)`**, for the explicit coefficients of the differential. -/
theorem projectiveResolution_extMk_bijective (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) (k : ℕ) :
    Function.Bijective fun f : (projectiveResolution θ ht hu).complex.X k ⟶
        ModuleCat.of (KLRWAlg θ (structureA n)) 𝕃 =>
      (projectiveResolution θ ht hu).extMk f (k + 1) rfl
        (projectiveResolution_d_comp_eq_zero θ ht hu _ _ f) :=
  ProjectiveResolution.extMk_bijective_of_d_comp_eq_zero _
    (projectiveResolution_d_comp_eq_zero θ ht hu) k

end KLRW.SlOmega1
