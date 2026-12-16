/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.LeftModule
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution

/-!
# The complex of projective left modules as a projective resolution

Let `T` be an `IdempotentSumComplex` in the KLRW category `KLRWCat θ P`, with KLRW algebra
`A = KLRWAlg θ P`. This file packages the projective left modules `P_n = leftModule T n` and the
differential `leftD` of `KLRW/Exactness/LeftModule.lean` as a chain complex in
`ModuleCat A`, whose terms are projective objects. If the complexes of morphisms from all
objects of the KLRW category into the summands of `T` are exact in the degrees `n ≥ 1`, the
complex is a projective resolution of the cokernel `P_0 ⧸ ∂ P_1` of its first differential.

## Main definitions

* `KLRW.leftDRestrict`: the differential `P_{n+1} → P_n`.
* `KLRW.leftChainComplex`: the chain complex `⋯ → P_1 → P_0` in `ModuleCat A`.
* `KLRW.leftProjectiveResolution`: the projective resolution of `P_0 ⧸ ∂ P_1`.

## Main statements

* `KLRW.leftChainComplex_exactAt_succ`: exactness in degree `n + 1`.
-/

@[expose] public section

namespace KLRW

open CategoryTheory Limits

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable (T : IdempotentSumComplex (KLRWCat θ P))

/-- The differential `∂ : P_{n+1} → P_n` of the complex of projective left modules of `T`, the
restriction of `leftD`. -/
noncomputable def leftDRestrict (n : ℕ) :
    leftModule T (n + 1) →ₗ[KLRWAlg θ P] leftModule T n :=
  (leftD T).restrict fun _ hx => leftD_mem_leftModule hx

lemma coe_leftDRestrict (n : ℕ) (x : leftModule T (n + 1)) :
    (leftDRestrict T n x : T.ι → KLRWAlg θ P) = leftD T x :=
  rfl

/-- The complex of projective left modules of `T`: the module `P_n = leftModule T n` in degree
`n`, with the differential `leftDRestrict`. -/
noncomputable def leftChainComplex : ChainComplex (ModuleCat (KLRWAlg θ P)) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of _ (leftModule T n))
    (fun n => ModuleCat.ofHom (leftDRestrict T n))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (leftD_leftD T x.1)))

lemma leftChainComplex_X (n : ℕ) :
    (leftChainComplex T).X n = ModuleCat.of _ (leftModule T n) :=
  rfl

lemma leftChainComplex_d (n : ℕ) :
    (leftChainComplex T).d (n + 1) n = ModuleCat.ofHom (leftDRestrict T n) := by
  simp only [leftChainComplex, ChainComplex.of_d]

/-- The terms of the complex of projective left modules are projective objects of
`ModuleCat A`. -/
instance instProjectiveLeftChainComplexX (n : ℕ) : Projective ((leftChainComplex T).X n) :=
  (IsProjective.iff_projective (leftModule T n)).1 inferInstance

/-- **Exactness in degree `n + 1`.** If, for every object `Y`, every cycle of degree `n + 1` in
the image of `homIdem` in the complex of morphisms from `Y` is the boundary of an element of
degree `n + 2` of the image, then the complex of projective left modules is exact in degree
`n + 1`. -/
theorem leftChainComplex_exactAt_succ {n : ℕ}
    (h : ∀ (Y : KLRWObject P) (z : T.HomFrom (KLRWCat.of θ Y)),
      (∀ a, T.deg a ≠ n + 1 → z a = 0) → T.homIdem S _ z = z → T.homD S _ z = 0 →
      ∃ w : T.HomFrom (KLRWCat.of θ Y), (∀ a, T.deg a ≠ n + 1 + 1 → w a = 0) ∧
        T.homIdem S _ w = w ∧ T.homD S _ w = z) :
    (leftChainComplex T).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  simp only [HomologicalComplex.shortComplexFunctor'_obj_g, leftChainComplex_d] at hx
  obtain ⟨w, hw, hwx⟩ := exists_leftD_eq_of_forall_homFrom h x.2 (congrArg Subtype.val hx)
  refine ⟨⟨w, hw⟩, ?_⟩
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f, leftChainComplex_d]
  exact Subtype.ext hwx

lemma ofHom_leftDRestrict_comp_mkQ :
    ModuleCat.ofHom (leftDRestrict T 0) ≫
      ModuleCat.ofHom (LinearMap.range (leftDRestrict T 0)).mkQ = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x =>
    (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ x))

/-- The first differential followed by the quotient map onto its cokernel is zero. -/
lemma leftChainComplex_d_comp_mkQ :
    (leftChainComplex T).d 1 0 ≫ ModuleCat.ofHom (LinearMap.range (leftDRestrict T 0)).mkQ = 0 := by
  rw [leftChainComplex_d]
  exact ofHom_leftDRestrict_comp_mkQ T

/-- The sequence `P_1 → P_0 → P_0 ⧸ ∂ P_1 → 0` is exact. -/
lemma exact_leftDRestrict_and_epi_mkQ :
    (ShortComplex.mk (ModuleCat.ofHom (leftDRestrict T 0))
      (ModuleCat.ofHom (LinearMap.range (leftDRestrict T 0)).mkQ)
      (ofHom_leftDRestrict_comp_mkQ T)).Exact ∧
    Epi (ModuleCat.ofHom (LinearMap.range (leftDRestrict T 0)).mkQ) := by
  refine ⟨(ShortComplex.moduleCat_exact_iff _).2 fun x hx => ?_,
    (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)⟩
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
  exact ⟨y, hy⟩

/-- **The projective resolution.** If, for every `n` and every object `Y`, every cycle of
degree `n + 1` in the image of `homIdem` in the complex of morphisms from `Y` is the boundary of
an element of degree `n + 2` of the image, then the complex of projective left modules of `T`,
augmented by the quotient map, is a projective resolution of the cokernel `P_0 ⧸ ∂ P_1` of its
first differential. -/
noncomputable def leftProjectiveResolution
    (h : ∀ (n : ℕ) (Y : KLRWObject P) (z : T.HomFrom (KLRWCat.of θ Y)),
      (∀ a, T.deg a ≠ n + 1 → z a = 0) → T.homIdem S _ z = z → T.homD S _ z = 0 →
      ∃ w : T.HomFrom (KLRWCat.of θ Y), (∀ a, T.deg a ≠ n + 1 + 1 → w a = 0) ∧
        T.homIdem S _ w = w ∧ T.homD S _ w = z) :
    ProjectiveResolution
      (ModuleCat.of (KLRWAlg θ P) (leftModule T 0 ⧸ LinearMap.range (leftDRestrict T 0))) where
  complex := leftChainComplex T
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨_, leftChainComplex_d_comp_mkQ T⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 (exact_leftDRestrict_and_epi_mkQ T)
        refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          ((Category.id_comp _).trans (Category.comp_id _).symm) ?_
        simp only [Iso.refl_hom, HomologicalComplex.shortComplexFunctor'_map_τ₂]
        exact (Category.id_comp _).trans (Category.comp_id _).symm
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact leftChainComplex_exactAt_succ T (h n)
      · exact ChainComplex.exactAt_succ_single_obj _ _⟩

end KLRW
