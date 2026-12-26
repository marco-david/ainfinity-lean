/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.LeftModule
public import KLRW.Exactness.ProjectiveResolutionIso
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution

/-! # The complex of projective left modules as a projective resolution

Let `T` be an `IdempotentSumComplex` in the KLRW category `KLRWCat θ P`, with KLRW algebra
`A = KLRWAlg θ P`. This file packages the projective left modules `P_n = leftModule T n` and the
differential `leftD` of `KLRW/Exactness/LeftModule.lean` as a chain complex in
`ModuleCat A`, whose terms are projective objects. If the complexes of morphisms from all
objects of the KLRW category into the summands of `T` are exact in the degrees `n ≥ 1`, the
complex is a projective resolution of the cokernel `P_0 ⧸ ∂ P_1` of its first differential.

## Main definitions

* `KLRW.leftDRestrict`: the differential `P_{n+1} → P_n`.
* `KLRW.leftChainComplex`: the chain complex `⋯ → P_1 → P_0` in `ModuleCat A`.
* `KLRW.leftProjectiveResolutionOfSurjective`: the projective resolution of a module `M` from a
  surjection `P_0 → M` whose kernel is `∂ P_1`, if every cycle of positive degree is a boundary.
* `KLRW.leftProjectiveResolution`: the projective resolution of `P_0 ⧸ ∂ P_1`.

## Main statements

* `KLRW.leftChainComplex_exactAt_succ_of_forall_mem`, `KLRW.leftChainComplex_exactAt_succ`:
  exactness in degree `n + 1`, from the tuples and from the complexes of morphisms.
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

variable {T} in
/-- The image of the differential `∂ : P_{n+1} → P_n`, in terms of tuples. -/
lemma mem_range_leftDRestrict_iff {n : ℕ} {x : leftModule T n} :
    x ∈ LinearMap.range (leftDRestrict T n) ↔ ∃ w ∈ leftModule T (n + 1), leftD T w = x :=
  ⟨fun ⟨w, h⟩ => ⟨w.1, w.2, congrArg Subtype.val h⟩, fun ⟨w, hw, h⟩ => ⟨⟨w, hw⟩, Subtype.ext h⟩⟩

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

/-- **Exactness in degree `n + 1` from tuples.** If every cycle of `P_{n+1}` is the boundary of an
element of `P_{n+2}`, then the complex of projective left modules is exact in degree `n + 1`. -/
theorem leftChainComplex_exactAt_succ_of_forall_mem {n : ℕ}
    (h : ∀ x ∈ leftModule T (n + 1), leftD T x = 0 → ∃ w ∈ leftModule T (n + 2), leftD T w = x) :
    (leftChainComplex T).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  simp only [HomologicalComplex.shortComplexFunctor'_obj_g, leftChainComplex_d] at hx
  obtain ⟨w, hw, hwx⟩ := h x.1 x.2 (congrArg Subtype.val hx)
  refine ⟨⟨w, hw⟩, ?_⟩
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f, leftChainComplex_d]
  exact Subtype.ext hwx

/-- **Exactness in degree `n + 1`.** If, for every object `Y`, the complex of morphisms from `Y`
into `T` is exact in degree `n + 1` (`IdempotentSumComplex.IsExactInDegree`), then the complex
of projective left modules is exact in degree `n + 1`. -/
theorem leftChainComplex_exactAt_succ {n : ℕ}
    (h : ∀ Y : KLRWObject P, T.IsExactInDegree S (KLRWCat.of θ Y) (n + 1)) :
    (leftChainComplex T).ExactAt (n + 1) :=
  leftChainComplex_exactAt_succ_of_forall_mem T fun _ hx => exists_leftD_eq_of_forall_homFrom h hx

section Augmentation

universe v u

variable {V : Type v} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {S : Type u} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable (T : IdempotentSumComplex (KLRWCat θ P))
variable {M : Type max u v} [AddCommGroup M] [Module (KLRWAlg θ P) M]
variable (π : leftModule T 0 →ₗ[KLRWAlg θ P] M)

/-- The first differential followed by a linear map whose kernel is its image is zero. -/
lemma ofHom_leftDRestrict_comp_ofHom
    (hker : LinearMap.ker π = LinearMap.range (leftDRestrict T 0)) :
    ModuleCat.ofHom (leftDRestrict T 0) ≫ ModuleCat.ofHom π = 0 :=
  ModuleCat.hom_ext (LinearMap.range_le_ker_iff.1 hker.ge)

/-- The first differential of the complex, followed by a linear map whose kernel is its image, is
zero. -/
lemma leftChainComplex_d_comp_ofHom
    (hker : LinearMap.ker π = LinearMap.range (leftDRestrict T 0)) :
    (leftChainComplex T).d 1 0 ≫ ModuleCat.ofHom π = 0 := by
  rw [leftChainComplex_d]
  exact ofHom_leftDRestrict_comp_ofHom T π hker

/-- The sequence `P_1 → P_0 → M → 0` is exact, if `P_0 → M` is surjective and its kernel is the
image of the first differential. -/
lemma exact_leftDRestrict_and_epi_ofHom (hπ : Function.Surjective π)
    (hker : LinearMap.ker π = LinearMap.range (leftDRestrict T 0)) :
    (ShortComplex.mk (ModuleCat.ofHom (leftDRestrict T 0)) (ModuleCat.ofHom π)
      (ofHom_leftDRestrict_comp_ofHom T π hker)).Exact ∧ Epi (ModuleCat.ofHom π) :=
  ⟨(ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 hker.symm,
    (ModuleCat.epi_iff_surjective _).2 hπ⟩

/-- **The projective resolution of a module from its augmentation.** Suppose that every cycle of
`P_{n+1}` is a boundary, for all `n`, and let `π : P_0 → M` be a surjective linear map whose kernel
is the image of the first differential. Then the complex of projective left modules of `T`,
augmented by `π`, is a projective resolution of `M`. -/
noncomputable def leftProjectiveResolutionOfSurjective
    (h : ∀ n, ∀ x ∈ leftModule T (n + 1), leftD T x = 0 →
      ∃ w ∈ leftModule T (n + 2), leftD T w = x)
    (hπ : Function.Surjective π) (hker : LinearMap.ker π = LinearMap.range (leftDRestrict T 0)) :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) M) where
  complex := leftChainComplex T
  π := (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨ModuleCat.ofHom π, leftChainComplex_d_comp_ofHom T π hker⟩
  quasiIso := ChainComplex.quasiIso_toSingle₀Equiv_symm _ _ _
    (by
      simp only [leftChainComplex_d]
      exact exact_leftDRestrict_and_epi_ofHom T π hπ hker)
    fun n => leftChainComplex_exactAt_succ_of_forall_mem T (h n)

/-- The complex of `leftProjectiveResolutionOfSurjective` is the complex of projective left
modules of `T`. -/
@[simp]
lemma leftProjectiveResolutionOfSurjective_complex
    (h : ∀ n, ∀ x ∈ leftModule T (n + 1), leftD T x = 0 →
      ∃ w ∈ leftModule T (n + 2), leftD T w = x)
    (hπ : Function.Surjective π) (hker : LinearMap.ker π = LinearMap.range (leftDRestrict T 0)) :
    (leftProjectiveResolutionOfSurjective T π h hπ hker).complex = leftChainComplex T :=
  rfl

/-- The augmentation of `leftProjectiveResolutionOfSurjective` is `π`. -/
lemma leftProjectiveResolutionOfSurjective_π_f_zero
    (h : ∀ n, ∀ x ∈ leftModule T (n + 1), leftD T x = 0 →
      ∃ w ∈ leftModule T (n + 2), leftD T w = x)
    (hπ : Function.Surjective π) (hker : LinearMap.ker π = LinearMap.range (leftDRestrict T 0)) :
    (leftProjectiveResolutionOfSurjective T π h hπ hker).π.f 0 = ModuleCat.ofHom π :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

end Augmentation

lemma ofHom_leftDRestrict_comp_mkQ :
    ModuleCat.ofHom (leftDRestrict T 0) ≫
      ModuleCat.ofHom (LinearMap.range (leftDRestrict T 0)).mkQ = 0 :=
  ofHom_leftDRestrict_comp_ofHom T _ (Submodule.ker_mkQ _)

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
    Epi (ModuleCat.ofHom (LinearMap.range (leftDRestrict T 0)).mkQ) :=
  exact_leftDRestrict_and_epi_ofHom T _ (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _)

/-- **The projective resolution.** If, for every object `Y`, the complex of morphisms from `Y`
into `T` is exact in all positive degrees (`IdempotentSumComplex.IsExactInDegree`), then the
complex of projective left modules of `T`, augmented by the quotient map, is a projective
resolution of the cokernel `P_0 ⧸ ∂ P_1` of its first differential. -/
noncomputable def leftProjectiveResolution
    (h : ∀ (n : ℕ) (Y : KLRWObject P), T.IsExactInDegree S (KLRWCat.of θ Y) (n + 1)) :
    ProjectiveResolution
      (ModuleCat.of (KLRWAlg θ P) (leftModule T 0 ⧸ LinearMap.range (leftDRestrict T 0))) :=
  leftProjectiveResolutionOfSurjective T _
    (fun n _ hx => exists_leftD_eq_of_forall_homFrom (h n) hx)
    (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _)

end KLRW
