/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.LeftModule

/-! # Linear maps out of the projective left modules of a complex of formal direct summands

Let `T` be an `IdempotentSumComplex` in the KLRW category with KLRW algebra `A`, and
`P_n = ⊕_{deg a = n} A ĝ_a` the projective left module of degree `n` (`KLRW.leftModule`). An
`A`-linear map `φ : P_n → M` is determined by its values at the generators `ĝ_a`, and the value at
`ĝ_a` is an element `m` of `M` with `ĝ_a m = m`. This file proves the consequences that are used to
compute `Hom_A(P_n, M)` when at most one of the summands of degree `n` contributes.

## Main definitions

* `KLRW.leftGenerator T n a`: the generator `ĝ_a` of the summand `a` of `P_n`.
* `KLRW.leftModuleHomOf T n a`: the linear map `x ↦ x a • m` from `P_n` to `M`, for `m : M`.

## Main statements

* `KLRW.leftModuleHom_apply_eq_sum`: a linear map is determined by its values at the generators.
* `KLRW.leftModuleHom_eq_zero`: there is no nonzero linear map from `P_n` to `M` if the idempotents
  of all summands of degree `n` act by zero on `M`.
* `KLRW.leftModuleHomOf_comp_bijective`: if only the summand `a₀` contributes, then the linear maps
  from `P_n` to `M` are the elements `m` of `M` with `ĝ_{a₀} m = m`.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable (T : IdempotentSumComplex (KLRWCat θ P)) (n : ℕ)
variable {M : Type*} [AddCommGroup M] [Module (KLRWAlg θ P) M]

open Classical in
/-- The generator `ĝ_a` of the summand `a` of `P_n`: the projection to `P_n` of the basis vector
of the free module at `a`. It is zero if the degree of `a` is not `n`. For `n = deg a` it is
`Pi.single a (leftIdem T a)` (`KLRW.leftGenerator_deg`), one of the elements that generate `P_n` by
`KLRW.leftModule_eq_span` (`KLRW/Grading/LeftModule.lean`). -/
noncomputable def leftGenerator (a : T.ι) : leftModule T n :=
  ⟨leftProj T n (Pi.single a 1), leftProj_mem_leftModule n _⟩

/-- The linear map `x ↦ x a • m` from `P_n` to `M`, as an additive function of `m : M`. -/
noncomputable def leftModuleHomOf (a : T.ι) : M →+ (leftModule T n →ₗ[KLRWAlg θ P] M) where
  toFun m := LinearMap.toSpanSingleton _ M m ∘ₗ LinearMap.proj a ∘ₗ (leftModule T n).subtype
  map_zero' := LinearMap.ext fun _ => smul_zero _
  map_add' _ _ := LinearMap.ext fun _ => smul_add _ _ _

variable {T n}

lemma leftModuleHomOf_apply (a : T.ι) (m : M) (x : leftModule T n) :
    leftModuleHomOf T n a m x = x.1 a • m := rfl

/-- The coordinate at `a` of the generator of the summand `a` of degree `n` is `ĝ_a`. -/
lemma leftGenerator_apply_self {a : T.ι} (ha : T.deg a = n) :
    (leftGenerator T n a).1 a = leftIdem T a := by
  classical
  refine (ite_eq_left ha).trans ?_
  rw [Pi.single_eq_same, one_mul]

/-- In its own degree, the generator of the summand `a` is `ĝ_a` at `a` and zero elsewhere. -/
lemma leftGenerator_deg [DecidableEq T.ι] (a : T.ι) :
    (leftGenerator T (T.deg a) a).1 = Pi.single a (leftIdem T a) := by
  ext b
  obtain rfl | hb := eq_or_ne b a
  · simp [leftGenerator, leftProj_apply]
  · simp [leftGenerator, leftProj_apply, hb]

/-- The generator of the summand `a` is fixed by the idempotent `ĝ_a`. -/
lemma leftIdem_smul_leftGenerator (a : T.ι) :
    leftIdem T a • leftGenerator T n a = leftGenerator T n a := by
  classical
  ext b
  change leftIdem T a * leftProj T n (Pi.single a 1) b = leftProj T n (Pi.single a 1) b
  obtain rfl | hb := eq_or_ne b a
  · by_cases h : T.deg b = n <;> simp [leftProj_apply, h]
  · simp [leftProj_apply, Pi.single_eq_of_ne hb]

/-- **A linear map out of `P_n` is determined by its values at the generators.** -/
theorem leftModuleHom_apply_eq_sum (φ : leftModule T n →ₗ[KLRWAlg θ P] M) (x : leftModule T n) :
    φ x = ∑ a, x.1 a • φ (leftGenerator T n a) := by
  classical
  let π := (leftProj T n).codRestrict (leftModule T n) (leftProj_mem_leftModule n)
  have hx : x = π x.1 := Subtype.ext (leftProj_eq_self x.2).symm
  conv_lhs => rw [hx, ← LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ]
  refine Finset.sum_congr rfl fun a _ => congrArg (x.1 a • φ ·) (Subtype.ext ?_)
  refine congrArg (leftProj T n) (funext fun b => ?_)
  simp only [Pi.single_apply, eq_comm]

/-- A linear map vanishes at the generator of a summand whose idempotent acts by zero on its
target. -/
lemma leftModuleHom_leftGenerator_eq_zero (φ : leftModule T n →ₗ[KLRWAlg θ P] M) {a : T.ι}
    (h : ∀ m : M, leftIdem T a • m = 0) : φ (leftGenerator T n a) = 0 := by
  rw [← leftIdem_smul_leftGenerator, map_smul, h]

/-- The term of the summand `a` in `leftModuleHom_apply_eq_sum` is zero, if `a` does not have
degree `n` or its idempotent acts by zero on the target. -/
lemma smul_leftModuleHom_leftGenerator_eq_zero (φ : leftModule T n →ₗ[KLRWAlg θ P] M) {a : T.ι}
    (h : T.deg a = n → ∀ m : M, leftIdem T a • m = 0) (x : leftModule T n) :
    x.1 a • φ (leftGenerator T n a) = 0 := by
  by_cases ha : T.deg a = n
  · rw [leftModuleHom_leftGenerator_eq_zero φ (h ha), smul_zero]
  · rw [eq_zero_of_mem_leftModule x.2 ha, zero_smul]

/-- **There is no nonzero linear map from `P_n` to `M`** if the idempotents of all summands of
degree `n` act by zero on `M`. -/
theorem leftModuleHom_eq_zero (h : ∀ a, T.deg a = n → ∀ m : M, leftIdem T a • m = 0)
    (φ : leftModule T n →ₗ[KLRWAlg θ P] M) : φ = 0 := by
  refine LinearMap.ext fun x => (leftModuleHom_apply_eq_sum φ x).trans ?_
  exact Finset.sum_eq_zero fun a _ => smul_leftModuleHom_leftGenerator_eq_zero φ (h a) x

/-- If only the summand `a₀` of degree `n` contributes, then a linear map `φ` from `P_n` to `M` is
`x ↦ x a₀ • φ ĝ_{a₀}`. -/
lemma leftModuleHom_eq_leftModuleHomOf {a₀ : T.ι}
    (h : ∀ a, T.deg a = n → a ≠ a₀ → ∀ m : M, leftIdem T a • m = 0)
    (φ : leftModule T n →ₗ[KLRWAlg θ P] M) :
    φ = leftModuleHomOf T n a₀ (φ (leftGenerator T n a₀)) := by
  refine LinearMap.ext fun x => (leftModuleHom_apply_eq_sum φ x).trans ?_
  exact Fintype.sum_eq_single a₀ fun a hne =>
    smul_leftModuleHom_leftGenerator_eq_zero φ (fun ha => h a ha hne) x

/-- **The linear maps from `P_n` to `M`, if one summand contributes.** Let `a₀` be a summand of
degree `n` such that the idempotents of the other summands of degree `n` act by zero on `M`. If
`γ : N → M` is an additive bijection onto the elements `m` of `M` with `ĝ_{a₀} m = m`, then
`y ↦ (x ↦ x a₀ • γ y)` is a bijection from `N` onto the linear maps from `P_n` to `M`. -/
theorem leftModuleHomOf_comp_bijective {N : Type*} [AddCommGroup N] {a₀ : T.ι}
    (ha₀ : T.deg a₀ = n) (h : ∀ a, T.deg a = n → a ≠ a₀ → ∀ m : M, leftIdem T a • m = 0)
    {γ : N →+ M} (hγ : Function.Injective γ) (hfix : ∀ y, leftIdem T a₀ • γ y = γ y)
    (hsurj : ∀ m, leftIdem T a₀ • m = m → ∃ y, γ y = m) :
    Function.Bijective ((leftModuleHomOf T n a₀).comp γ) := by
  refine ⟨fun y z hyz => hγ ?_, fun φ => ?_⟩
  · have hval := LinearMap.congr_fun hyz (leftGenerator T n a₀)
    simpa only [AddMonoidHom.comp_apply, leftModuleHomOf_apply, leftGenerator_apply_self ha₀,
      hfix] using hval
  · obtain ⟨y, hy⟩ := hsurj (φ (leftGenerator T n a₀))
      (by rw [← map_smul, leftIdem_smul_leftGenerator])
    exact ⟨y, by rw [AddMonoidHom.comp_apply, hy, ← leftModuleHom_eq_leftModuleHomOf h]⟩

end KLRW
