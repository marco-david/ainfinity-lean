/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.LinearAlgebra.Pi

/-! # The projective dimension of modules and of the cokernel of a graded exact complex

Let `A` be a ring. This file states facts on the projective dimension
(`CategoryTheory.HasProjectiveDimensionLT`) of `A`-modules in terms of linear maps, and bounds the
projective dimension of a module with a finite resolution by modules of bounded projective
dimension. The resolution is given as one module `C` with an endomorphism `D` and an augmentation
`ε`. The file does not mention anything specific to KLRW algebras and is a candidate for Mathlib.

## Main statements

* `ModuleCat.hasProjectiveDimensionLT_of_exact`: the bound for the quotient in a short exact
  sequence of linear maps.
* `ModuleCat.hasProjectiveDimensionLT_pi`: the bound for finite products.
* `ModuleCat.hasProjectiveDimensionLT_of_projections_add_one`: the bound for the target of the
  augmentation of a graded exact complex, where the grading is given by the projections to the
  degrees.
* `ModuleCat.hasProjectiveDimensionLT_of_exact_pi_add_one`: the same for a finite product of
  modules, each of which has a degree.
* `ModuleCat.hasProjectiveDimensionLT_of_projections`,
  `ModuleCat.hasProjectiveDimensionLT_of_exact_pi`: the same with weaker bounds.

## Proof

Let `C k` be the part of degree `k` of the complex, and `Z k` the submodule of the elements of `C k`
that `D` and `ε` kill. Then `D` maps `C (k + 1)` onto `Z k` with the kernel `Z (k + 1)`, and `ε`
maps `C 0` onto its target with the kernel `Z 0`. As `Z k` is zero for large `k`, the bound follows
by descending induction on `k`.
-/

public section

universe w v u

open CategoryTheory

namespace ModuleCat

variable {A : Type u} [Ring A]

/-! ## Short exact sequences, retracts and products -/

section Basic

variable {M₁ M₂ M₃ : Type v} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
variable [Module A M₁] [Module A M₂] [Module A M₃] {n : ℕ}

/-- **Short exact sequences.** Let `0 → M₁ → M₂ → M₃ → 0` be an exact sequence of linear maps. If
`M₁` has projective dimension less than `n` and `M₂` less than `n + 1`, then `M₃` has projective
dimension less than `n + 1`. -/
theorem hasProjectiveDimensionLT_of_exact {f : M₁ →ₗ[A] M₂} {g : M₂ →ₗ[A] M₃}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (h₁ : HasProjectiveDimensionLT (ModuleCat.of A M₁) n)
    (h₂ : HasProjectiveDimensionLT (ModuleCat.of A M₂) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of A M₃) (n + 1) :=
  ShortComplex.ShortExact.hasProjectiveDimensionLT_X₃
    (S := ShortComplex.moduleCatMk f g hfg.linearMap_comp_eq_zero)
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 hfg
      mono_f := (ModuleCat.mono_iff_injective _).2 hf
      epi_g := (ModuleCat.epi_iff_surjective _).2 hg } n h₁ h₂

/-- The bound for the image of a submodule `P` under a linear map `g`, from the bounds for `P` and
for the kernel of `g` on `P`. -/
lemma hasProjectiveDimensionLT_map (g : M₂ →ₗ[A] M₃) (P : Submodule A M₂)
    (h₁ : HasProjectiveDimensionLT (ModuleCat.of A ↥(P ⊓ LinearMap.ker g)) n)
    (h₂ : HasProjectiveDimensionLT (ModuleCat.of A P) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of A (P.map g)) (n + 1) := by
  refine hasProjectiveDimensionLT_of_exact (f := Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective _) (g.submoduleMap_surjective P) (fun x => ?_) h₁ h₂
  refine Subtype.ext_iff.trans ⟨fun h => ⟨⟨x, x.2, h⟩, rfl⟩, ?_⟩
  rintro ⟨y, rfl⟩
  exact y.2.2

/-- If `M₁` has projective dimension less than `n`, so has the range of an idempotent endomorphism
of `M₁`. -/
lemma hasProjectiveDimensionLT_range {p : M₁ →ₗ[A] M₁} (hp : p ∘ₗ p = p)
    (h : HasProjectiveDimensionLT (ModuleCat.of A M₁) n) :
    HasProjectiveDimensionLT (ModuleCat.of A (LinearMap.range p)) n := by
  refine Retract.hasProjectiveDimensionLT (Y := ModuleCat.of A M₁)
    ⟨ofHom (LinearMap.range p).subtype, ofHom p.rangeRestrict, hom_ext <| LinearMap.ext ?_⟩ n
  rintro ⟨_, x, rfl⟩
  exact Subtype.ext congr($hp x)

variable {ι : Type w} [Finite ι] {M : ι → Type (max w v)} [∀ i, AddCommGroup (M i)]
variable [∀ i, Module A (M i)]

omit [Finite ι] in
/-- The identity of a finite product of modules is the sum, over the factors, of the projection
followed by the inclusion. -/
lemma id_pi_eq_sum_proj_comp_single [Fintype ι] [DecidableEq ι] :
    𝟙 (ModuleCat.of A ((i : ι) → M i)) =
      ∑ i, ofHom (LinearMap.proj i) ≫ ofHom (LinearMap.single A M i) :=
  hom_ext <| LinearMap.ext fun x => by simp [Finset.univ_sum_single]

/-- **Finite products.** If every member of a finite family of modules has projective dimension less
than `n`, so has the product. -/
theorem hasProjectiveDimensionLT_pi
    (h : ∀ i, HasProjectiveDimensionLT (ModuleCat.of A (M i)) n) :
    HasProjectiveDimensionLT (ModuleCat.of A ((i : ι) → M i)) n := by
  classical
  have := Fintype.ofFinite ι
  let := HasExt.standard (ModuleCat.{max w v} A)
  refine (hasProjectiveDimensionLT_iff _ _).2 fun k hk Y x => ?_
  rw [← x.mk₀_id_comp, id_pi_eq_sum_proj_comp_single, Abelian.Ext.mk₀_sum, Abelian.Ext.sum_comp]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h₀ := ((Abelian.Ext.mk₀ (ofHom (LinearMap.single A M i))).comp x
    (zero_add k)).eq_zero_of_hasProjectiveDimensionLT n hk
  rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.comp_assoc_of_second_deg_zero, h₀,
    Abelian.Ext.comp_zero]

omit [Finite ι] in
/-- If a product of modules has projective dimension less than `n`, so has every factor. -/
lemma hasProjectiveDimensionLT_of_pi
    (h : HasProjectiveDimensionLT (ModuleCat.of A ((i : ι) → M i)) n) (i : ι) :
    HasProjectiveDimensionLT (ModuleCat.of A (M i)) n := by
  classical
  refine Retract.hasProjectiveDimensionLT (Y := ModuleCat.of A ((i : ι) → M i))
    ⟨ofHom (LinearMap.single A M i), ofHom (LinearMap.proj i), hom_ext <| LinearMap.ext fun x => ?_⟩
    n
  exact Pi.single_eq_same i x

end Basic

/-! ## Graded exact complexes -/

section Projections

variable {C L : Type v} [AddCommGroup C] [Module A C] [AddCommGroup L] [Module A L]
variable {D : C →ₗ[A] C} {ε : C →ₗ[A] L} {p : ℕ → C →ₗ[A] C}

/-- In a graded exact complex, the elements of degree `k` that `D` and `ε` kill are the images of
the elements of degree `k + 1`. -/
lemma map_range_succ_eq_of_exact (hD : ∀ k, D ∘ₗ p (k + 1) = p k ∘ₗ D)
    (hex : LinearMap.ker D ⊓ LinearMap.ker ε = LinearMap.range D) (hp : ∀ k, p k ∘ₗ p k = p k)
    (k : ℕ) :
    (LinearMap.range (p (k + 1))).map D =
      LinearMap.range (p k) ⊓ (LinearMap.ker D ⊓ LinearMap.ker ε) := by
  rw [← LinearMap.range_comp, hex]
  refine le_antisymm (le_inf ?_ (LinearMap.range_comp_le_range _ _)) ?_
  · exact hD k ▸ LinearMap.range_comp_le_range _ _
  · rintro _ ⟨⟨x, hx⟩, y, rfl⟩
    refine ⟨y, congr($(hD k) y).trans ?_⟩
    rw [LinearMap.comp_apply, ← hx]
    exact congr($(hp k) x)

/-- In a graded exact complex with degrees less than `d`, the module of the elements of degree `k`
that `D` and `ε` kill has projective dimension less than `n + j` if `d ≤ k + j + 1` and the complex
has projective dimension less than `n + 1`. -/
lemma hasProjectiveDimensionLT_range_inf_ker_of_le_add_one {d n : ℕ} (hp : ∀ k, p k ∘ₗ p k = p k)
    (hpd : ∀ k, d ≤ k → p k = 0) (hD : ∀ k, D ∘ₗ p (k + 1) = p k ∘ₗ D)
    (hε : ∀ k, ε ∘ₗ p (k + 1) = 0) (hex : LinearMap.ker D ⊓ LinearMap.ker ε = LinearMap.range D)
    (hC : HasProjectiveDimensionLT (ModuleCat.of A C) (n + 1)) (j k : ℕ) (hjk : d ≤ k + j + 1) :
    HasProjectiveDimensionLT (ModuleCat.of A
      ↥(LinearMap.range (p k) ⊓ (LinearMap.ker D ⊓ LinearMap.ker ε))) (n + j) := by
  induction j generalizing k with
  | zero =>
    rw [← map_range_succ_eq_of_exact hD hex hp, hpd (k + 1) hjk, LinearMap.range_zero,
      Submodule.map_bot]
    have := (isZero_of_subsingleton
      (ModuleCat.of A (⊥ : Submodule A C))).hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 _ (Nat.zero_le _)
  | succ j ih =>
    have h := ih (k + 1) (by omega)
    rw [inf_left_comm, inf_eq_left.2 (LinearMap.range_le_ker_iff.2 (hε k)), inf_comm] at h
    have := hasProjectiveDimensionLT_range (hp (k + 1)) hC
    rw [← map_range_succ_eq_of_exact hD hex hp]
    exact hasProjectiveDimensionLT_map D _ h (hasProjectiveDimensionLT_of_ge _ (n + 1) _ (by lia))

/-- In a graded exact complex with degrees less than `d`, the module of the elements of degree `k`
that `D` and `ε` kill has projective dimension less than `n + j` if `d ≤ k + j`. -/
lemma hasProjectiveDimensionLT_range_inf_ker {d n : ℕ} (hp : ∀ k, p k ∘ₗ p k = p k)
    (hpd : ∀ k, d ≤ k → p k = 0) (hD : ∀ k, D ∘ₗ p (k + 1) = p k ∘ₗ D)
    (hε : ∀ k, ε ∘ₗ p (k + 1) = 0) (hex : LinearMap.ker D ⊓ LinearMap.ker ε = LinearMap.range D)
    (hC : HasProjectiveDimensionLT (ModuleCat.of A C) n) (j k : ℕ) (hjk : d ≤ k + j) :
    HasProjectiveDimensionLT (ModuleCat.of A
      ↥(LinearMap.range (p k) ⊓ (LinearMap.ker D ⊓ LinearMap.ker ε))) (n + j) :=
  hasProjectiveDimensionLT_range_inf_ker_of_le_add_one hp hpd hD hε hex
    (hasProjectiveDimensionLT_of_ge _ n _ n.le_succ) j k (hjk.trans (Nat.le_succ _))

/-- **Graded exact complexes.** Let the module `C` with the endomorphism `D` and the surjective
augmentation `ε : C → L` be an exact complex. Let `p k` be the projections to the parts of degree
`k`, such that `D` lowers the degree by one, `ε` is zero in positive degrees and the degrees are
less than `d`. If `C` has projective dimension less than `n + 1`, then `L` has projective dimension
less than `n + d`. So a resolution by projective modules in the degrees less than `d` gives a
projective dimension less than `d`. -/
theorem hasProjectiveDimensionLT_of_projections_add_one {d n : ℕ} (hp : ∀ k, p k ∘ₗ p k = p k)
    (hpd : ∀ k, d ≤ k → p k = 0) (hD : ∀ k, D ∘ₗ p (k + 1) = p k ∘ₗ D) (hD₀ : D ∘ₗ p 0 = 0)
    (hε : ∀ k, ε ∘ₗ p (k + 1) = 0) (hε₀ : ε ∘ₗ p 0 = ε) (hsurj : Function.Surjective ε)
    (hex : LinearMap.ker D ⊓ LinearMap.ker ε = LinearMap.range D)
    (hC : HasProjectiveDimensionLT (ModuleCat.of A C) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of A L) (n + d) := by
  cases d with
  | zero =>
    rw [hpd 0 le_rfl, LinearMap.comp_zero] at hε₀
    have : Subsingleton L := subsingleton_of_forall_eq 0 fun y => by
      obtain ⟨x, rfl⟩ := hsurj y
      rw [← hε₀, LinearMap.zero_apply]
    have := (isZero_of_subsingleton (ModuleCat.of A L)).hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 _ (Nat.zero_le _)
  | succ d =>
    have h := hasProjectiveDimensionLT_range_inf_ker_of_le_add_one hp hpd hD hε hex hC d 0
      (by omega)
    rw [← inf_assoc, inf_eq_left.2 (LinearMap.range_le_ker_iff.2 hD₀)] at h
    have := hasProjectiveDimensionLT_range (hp 0) hC
    have h' := hasProjectiveDimensionLT_map ε _ h
      (hasProjectiveDimensionLT_of_ge _ (n + 1) _ (by lia))
    rw [← LinearMap.range_comp, hε₀, LinearMap.range_eq_top.2 hsurj] at h'
    exact hasProjectiveDimensionLT_of_iso (LinearEquiv.toModuleIso Submodule.topEquiv) _

/-- The weaker bound `n + d + 1` for a complex of projective dimension less than `n`. The bound is
not sharp, see `ModuleCat.hasProjectiveDimensionLT_of_projections_add_one`. -/
theorem hasProjectiveDimensionLT_of_projections {d n : ℕ} (hp : ∀ k, p k ∘ₗ p k = p k)
    (hpd : ∀ k, d ≤ k → p k = 0) (hD : ∀ k, D ∘ₗ p (k + 1) = p k ∘ₗ D) (hD₀ : D ∘ₗ p 0 = 0)
    (hε : ∀ k, ε ∘ₗ p (k + 1) = 0) (hε₀ : ε ∘ₗ p 0 = ε) (hsurj : Function.Surjective ε)
    (hex : LinearMap.ker D ⊓ LinearMap.ker ε = LinearMap.range D)
    (hC : HasProjectiveDimensionLT (ModuleCat.of A C) n) :
    HasProjectiveDimensionLT (ModuleCat.of A L) (n + d + 1) := by
  have := hasProjectiveDimensionLT_of_projections_add_one hp hpd hD hD₀ hε hε₀ hsurj hex
    (hasProjectiveDimensionLT_of_ge _ n _ n.le_succ)
  exact hasProjectiveDimensionLT_of_ge _ (n + d) _ (Nat.le_succ _)

end Projections

section Pi

variable {ι : Type w} [DecidableEq ι] {M : ι → Type (max w v)} [∀ i, AddCommGroup (M i)]
variable [∀ i, Module A (M i)]

/-- The projection of a product to the factors of degree `k`, followed by a linear map `f`, on an
element of one factor. -/
lemma comp_pi_ite_proj_single {N : Type*} [AddCommGroup N] [Module A N]
    (f : ((i : ι) → M i) →ₗ[A] N) (deg : ι → ℕ) (k : ℕ) (i : ι) (v : M i) :
    (f ∘ₗ LinearMap.pi fun j => if deg j = k then LinearMap.proj j else 0) (Pi.single i v) =
      if deg i = k then f (Pi.single i v) else 0 := by
  rw [LinearMap.comp_apply, ← map_zero f, ← apply_ite f]
  refine congrArg f (funext fun j => ?_)
  obtain rfl | h := eq_or_ne j i
  · by_cases hk : deg j = k <;> simp [hk]
  · by_cases hk : deg j = k <;> by_cases hi : deg i = k <;> simp [hk, hi, h]

/-- **Graded exact complexes on a finite product.** Let the finite product `C` of the modules `M i`
with the endomorphism `D` and the surjective augmentation `ε : C → L` be an exact complex. Let every
index have a degree less than `d`, such that `D` lowers the degree by one and `ε` is zero on the
factors of positive degree. If every `M i` has projective dimension less than `n + 1`, then `L` has
projective dimension less than `n + d`. -/
theorem hasProjectiveDimensionLT_of_exact_pi_add_one [Finite ι]
    {L : Type (max w v)} [AddCommGroup L] [Module A L]
    (deg : ι → ℕ) {d : ℕ} (hdeg : ∀ i, deg i < d)
    (D : ((i : ι) → M i) →ₗ[A] (i : ι) → M i) (ε : ((i : ι) → M i) →ₗ[A] L)
    (hD : ∀ i (v : M i) j, D (Pi.single i v) j ≠ 0 → deg i = deg j + 1)
    (hε : ∀ i (v : M i), ε (Pi.single i v) ≠ 0 → deg i = 0)
    (hsurj : Function.Surjective ε)
    (hex : LinearMap.ker D ⊓ LinearMap.ker ε = LinearMap.range D)
    {n : ℕ} (hM : ∀ i, HasProjectiveDimensionLT (ModuleCat.of A (M i)) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of A L) (n + d) := by
  have hD' (i) (v : M i) (j) (h : deg i ≠ deg j + 1) : D (Pi.single i v) j = 0 :=
    not_imp_comm.1 (hD i v j) h
  have hε' (i) (v : M i) (h : deg i ≠ 0) : ε (Pi.single i v) = 0 := not_imp_comm.1 (hε i v) h
  refine hasProjectiveDimensionLT_of_projections_add_one (D := D) (ε := ε)
    (p := fun k => LinearMap.pi fun i => if deg i = k then LinearMap.proj i else 0)
    (fun k => ?_) (fun k hk => ?_) (fun k => ?_) ?_ (fun k => ?_) ?_ hsurj hex
    (hasProjectiveDimensionLT_pi hM)
  · refine LinearMap.ext fun x => funext fun i => ?_
    by_cases h : deg i = k <;> simp [h]
  · refine LinearMap.ext fun x => funext fun i => ?_
    simp [((hdeg i).trans_le hk).ne]
  · refine LinearMap.pi_ext fun i v => funext fun j => ?_
    rw [comp_pi_ite_proj_single]
    by_cases h : deg j = k <;> by_cases h' : deg i = k + 1 <;> simp [h, h']
    · exact (hD' i v j (by omega)).symm
    · exact hD' i v j (by omega)
  · refine LinearMap.pi_ext fun i v => (comp_pi_ite_proj_single D deg 0 i v).trans ?_
    exact ite_eq_right_iff.2 fun h => funext fun j => hD' i v j (by omega)
  · refine LinearMap.pi_ext fun i v => (comp_pi_ite_proj_single ε deg _ i v).trans ?_
    exact ite_eq_right_iff.2 fun h => hε' i v (by omega)
  · refine LinearMap.pi_ext fun i v => (comp_pi_ite_proj_single ε deg 0 i v).trans ?_
    exact ite_eq_left_iff.2 fun h => (hε' i v h).symm

/-- The weaker bound `n + d + 1` for modules `M i` of projective dimension less than `n`. The bound
is not sharp, see `ModuleCat.hasProjectiveDimensionLT_of_exact_pi_add_one`. -/
theorem hasProjectiveDimensionLT_of_exact_pi [Finite ι]
    {L : Type (max w v)} [AddCommGroup L] [Module A L]
    (deg : ι → ℕ) {d : ℕ} (hdeg : ∀ i, deg i < d)
    (D : ((i : ι) → M i) →ₗ[A] (i : ι) → M i) (ε : ((i : ι) → M i) →ₗ[A] L)
    (hD : ∀ i (v : M i) j, D (Pi.single i v) j ≠ 0 → deg i = deg j + 1)
    (hε : ∀ i (v : M i), ε (Pi.single i v) ≠ 0 → deg i = 0)
    (hsurj : Function.Surjective ε)
    (hex : LinearMap.ker D ⊓ LinearMap.ker ε = LinearMap.range D)
    {n : ℕ} (hM : ∀ i, HasProjectiveDimensionLT (ModuleCat.of A (M i)) n) :
    HasProjectiveDimensionLT (ModuleCat.of A L) (n + d + 1) := by
  have := hasProjectiveDimensionLT_of_exact_pi_add_one deg hdeg D ε hD hε hsurj hex
    fun i => hasProjectiveDimensionLT_of_ge _ n _ n.le_succ
  exact hasProjectiveDimensionLT_of_ge _ (n + d) _ (Nat.le_succ _)

end Pi

end ModuleCat
