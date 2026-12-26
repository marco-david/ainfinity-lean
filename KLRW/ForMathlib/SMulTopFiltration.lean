/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.FilteredGauge
public import KLRW.ForMathlib.SMulTopIdeal
public import Mathlib.LinearAlgebra.Matrix.Basis

/-! # The adic filtration of an algebra by an ideal of scalars

Let `E` be an algebra over a commutative ring `R` and `J` an ideal of `R`. The two-sided ideals
`J ^ n • E` (`TwoSidedIdeal.smulTop`) form a multiplicative filtration of `E`. This file states the
construction of gauge transformations of `KLRW/ForMathlib/FilteredGauge.lean` for this filtration,
and describes the filtration of a matrix algebra by entries.

## Main statements

* `TwoSidedIdeal.exists_mul_one_add_sub_mem_smul_top`: two square-zero elements that agree modulo
  `J • E` are gauge equivalent modulo `J ^ N • E`, if every error can be corrected to the next
  order.
* `Submodule.mem_smul_top_matrix_iff`: a matrix lies in `J • Matrix` if and only if its entries lie
  in `J • A`.
-/

public section

namespace TwoSidedIdeal

variable {R E : Type*} [CommRing R] [Ring E] [Algebra R E] (J : Ideal R)

/-- The filtration of an algebra by the powers of an ideal of scalars is multiplicative. -/
lemma mul_mem_smulTop_pow ⦃i j : ℕ⦄ ⦃x y : E⦄ (hx : x ∈ smulTop E (J ^ i))
    (hy : y ∈ smulTop E (J ^ j)) : x * y ∈ smulTop E (J ^ (i + j)) :=
  pow_add J i j ▸ mul_mem_smulTop hx hy

variable {J}

/-- The powers of an element of `J • E` go down the filtration. -/
lemma pow_mem_pow_smul_top {x : E} (hx : x ∈ J • (⊤ : Submodule R E)) {N : ℕ} (hN : 0 < N) :
    x ^ N ∈ J ^ N • (⊤ : Submodule R E) := by
  rw [← pow_one J] at hx
  exact mem_smulTop.1 (pow_mem_of_mem_one (F := fun n => smulTop E (J ^ n))
    (mul_mem_smulTop_pow J) (mem_smulTop.2 hx) hN)

/-- **Gauge equivalence, order by order, for the `J`-adic filtration.** Let `d` and `d'` be
square-zero elements of `E₁` that agree modulo `J • E`. Suppose that every `x ∈ E₁ ∩ J ^ n • E`
with `d * x + x * d ∈ J ^ (n + 1) • E` is of the form `c * d - d * c` modulo `J ^ (n + 1) • E`,
with `c ∈ E₀ ∩ J ^ n • E`. Then there is `h ∈ E₀ ∩ J • E` with
`d' * (1 + h) - (1 + h) * d ∈ J ^ N • E`. -/
theorem exists_mul_one_add_sub_mem_smul_top {E₀ E₁ : AddSubgroup E}
    (h00 : ∀ ⦃x y⦄, x ∈ E₀ → y ∈ E₀ → x * y ∈ E₀) (h10 : ∀ ⦃x y⦄, x ∈ E₁ → y ∈ E₀ → x * y ∈ E₁)
    (h01 : ∀ ⦃x y⦄, x ∈ E₀ → y ∈ E₁ → x * y ∈ E₁) {d d' : E} (hd : d ∈ E₁) (hd' : d' ∈ E₁)
    (hdd : d * d = 0) (hdd' : d' * d' = 0) (h1 : d' - d ∈ J • (⊤ : Submodule R E))
    (H : ∀ n, ∀ x ∈ E₁, x ∈ J ^ n • (⊤ : Submodule R E) →
      d * x + x * d ∈ J ^ (n + 1) • (⊤ : Submodule R E) →
      ∃ c ∈ E₀, c ∈ J ^ n • (⊤ : Submodule R E) ∧
        x + d * c - c * d ∈ J ^ (n + 1) • (⊤ : Submodule R E)) (N : ℕ) :
    ∃ h ∈ E₀, h ∈ J • (⊤ : Submodule R E) ∧
      d' * (1 + h) - (1 + h) * d ∈ J ^ N • (⊤ : Submodule R E) := by
  rw [← pow_one J] at h1
  obtain ⟨h, h0, hh1, hhN⟩ := exists_mul_one_add_sub_mem (F := fun n => smulTop E (J ^ n))
    h00 h10 h01 (mul_mem_smulTop_pow J) (fun _ _ h => smulTop_mono (Ideal.pow_le_pow_right h))
    hd hd' hdd hdd' (mem_smulTop.2 h1) N fun n _ _ x hx hxn hdx => by
      simpa only [mem_smulTop] using H n x hx (mem_smulTop.1 hxn) (mem_smulTop.1 hdx)
  exact ⟨h, h0, pow_one J ▸ mem_smulTop.1 hh1, mem_smulTop.1 hhN⟩

end TwoSidedIdeal

/-- A matrix lies in `J • Matrix` if and only if its entries lie in `J • A`. -/
lemma Submodule.mem_smul_top_matrix_iff {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Fintype ι] {J : Ideal R} {x : Matrix ι ι A} :
    x ∈ J • (⊤ : Submodule R (Matrix ι ι A)) ↔ ∀ b a, x b a ∈ J • (⊤ : Submodule R A) := by
  classical
  refine ⟨fun h b a => smul_top_le_comap_smul_top _ (Matrix.entryLinearMap _ _ b a) h, fun h => ?_⟩
  rw [Matrix.matrix_eq_sum_single x]
  exact sum_mem fun b _ => sum_mem fun a _ =>
    smul_top_le_comap_smul_top J (Matrix.singleLinearMap _ b a) (h b a)
