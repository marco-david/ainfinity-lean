/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.SMulTopFiltration
import Mathlib.Tactic.NoncommRing

/-! # Correction of an element to a square-zero element, order by order

Let `E` be a ring with a decreasing chain of two-sided ideals `F 0 ⊇ F 1 ⊇ ...` such that
`F j * F k ⊆ F (j + k)`, and let `d` be an element with `d * d ∈ F 1`. This file constructs
elements `d'` with `d' - d ∈ F 1` and `d' * d' ∈ F N`. It is the companion of
`KLRW/ForMathlib/FilteredGauge.lean`, which is about the uniqueness of such elements.

If `d' - d ∈ F 1` and `y = d' * d'` lies in `F k`, then `y` is a cocycle modulo `F (k + 1)`:
`d * y - y * d ∈ F (k + 1)`, because `d'` commutes with its square. If every such cocycle is a
coboundary modulo `F (k + 1)`, that is `y - (d * c + c * d) ∈ F (k + 1)` for some `c ∈ F k`, then
the square of `d' - c` lies in `F (k + 1)`. This is the standard argument of deformation theory:
the obstruction to the existence of a deformation is a class in a second cohomology group.

The elements `d`, `d'`, `c` are taken in an additive subgroup `E₁` (endomorphisms of degree `-1`)
and the squares in an additive subgroup `E₂` (endomorphisms of degree `-2`), so that the
hypothesis on cocycles is needed only in `E₂`.

## Main statements

* `TwoSidedIdeal.exists_sub_mem_mul_self_mem`: if the cocycles of `E₂` are coboundaries at every
  order below `N`, there is `d' ∈ E₁` with `d' - d ∈ F 1` and `d' * d' ∈ F N`.
* `TwoSidedIdeal.exists_sub_mem_mul_self_mem_smul_top`: the statement for the filtration by the
  powers of an ideal of scalars.
-/

public section

namespace TwoSidedIdeal

section Filtration

variable {E : Type*} [Ring E] {F : ℕ → TwoSidedIdeal E}

/-- If the square of `d'` lies in `F k`, it is a cocycle for `d` modulo `F (k + 1)`. -/
lemma mul_self_cocycle_mem (hF : ∀ ⦃j k x y⦄, x ∈ F j → y ∈ F k → x * y ∈ F (j + k)) {d d' : E}
    (h1 : d' - d ∈ F 1) {k : ℕ} (hk : d' * d' ∈ F k) :
    d * (d' * d') - d' * d' * d ∈ F (k + 1) := by
  have h : d * (d' * d') - d' * d' * d = d' * d' * (d' - d) - (d' - d) * (d' * d') := by
    noncomm_ring
  exact h ▸ (F _).sub_mem (hF hk h1) (add_comm 1 k ▸ hF h1 hk)

/-- The square of the corrected element `d' - c`. -/
lemma sub_mul_self_eq (d d' c : E) : (d' - c) * (d' - c) =
    d' * d' - (d * c + c * d) - ((d' - d) * c + c * (d' - d)) + c * c := by
  noncomm_ring

/-- **Existence of a square-zero correction, order by order.** Let `d` be an element of `E₁` whose
square lies in `F 1`. Suppose that for `1 ≤ k < N` every `y ∈ E₂ ∩ F k` with
`d * y - y * d ∈ F (k + 1)` is of the form `d * c + c * d` modulo `F (k + 1)`, with
`c ∈ E₁ ∩ F k`. Then there is `d' ∈ E₁` with `d' - d ∈ F 1` and `d' * d' ∈ F N`. -/
theorem exists_sub_mem_mul_self_mem {E₁ E₂ : AddSubgroup E}
    (h11 : ∀ ⦃x y⦄, x ∈ E₁ → y ∈ E₁ → x * y ∈ E₂)
    (hF : ∀ ⦃j k x y⦄, x ∈ F j → y ∈ F k → x * y ∈ F (j + k)) (hanti : Antitone F)
    {d : E} (hd : d ∈ E₁) (hdd : d * d ∈ F 1) (N : ℕ)
    (H : ∀ k, 1 ≤ k → k < N → ∀ y ∈ E₂, y ∈ F k → d * y - y * d ∈ F (k + 1) →
      ∃ c ∈ E₁, c ∈ F k ∧ y - (d * c + c * d) ∈ F (k + 1)) :
    ∃ d' ∈ E₁, d' - d ∈ F 1 ∧ d' * d' ∈ F N := by
  induction N with
  | zero => exact ⟨d, hd, by simp, hanti (Nat.zero_le 1) hdd⟩
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨d, hd, by simp, hdd⟩
    obtain ⟨d', hd', h1, hy⟩ := ih fun k hk hkN => H k hk (Nat.lt_succ_of_lt hkN)
    obtain ⟨c, hc, hcN, hyc⟩ := H N hN (Nat.lt_succ_self N) _ (h11 hd' hd') hy
      (mul_self_cocycle_mem hF h1 hy)
    refine ⟨d' - c, E₁.sub_mem hd' hc, ?_, ?_⟩
    · exact sub_right_comm d' c d ▸ (F 1).sub_mem h1 (hanti hN hcN)
    · rw [sub_mul_self_eq d]
      refine (F _).add_mem ((F _).sub_mem hyc ((F _).add_mem ?_ (hF hcN h1)))
        (hanti (by omega) (hF hcN hcN))
      exact add_comm 1 N ▸ hF h1 hcN

end Filtration

section Adic

variable {R E : Type*} [CommRing R] [Ring E] [Algebra R E] {J : Ideal R}

/-- **Existence of a square-zero correction, for the `J`-adic filtration.** Let `d ∈ E₁` have its
square in `J • E`. Suppose that every `y ∈ E₂ ∩ J ^ n • E` with `d * y - y * d ∈ J ^ (n + 1) • E`
is of the form `d * c + c * d` modulo `J ^ (n + 1) • E`, with `c ∈ E₁ ∩ J ^ n • E`. Then there is
`d' ∈ E₁` with `d' - d ∈ J • E` and `d' * d' ∈ J ^ N • E`. -/
theorem exists_sub_mem_mul_self_mem_smul_top {E₁ E₂ : AddSubgroup E}
    (h11 : ∀ ⦃x y⦄, x ∈ E₁ → y ∈ E₁ → x * y ∈ E₂) {d : E} (hd : d ∈ E₁)
    (hdd : d * d ∈ J • (⊤ : Submodule R E))
    (H : ∀ n, ∀ y ∈ E₂, y ∈ J ^ n • (⊤ : Submodule R E) →
      d * y - y * d ∈ J ^ (n + 1) • (⊤ : Submodule R E) →
      ∃ c ∈ E₁, c ∈ J ^ n • (⊤ : Submodule R E) ∧
        y - (d * c + c * d) ∈ J ^ (n + 1) • (⊤ : Submodule R E)) (N : ℕ) :
    ∃ d' ∈ E₁, d' - d ∈ J • (⊤ : Submodule R E) ∧ d' * d' ∈ J ^ N • (⊤ : Submodule R E) := by
  rw [← pow_one J] at hdd
  obtain ⟨d', hd', h1, hN⟩ := exists_sub_mem_mul_self_mem (F := fun n => smulTop E (J ^ n))
    h11 (mul_mem_smulTop_pow J) (fun _ _ h => smulTop_mono (Ideal.pow_le_pow_right h))
    hd (mem_smulTop.2 hdd) N fun n _ _ y hy hyn hdy => by
      simpa only [mem_smulTop] using H n y hy (mem_smulTop.1 hyn) (mem_smulTop.1 hdy)
  exact ⟨d', hd', pow_one J ▸ mem_smulTop.1 h1, mem_smulTop.1 hN⟩

end Adic

end TwoSidedIdeal
