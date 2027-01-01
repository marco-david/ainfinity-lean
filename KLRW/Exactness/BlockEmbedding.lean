/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.IntervalResolution

/-! # Blocks of a complex that are copies of another complex

Let `T` be a complex of formal direct summands over the KLRW category with a rank function, and let
the summands of `T` with rank in `[lo, hi)` be the summands of another complex `M`, with the same
idempotents and the same components, and with all degrees raised by `k`. Then the tuples on the
interval are the tuples of `M`, and if `M` is a resolution, then the interval is a resolution that
starts in degree `k`.

Two cases are used: the two parts of a cone, and the renaming of all summands.

## Main statements

* `KLRW.isResolutionOn_of_embedding`: the interval is a resolution.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {M T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ} {lo hi k n : ℕ}
variable {j : M.ι → T.ι} {x : T.ι → KLRWAlg θ P} {y : M.ι → KLRWAlg θ P}

/-- Tuples on the interval are determined by their components on the summands of `M`. -/
lemma comp_embedding_injOn (hmem : ∀ a, lo ≤ rank a ∧ rank a < hi → a ∈ Set.range j) :
    Set.InjOn (fun x : T.ι → KLRWAlg θ P => x ∘ j) (leftModuleOn T rank lo hi n) :=
  fun x hx z hz h => funext fun a => by
    by_cases ha : lo ≤ rank a ∧ rank a < hi
    · obtain ⟨b, rfl⟩ := hmem a ha
      exact congrFun h b
    · rw [apply_eq_zero_of_mem_leftModuleOn hx ha, apply_eq_zero_of_mem_leftModuleOn hz ha]

/-- The components of a tuple on the summands of `M` are a tuple of `M`. -/
lemma comp_embedding_mem_leftModule (hdeg : ∀ a, T.deg (j a) = k + M.deg a)
    (hidem : ∀ a, leftIdem T (j a) = leftIdem M a) (hx : x ∈ leftModule T (k + n)) :
    x ∘ j ∈ leftModule M n :=
  ⟨fun a => by rw [← hidem]; exact hx.1 (j a), fun a ha => hx.2 (j a) (by rw [hdeg]; omega)⟩

/-- A tuple of `M`, extended by zero, is a tuple on the interval. -/
lemma extend_mem_leftModuleOn (hj : Function.Injective j)
    (hrank : ∀ a, lo ≤ rank (j a) ∧ rank (j a) < hi) (hdeg : ∀ a, T.deg (j a) = k + M.deg a)
    (hidem : ∀ a, leftIdem T (j a) = leftIdem M a) (hy : y ∈ leftModule M n) :
    Function.extend j y 0 ∈ leftModuleOn T rank lo hi (k + n) := by
  have h (b : T.ι) (hb : ∀ a, j a = b → y a = 0) : Function.extend j y 0 b = 0 := by
    by_cases hb' : ∃ a, j a = b
    · obtain ⟨a, rfl⟩ := hb'
      rw [hj.extend_apply, hb a rfl]
    · exact Function.extend_apply' _ _ _ hb'
  refine mem_leftModuleOn_iff.2 ⟨⟨fun b => ?_, fun b hb => h b ?_⟩, fun b hb => h b ?_⟩
  · by_cases hb : ∃ a, j a = b
    · obtain ⟨a, rfl⟩ := hb
      rw [hj.extend_apply, hidem, hy.1 a]
    · rw [Function.extend_apply' _ _ _ hb, Pi.zero_apply, zero_mul]
  · rintro a rfl
    exact hy.2 a fun ha => hb (by rw [hdeg, ha])
  · rintro a rfl
    exact absurd (hrank a) hb

/-- The differential of the interval is that of `M`. -/
lemma leftDOn_comp_embedding (hj : Function.Injective j)
    (hmem : ∀ a, lo ≤ rank a ∧ rank a < hi ↔ a ∈ Set.range j)
    (hd : ∀ a b, leftComponent T (j a) (j b) = leftComponent M a b)
    (hx : x ∈ leftModuleOn T rank lo hi n) :
    leftDOn T rank lo hi x ∘ j = leftD M (x ∘ j) := by
  funext b
  rw [Function.comp_apply, leftDOn_apply, rankProj_apply_of_mem _ ((hmem _).2 ⟨b, rfl⟩),
    leftD_apply, leftD_apply]
  refine (Fintype.sum_of_injective j hj _ _ (fun a ha => ?_) fun a => ?_).symm
  · rw [apply_eq_zero_of_mem_leftModuleOn hx (mt (hmem a).1 ha), zero_mul]
  · rw [hd, Function.comp_apply]

/-- **A block that is a copy of a resolution is a resolution.** Let the summands of `T` with rank in
`[lo, hi)` be the image of the summands of `M` under `j`, with the same idempotents and components
and the degrees raised by `k`. If `M` is exact in positive degrees, and `N` contains the tuples that
`M` has as boundaries in degree zero, then the interval is a resolution with boundaries `N`. -/
theorem isResolutionOn_of_embedding {N : Submodule (KLRWAlg θ P) (T.ι → KLRWAlg θ P)}
    (hj : Function.Injective j) (hmem : ∀ a, lo ≤ rank a ∧ rank a < hi ↔ a ∈ Set.range j)
    (hdeg : ∀ a, T.deg (j a) = k + M.deg a) (hidem : ∀ a, leftIdem T (j a) = leftIdem M a)
    (hd : ∀ a b, leftComponent T (j a) (j b) = leftComponent M a b)
    (hexact : ∀ n, ∀ y ∈ leftModule M (n + 1), leftD M y = 0 →
      ∃ w ∈ leftModule M (n + 2), leftD M w = y)
    (hN : ∀ x ∈ leftModuleOn T rank lo hi k,
      (∃ w ∈ leftModule M 1, leftD M w = x ∘ j) ↔ x ∈ N) :
    IsResolutionOn T rank lo hi k N := by
  have hlift (n : ℕ) (x) (hx : x ∈ leftModuleOn T rank lo hi (k + n))
      (h : ∃ w ∈ leftModule M (n + 1), leftD M w = x ∘ j) :
      ∃ w ∈ leftModuleOn T rank lo hi (k + n + 1), leftDOn T rank lo hi w = x := by
    obtain ⟨w, hw, he⟩ := h
    have hw' := extend_mem_leftModuleOn hj (fun a => (hmem _).2 ⟨a, rfl⟩) hdeg hidem hw
    refine ⟨_, hw', comp_embedding_injOn (fun a => (hmem a).1)
      (leftDOn_mem_leftModuleOn (n := k + n) hw'.1) hx ?_⟩
    exact (leftDOn_comp_embedding hj hmem hd hw').trans
      ((congrArg _ (Function.extend_comp hj _ _)).trans he)
  refine ⟨fun a h₁ h₂ => ?_, fun m hm x hx h0 => ?_, fun x hx => ?_⟩
  · obtain ⟨b, rfl⟩ := (hmem a).1 ⟨h₁, h₂⟩
    exact hdeg b ▸ Nat.le_add_right _ _
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hm
    refine hlift (n + 1) x hx (hexact n _ (comp_embedding_mem_leftModule hdeg hidem hx.1) ?_)
    rw [← leftDOn_comp_embedding hj hmem hd hx, h0]
    rfl
  · rw [← hN x hx]
    refine ⟨fun ⟨w, hw, he⟩ => ⟨w ∘ j, comp_embedding_mem_leftModule hdeg hidem hw.1, ?_⟩,
      hlift 0 x hx⟩
    rw [← leftDOn_comp_embedding hj hmem hd hw, he]

end KLRW
