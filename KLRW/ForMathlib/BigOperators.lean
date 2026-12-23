/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-! # General lemmas on finite products

Two lemmas on products over finite types. They do not mention anything specific to KLRW algebras
and are candidates for Mathlib.

* `Fintype.exists_prod_eq_mul_mul`: two products whose factors agree outside of two indices.
* `Fin.prod_prod_eq_prod_castSucc_succ`: a double product over `Fin (m + 1)` in which only the pairs
  of neighbours contribute.
-/

@[expose] public section

/-- Two products over a finite type whose factors agree outside of `a` and `b` have a common
cofactor of the factors at `a` and `b`. -/
lemma Fintype.exists_prod_eq_mul_mul {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid R]
    {f g : ι → R} {a b : ι} (hab : a ≠ b) (h : ∀ x, x ≠ a → x ≠ b → f x = g x) :
    ∃ r, ∏ x, f x = f a * f b * r ∧ ∏ x, g x = g a * g b * r := by
  refine ⟨∏ x ∈ Finset.univ \ {a, b}, f x, ?_, ?_⟩
  · rw [← Finset.prod_pair hab, mul_comm, Finset.prod_sdiff (Finset.subset_univ _)]
  · rw [Finset.prod_congr rfl fun x hx => h x (by simp_all) (by simp_all),
      ← Finset.prod_pair hab, mul_comm, Finset.prod_sdiff (Finset.subset_univ _)]

/-- A double product over `Fin (m + 1)` whose factors are `1` except at the pairs of neighbours is a
product over the pairs of neighbours. -/
lemma Fin.prod_prod_eq_prod_castSucc_succ {R : Type*} [CommMonoid R] {m : ℕ}
    (G : Fin (m + 1) → Fin (m + 1) → R)
    (hG : ∀ k l : Fin (m + 1), k.val + 1 ≠ l.val → l.val + 1 ≠ k.val → G k l = 1) :
    ∏ k, ∏ l, G k l = ∏ e : Fin m, G e.castSucc e.succ * G e.succ e.castSucc := by
  induction m with
  | zero => simp [hG]
  | succ m ih =>
    have h₁ : ∏ l : Fin (m + 1), G 0 l.succ = G 0 1 :=
      Fintype.prod_eq_single 0 fun l hl => hG _ _ (by simpa using hl) (by simp)
    have h₂ : ∏ k : Fin (m + 1), G k.succ 0 = G 1 0 :=
      Fintype.prod_eq_single 0 fun k hk => hG _ _ (by simp) (by simpa using hk)
    have h₃ := ih (fun k l => G k.succ l.succ) fun k l h h' => hG _ _ (by simpa) (by simpa)
    trans G 0 1 * (G 1 0 * ∏ k : Fin (m + 1), ∏ l : Fin (m + 1), G k.succ l.succ)
    · simp only [Fin.prod_univ_succ (n := m + 1), Finset.prod_mul_distrib, h₁, h₂]
      rw [hG 0 0 (by simp) (by simp), one_mul]
    · rw [h₃, ← mul_assoc, Fin.prod_univ_succ (n := m)]
      rfl
