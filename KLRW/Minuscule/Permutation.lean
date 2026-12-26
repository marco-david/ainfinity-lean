/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Inversions
public import KLRW.Minuscule.Crossing

/-! # Permutations and adjacent positions

Facts about permutations of `Fin n` that the files on far crossings use. No KLRW object occurs.

## Main statements

* `KLRW.perm_eq_of_comp_inv_eq`: a permutation that keeps the order of the positions with the same
  value of `s` is determined by the sequences `s` and `s ∘ π⁻¹`.
* `KLRW.exists_apply_adjRight_lt_of_ne_one`: a permutation other than `1` reverses the order of two
  adjacent positions.
* `KLRW.card_inversions_mul_adjSwap_lt`: composing with the swap of two such positions lowers the
  number of inversions.
-/

@[expose] public section

namespace KLRW

/-! ## Permutations that keep the order of equal strands -/

/-- A permutation of a finite linear order that preserves the fibres of `s` and is increasing on
each of them is the identity. -/
lemma perm_eq_one_of_strictMono_fibres {n : ℕ} {α : Type*} {s : Fin n → α}
    {τ : Equiv.Perm (Fin n)} (hs : ∀ p, s (τ p) = s p)
    (hτ : ∀ p q, p < q → s p = s q → τ p < τ q) : τ = 1 := by
  ext1 p
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    rcases lt_trichotomy (τ p) p with hlt | heq | hgt
    · exact τ.injective (ih _ hlt)
    · exact heq
    · obtain ⟨q, rfl⟩ := τ.surjective p
      rcases lt_trichotomy q (τ q) with hlt | heq | hq
      · exact congrArg τ (ih q hlt)
      · exact congrArg τ heq.symm
      · exact absurd (hτ _ _ hq (hs q)) hgt.asymm

/-- A permutation `π` that keeps the order of any two positions with the same value of `s` is
determined by the sequences `s` and `s ∘ π⁻¹`. -/
lemma perm_eq_of_comp_inv_eq {n : ℕ} {α : Type*} {s : Fin n → α} {π π' : Equiv.Perm (Fin n)}
    (hπ : ∀ p q, p < q → s p = s q → π p < π q)
    (hπ' : ∀ p q, p < q → s p = s q → π' p < π' q) (h : s ∘ ⇑π⁻¹ = s ∘ ⇑π'⁻¹) : π = π' := by
  have hs (p) : s ((π'⁻¹ * π) p) = s p := by simpa using (congrFun h (π p)).symm
  refine (inv_mul_eq_one.1 (perm_eq_one_of_strictMono_fibres hs fun p q hpq hsq => ?_)).symm
  by_contra hle
  rcases (not_lt.1 hle).eq_or_lt with heq | hlt
  · exact hpq.ne' ((π'⁻¹ * π).injective heq)
  · have := hπ' _ _ hlt (by rw [hs, hs, hsq])
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
    exact this.asymm (hπ p q hpq hsq)

/-! ## Permutations and adjacent positions -/

section Perm

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} {k l : Fin (n - 1)}

/-- A permutation other than `1` reverses the order of two adjacent positions. -/
lemma exists_apply_adjRight_lt_of_ne_one (hσ : σ ≠ 1) :
    ∃ l : Fin (n - 1), σ (adjRight l) < σ (adjLeft l) := by
  by_contra! h
  have hlt (l : Fin (n - 1)) : σ (adjLeft l) < σ (adjRight l) :=
    (h l).lt_of_ne (σ.injective.ne (adjLeft_ne_adjRight l))
  refine hσ (perm_eq_one_of_strictMono_fibres (s := fun _ => ()) (fun _ => rfl)
    fun p q hpq _ => ?_)
  cases n with
  | zero => exact p.elim0
  | succ n => exact Fin.strictMono_iff_lt_succ.2 hlt hpq

/-- If `σ` reverses the order of the positions `l` and `l + 1`, then `σ * adjSwap l` has fewer
inversions. -/
lemma card_inversions_mul_adjSwap_lt (h : σ (adjRight l) < σ (adjLeft l)) :
    (inversions (σ * adjSwap l)).card < (inversions σ).card := by
  have hasc : ¬ IsLeftAscent σ⁻¹ l := by simpa [IsLeftAscent] using h.le
  have := card_inversions_adjSwap_mul_of_not hasc
  rw [← card_inversions_inv, ← card_inversions_inv σ, mul_inv_rev, adjSwap_inv]
  omega

/-- Let `σ` move the positions `k` and `k + 1` to adjacent positions, in this order, and let it
reverse the order of the positions of an adjacent crossing `l`. Then `σ * adjSwap l` reverses the
order of `k` and `k + 1`. -/
lemma mul_adjSwap_adjRight_lt (h : l.val + 1 = k.val ∨ k.val + 1 = l.val)
    (hk : (σ (adjRight k)).val = (σ (adjLeft k)).val + 1)
    (hl : σ (adjRight l) < σ (adjLeft l)) :
    (σ * adjSwap l) (adjRight k) < (σ * adjSwap l) (adjLeft k) := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rcases h with h | h
  · have hr : adjRight l = adjLeft k := Fin.ext h
    have hne : σ (adjRight k) ≠ σ (adjLeft l) :=
      σ.injective.ne (Fin.ne_of_val_ne (by simp only [val_adjRight, val_adjLeft]; omega))
    rw [adjSwap_apply_of_ne l (Fin.ne_of_val_ne (by simp only [val_adjRight, val_adjLeft]; omega))
      (Fin.ne_of_val_ne (by simp only [val_adjRight]; omega)), ← hr, adjSwap_adjRight]
    rw [hr] at hl
    omega
  · have hr : adjRight k = adjLeft l := Fin.ext h
    have hne : σ (adjRight l) ≠ σ (adjLeft k) :=
      σ.injective.ne (Fin.ne_of_val_ne (by simp only [val_adjRight, val_adjLeft]; omega))
    rw [adjSwap_apply_of_ne l (p := adjLeft k)
      (Fin.ne_of_val_ne (by simp only [val_adjLeft]; omega))
      (Fin.ne_of_val_ne (by simp only [val_adjRight, val_adjLeft]; omega)), hr, adjSwap_adjLeft]
    rw [← hr] at hl
    omega

end Perm

end KLRW
