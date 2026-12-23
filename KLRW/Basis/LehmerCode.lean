/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Inversions

/-! # Normal words and permutations

The normal words on `n` strands are in bijection with the permutations of the `n` positions, by
`wordPerm`: this is the bijection between permutations and their Lehmer codes. The normal words
are reduced.

## Main definitions

* `KLRW.normalWord π`: the normal word of the permutation `π`.

## Main results

* `KLRW.IsNormalWord.isReducedWord`: normal words are reduced.
* `KLRW.exists_isNormalWord_wordPerm_eq`: every permutation of the first `m` positions is the
  permutation of a normal word on the first `m` strands.
* `KLRW.isNormalWord_normalWord`, `KLRW.wordPerm_normalWord`, `KLRW.normalWord_wordPerm`:
  `normalWord` is the inverse of `wordPerm` on the normal words on `n` strands.
* `KLRW.normalWord_one`, `KLRW.normalWord_adjSwap`: the normal words of the identity and of the
  exchange of two neighbouring strands.
* `KLRW.val_cyclePerm_apply_eq_ite`: the positions after the cycle `cyclePerm a q`.
-/

@[expose] public section

namespace KLRW

variable {n m : ℕ}

/-- A cycle word on top of a reduced normal word is reduced: each of its crossings crosses the
strand that it moves with a strand that it has not crossed yet. -/
lemma isReducedWord_cycleWord_append {w : List (Fin (n - 1))} (hm : m < n)
    (hw : IsNormalWord m w) (hred : IsReducedWord w) {j : ℕ} (hj : j ≤ m) :
    IsReducedWord (cycleWord j m ++ w) := by
  induction hj using Nat.decreasingInduction with
  | self => simpa using hred
  | of_succ j hj ih =>
    obtain ⟨k, rfl⟩ : ∃ k : Fin (n - 1), k.val = j := ⟨⟨j, by omega⟩, rfl⟩
    rw [cycleWord_eq_cons hj, List.cons_append, isReducedWord_cons, wordPerm_append,
      wordPerm_cycleWord]
    exact ⟨ih, isLeftAscent_cyclePerm_mul_of_succ_eq (fun _ hp => hw.wordPerm_apply_of_le hp)
      (by omega) hm rfl⟩

/-- **Normal words are reduced.** -/
theorem IsNormalWord.isReducedWord {v : List (Fin (n - 1))} (hv : IsNormalWord m v) :
    IsReducedWord v := by
  induction hv with
  | zero => trivial
  | succ j hj hm hw ih => exact isReducedWord_cycleWord_append hm hw ih hj

/-- A cycle permutation fixes the positions to the right of its cycle. -/
lemma cyclePerm_inv_apply_of_gt {j : ℕ} {p : Fin n} (hp : m < p.val) :
    (cyclePerm j m)⁻¹ p = p :=
  Equiv.Perm.inv_eq_iff_eq.mpr (wordPerm_apply_of_forall fun _ hl => .inr (by
    have := (mem_cycleWord.mp hl).2
    omega)).symm

/-- The cycle `cyclePerm a q` moves the position `q` to `a` and the positions `a, …, q - 1` one step
to the right. -/
lemma val_cyclePerm_apply_eq_ite {n : ℕ} {a q : Fin n} (haq : a ≤ q) (r : Fin n) :
    (cyclePerm a.val q.val r).val =
      if r = q then a.val else if a ≤ r ∧ r < q then r.val + 1 else r.val := by
  split_ifs with h h'
  · exact h ▸ val_cyclePerm_apply haq q.isLt
  · exact val_cyclePerm_apply_of_lt q.isLt h'.1 h'.2
  · obtain hr | hr : r < a ∨ q < r := by omega
    · rw [cyclePerm_apply_of_lt hr]
    · rw [← Equiv.Perm.inv_eq_iff_eq.1 (cyclePerm_inv_apply_of_gt (j := a.val) hr)]

/-- The cycle `cyclePerm a q` moves the position `q` to `a`. -/
lemma cyclePerm_apply_right {n : ℕ} {a q : Fin n} (haq : a ≤ q) :
    cyclePerm a.val q.val q = a :=
  Fin.ext (val_cyclePerm_apply haq q.isLt)

/-- The cycle `cyclePerm a q` preserves the order of the positions other than `q`. -/
lemma cyclePerm_lt_iff {n : ℕ} {a q r s : Fin n} (haq : a ≤ q) (hr : r ≠ q) (hs : s ≠ q) :
    cyclePerm a.val q.val r < cyclePerm a.val q.val s ↔ r < s := by
  rw [Fin.lt_def, val_cyclePerm_apply_eq_ite haq, val_cyclePerm_apply_eq_ite haq]
  split_ifs <;> omega

/-- The cycle `cyclePerm a q` moves the positions `s ≥ a` other than `q` to the right of `a`. -/
lemma lt_cyclePerm_iff {n : ℕ} {a q s : Fin n} (haq : a ≤ q) (hs : s ≠ q) :
    a < cyclePerm a.val q.val s ↔ a ≤ s := by
  rw [Fin.lt_def, val_cyclePerm_apply_eq_ite haq]
  split_ifs <;> omega

/-- The permutation `cyclePerm a ℓ * σ` determines `a` and `σ` if `σ` fixes `ℓ`. -/
lemma eq_and_eq_of_cyclePerm_mul_eq {n : ℕ} {ℓ a a₁ : Fin n} {σ σ₁ : Equiv.Perm (Fin n)}
    (haℓ : a ≤ ℓ) (haℓ₁ : a₁ ≤ ℓ) (hσ : σ ℓ = ℓ) (hσ₁ : σ₁ ℓ = ℓ)
    (h : cyclePerm a.val ℓ.val * σ = cyclePerm a₁.val ℓ.val * σ₁) : a = a₁ ∧ σ = σ₁ := by
  have haa : a = a₁ := by
    simpa [hσ, hσ₁, cyclePerm_apply_right, haℓ, haℓ₁] using Equiv.congr_fun h ℓ
  subst haa
  exact ⟨rfl, mul_left_cancel h⟩

/-- If `π` fixes the positions `≥ m + 1`, then undoing the cycle that brings position `m` to
`π m` gives a permutation that fixes the positions `≥ m`. -/
lemma cyclePerm_inv_mul_apply_eq_self {π : Equiv.Perm (Fin n)} (hm : m < n)
    (hπ : ∀ p : Fin n, m + 1 ≤ p.val → π p = p) (hj : (π ⟨m, hm⟩).val ≤ m) {p : Fin n}
    (hp : m ≤ p.val) : ((cyclePerm (π ⟨m, hm⟩).val m)⁻¹ * π : Equiv.Perm (Fin n)) p = p := by
  rw [Equiv.Perm.mul_apply]
  rcases hp.eq_or_lt with hp | hp
  · rw [show p = ⟨m, hm⟩ from Fin.ext hp.symm]
    exact cyclePerm_inv_apply_of_eq hj hm rfl
  · rw [hπ p hp, cyclePerm_inv_apply_of_gt hp]

/-- **Surjectivity of the Lehmer code.** Every permutation of the first `m` positions is the
permutation of a normal word on the first `m` strands. -/
theorem exists_isNormalWord_wordPerm_eq (hm : m ≤ n) (π : Equiv.Perm (Fin n))
    (hπ : ∀ p : Fin n, m ≤ p.val → π p = p) : ∃ v, IsNormalWord m v ∧ wordPerm v = π := by
  induction m generalizing π with
  | zero => exact ⟨[], .zero, Equiv.ext fun p => (hπ p (Nat.zero_le _)).symm⟩
  | succ m ih =>
    have hj := Nat.lt_succ_iff.mp
      (π.val_apply_lt_of_forall_le hπ (q := ⟨m, by omega⟩) m.lt_succ_self)
    obtain ⟨v, hv, hpv⟩ := ih (by omega) _ fun _ => cyclePerm_inv_mul_apply_eq_self (by omega) hπ hj
    refine ⟨_, .succ _ hj (by omega) hv, ?_⟩
    rw [wordPerm_append, wordPerm_cycleWord, hpv, mul_inv_cancel_left]

/-- Every permutation of the `n` positions is the permutation of a normal word on `n` strands. -/
lemma exists_isNormalWord_wordPerm_eq_self (π : Equiv.Perm (Fin n)) :
    ∃ v, IsNormalWord n v ∧ wordPerm v = π :=
  exists_isNormalWord_wordPerm_eq le_rfl π fun p hp => absurd p.isLt (by omega)

/-- The normal word on `n` strands of a permutation `π` of the `n` positions: the normal word
given by the Lehmer code of `π`. -/
noncomputable def normalWord (π : Equiv.Perm (Fin n)) : List (Fin (n - 1)) :=
  (exists_isNormalWord_wordPerm_eq_self π).choose

lemma isNormalWord_normalWord (π : Equiv.Perm (Fin n)) : IsNormalWord n (normalWord π) :=
  (exists_isNormalWord_wordPerm_eq_self π).choose_spec.1

@[simp] lemma wordPerm_normalWord (π : Equiv.Perm (Fin n)) : wordPerm (normalWord π) = π :=
  (exists_isNormalWord_wordPerm_eq_self π).choose_spec.2

/-- A normal word on `n` strands is the normal word of its permutation. -/
lemma normalWord_wordPerm {v : List (Fin (n - 1))} (hv : IsNormalWord n v) :
    normalWord (wordPerm v) = v :=
  (isNormalWord_normalWord _).eq_of_wordPerm_eq hv (wordPerm_normalWord _)

lemma isReducedWord_normalWord (π : Equiv.Perm (Fin n)) : IsReducedWord (normalWord π) :=
  (isNormalWord_normalWord π).isReducedWord

/-- The normal word of the identity is empty. -/
@[simp] lemma normalWord_one : normalWord (1 : Equiv.Perm (Fin n)) = [] :=
  normalWord_wordPerm (IsNormalWord.nil le_rfl)

/-- The normal word of the exchange of two neighbouring strands is the crossing of these
strands. -/
@[simp] lemma normalWord_adjSwap (k : Fin (n - 1)) : normalWord (adjSwap k) = [k] := by
  have hk : IsReducedWord [k] := by simp [IsLeftAscent, Fin.lt_def]
  have hlen := isReducedWord_iff_card_inversions.1 (isReducedWord_normalWord (adjSwap k))
  have hcard := isReducedWord_iff_card_inversions.1 hk
  rw [wordPerm_cons, wordPerm_nil, mul_one, List.length_singleton] at hcard
  rw [wordPerm_normalWord, hcard] at hlen
  obtain ⟨l, hl⟩ := List.length_eq_one_iff.1 hlen.symm
  have h := wordPerm_normalWord (adjSwap k)
  rw [hl, wordPerm_cons, wordPerm_nil, mul_one] at h
  rw [hl, adjSwap_injective h]

/-! ## Normal words and the last position -/

section LastPosition

variable {a : ℕ} {ℓ : Fin n} {σ : Equiv.Perm (Fin n)}

/-- The normal word of a permutation that fixes the last position `ℓ` is a normal word on the
positions to the left of `ℓ`. -/
lemma isNormalWord_normalWord_of_apply_eq (hℓ : ℓ.val + 1 = n) (hσ : σ ℓ = ℓ) :
    IsNormalWord ℓ.val (normalWord σ) := by
  obtain ⟨v, hv, rfl⟩ := exists_isNormalWord_wordPerm_eq ℓ.isLt.le σ fun p hp => by
    rwa [show p = ℓ from Fin.ext (by omega)]
  have hv' := hv.succ ℓ.val le_rfl ℓ.isLt
  rw [cycleWord_self, List.nil_append, hℓ] at hv'
  rwa [normalWord_wordPerm hv']

/-- The cycle word that moves the last strand to the position `a`, followed by the normal word of a
permutation `σ` that fixes the last position `ℓ`, is a normal word. -/
lemma isNormalWord_cycleWord_append (hℓ : ℓ.val + 1 = n) (hσ : σ ℓ = ℓ) (ha : a ≤ ℓ.val) :
    IsNormalWord n (cycleWord a ℓ.val ++ normalWord σ) := by
  have h := (isNormalWord_normalWord_of_apply_eq hℓ hσ).succ a ha ℓ.isLt
  rwa [hℓ] at h

/-- **The normal word of `cyclePerm a ℓ * σ`**, where `σ` fixes the last position `ℓ`: the cycle
word that moves the last strand to the position `a`, followed by the normal word of `σ`. -/
theorem normalWord_cyclePerm_mul (hℓ : ℓ.val + 1 = n) (hσ : σ ℓ = ℓ) (ha : a ≤ ℓ.val) :
    normalWord (cyclePerm a ℓ.val * σ) = cycleWord a ℓ.val ++ normalWord σ := by
  rw [← normalWord_wordPerm (isNormalWord_cycleWord_append hℓ hσ ha), wordPerm_append,
    wordPerm_cycleWord, wordPerm_normalWord]

/-- Undoing the cycle that brings the last position `ℓ` to `π ℓ` gives a permutation that
fixes `ℓ`. -/
lemma cyclePerm_inv_mul_apply_last (hℓ : ℓ.val + 1 = n) (π : Equiv.Perm (Fin n)) :
    ((cyclePerm (π ℓ).val ℓ.val)⁻¹ * π : Equiv.Perm (Fin n)) ℓ = ℓ :=
  cyclePerm_inv_mul_apply_eq_self ℓ.isLt (fun p hp => absurd p.isLt (by omega))
    (by omega) le_rfl

/-- **Every normal word starts with the last strand.** The normal word of `π` is the cycle word
that moves the last strand to the position `π ℓ`, followed by the normal word of a permutation
that fixes the last position `ℓ`. -/
theorem normalWord_eq_cycleWord_append (hℓ : ℓ.val + 1 = n) (π : Equiv.Perm (Fin n)) :
    normalWord π =
      cycleWord (π ℓ).val ℓ.val ++ normalWord ((cyclePerm (π ℓ).val ℓ.val)⁻¹ * π) := by
  rw [← normalWord_cyclePerm_mul hℓ (cyclePerm_inv_mul_apply_last hℓ π) (by omega),
    mul_inv_cancel_left]

end LastPosition

end KLRW
