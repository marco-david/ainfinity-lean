/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.NormalWord

/-! # The permutation of a crossing word

A crossing word `v : List (Fin (n - 1))` (read from right to left, as in `NormalWord.lean`)
permutes the positions of the strands. This file defines this permutation and computes it for the
cycle words, of which the normal words are made.

## Main definitions

* `KLRW.cyclePerm j m`: the permutation of the cycle word `cycleWord j m`.
* `KLRW.wordPerm v`: the permutation of the positions of the strands by the crossing word `v`:
  the strand that starts at position `p` ends at position `wordPerm v p`.

## Main results

* `KLRW.val_cyclePerm_apply_eq_ite`, `KLRW.val_cyclePerm_inv_apply_of_ne`: the values of a cycle
  permutation and of its inverse.
* `KLRW.adjSwap_mul_cyclePerm_of_lt`, `KLRW.adjSwap_mul_cyclePerm_of_gt`: a swap passes a cycle
  permutation.
* `KLRW.strandSeq_strandGenSeqEnd_map_cross`: a word of crossings that never crosses two red
  strands permutes the strands of the object by its permutation.
-/

@[expose] public section

namespace KLRW

/-! ## Cycle permutations -/

/-- The permutation `s_j s_{j+1} ⋯ s_{m-1}` of the cycle word `cycleWord j m`: for `j ≤ m < n` it
maps position `m` to `j`, moves the positions `j, …, m - 1` one step to the right and fixes the
others. It is `1` if `m ≤ j`. Compare Mathlib's `Fin.cycleIcc`. -/
def cyclePerm {n : ℕ} (j m : ℕ) : Equiv.Perm (Fin n) :=
  ((cycleWord j m : List (Fin (n - 1))).map adjSwap).prod

@[simp] lemma cyclePerm_self {n : ℕ} (m : ℕ) : (cyclePerm m m : Equiv.Perm (Fin n)) = 1 := by
  simp [cyclePerm]

lemma cyclePerm_eq_adjSwap_mul {n m : ℕ} {k : Fin (n - 1)} (hk : k.val < m) :
    (cyclePerm k.val m : Equiv.Perm (Fin n)) = adjSwap k * cyclePerm (k.val + 1) m := by
  rw [cyclePerm, cycleWord_eq_cons hk, List.map_cons, List.prod_cons, cyclePerm]

lemma val_adjSwap_apply_of_val_eq {n : ℕ} {k : Fin (n - 1)} {p : Fin n}
    (hp : p.val = k.val + 1) : (adjSwap k p).val = k.val := by
  rw [adjSwap_val]
  simp [hp]

/-- `cyclePerm j m` maps position `m` to position `j`. -/
lemma val_cyclePerm_apply {n m j : ℕ} (hjm : j ≤ m) (hm : m < n) :
    (cyclePerm j m ⟨m, hm⟩ : Fin n).val = j := by
  induction hjm using Nat.decreasingInduction with
  | self => simp
  | of_succ j hj ih =>
    obtain ⟨k, rfl⟩ : ∃ k : Fin (n - 1), k.val = j := ⟨⟨j, by omega⟩, rfl⟩
    rw [cyclePerm_eq_adjSwap_mul hj, Equiv.Perm.mul_apply]
    exact val_adjSwap_apply_of_val_eq ih

/-- If `τ` fixes position `m`, then `cyclePerm j m * τ` maps it to `j`. -/
lemma val_cyclePerm_mul_apply {n m j : ℕ} (hjm : j ≤ m) (hm : m < n) {τ : Equiv.Perm (Fin n)}
    (hτ : τ ⟨m, hm⟩ = ⟨m, hm⟩) : ((cyclePerm j m * τ : Equiv.Perm (Fin n)) ⟨m, hm⟩).val = j := by
  rw [Equiv.Perm.mul_apply, hτ, val_cyclePerm_apply hjm hm]

/-- If `s_k` moves position `p` to a position `> k`, then `p ≥ k`. -/
lemma le_val_of_le_val_adjSwap_apply {n : ℕ} {k : Fin (n - 1)} {p : Fin n}
    (h : k.val + 1 ≤ (adjSwap k p).val) : k.val ≤ p.val := by
  rw [adjSwap_val] at h
  split_ifs at h <;> omega

/-- If `s_k ρ` fixes a position to the right of `k + 1`, so does `ρ`. -/
lemma apply_eq_self_of_adjSwap_mul_apply {n : ℕ} {k : Fin (n - 1)} {ρ : Equiv.Perm (Fin n)}
    {p : Fin n} (hp : k.val + 1 < p.val) (h : (adjSwap k * ρ) p = p) : ρ p = p := by
  have h₁ : p ≠ adjLeft k := fun h' => by simp [h'] at hp
  have h₂ : p ≠ adjRight k := fun h' => by simp [h'] at hp
  rwa [Equiv.Perm.mul_apply, adjSwap, Equiv.swap_apply_eq_iff,
    Equiv.swap_apply_of_ne_of_ne h₁ h₂] at h

/-! ## The permutation of a crossing word -/

section WordPerm

variable {n : ℕ}

/-- The permutation `adjSwap k` determines the crossing `k`. -/
lemma adjSwap_injective : Function.Injective (adjSwap (n := n)) := by
  intro k l h
  have := congrArg Fin.val (Equiv.congr_fun h (adjLeft k))
  rw [adjSwap_adjLeft, adjSwap_val, val_adjRight, val_adjLeft] at this
  split_ifs at this <;> exact Fin.ext (by omega)

/-- The permutation of the positions of the strands by the crossing word `v`: the strand that
starts at position `p` ends at position `wordPerm v p`. It is the product $s_{k_1} ⋯ s_{k_r}$ of
the transpositions of the crossings `v = [k₁, …, k_r]`. -/
def wordPerm (v : List (Fin (n - 1))) : Equiv.Perm (Fin n) :=
  (v.map adjSwap).prod

@[simp] lemma wordPerm_nil : wordPerm ([] : List (Fin (n - 1))) = 1 :=
  rfl

@[simp] lemma wordPerm_cons (k : Fin (n - 1)) (v : List (Fin (n - 1))) :
    wordPerm (k :: v) = adjSwap k * wordPerm v :=
  List.prod_cons

@[simp] lemma wordPerm_append (u v : List (Fin (n - 1))) :
    wordPerm (u ++ v) = wordPerm u * wordPerm v := by
  simp [wordPerm]

lemma wordPerm_cycleWord (j m : ℕ) :
    wordPerm (cycleWord j m : List (Fin (n - 1))) = cyclePerm j m :=
  rfl

/-- A crossing word fixes the positions that none of its crossings involves. -/
lemma wordPerm_apply_of_forall {v : List (Fin (n - 1))} {p : Fin n}
    (h : ∀ l ∈ v, p.val < l.val ∨ l.val + 1 < p.val) : wordPerm v p = p := by
  induction v with
  | nil => rfl
  | cons l v ih =>
    have hl := h l List.mem_cons_self
    rw [wordPerm_cons, Equiv.Perm.mul_apply, ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')]
    exact adjSwap_apply_of_ne l (by rw [ne_eq, Fin.ext_iff, val_adjLeft]; omega)
      (by rw [ne_eq, Fin.ext_iff, val_adjRight]; omega)

/-- A swap commutes with a crossing word all of whose crossings are far from it. -/
lemma adjSwap_mul_wordPerm_comm {k : Fin (n - 1)} {v : List (Fin (n - 1))}
    (h : ∀ l ∈ v, k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    adjSwap k * wordPerm v = wordPerm v * adjSwap k := by
  induction v with
  | nil => simp
  | cons l v ih =>
    have hkl : adjSwap k * adjSwap l = adjSwap l * adjSwap k :=
      Equiv.ext fun p => adjSwap_comm_of_far (h l List.mem_cons_self) p
    rw [wordPerm_cons, ← mul_assoc, hkl, mul_assoc,
      ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl'), mul_assoc]

/-- The braid relation for the swaps at two adjacent positions `k'` and `k = k' + 1`. -/
lemma adjSwap_mul_adjSwap_mul_adjSwap {k' k : Fin (n - 1)} (hk : k'.val + 1 = k.val) :
    adjSwap k * adjSwap k' * adjSwap k = adjSwap k' * adjSwap k * adjSwap k' := by
  obtain ⟨b, rfl, rfl⟩ := exists_braidCrossLeft_eq_and_braidCrossRight_eq hk
  exact Equiv.ext fun p => (adjSwap_braid b p).symm

/-- A swap to the left of a cycle word commutes with it. -/
lemma adjSwap_mul_cyclePerm_of_lt {j m : ℕ} {k : Fin (n - 1)} (hkj : k.val + 1 < j) :
    adjSwap k * cyclePerm j m = cyclePerm j m * adjSwap k :=
  adjSwap_mul_wordPerm_comm fun _ hl => .inl (by have := (mem_cycleWord.mp hl).1; omega)

/-- A swap inside a cycle word passes it with one braid relation, becoming the swap one position
to the left. -/
lemma adjSwap_mul_cyclePerm_of_gt {j m : ℕ} {k' k : Fin (n - 1)} (hk : k'.val + 1 = k.val)
    (hjk : j ≤ k'.val) (hkm : k.val < m) :
    adjSwap k * cyclePerm j m = cyclePerm j m * adjSwap k' := by
  have hB : wordPerm (cycleWord (k.val + 1) m) * adjSwap k' =
      adjSwap k' * wordPerm (cycleWord (k.val + 1) m) :=
    (adjSwap_mul_wordPerm_comm fun _ hl => .inl (by have := (mem_cycleWord.mp hl).1; omega)).symm
  rw [← wordPerm_cycleWord, cycleWord_eq_append_cons_cons hk hjk hkm, wordPerm_append,
    wordPerm_cons, wordPerm_cons, ← mul_assoc, adjSwap_mul_wordPerm_comm fun _ hl => .inr (by
      have := (mem_cycleWord.mp hl).2; omega)]
  simp only [mul_assoc, hB]
  rw [← mul_assoc (adjSwap k), ← mul_assoc (adjSwap k * adjSwap k'),
    adjSwap_mul_adjSwap_mul_adjSwap hk]
  simp only [mul_assoc]

/-- A cycle permutation fixes the positions to the left of its cycle. -/
lemma cyclePerm_apply_of_lt {j m : ℕ} {p : Fin n} (hp : p.val < j) : cyclePerm j m p = p :=
  wordPerm_apply_of_forall fun l hl => .inl (by have := (mem_cycleWord.mp hl).1; omega)

/-- A cycle permutation fixes the positions to the right of its cycle. -/
lemma cyclePerm_apply_of_gt {j m : ℕ} {p : Fin n} (hp : m < p.val) : cyclePerm j m p = p :=
  wordPerm_apply_of_forall fun _ hl => .inr (by have := (mem_cycleWord.mp hl).2; omega)

/-- `cyclePerm j m` moves each position `p` with `j ≤ p < m` one step to the right. -/
lemma val_cyclePerm_apply_of_lt {j m : ℕ} (hm : m < n) {p : Fin n} (hjp : j ≤ p.val)
    (hpm : p.val < m) : (cyclePerm j m p).val = p.val + 1 := by
  have hcyc : (cycleWord j m : List (Fin (n - 1))) =
      cycleWord j p.val ++ ⟨p.val, by omega⟩ :: cycleWord (p.val + 1) m := by
    rw [← cycleWord_eq_cons (k := ⟨p.val, by omega⟩) hpm, cycleWord_append hjp hpm.le]
  have hs : adjSwap (⟨p.val, by omega⟩ : Fin (n - 1)) p = ⟨p.val + 1, by omega⟩ :=
    Fin.ext (by rw [adjSwap_val]; simp)
  rw [← wordPerm_cycleWord, hcyc, wordPerm_append, wordPerm_cons, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, wordPerm_cycleWord (n := n) (p.val + 1) m,
    cyclePerm_apply_of_lt (Nat.lt_succ_self _), hs,
    wordPerm_apply_of_forall fun l hl => .inr (by
      have := (mem_cycleWord.mp hl).2
      dsimp only
      omega)]

/-! ## Values of cycle permutations and of their inverses -/

variable {π : Equiv.Perm (Fin n)} {m : ℕ}

/-- A permutation that fixes the positions `≥ m` maps the positions `< m` to positions `< m`. -/
lemma _root_.Equiv.Perm.val_apply_lt_of_forall_le (hπ : ∀ p : Fin n, m ≤ p.val → π p = p)
    {q : Fin n} (hq : q.val < m) : (π q).val < m := by
  by_contra h
  rw [π.injective (hπ _ (not_lt.mp h))] at h
  exact h hq

/-- The inverse of a permutation that fixes the positions `≥ m` fixes them. -/
lemma _root_.Equiv.Perm.inv_apply_eq_self_of_forall_le
    (hπ : ∀ p : Fin n, m ≤ p.val → π p = p) {q : Fin n} (hq : m ≤ q.val) : π⁻¹ q = q :=
  Equiv.Perm.inv_eq_iff_eq.mpr (hπ q hq).symm

/-- The inverse of a permutation that fixes the positions `≥ m` maps the positions `< m` to
positions `< m`. -/
lemma val_inv_apply_lt (hπ : ∀ p : Fin n, m ≤ p.val → π p = p) {q : Fin n} (hq : q.val < m) :
    (π⁻¹ q).val < m :=
  π⁻¹.val_apply_lt_of_forall_le (fun _ => π.inv_apply_eq_self_of_forall_le hπ) hq

/-- The inverse of `cyclePerm j m` maps `j` to `m`. -/
lemma cyclePerm_inv_apply_of_eq {j : ℕ} (hjm : j ≤ m) (hm : m < n) {q : Fin n}
    (hq : q.val = j) : (cyclePerm j m)⁻¹ q = ⟨m, hm⟩ :=
  Equiv.Perm.inv_eq_iff_eq.mpr (Fin.ext (by rw [val_cyclePerm_apply hjm hm, hq]))

/-- The inverse of `cyclePerm j m` maps `p + 1` to `p` for `j ≤ p < m`. -/
lemma cyclePerm_inv_apply_of_lt {j : ℕ} (hm : m < n) {p q : Fin n} (hjp : j ≤ p.val)
    (hpm : p.val < m) (hq : q.val = p.val + 1) : (cyclePerm j m)⁻¹ q = p :=
  Equiv.Perm.inv_eq_iff_eq.mpr (Fin.ext (by rw [val_cyclePerm_apply_of_lt hm hjp hpm, hq]))

lemma cyclePerm_inv_apply_of_lt_left {j : ℕ} {q : Fin n} (hq : q.val < j) :
    (cyclePerm j m)⁻¹ q = q :=
  Equiv.Perm.inv_eq_iff_eq.mpr (cyclePerm_apply_of_lt hq).symm

/-- The inverse of `cyclePerm a m` keeps the positions `p < a` and moves the positions `a < p ≤ m`
one step to the left. -/
lemma val_cyclePerm_inv_apply_of_ne {a : ℕ} (hm : m < n) {p : Fin n} (hpa : p.val ≠ a)
    (hpm : p.val ≤ m) :
    ((cyclePerm a m)⁻¹ p).val = if p.val < a then p.val else p.val - 1 := by
  split_ifs with h
  · rw [cyclePerm_inv_apply_of_lt_left h]
  · rw [cyclePerm_inv_apply_of_lt (p := ⟨p.val - 1, by omega⟩) hm (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega)]

/-- For the last position `ℓ`, the inverse of `cyclePerm a ℓ` keeps the order of the positions
other than `a`. -/
lemma cyclePerm_inv_lt_iff {a : ℕ} {ℓ : Fin n} (hℓ : ℓ.val + 1 = n) {p q : Fin n}
    (hp : p.val ≠ a) (hq : q.val ≠ a) :
    (cyclePerm a ℓ.val)⁻¹ p < (cyclePerm a ℓ.val)⁻¹ q ↔ p < q := by
  rw [Fin.lt_def, Fin.lt_def, val_cyclePerm_inv_apply_of_ne ℓ.isLt hp (by omega),
    val_cyclePerm_inv_apply_of_ne ℓ.isLt hq (by omega)]
  split_ifs <;> omega

/-- If `σ` fixes the last position `ℓ`, its inverse maps the other positions to the left
of `ℓ`. -/
lemma inv_apply_lt_last {ℓ : Fin n} {σ : Equiv.Perm (Fin n)} (hℓ : ℓ.val + 1 = n)
    (hσ : σ ℓ = ℓ) {p : Fin n} (hp : p ≠ ℓ) : σ⁻¹ p < ℓ := by
  have h : σ⁻¹ p ≠ ℓ := fun h => hp ((Equiv.Perm.inv_eq_iff_eq.1 h).trans hσ)
  rw [ne_eq, Fin.ext_iff] at h
  exact Fin.lt_def.2 (by omega)

/-- The inverse of a cycle permutation fixes the positions to the right of the cycle. -/
lemma cyclePerm_inv_apply_of_gt {j : ℕ} {p : Fin n} (hp : m < p.val) :
    (cyclePerm j m)⁻¹ p = p :=
  Equiv.Perm.inv_eq_iff_eq.mpr (cyclePerm_apply_of_gt hp).symm

/-- The cycle `cyclePerm a q` moves the position `q` to `a` and the positions `a, …, q - 1` one step
to the right. -/
lemma val_cyclePerm_apply_eq_ite {a q : Fin n} (haq : a ≤ q) (r : Fin n) :
    (cyclePerm a.val q.val r).val =
      if r = q then a.val else if a ≤ r ∧ r < q then r.val + 1 else r.val := by
  split_ifs with h h'
  · exact h ▸ val_cyclePerm_apply haq q.isLt
  · exact val_cyclePerm_apply_of_lt q.isLt h'.1 h'.2
  · obtain hr | hr : r < a ∨ q < r := by omega
    · rw [cyclePerm_apply_of_lt hr]
    · rw [cyclePerm_apply_of_gt hr]

/-- The cycle `cyclePerm a q` moves the position `q` to `a`. -/
lemma cyclePerm_apply_right {a q : Fin n} (haq : a ≤ q) :
    cyclePerm a.val q.val q = a :=
  Fin.ext (val_cyclePerm_apply haq q.isLt)

/-- The cycle `cyclePerm a q` preserves the order of the positions other than `q`. -/
lemma cyclePerm_lt_iff {a q r s : Fin n} (haq : a ≤ q) (hr : r ≠ q) (hs : s ≠ q) :
    cyclePerm a.val q.val r < cyclePerm a.val q.val s ↔ r < s := by
  rw [Fin.lt_def, val_cyclePerm_apply_eq_ite haq, val_cyclePerm_apply_eq_ite haq]
  split_ifs <;> omega

/-- The cycle `cyclePerm a q` moves the positions `s ≥ a` other than `q` to the right of `a`. -/
lemma lt_cyclePerm_iff {a q s : Fin n} (haq : a ≤ q) (hs : s ≠ q) :
    a < cyclePerm a.val q.val s ↔ a ≤ s := by
  rw [Fin.lt_def, val_cyclePerm_apply_eq_ite haq]
  split_ifs <;> omega

/-- The permutation `cyclePerm a ℓ * σ` determines `a` and `σ` if `σ` fixes `ℓ`. -/
lemma eq_and_eq_of_cyclePerm_mul_eq {ℓ a a₁ : Fin n} {σ σ₁ : Equiv.Perm (Fin n)}
    (haℓ : a ≤ ℓ) (haℓ₁ : a₁ ≤ ℓ) (hσ : σ ℓ = ℓ) (hσ₁ : σ₁ ℓ = ℓ)
    (h : cyclePerm a.val ℓ.val * σ = cyclePerm a₁.val ℓ.val * σ₁) : a = a₁ ∧ σ = σ₁ := by
  have haa : a = a₁ := by
    simpa [hσ, hσ₁, cyclePerm_apply_right, haℓ, haℓ₁] using Equiv.congr_fun h ℓ
  subst haa
  exact ⟨rfl, mul_left_cancel h⟩

/-- A normal word on the first `m` strands fixes the positions `≥ m`. -/
lemma IsNormalWord.wordPerm_apply_of_le {v : List (Fin (n - 1))} (hv : IsNormalWord m v)
    {p : Fin n} (hp : m ≤ p.val) : wordPerm v p = p :=
  wordPerm_apply_of_forall fun _ hl => .inr (by have := hv.val_add_one_lt hl; omega)

end WordPerm

/-! ## The strands at the top of a word of crossings -/

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-- A word of crossings that never crosses two red strands permutes the strands of `X` by its
permutation: the strand at position `p` at the top is the strand of `X` at the position
`(wordPerm u)⁻¹ p`. -/
lemma strandSeq_strandGenSeqEnd_map_cross {X : KLRWObject P} {u : List (Fin (P.numStrands - 1))}
    (h : X.IsCrossable u) :
    (strandGenSeqEnd X (u.map .cross)).strandSeq = X.strandSeq ∘ ⇑(wordPerm u)⁻¹ := by
  induction u with
  | nil => rfl
  | cons k u ih =>
    rw [List.map_cons, strandGenSeqEnd_cons, StrandGenOp.apply_cross,
      KLRWObject.afterCross_strandSeq _ h.2, ih h.1]
    funext p
    simp [adjSwap, Equiv.swap_inv]

/-- Two words of crossings with the same permutation that never cross two red strands take `X` to
the same object. -/
lemma strandGenSeqEnd_map_cross_congr {X : KLRWObject P} {v w : List (Fin (P.numStrands - 1))}
    (hv : X.IsCrossable v) (hw : X.IsCrossable w) (h : wordPerm v = wordPerm w) :
    strandGenSeqEnd X (v.map .cross) = strandGenSeqEnd X (w.map .cross) := by
  ext1
  rw [strandSeq_strandGenSeqEnd_map_cross hv, strandSeq_strandGenSeqEnd_map_cross hw, h]

variable {W : KLRWObject P} {q : Fin P.numStrands} in
/-- A black strand can move left across all strands. -/
lemma KLRWObject.isCrossable_cycleWord (hq : (W.strandSeq q).color = .black) (a : ℕ) :
    W.IsCrossable (cycleWord a q.val) := by
  obtain h | h := le_total q.val a
  · simp [cycleWord_eq_nil_of_le h]
  induction h using Nat.decreasingInduction with
  | self => simp
  | of_succ a ha ih =>
    have ha' : a < P.numStrands - 1 := by omega
    rw [cycleWord_eq_cons (k := ⟨a, ha'⟩) ha, KLRWObject.isCrossable_cons]
    refine ⟨ih, fun hr => ?_⟩
    have hr' := hr.2
    rw [strandSeq_strandGenSeqEnd_map_cross ih, Function.comp_apply, wordPerm_cycleWord,
      cyclePerm_inv_apply_of_eq ha q.isLt (by simp), hq] at hr'
    exact absurd hr' (by simp)

end KLRW
