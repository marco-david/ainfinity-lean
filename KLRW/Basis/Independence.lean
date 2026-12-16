/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.PolynomialRep.Expansion
public import KLRW.Basis.NormalWord

/-! # Linear independence of the normal words

For nondegenerate parameters over a domain, the operators of the normal words `y^a ψ_v` from `X`
to `Y` on the polynomial ring `S[X_p]` are linearly independent. This is the injectivity half of
the basis theorem for the KLRW algebra.

## Main results

* `KLRW.exists_hasExpansion_wordAction_map_cross`: the operator of a word of crossings has an
  expansion in the permutations of the variables (`KLRW.HasExpansion`).
* `KLRW.exists_hasExpansion_cycleWord_comp`: the cycle word `cycleWord j m` moves the variable
  of position `m` to position `j`, and the leading coefficient of its expansion is nonzero.
* `KLRW.eq_zero_of_forall_sum_mul_wordAction_eq_zero`: the operators of the crossable normal
  words are linearly independent over the polynomial ring.
* `KLRW.linearIndependent_wordAction_normalIndexSet`: the operators of the normal words `y^a ψ_v`
  are linearly independent over `S`.

## Proof

Multiplied by a power of the discriminant, the operator of a word of crossings becomes a
combination `∑ τ, c τ * τ(f)` of permutations, and the coefficients are unique (Dedekind's
lemma). A normal word on `m + 1` strands is `cycleWord j m ++ v` with `v` normal on `m` strands;
the expansion of `v` only involves permutations of the first `m` positions, and the cycle word
then moves position `m` to position `j`. Comparing the coefficients of the permutations
`cyclePerm j m * τ` for the least `j` peels off the cycle words, by induction on `m`.
-/

@[expose] public section

namespace KLRW

open MvPolynomial

/-! ## Cycle permutations -/

/-- The permutation `s_j s_{j+1} ⋯ s_{m-1}` of the cycle word `cycleWord j m`: it maps position
`m` to position `j`. -/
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

/-! ## Renaming by a permutation -/

section Rename

variable {σ S : Type*} [CommRing S]

@[simp] lemma rename_perm_eq_zero_iff (γ : Equiv.Perm σ) {f : MvPolynomial σ S} :
    rename γ f = 0 ↔ f = 0 :=
  map_eq_zero_iff _ (rename_injective _ γ.injective)

@[simp] lemma rename_inv_rename (γ : Equiv.Perm σ) (f : MvPolynomial σ S) :
    rename ⇑γ⁻¹ (rename γ f) = f := by
  rw [rename_rename, ← Equiv.Perm.coe_mul, inv_mul_cancel, Equiv.Perm.coe_one, rename_id_apply]

lemma ne_zero_of_mul_add_mul_rename_ne_zero {a b x y : MvPolynomial σ S} {γ : Equiv.Perm σ}
    (h : a * x + b * rename γ y ≠ 0) (hx : x = 0) : y ≠ 0 :=
  fun hy => h (by simp [hx, hy])

/-- Renaming a vanishing sum by `γ⁻¹`. -/
lemma sum_rename_inv_mul_eq_zero {ι : Type*} {s : Finset ι} (γ : Equiv.Perm σ)
    {A B c : ι → MvPolynomial σ S} (h : ∑ i ∈ s, A i * (B i * rename γ (c i)) = 0) :
    ∑ i ∈ s, rename ⇑γ⁻¹ (A i * B i) * c i = 0 := by
  simpa [map_sum, mul_assoc] using congrArg (rename ⇑γ⁻¹) h

end Rename

/-- In a vanishing sum `∑ A i * x i`, if the terms with `j i < j₀` have zero coefficient and those
with `j i > j₀` vanish, then the terms with `j i = j₀` sum to zero. -/
lemma sum_filter_eq_zero_of_sum_eq_zero {ι R : Type*} [CommRing R] {s : Finset ι} (j : ι → ℕ)
    (j₀ : ℕ) {A x y : ι → R} (hsum : ∑ i ∈ s, A i * x i = 0)
    (hlt : ∀ i ∈ s, j i < j₀ → A i = 0) (hgt : ∀ i ∈ s, x i ≠ 0 → j i ≤ j₀)
    (heq : ∀ i ∈ s, j i = j₀ → x i = y i) :
    ∑ i ∈ s with j i = j₀, A i * y i = 0 := by
  rw [Finset.sum_filter]
  refine (Finset.sum_congr rfl fun i hi => ?_).trans hsum
  split_ifs with h
  · rw [heq i hi h]
  · rcases lt_or_gt_of_ne h with h | h
    · simp [hlt i hi h]
    · have hx : x i = 0 := by_contra fun hx => absurd (hgt i hi hx) (by omega)
      simp [hx]

/-- Two words `w (j i) ++ v i` with the same `j i` and the same `v i` are equal; so if the words
`u i = w (j i) ++ v i` are distinct, so are the `v i` with a given `j i`. -/
lemma injOn_filter_of_eq_append {ι α : Type*} {F : Finset ι} {u v : ι → List α}
    {w : ℕ → List α} {j : ι → ℕ} (hu : Set.InjOn u F) (hw : ∀ i ∈ F, u i = w (j i) ++ v i)
    (j₀ : ℕ) : Set.InjOn v (F.filter fun i => j i = j₀) := fun i₁ hi₁ i₂ hi₂ h => by
  rw [Finset.coe_filter] at hi₁ hi₂
  exact hu hi₁.1 hi₂.1 (by rw [hw i₁ hi₁.1, hw i₂ hi₂.1, hi₁.2, hi₂.2, h])

section Fibre

variable {S : Type*} [CommRing S] {ι : Type*} {F : Finset ι} {n m : ℕ} {j : ι → ℕ}
  {c₁ c₂ : ι → Equiv.Perm (Fin n) → MvPolynomial (Fin n) S}

/-- If the coefficients `c₁ i` are supported on permutations fixing the positions `≥ m`, their
combinations vanish at a permutation that moves such a position. -/
lemma sum_filter_mul_eq_zero_of_apply_ne {A : ι → MvPolynomial (Fin n) S} (j₀ : ℕ)
    (hs₁ : ∀ i ∈ F, ∀ τ, c₁ i τ ≠ 0 → ∀ p : Fin n, m ≤ p.val → τ p = p)
    {τ : Equiv.Perm (Fin n)} {p : Fin n} (hp : m ≤ p.val) (hτp : τ p ≠ p) :
    ∑ i ∈ F with j i = j₀, A i * c₁ i τ = 0 :=
  Finset.sum_eq_zero fun i hi => by
    rw [show c₁ i τ = 0 from by_contra fun hc => hτp (hs₁ i (Finset.mem_filter.mp hi).1 τ hc p hp),
      mul_zero]

/-- The fibre `j i = j₀` of a vanishing combination `∑ A i * c₂ i` of coefficients, when the
terms with `j i < j₀` have zero coefficient, `c₂ i` is supported on permutations moving position
`m` to a position `≥ j i`, and `c₂ i (cyclePerm (j i) m * τ) = B i * cyclePerm (j i) m (c₁ i τ)`:
comparing the coefficients of `cyclePerm j₀ m * τ` gives a vanishing combination of the `c₁ i`. -/
lemma sum_filter_rename_inv_mul_eq_zero (hm : m < n) {j₀ : ℕ} (hj₀ : j₀ ≤ m)
    {A B : ι → MvPolynomial (Fin n) S} (hsum : ∀ ρ, ∑ i ∈ F, A i * c₂ i ρ = 0)
    (hlt : ∀ i ∈ F, j i < j₀ → A i = 0)
    (hs₁ : ∀ i ∈ F, ∀ τ, c₁ i τ ≠ 0 → ∀ p : Fin n, m ≤ p.val → τ p = p)
    (hi₂ : ∀ i ∈ F, ∀ ρ, c₂ i ρ ≠ 0 → j i ≤ (ρ ⟨m, hm⟩).val)
    (hii₂ : ∀ i ∈ F, ∀ τ, τ ⟨m, hm⟩ = ⟨m, hm⟩ →
      c₂ i (cyclePerm (j i) m * τ) = B i * rename (cyclePerm (j i) m) (c₁ i τ))
    (τ : Equiv.Perm (Fin n)) :
    ∑ i ∈ F with j i = j₀, rename ⇑(cyclePerm j₀ m)⁻¹ (A i * B i) * c₁ i τ = 0 := by
  by_cases hτ : ∀ p : Fin n, m ≤ p.val → τ p = p
  · refine sum_rename_inv_mul_eq_zero _ (sum_filter_eq_zero_of_sum_eq_zero j j₀
      (hsum (cyclePerm j₀ m * τ)) hlt (fun i hi hne => ?_) fun i hi hji => ?_)
    · have := hi₂ i hi _ hne
      rwa [Equiv.Perm.mul_apply, hτ _ le_rfl, val_cyclePerm_apply hj₀ hm] at this
    · rw [← hji]
      exact hii₂ i hi τ (hτ _ le_rfl)
  · push Not at hτ
    obtain ⟨p, hp, hτp⟩ := hτ
    exact sum_filter_mul_eq_zero_of_apply_ne j₀ hs₁ hp hτp

end Fibre

/-! ## Normal words -/

lemma IsNormalWord.eq_nil_of_zero {n : ℕ} {v : List (Fin (n - 1))} (h : IsNormalWord 0 v) :
    v = [] := by
  cases h
  rfl

/-- A normal word on `m + 1` strands is a cycle word followed by a normal word on `m` strands. -/
lemma IsNormalWord.exists_cycleWord_append {n m : ℕ} {w : List (Fin (n - 1))}
    (h : IsNormalWord (m + 1) w) :
    ∃ j v, j ≤ m ∧ m < n ∧ IsNormalWord m v ∧ w = cycleWord j m ++ v := by
  cases h with
  | succ j hj hm hv => exact ⟨j, _, hj, hm, hv, rfl⟩

variable {V : Type*} [LinearOrder V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ} {S : Type*}
  [CommRing S] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}

/-- `u ++ v` is crossable from `X` if and only if `v` is, and `u` is crossable from the object
that `v` leads to. -/
lemma KLRWObject.isCrossable_append (X : KLRWObject P) (u v : List (Fin (P.numStrands - 1))) :
    X.IsCrossable (u ++ v) ↔
      X.IsCrossable v ∧ (strandGenSeqEnd X (v.map .cross)).IsCrossable u := by
  induction u with
  | nil => simp
  | cons k u ih =>
    have hend : strandGenSeqEnd X ((u ++ v).map .cross) =
        strandGenSeqEnd (strandGenSeqEnd X (v.map .cross)) (u.map .cross) := by
      rw [List.map_append, strandGenSeqEnd_append]
    rw [List.cons_append, KLRWObject.isCrossable_cons, KLRWObject.isCrossable_cons, ih, hend,
      and_assoc]

lemma KLRWObject.isCrossable_of_append {X : KLRWObject P}
    {u v : List (Fin (P.numStrands - 1))} (h : X.IsCrossable (u ++ v)) : X.IsCrossable v :=
  ((X.isCrossable_append u v).mp h).1

/-! ## Expansions of words of crossings -/

/-- One more crossing at the object `M`: an expansion of `φ` gives one of `ψ_k ∘ φ`, whose
coefficient of the swap is nonzero unless the crossing is of two red strands. -/
lemma exists_hasExpansion_opAction_cross_comp (M : KLRWObject P) (k : Fin (P.numStrands - 1))
    {φ : MvPolynomial (Fin P.numStrands) S →ₗ[S] MvPolynomial (Fin P.numStrands) S} {N : ℕ}
    {c : Equiv.Perm (Fin P.numStrands) → MvPolynomial (Fin P.numStrands) S}
    (h : HasExpansion φ N c) :
    ∃ a b : MvPolynomial (Fin P.numStrands) S,
      HasExpansion (opAction θ M (.cross k) ∘ₗ φ) (N + 1)
        (fun ρ => a * c ρ + b * rename (adjSwap k) (c (adjSwap k * ρ))) ∧
      (IsDomain S → θ.IsNondegenerate → ¬ M.BothRed k → b ≠ 0) := by
  obtain ⟨a, b, hψ, hb⟩ := exists_X_sub_X_mul_crossOp_eq (θ := θ) (P := P)
    (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) (adjLeft_ne_adjRight k)
  obtain ⟨e, he⟩ := X_sub_X_dvd_discr (S := S) (adjLeft_ne_adjRight k)
  refine ⟨e * a, e * b, h.comp_of_X_sub_X_mul hψ he, fun hS hθ hk => ?_⟩
  have he0 : (X (adjLeft k) - X (adjRight k)) * e ≠ 0 := by
    rw [← he]
    exact discr_ne_zero
  exact mul_ne_zero (right_ne_zero_of_mul he0) (hb hS hθ hk)

/-- The operator of a word of crossings has an expansion; if the word only crosses strands among
the first `m`, its coefficients are supported on permutations fixing the positions `≥ m`. -/
theorem exists_hasExpansion_wordAction_map_cross (M : KLRWObject P)
    (v : List (Fin (P.numStrands - 1))) :
    ∃ N c, HasExpansion (wordAction θ M (v.map .cross)) N c ∧
      ∀ m, (∀ k ∈ v, k.val + 1 < m) →
        ∀ τ, c τ ≠ 0 → ∀ p : Fin P.numStrands, m ≤ p.val → τ p = p := by
  induction v with
  | nil =>
    refine ⟨0, Pi.single 1 1, hasExpansion_id, fun m _ τ hτ p _ => ?_⟩
    obtain rfl : τ = 1 := by_contra fun hne => hτ (Pi.single_eq_of_ne hne _)
    rfl
  | cons k v ih =>
    obtain ⟨N, c, h, hc⟩ := ih
    obtain ⟨a, b, h', -⟩ :=
      exists_hasExpansion_opAction_cross_comp θ (strandGenSeqEnd M (v.map .cross)) k h
    simp only [List.map_cons, wordAction_cons]
    refine ⟨N + 1, _, h', fun m hm τ hτ p hp => ?_⟩
    have hv : ∀ k' ∈ v, k'.val + 1 < m := fun k' hk' => hm k' (List.mem_cons_of_mem k hk')
    by_cases h0 : c τ = 0
    · have hk := hm k List.mem_cons_self
      exact apply_eq_self_of_adjSwap_mul_apply (by omega)
        (hc m hv _ (ne_zero_of_mul_add_mul_rename_ne_zero hτ h0) p hp)
    · exact hc m hv τ h0 p hp

/-- The cycle word `cycleWord j m` after an operator `φ` whose expansion only involves
permutations fixing position `m`: the expansion of the composite only involves permutations
moving position `m` to a position `≥ j`, and its coefficient of `cyclePerm j m * τ` is a nonzero
multiple (if the cycle word is crossable) of the renamed coefficient of `τ` in `φ`. -/
theorem exists_hasExpansion_cycleWord_comp {m : ℕ} (hm : m < P.numStrands)
    {φ : MvPolynomial (Fin P.numStrands) S →ₗ[S] MvPolynomial (Fin P.numStrands) S} {N : ℕ}
    {c : Equiv.Perm (Fin P.numStrands) → MvPolynomial (Fin P.numStrands) S}
    (hφ : HasExpansion φ N c) (hc : ∀ τ, c τ ≠ 0 → τ ⟨m, hm⟩ = ⟨m, hm⟩) (M : KLRWObject P)
    {j : ℕ} (hj : j ≤ m) :
    ∃ N' c' B, HasExpansion (wordAction θ M ((cycleWord j m).map .cross) ∘ₗ φ) N' c' ∧
      (∀ ρ, c' ρ ≠ 0 → j ≤ (ρ ⟨m, hm⟩).val) ∧
      (∀ τ, τ ⟨m, hm⟩ = ⟨m, hm⟩ →
        c' (cyclePerm j m * τ) = B * rename (cyclePerm j m) (c τ)) ∧
      (IsDomain S → θ.IsNondegenerate → M.IsCrossable (cycleWord j m) → B ≠ 0) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    refine ⟨N, c, 1, by simpa using hφ, fun ρ hρ => (congrArg Fin.val (hc ρ hρ)).ge,
      fun τ _ => by simp, fun hS _ _ => ?_⟩
    have := hS
    exact one_ne_zero
  | of_succ j hj ih =>
    obtain ⟨k, rfl⟩ : ∃ k : Fin (P.numStrands - 1), k.val = j := ⟨⟨j, by omega⟩, rfl⟩
    obtain ⟨N', c', B', h', hi, hii, hB⟩ := ih
    obtain ⟨a, b, h'', hb⟩ := exists_hasExpansion_opAction_cross_comp θ
      (strandGenSeqEnd M ((cycleWord (k.val + 1) m).map .cross)) k h'
    have hword := cycleWord_eq_cons (n := P.numStrands) hj
    refine ⟨N' + 1, fun ρ => a * c' ρ + b * rename (adjSwap k) (c' (adjSwap k * ρ)),
      b * rename (adjSwap k) B', ?_, fun ρ hρ => ?_, fun τ hτ => ?_, fun hS hθ hcr => ?_⟩
    · rw [hword, List.map_cons, wordAction_cons, LinearMap.comp_assoc]
      exact h''
    · by_cases h0 : c' ρ = 0
      · exact le_val_of_le_val_adjSwap_apply (hi _ (ne_zero_of_mul_add_mul_rename_ne_zero hρ h0))
      · exact (hi ρ h0).trans' (Nat.le_succ _)
    · have h0 : c' (cyclePerm k.val m * τ) = 0 := by_contra fun h0 => by
        have := hi _ h0
        rw [Equiv.Perm.mul_apply, hτ, val_cyclePerm_apply hj.le hm] at this
        omega
      dsimp only
      rw [h0, cyclePerm_eq_adjSwap_mul hj, mul_assoc (adjSwap k), adjSwap,
        Equiv.swap_mul_self_mul, hii τ hτ, map_mul, rename_rename, ← Equiv.Perm.coe_mul]
      ring
    · rw [hword, KLRWObject.isCrossable_cons] at hcr
      exact mul_ne_zero (hb hS hθ hcr.2) ((rename_perm_eq_zero_iff _).not.mpr (hB hS hθ hcr.1))

/-- The expansion of a normal word `w = cycleWord j m ++ v` on `m + 1` strands, in terms of the
expansion of the normal word `v` on `m` strands. -/
theorem exists_expansion_of_isNormalWord_succ (X : KLRWObject P) {m : ℕ}
    {w : List (Fin (P.numStrands - 1))} (hw : IsNormalWord (m + 1) w) (hm : m < P.numStrands) :
    ∃ (j : ℕ) (v : List (Fin (P.numStrands - 1))) (N₁ : ℕ)
      (c₁ : Equiv.Perm (Fin P.numStrands) → MvPolynomial (Fin P.numStrands) S) (N₂ : ℕ)
      (c₂ : Equiv.Perm (Fin P.numStrands) → MvPolynomial (Fin P.numStrands) S)
      (B : MvPolynomial (Fin P.numStrands) S),
      j ≤ m ∧ IsNormalWord m v ∧ w = cycleWord j m ++ v ∧
      HasExpansion (wordAction θ X (v.map .cross)) N₁ c₁ ∧
      (∀ τ, c₁ τ ≠ 0 → ∀ p : Fin P.numStrands, m ≤ p.val → τ p = p) ∧
      HasExpansion (wordAction θ X (w.map .cross)) N₂ c₂ ∧
      (∀ ρ, c₂ ρ ≠ 0 → j ≤ (ρ ⟨m, hm⟩).val) ∧
      (∀ τ, τ ⟨m, hm⟩ = ⟨m, hm⟩ →
        c₂ (cyclePerm j m * τ) = B * rename (cyclePerm j m) (c₁ τ)) ∧
      (IsDomain S → θ.IsNondegenerate → X.IsCrossable w → B ≠ 0) := by
  obtain ⟨j, v, hj, -, hv, rfl⟩ := hw.exists_cycleWord_append
  obtain ⟨N₁, c₁, h₁, hs₁⟩ := exists_hasExpansion_wordAction_map_cross θ X v
  have hs := hs₁ m fun k hk => hv.val_add_one_lt hk
  obtain ⟨N₂, c₂, B, h₂, hi, hii, hB⟩ := exists_hasExpansion_cycleWord_comp θ hm h₁
    (fun τ hτ => hs τ hτ _ le_rfl) (strandGenSeqEnd X (v.map .cross)) hj
  refine ⟨j, v, N₁, c₁, N₂, c₂, B, hj, hv, rfl, h₁, hs, ?_, hi, hii,
    fun hS hθ hcr => hB hS hθ ((X.isCrossable_append _ _).mp hcr).2⟩
  rwa [List.map_append, wordAction_append]

/-! ## Independence of the crossing words -/

/-- The operators of the crossable normal words on the first `m` strands are linearly independent
over the polynomial ring. -/
theorem eq_zero_of_forall_sum_mul_wordAction_eq_zero [IsDomain S] (hθ : θ.IsNondegenerate)
    {ι : Type*} (m : ℕ) (hmn : m ≤ P.numStrands) (X : KLRWObject P) {F : Finset ι}
    {u : ι → List (Fin (P.numStrands - 1))} (hu : Set.InjOn u F)
    (hF : ∀ i ∈ F, IsNormalWord m (u i) ∧ X.IsCrossable (u i))
    {Q : ι → MvPolynomial (Fin P.numStrands) S}
    (hQ : ∀ f, ∑ i ∈ F, Q i * wordAction θ X ((u i).map .cross) f = 0) :
    ∀ i ∈ F, Q i = 0 := by
  induction m generalizing F u Q with
  | zero =>
    intro i hi
    have hnil : ∀ i' ∈ F, u i' = [] := fun i' hi' => (hF i' hi').1.eq_nil_of_zero
    have hF' : F = {i} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hi, fun i' hi' => hu hi' hi ((hnil i' hi').trans (hnil i hi).symm)⟩
    simpa [hF', hnil i hi] using hQ 1
  | succ m ih =>
    have hm : m < P.numStrands := hmn
    choose! j v N₁ c₁ N₂ c₂ B hj hv hw h₁ hs₁ h₂ hi₂ hii₂ hB using
      fun i (hi : i ∈ F) => exists_expansion_of_isNormalWord_succ θ X (hF i hi).1 hm
    obtain ⟨K, hK⟩ : ∃ K, ∀ i ∈ F, N₂ i ≤ K := ⟨F.sup N₂, fun i hi => Finset.le_sup hi⟩
    suffices ∀ j₀, ∀ i ∈ F, j i = j₀ → Q i = 0 from fun i hi => this _ i hi rfl
    intro j₀
    induction j₀ using Nat.strong_induction_on with
    | _ j₀ ihj =>
    rcases lt_or_ge m j₀ with hj₀ | hj₀
    · exact fun i hi hji => absurd (hj i hi) (by omega)
    have hfib := sum_filter_rename_inv_mul_eq_zero hm hj₀
      (sum_mul_discr_pow_mul_eq_zero h₂ hK hQ)
      (fun i hi hlt => by simp [ihj _ hlt i hi rfl]) hs₁ hi₂ hii₂
    intro i hi hji
    have h0 := ih hm.le (injOn_filter_of_eq_append (w := fun j => cycleWord j m) hu hw j₀)
      (fun i hi => ⟨hv i (Finset.mem_filter.mp hi).1, KLRWObject.isCrossable_of_append
        (by rw [← hw i (Finset.mem_filter.mp hi).1]; exact (hF i (Finset.mem_filter.mp hi).1).2)⟩)
      (fun f => (sum_mul_discr_pow_mul_eq (fun i hi => h₁ i (Finset.mem_filter.mp hi).1)
        (fun i => rename ⇑(cyclePerm j₀ m)⁻¹ (Q i * discr ^ (K - N₂ i) * B i)) f).trans
        (by simp only [hfib, zero_mul, Finset.sum_const_zero]))
      i (Finset.mem_filter.mpr ⟨hi, hji⟩)
    simpa [discr_ne_zero, hB i hi ‹_› hθ (hF i hi).2] using h0

/-! ## Dots -/

/-- Dots do not move the strands. -/
lemma strandGenSeqEnd_flatMap_replicate_dot (M : KLRWObject P) (a : Fin P.numStrands → ℕ)
    (l : List (Fin P.numStrands)) :
    strandGenSeqEnd M (l.flatMap fun p => List.replicate (a p) (.dot p)) = M := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [List.flatMap_cons, strandGenSeqEnd_append, ih, strandGenSeqEnd_replicate_dot]

/-- `k` dots on a strand multiply by the `k`-th power of its variable (if the strand is red,
`k = 0`). -/
lemma wordAction_replicate_dot_of_red_eq_zero (M : KLRWObject P) {p : Fin P.numStrands} {k : ℕ}
    (h : (M.strandSeq p).color = .red → k = 0) (f : MvPolynomial (Fin P.numStrands) S) :
    wordAction θ M (List.replicate k (.dot p)) f = X p ^ k * f := by
  rcases hd : M.strandSeq p with i | r
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, wordAction_cons, strandGenSeqEnd_replicate_dot, LinearMap.comp_apply,
        ih fun h' => by simp [hd] at h', opAction_dot, hd, dotOp_black, pow_succ, mul_assoc,
        mul_left_comm]
  · obtain rfl := h (by simp [hd])
    simp

/-- The word of dots `dotsWord a` multiplies by the monomial `∏ p, X p ^ a p`. -/
lemma wordAction_flatMap_replicate_dot (M : KLRWObject P) {a : Fin P.numStrands → ℕ}
    (ha : ∀ p, (M.strandSeq p).color = .red → a p = 0) (l : List (Fin P.numStrands))
    (f : MvPolynomial (Fin P.numStrands) S) :
    wordAction θ M (l.flatMap fun p => List.replicate (a p) (.dot p)) f =
      (l.map fun p => X p ^ a p).prod * f := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.flatMap_cons, wordAction_append, strandGenSeqEnd_flatMap_replicate_dot,
      LinearMap.comp_apply, ih, wordAction_replicate_dot_of_red_eq_zero θ M (ha p),
      List.map_cons, List.prod_cons, mul_assoc]

/-- The operator of `y^a ψ_v`, for `a` vanishing on the red strands of the target of `v`. -/
lemma wordAction_dotsWord_append {M Y : KLRWObject P} {v : List (Fin (P.numStrands - 1))}
    (hY : strandGenSeqEnd M (v.map .cross) = Y) {a : Fin P.numStrands → ℕ}
    (ha : ∀ p, (Y.strandSeq p).color = .red → a p = 0) (f : MvPolynomial (Fin P.numStrands) S) :
    wordAction θ M (dotsWord a ++ v.map .cross) f =
      monomial (Finsupp.equivFunOnFinite.symm a) 1 * wordAction θ M (v.map .cross) f := by
  rw [wordAction_append, hY, LinearMap.comp_apply, dotsWord,
    wordAction_flatMap_replicate_dot θ Y ha, ← Fin.prod_univ_def, ← prod_X_pow_eq_monomial]
  congr 1
  exact (Finset.prod_subset (Finset.subset_univ _) fun p _ hp => by simp_all).symm

/-! ## The main theorem -/

/-- For nondegenerate parameters over a domain, the operators of the normal words `y^a ψ_v` from
`X` to `Y` are linearly independent. -/
theorem linearIndependent_wordAction_normalIndexSet [IsDomain S] (hθ : θ.IsNondegenerate)
    (X Y : KLRWObject P) :
    LinearIndependent S (fun i : normalIndexSet X Y =>
      wordAction θ X (dotsWord i.1.1 ++ i.1.2.map .cross)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hf : ∀ f, ∑ v ∈ s.image (fun i => i.1.2),
      (∑ i ∈ s with i.1.2 = v, C (g i) * monomial (Finsupp.equivFunOnFinite.symm i.1.1) 1) *
        wordAction θ X (v.map .cross) f = 0 := fun f => by
    refine Eq.trans ?_ ((LinearMap.congr_fun hg f).trans (LinearMap.zero_apply f))
    rw [LinearMap.sum_apply,
      ← Finset.sum_fiberwise_of_maps_to (g := fun i : normalIndexSet X Y => i.1.2)
        fun i hi => Finset.mem_image_of_mem (fun i : normalIndexSet X Y => i.1.2) hi]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [LinearMap.smul_apply, wordAction_dotsWord_append θ i.2.2.2.1 i.2.2.2.2,
      (Finset.mem_filter.mp hi).2, smul_eq_C_mul, mul_assoc]
  have hQ := eq_zero_of_forall_sum_mul_wordAction_eq_zero θ hθ P.numStrands le_rfl X
    (Set.injOn_id _) (fun v hv => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨i.2.1, i.2.2.1⟩) hf i.1.2 (Finset.mem_image_of_mem _ hi)
  have hcoeff := congrArg (fun q => q.coeff (Finsupp.equivFunOnFinite.symm i.1.1)) hQ
  rw [coeff_sum, Finset.sum_eq_single i] at hcoeff
  · simpa using hcoeff
  · intro i' hi' hne
    have ha : Finsupp.equivFunOnFinite.symm i'.1.1 ≠ Finsupp.equivFunOnFinite.symm i.1.1 :=
      fun h => hne (Subtype.ext (Prod.ext (Finsupp.equivFunOnFinite.symm.injective h)
        (Finset.mem_filter.mp hi').2))
    simp [coeff_C_mul, coeff_monomial, ha]
  · exact fun h => (h (Finset.mem_filter.mpr ⟨hi, rfl⟩)).elim

end KLRW
