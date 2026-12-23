/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.Basis
public import KLRW.Standard.BlockMove
public import KLRW.Standard.FarTransport
public import KLRW.Standard.MoveBasis

/-! # The cuts of a state and the last block

Let `P` have two red strands and weight zero, and let `Y` be a state whose blocks are minuscule
words. The basis of the standard module of `Y` at a state `Z` is given by the *cuts* `(Z, σ)` of `Z`
for `Y`, the elements of `KLRW.KLRWObject.standardIndexSet Y`. This file collects the statements
about cuts that make the complex of the standard modules exact at `Z`. Let `ℓ` be the last position.

If the last strand of `Z` is black with label `i`, a state `Y` with a cut has a last block of
pairing `-1` or `1` with the simple coroot of `i`. The strand with the label `i` that moves out of
the last block gives a bijection from the cuts for the states with pairing `-1` to the cuts for the
states with pairing `1`. It sends basis elements to basis elements. A strand with another label does
not lead to a state with pairing `1`. If the last strand of `Z` is red, the only cut is `(Z, 1)`.

## Main statements

* `KLRW.KLRWObject.IsBlockMinuscule.blockPairing_two_of_mem_standardIndexSet`: the two types of
  states with a cut.
* `KLRW.exists_isRightFree_and_standardMorph_mul_pushRightMorph`: from pairing `-1` to pairing `1`.
* `KLRW.mul_pushRightMorph_mul_farMorph_mem_span_standardMorph_sup`: the moves of strands with
  other labels.
* `KLRW.KLRWObject.IsBlockMinuscule.exists_cut_of_blockPairing_two_eq_one`: from pairing `1` back
  to pairing `-1`.
* `KLRW.KLRWObject.IsBlockMinuscule.eq_and_isFarReachable_of_cyclePerm_mul_eq`: the map of the cuts
  is injective.
* `KLRW.KLRWObject.eq_one_of_mem_standardIndexSet_of_color_eq_red`,
  `KLRW.standardMorph_mk_one`: the cut of a state with a red last strand.
* `KLRW.KLRWObject.IsBlockMinuscule.standardIdeal_le_span_violatedIdem`: if the last strand of `X`
  is red, the ideal of the standard module of `X` lies in the ideal of the violated idempotent.
-/

@[expose] public section

namespace KLRW

open KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {S : Type*} [CommRing S]

/-! ## A red last strand -/

section RedLast

variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

namespace KLRWObject

variable {Y Z : KLRWObject P} {ℓ q : Fin P.numStrands} {σ : Equiv.Perm (Fin P.numStrands)} {i : V}

/-- If the last strand of `Z` is red, every cut of `Z` keeps it at the last position: the red
strands keep their order. -/
theorem apply_last_eq_of_color_eq_red (hℓ : ℓ.val + 1 = P.numStrands)
    (hZ : (Z.strandSeq ℓ).color = .red) (h : (Z, σ) ∈ Y.standardIndexSet) : σ ℓ = ℓ := by
  by_contra hne
  obtain ⟨r, hr, hred⟩ := (apply_last_eq_or_exists_color_eq_red hℓ h).resolve_left hne
  obtain ⟨s, rfl⟩ := σ.surjective r
  have hsource := strandSeq_shuffleSource_apply h.1
  rw [← h.2.color_eq, hsource] at hred
  have hm := StrandData.eq_red_redIndex _ hZ
  have hm' := StrandData.eq_red_redIndex _ hred
  have hlt := (shuffleSource Z σ).red_ordered ((hsource ℓ).trans hm) ((hsource s).trans hm')
    (Fin.lt_def.2 (by dsimp only; omega))
  have hs : s ≠ ℓ := fun h => by simp [h] at hr
  exact hlt.asymm (Z.red_ordered hm' hm (lt_of_le_of_ne (by omega) hs))

/-- If the last strand of `Z` is red and `Z` has a cut for `Y`, the last strand of `Y` is red. -/
theorem color_last_eq_red_of_mem_standardIndexSet (hℓ : ℓ.val + 1 = P.numStrands)
    (hZ : (Z.strandSeq ℓ).color = .red) (h : (Z, σ) ∈ Y.standardIndexSet) :
    (Y.strandSeq ℓ).color = .red := by
  rwa [← h.2.color_eq,
    strandSeq_shuffleSource_of_apply_eq h.1.2 (apply_last_eq_of_color_eq_red hℓ hZ h)]

/-- If the last strand is red, no position is free. -/
theorem not_isRightFree_of_color_last_eq_red (hℓ : ℓ.val + 1 = P.numStrands)
    (hY : (Y.strandSeq ℓ).color = .red) : ¬ Y.IsRightFree i q := fun hq => by
  obtain rfl | hlt := (show q ≤ ℓ by omega).eq_or_lt
  · simp [hq.color_eq] at hY
  · obtain ⟨i', j, ⟨-, hj⟩, -⟩ := hq.2 ℓ hlt
    simp [hj] at hY

end KLRWObject

/-- The basis element of the cut `(Z, 1)` is the far morphism. -/
theorem standardMorph_mk_one (θ : KLRWParams S Γ) (Y Z : KLRWObject P) :
    standardMorph θ Y (Z, 1) = farMorph θ Z Y := by
  rw [standardMorph, shuffleMorph_one, shuffleSource, normalWord_one, List.map_nil,
    strandGenSeqEnd_nil, idemMorph_mul_of_mem _ (farMorph_mem_klrwHom θ Z Y)]

end RedLast

section TwoBlocks

variable {P : KLRWStructure Γ 2}

namespace KLRWObject

variable {Y Z : KLRWObject P} {ℓ : Fin P.numStrands} {σ : Equiv.Perm (Fin P.numStrands)}

/-- **The cut of a state with a red last strand.** If the last strand of `Z` is red and the first
strand of `Y` is red, the only possible cut of `Z` for `Y` is `(Z, 1)`. -/
theorem eq_one_of_mem_standardIndexSet_of_color_eq_red (hℓ : ℓ.val + 1 = P.numStrands)
    (h0 : ∀ p : Fin P.numStrands, p.val = 0 → (Y.strandSeq p).color = .red)
    (hZ : (Z.strandSeq ℓ).color = .red) (h : (Z, σ) ∈ Y.standardIndexSet) : σ = 1 := by
  have hσ := apply_last_eq_of_color_eq_red hℓ hZ h
  have hblk (p) (hp : p < ℓ) : Y.redBlock p = 1 := by
    have := redBlock_lt_of_color_eq_red hp (color_last_eq_red_of_mem_standardIndexSet hℓ hZ h)
    have := Y.redBlock_le ℓ
    have := one_le_redBlock h0 p
    omega
  have hmono : StrictMono ⇑σ⁻¹ := fun p q hpq => by
    obtain rfl | hq := (show q ≤ ℓ by omega).eq_or_lt
    · rw [Equiv.Perm.inv_eq_iff_eq.2 hσ.symm]
      exact inv_apply_lt_last hℓ hσ hpq.ne
    · exact h.1.1 p q hpq ((hblk p (hpq.trans hq)).trans (hblk q hq).symm)
  exact inv_eq_one.1 (Equiv.ext fun p => le_antisymm hmono.apply_le hmono.le_apply)

/-- If the last strand of `Z` is red and the first strand of `Y` is red, a state `Z` with a cut for
`Y` is in the far class of `Y`. -/
theorem isFarReachable_of_mem_standardIndexSet_of_color_eq_red (hℓ : ℓ.val + 1 = P.numStrands)
    (h0 : ∀ p : Fin P.numStrands, p.val = 0 → (Y.strandSeq p).color = .red)
    (hZ : (Z.strandSeq ℓ).color = .red) (h : (Z, σ) ∈ Y.standardIndexSet) :
    Z.IsFarReachable Y := by
  obtain rfl := eq_one_of_mem_standardIndexSet_of_color_eq_red hℓ h0 hZ h
  simpa [shuffleSource] using h.2

end KLRWObject

/-! ## A black last strand: the two types of states -/

variable [DecidableRel Γ.Adj] {Y Y₁ Y₂ Z : KLRWObject P} {ℓ a a₁ q : Fin P.numStrands}
variable {σ σ₁ π : Equiv.Perm (Fin P.numStrands)} {i j : V}

/-- **The two types of states with a cut.** Let the last strand of `Z` be black with label `i`. If
`Z` has a cut `(Z, σ)` for `Y`, either the last block of `Y` has pairing `-1` with the simple
coroot of `i` and the last strand of `Z` stays at the last position, or this pairing is `1` and
the last strand of `Z` goes to the left of the last red strand of `Y`. -/
theorem KLRWObject.IsBlockMinuscule.blockPairing_two_of_mem_standardIndexSet
    (hY : Y.IsBlockMinuscule) (hℓ : ℓ.val + 1 = P.numStrands) (hw : P.weight = 0)
    (ha : (Y.strandSeq a).color = .red) (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black)
    (hi : Z.strandSeq ℓ = .black i) (h : (Z, σ) ∈ Y.standardIndexSet) :
    Y.blockPairing 2 i = -1 ∧ σ ℓ = ℓ ∨ Y.blockPairing 2 i = 1 ∧ (σ ℓ).val + 1 = a.val := by
  by_cases hσ : σ ℓ = ℓ
  · exact .inl ⟨blockPairing_two_eq_neg_one_of_apply_last_eq hℓ hY.2 h hi hσ, hσ⟩
  · exact .inr ⟨blockPairing_two_eq_one_of_apply_last_ne hℓ hw hY.1 hY.2 h hi hσ,
      val_apply_last_add_one_of_apply_last_ne hℓ hY.1 ha hblack h hσ⟩

/-! ### From pairing `-1` to pairing `1` -/

omit [DecidableRel Γ.Adj] in
/-- If a cut of `Z` for `Y` keeps the last strand, which is black with label `i`, at the last
position, then `Y` has a free position with the label `i` to the right of every red strand. -/
lemma KLRWObject.exists_isRightFree_of_mem_standardIndexSet {numRed : ℕ}
    {P : KLRWStructure Γ numRed} {Y Z : KLRWObject P} {ℓ a : Fin P.numStrands}
    {σ : Equiv.Perm (Fin P.numStrands)} (hℓ : ℓ.val + 1 = P.numStrands)
    (ha : (Y.strandSeq a).color = .red) (hi : Z.strandSeq ℓ = .black i)
    (h : (Z, σ) ∈ Y.standardIndexSet) (hσ : σ ℓ = ℓ) : ∃ q₀, a < q₀ ∧ Y.IsRightFree i q₀ := by
  have hfree := isRightFree_shuffleSource_last hℓ h hσ hi
  rw [← h.2.color_eq] at ha
  have hne : a ≠ ℓ := fun hne => by simp [hne, hfree.color_eq] at ha
  exact h.2.symm.exists_isRightFree ha (lt_of_le_of_ne (by omega) hne) hfree

/-- **From pairing `-1` to pairing `1`.** Let the last strand of `Z` be black with label `i`, and
let the last block of `Y` have pairing `-1` with the simple coroot of `i`. If `Z` has a cut `(Z, σ)`
for `Y`, then `Y` has a free position `q₀` with the label `i` in its last block. The state
`Y.pullLeft a q₀` has pairing `1`, and the moving strand sends the basis element of `(Z, σ)` to the
basis element of the cut `(Z, cyclePerm a ℓ * σ)` for this state. -/
theorem exists_isRightFree_and_standardMorph_mul_pushRightMorph (θ : KLRWParams S Γ)
    (hY : Y.IsBlockMinuscule) (hℓ : ℓ.val + 1 = P.numStrands) (hw : P.weight = 0)
    (ha : (Y.strandSeq a).color = .red) (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black)
    (hi : Z.strandSeq ℓ = .black i) (h2 : Y.blockPairing 2 i = -1)
    (h : (Z, σ) ∈ Y.standardIndexSet) :
    ∃ q₀, a < q₀ ∧ Y.IsRightFree i q₀ ∧ (Y.pullLeft a q₀).IsBlockMinuscule ∧
      (Y.pullLeft a q₀).blockPairing 2 i = 1 ∧
      (Z, cyclePerm a.val ℓ.val * σ) ∈ (Y.pullLeft a q₀).standardIndexSet ∧
      standardMorph θ Y (Z, σ) * pushRightMorph θ Y a q₀ =
        standardMorph θ (Y.pullLeft a q₀) (Z, cyclePerm a.val ℓ.val * σ) := by
  have hσ := apply_last_eq_of_blockPairing_two hℓ hw hY.1 hY.2 h hi h2
  obtain ⟨q₀, haq₀, hq₀⟩ := exists_isRightFree_of_mem_standardIndexSet hℓ ha hi h hσ
  exact ⟨q₀, haq₀, hq₀, hY.pullLeft hw ha hblack hq₀ haq₀,
    hY.blockPairing_two_pullLeft_eq_one ha hblack hq₀ haq₀,
    cyclePerm_mul_mem_standardIndexSet hℓ ha h hσ hi haq₀ hq₀,
    standardMorph_mul_pushRightMorph θ hℓ ha h hσ hi haq₀ hq₀⟩

/-! ### The moves of the strands with other labels -/

/-- Let the last strand of `Z` be black with label `i`, and let the last block of `Y` have pairing
`-1` with the simple coroot of `i`. After the move of a free strand with a label `j ≠ i`, the
states with a cut of `Z` have again pairing `-1`. -/
theorem KLRWObject.IsBlockMinuscule.blockPairing_two_eq_neg_one_of_pullLeft
    (hY : Y.IsBlockMinuscule) (hℓ : ℓ.val + 1 = P.numStrands) (hw : P.weight = 0)
    (ha : (Y.strandSeq a).color = .red) (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black)
    (hi : Z.strandSeq ℓ = .black i) (h2 : Y.blockPairing 2 i = -1) (hq : Y.IsRightFree j q)
    (haq : a < q) (hij : j ≠ i) (hY₂ : (Y.pullLeft a q).IsFarReachable Y₂)
    (h : (Z, σ) ∈ Y₂.standardIndexSet) : Y₂.blockPairing 2 i = -1 := by
  have hmin := hY.pullLeft hw ha hblack hq haq
  rw [← hY₂.standardIndexSet_eq] at h
  rw [← hY₂.blockPairing_eq]
  refine blockPairing_two_eq_neg_one_of_apply_last_eq hℓ hmin.2 h hi (by_contra fun hσ => ?_)
  exact blockPairing_two_pullLeft_ne_one ha hblack hq.1 haq hij.symm h2
    (blockPairing_two_eq_one_of_apply_last_ne hℓ hw hmin.1 hmin.2 h hi hσ)

omit [DecidableRel Γ.Adj] in
/-- Modulo the ideal of the standard module of `Y`, a morphism from `Y` to `Z` is a combination of
the basis elements of the cuts of `Z` for `Y`. -/
theorem klrwHom_le_span_standardMorph_sup {numRed : ℕ} {P : KLRWStructure Γ numRed}
    {Y : KLRWObject P} {θ : KLRWParams S Γ} (hY : Y.IsStandard) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) (Z : KLRWObject P) :
    klrwHom θ Y Z ≤ Submodule.span S
        ((fun σ => standardMorph θ Y (Z, σ)) '' {σ | (Z, σ) ∈ Y.standardIndexSet}) ⊔
      (standardIdeal θ Y).restrictScalars S := by
  refine (klrwHom_le_span_shuffleMorph_mul_farMorph_sup hY ht hu Z).trans
    (sup_le_sup_right (Submodule.span_mono ?_) _)
  rintro _ ⟨σ, hσ, h, rfl⟩
  exact ⟨σ, ⟨hσ, h⟩, rfl⟩

/-- **The moves of the strands with other labels.** Let the last strand of `Z` be black with
label `i`, and let the last block of `Y` have pairing `-1` with the simple coroot of `i`. Let `Y₂`
be in the far class of the state after the move of a free strand of `Y` with a label `j ≠ i`. Modulo
the ideal of the standard module of `Y₂`, this move sends a morphism from `Y` to `Z` to a
combination of the basis elements of the cuts of `Z` for `Y₂`. If there is such a cut, the last
block of `Y₂` has pairing `-1` as well. -/
theorem mul_pushRightMorph_mul_farMorph_mem_span_standardMorph_sup {θ : KLRWParams S Γ}
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (hY : Y.IsBlockMinuscule)
    (hℓ : ℓ.val + 1 = P.numStrands) (hw : P.weight = 0) (ha : (Y.strandSeq a).color = .red)
    (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black) (hi : Z.strandSeq ℓ = .black i)
    (h2 : Y.blockPairing 2 i = -1) (hq : Y.IsRightFree j q) (haq : a < q) (hij : j ≠ i)
    (hY₂ : (Y.pullLeft a q).IsFarReachable Y₂) {x : KLRWAlg θ P} (hx : x ∈ klrwHom θ Y Z) :
    x * (pushRightMorph θ Y a q * farMorph θ (Y.pullLeft a q) Y₂) ∈ Submodule.span S
          ((fun σ => standardMorph θ Y₂ (Z, σ)) '' {σ | (Z, σ) ∈ Y₂.standardIndexSet}) ⊔
        (standardIdeal θ Y₂).restrictScalars S ∧
      ∀ σ, (Z, σ) ∈ Y₂.standardIndexSet → Y₂.blockPairing 2 i = -1 := by
  have hmin := hY₂.symm.isBlockMinuscule (hY.pullLeft hw ha hblack hq haq)
  exact ⟨klrwHom_le_span_standardMorph_sup hmin.isStandard ht hu Z (mul_mem_klrwHom
      (mul_mem_klrwHom (farMorph_mem_klrwHom θ _ _) (pushRightMorph_mem_klrwHom θ _ _ _)) hx),
    fun _ => hY.blockPairing_two_eq_neg_one_of_pullLeft hℓ hw ha hblack hi h2 hq haq hij hY₂⟩

/-! ### From pairing `1` to pairing `-1` -/

/-- **From pairing `1` to pairing `-1`.** Let the last strand of `Z` be black with label `i`, let
the last block of `Y` have pairing `1` with the simple coroot of `i`, and let `(Z, π)` be a cut for
`Y`. Put `σ = (cyclePerm (π ℓ) ℓ)⁻¹ * π`, and let `U` be the source of `σ`. Then `U` has pairing
`-1`, its last red strand is at `π ℓ`, and `(Z, σ)` is a cut for `U`. The free position of `U` with
the label `i` is `ℓ`, and the move of the strand at `ℓ` leads back to the far class of `Y` and
to `π`. -/
theorem KLRWObject.IsBlockMinuscule.exists_cut_of_blockPairing_two_eq_one
    (hY : Y.IsBlockMinuscule) (hℓ : ℓ.val + 1 = P.numStrands) (hw : P.weight = 0)
    (ha : (Y.strandSeq a).color = .red) (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black)
    (hi : Z.strandSeq ℓ = .black i) (h2 : Y.blockPairing 2 i = 1)
    (h : (Z, π) ∈ Y.standardIndexSet) :
    ∃ U σ, σ = (cyclePerm (π ℓ).val ℓ.val)⁻¹ * π ∧ U = shuffleSource Z σ ∧
      U.IsBlockMinuscule ∧ U.blockPairing 2 i = -1 ∧
      (U.strandSeq (π ℓ)).color = .red ∧ (∀ p, π ℓ < p → (U.strandSeq p).color = .black) ∧
      (π ℓ).val + 1 = a.val ∧ π ℓ < ℓ ∧ (Z, σ) ∈ U.standardIndexSet ∧ σ ℓ = ℓ ∧
      U.IsRightFree i ℓ ∧ U.pullLeft (π ℓ) ℓ = shuffleSource Z π ∧
      (U.pullLeft (π ℓ) ℓ).IsFarReachable Y ∧ π = cyclePerm (π ℓ).val ℓ.val * σ := by
  have hπ := val_apply_last_add_one_of_blockPairing_two hℓ hY.1 hY.2 ha hblack h hi h2
  have hZ : (Z.strandSeq ℓ).color = .black := by rw [hi, StrandData.color_black]
  have hred := color_shuffleSource_cyclePerm_inv_mul_eq_red hℓ h hZ hπ.symm ha
  have hbl := fun p =>
    color_shuffleSource_cyclePerm_inv_mul_eq_black (p := p) hℓ h hZ hπ.symm hblack
  have hcut := cyclePerm_inv_mul_mem_standardIndexSet hℓ h hZ
  have hσ := cyclePerm_inv_mul_apply_last hℓ π
  have hfree := isRightFree_shuffleSource_last hℓ hcut hσ hi
  have hpull := pullLeft_shuffleSource_cyclePerm_inv_mul hℓ Z π
  have hlt : π ℓ < ℓ := Fin.lt_def.2 (by omega)
  have hmin := IsBlockMinuscule.of_pullLeft_last hw hℓ hfree.1 hred hbl hlt
    (hpull ▸ h.2.isBlockMinuscule hY)
  exact ⟨_, _, rfl, rfl, hmin, blockPairing_two_eq_neg_one_of_apply_last_eq hℓ hmin.2 hcut hi hσ,
    hred, hbl, hπ, hlt, hcut, hσ, hfree, hpull, hpull ▸ h.2, (mul_inv_cancel_left _ _).symm⟩

/-! ### The map of the cuts is injective -/

/-- The permutation `cyclePerm a ℓ * σ` determines `a` and `σ` if `σ` fixes `ℓ`. -/
lemma eq_and_eq_of_cyclePerm_mul_eq {n : ℕ} {ℓ a a₁ : Fin n} {σ σ₁ : Equiv.Perm (Fin n)}
    (haℓ : a ≤ ℓ) (haℓ₁ : a₁ ≤ ℓ) (hσ : σ ℓ = ℓ) (hσ₁ : σ₁ ℓ = ℓ)
    (h : cyclePerm a.val ℓ.val * σ = cyclePerm a₁.val ℓ.val * σ₁) : a = a₁ ∧ σ = σ₁ := by
  have haa : a = a₁ := by
    simpa [hσ, hσ₁, cyclePerm_apply_right, haℓ, haℓ₁] using Equiv.congr_fun h ℓ
  subst haa
  exact ⟨rfl, mul_left_cancel h⟩

/-- **The map of the cuts is injective.** Let the last strand of `Z` be black with label `i`, and
let the last blocks of `Y` and `Y₁` have pairing `-1` with the simple coroot of `i`. If two cuts
`(Z, σ)` for `Y` and `(Z, σ₁)` for `Y₁` give the same permutation after the move, they are equal,
and `Y` and `Y₁` are in one far class. The positions `a` and `a₁` are arbitrary. -/
theorem KLRWObject.IsBlockMinuscule.eq_and_isFarReachable_of_cyclePerm_mul_eq
    (hY : Y.IsBlockMinuscule) (hY₁ : Y₁.IsBlockMinuscule) (hℓ : ℓ.val + 1 = P.numStrands)
    (hw : P.weight = 0) (hi : Z.strandSeq ℓ = .black i) (h2 : Y.blockPairing 2 i = -1)
    (h2₁ : Y₁.blockPairing 2 i = -1) (h : (Z, σ) ∈ Y.standardIndexSet)
    (h₁ : (Z, σ₁) ∈ Y₁.standardIndexSet)
    (heq : cyclePerm a.val ℓ.val * σ = cyclePerm a₁.val ℓ.val * σ₁) :
    a = a₁ ∧ σ = σ₁ ∧ Y.IsFarReachable Y₁ := by
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_cyclePerm_mul_eq (by omega) (by omega)
    (apply_last_eq_of_blockPairing_two hℓ hw hY.1 hY.2 h hi h2)
    (apply_last_eq_of_blockPairing_two hℓ hw hY₁.1 hY₁.2 h₁ hi h2₁) heq
  exact ⟨rfl, rfl, isFarReachable_of_mem_standardIndexSet h h₁⟩

end TwoBlocks

/-! ## The ideal of the violated idempotent -/

section Violated

variable {numRed : ℕ} {P : KLRWStructure Γ numRed} {θ : KLRWParams S Γ}
variable {X Y : KLRWObject P} {ℓ : Fin P.numStrands}

/-- If the last strand of `Y` is black, the idempotent of `Y` lies in the ideal of the violated
idempotent. -/
theorem idemMorph_mem_span_violatedIdem_of_color_last_eq_black (hℓ : ℓ.val + 1 = P.numStrands)
    (hY : (Y.strandSeq ℓ).color = .black) :
    idemMorph θ Y ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  refine idemMorph_mem_span_violatedIdem_of_isViolated (.inl (by_contra fun h => ?_))
  exact absurd (hY.symm.trans (not_isRightViolated_iff.1 h ℓ hℓ)) (by decide)

variable [DecidableRel Γ.Adj]

/-- For a minuscule state `X`, the ideal of the standard module lies in the ideal of the violated
idempotent: the crossings of the exits lead to states whose idempotents lie in this ideal. -/
theorem KLRWObject.IsMinuscule.standardIdeal_le_span_violatedIdem (hX : X.IsMinuscule)
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    standardIdeal θ X ≤ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨e, -, rfl⟩
  rw [SetLike.mem_coe, TwoSidedIdeal.mem_asIdeal,
    ← idemMorph_mul_of_mem _ (e.comorph_mem_klrwHom θ)]
  exact TwoSidedIdeal.mul_mem_right _ _ _ ((e.isFarReachable.isMinuscule
    hX).idemMorph_afterCross_mem_span_violatedIdem hr ht hu e.not_isFarCross e.not_bothRed)

/-- If the blocks of `X` are minuscule words, there are at most two red strands and the last strand
is red, then `X` is minuscule. -/
theorem KLRWObject.IsBlockMinuscule.isMinuscule_of_color_last_eq_red (hX : X.IsBlockMinuscule)
    (hn : numRed ≤ 2) (hℓ : ℓ.val + 1 = P.numStrands) (hred : (X.strandSeq ℓ).color = .red) :
    X.IsMinuscule :=
  hX.isMinuscule_of_not_isRightViolated hn (not_isRightViolated_iff.2 fun p hp => by
    rwa [show p = ℓ by omega])

/-- **The standard ideal of a state with a red last strand.** If the blocks of `X` are minuscule
words, there are at most two red strands and the last strand is red, then the ideal of the standard
module of `X` lies in the ideal of the violated idempotent. -/
theorem KLRWObject.IsBlockMinuscule.standardIdeal_le_span_violatedIdem (hX : X.IsBlockMinuscule)
    (hn : numRed ≤ 2) (hℓ : ℓ.val + 1 = P.numStrands) (hred : (X.strandSeq ℓ).color = .red)
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    standardIdeal θ X ≤ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal :=
  (hX.isMinuscule_of_color_last_eq_red hn hℓ hred).standardIdeal_le_span_violatedIdem hr ht hu

end Violated

end KLRW
