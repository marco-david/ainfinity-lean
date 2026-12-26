/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.BigOperators
public import KLRW.Standard.MoveBasis
public import KLRW.Standard.MoveTerm
public import KLRW.Standard.TwoStrands

/-! # The square of the differential of the complex of standard modules

Consider a structure with two red strands and weight zero, and states whose blocks are minuscule
words (`KLRW.KLRWObject.IsBlockMinuscule`). The element `KLRW.moveElt θ Y Y₁` gives the component of
the differential from the standard module of `Y` to the one of `Y₁`. This file proves that the
square of the differential is zero: the sum of the products `moveElt θ Y Y₁ * moveElt θ Y₁ Y₂`, over
one state `Y₁` of each far class, lies in the left ideal of the standard module of `Y₂`.

## Main statements

* `KLRW.mem_standardIdeal_of_isRightFree`: if a strand of `Y` with the label `i` can move to the
  right end by far crossings, and the last block of `Y₂` does not have pairing `1` or `-1` with `i`,
  every morphism from `Y₂` to `Y` lies in the ideal of `Y₂`.
* `KLRW.pushRightMorph_mul_pushRightMorph_mul_farMorph_mem_standardIdeal`: two moves with labels
  that are equal or adjacent give an element of the ideal.
* `KLRW.pushRightMorph_mul_moveTerm_comm`: two moves with labels that are far from each other agree
  in the two orders.
* `KLRW.sum_moveElt_mul_moveElt_mem_standardIdeal`,
  `KLRW.sum_farRep_moveElt_mul_moveElt_mem_standardIdeal`: the square of the differential.

## Proof

By naturality, the sum over `Y₁` of the products of the terms of the labels `i` and `j` is the
composite of two moves: the strand `i` of `Y`, then the strand `j` of `Y.pullLeft a q`. If `i` and
`j` are equal or adjacent, it lies in the ideal, because a state of the far class of `Y` whose last
strand has the label `i` has no cut for `Y₂`. If `i` and `j` are far, the pairs `(i, j)` and
`(j, i)` give the same diagram with opposite signs.
-/

@[expose] public section

namespace KLRW

open KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]

/-! ## Two moves with labels that are not far -/

section NotFar

variable [DecidableRel Γ.Adj] {P : KLRWStructure Γ 2} {θ : KLRWParams S Γ}
variable {W Y Y₂ : KLRWObject P} {i j : V} {a a' q q' ℓ : Fin P.numStrands}

/-- If a strand of `Y` with the label `i` is far from all strands to its right, and the last block
of `Y₂` has a pairing other than `1` and `-1` with the simple coroot of `i`, every morphism from
`Y₂` to `Y` lies in the ideal of `Y₂`. -/
theorem mem_standardIdeal_of_isRightFree (hY₂ : Y₂.IsBlockMinuscule) (hw : P.weight = 0)
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (hq : Y.IsRightFree i q)
    (h1 : Y₂.blockPairing 2 i ≠ 1) (h2 : Y₂.blockPairing 2 i ≠ -1) {x : KLRWAlg θ P}
    (hx : x ∈ klrwHom θ Y₂ Y) : x ∈ standardIdeal θ Y₂ := by
  obtain ⟨ℓ, hℓ⟩ := Y.exists_val_add_one_eq two_pos
  obtain ⟨W, hWY, hW⟩ := hq.exists_isFarReachable_last hℓ
  rw [← idemMorph_mul_of_mem x hx, ← farMorph_mul_farMorph_symm θ hWY.symm, mul_assoc]
  exact Ideal.mul_mem_left _ _ (klrwHom_le_standardIdeal_of_blockPairing_two_ne hY₂ hw ht hu hℓ hW
    h1 h2 (mul_mem_klrwHom hx (farMorph_mem_klrwHom θ W Y)))

/-- **Two moves with labels that are not far.** Let the blocks of `Y` be minuscule words. Move a
strand with the label `i` out of the last block, and then a strand with the label `j`, where `j = i`
or `i` and `j` are adjacent. The diagram of the two moves, after a far morphism from `Y₂`, lies in
the ideal of `Y₂`. -/
theorem pushRightMorph_mul_pushRightMorph_mul_farMorph_mem_standardIdeal
    (hY : Y.IsBlockMinuscule) (hw : P.weight = 0) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) (ha : Y.IsLastRed a) (haq : a < q) (hq : Y.IsRightFree i q)
    (ha' : a'.val = a.val + 1) (haq' : a' < q') (hq' : (Y.pullLeft a q).IsRightFree j q')
    (hij : j = i ∨ Γ.Adj i j) (Y₂ : KLRWObject P) :
    pushRightMorph θ Y a q * (pushRightMorph θ (Y.pullLeft a q) a' q' *
      farMorph θ ((Y.pullLeft a q).pullLeft a' q') Y₂) ∈ standardIdeal θ Y₂ := by
  by_cases h : ((Y.pullLeft a q).pullLeft a' q').IsFarReachable Y₂
  swap
  · rw [farMorph_of_not_isFarReachable θ h, mul_zero, mul_zero]
    exact zero_mem _
  have ha₁ := ha.pullLeft haq ha'
  have hY₂ := h.symm.isBlockMinuscule
    ((hY.pullLeft hw ha.1 ha.2 hq haq).pullLeft hw ha₁.1 ha₁.2 hq' haq')
  have hne := hY.blockPairing_two_pullLeft_pullLeft_ne ha.1 ha.2 hq haq ha' hq'.1 haq' hij
  rw [h.blockPairing_eq] at hne
  exact mem_standardIdeal_of_isRightFree hY₂ hw ht hu hq hne.1 hne.2
    (mul_mem_klrwHom (mul_mem_klrwHom (farMorph_mem_klrwHom θ _ _)
      (pushRightMorph_mem_klrwHom θ _ _ _)) (pushRightMorph_mem_klrwHom θ _ _ _))

/-- Two moves with labels that are not far, for the term of the second label. -/
theorem pushRightMorph_mul_moveTerm_mem_standardIdeal (hY : Y.IsBlockMinuscule)
    (hw : P.weight = 0) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (ha : Y.IsLastRed a) (haq : a < q) (hq : Y.IsRightFree i q) (hij : j = i ∨ Γ.Adj i j)
    (Y₂ : KLRWObject P) :
    pushRightMorph θ Y a q * moveTerm θ (Y.pullLeft a q) j Y₂ ∈ standardIdeal θ Y₂ := by
  by_cases h : ∃ q', a.val + 1 < q'.val ∧ (Y.pullLeft a q).IsRightFree j q'
  · obtain ⟨q', haq', hq'⟩ := h
    rw [moveTerm_eq θ (ha.pullLeft_add_one haq) haq' hq']
    exact pushRightMorph_mul_pushRightMorph_mul_farMorph_mem_standardIdeal hY hw ht hu ha haq hq
      rfl haq' hq' hij Y₂
  · rw [moveTerm_eq_zero θ fun a' q' ha' haq' hq' => h ⟨q', ?_, hq'⟩, mul_zero]
    · exact zero_mem _
    · rwa [ha'.eq (ha.pullLeft_add_one haq)] at haq'

end NotFar

/-! ## Two moves with labels that are far -/

section Far

variable (θ : KLRWParams S Γ) {Y : KLRWObject P} {i j : V} {a p q : Fin P.numStrands}

/-- Two moves in the two orders, if the strand with the label `i` is to the left. -/
lemma pushRightMorph_mul_moveTerm_comm_of_lt (ha : Y.IsLastRed a) (hap : a < p)
    (hp : Y.IsRightFree i p) (hq : Y.IsRightFree j q) (hpq : p < q) (Y₂ : KLRWObject P) :
    pushRightMorph θ Y a p * moveTerm θ (Y.pullLeft a p) j Y₂ =
      pushRightMorph θ Y a q * moveTerm θ (Y.pullLeft a q) i Y₂ := by
  rw [moveTerm_eq θ (ha.pullLeft_add_one hap)
      (Fin.lt_def.2 (by dsimp only; omega)) (hp.pullLeft_of_lt hq hpq),
    moveTerm_eq θ (q := ⟨p.val + 1, by omega⟩) (ha.pullLeft_add_one (hap.trans hpq))
      (Fin.lt_def.2 (Nat.succ_lt_succ hap)) (hp.pullLeft_succ hap.le hpq rfl),
    ← mul_assoc, ← mul_assoc]
  exact pushRightMorph_mul_pushRightMorph_mul_farMorph_comm θ hp hq hap.le hpq Y₂

/-- **Two moves with labels that are far.** Let the last block of `Y` have two free positions, `p`
with the label `i` and `q` with the label `j ≠ i`. The diagrams that move the two strands out of the
last block, in the two orders, agree. -/
theorem pushRightMorph_mul_moveTerm_comm (ha : Y.IsLastRed a) (hap : a < p) (haq : a < q)
    (hp : Y.IsRightFree i p) (hq : Y.IsRightFree j q) (hij : i ≠ j) (Y₂ : KLRWObject P) :
    pushRightMorph θ Y a p * moveTerm θ (Y.pullLeft a p) j Y₂ =
      pushRightMorph θ Y a q * moveTerm θ (Y.pullLeft a q) i Y₂ := by
  obtain h | rfl | h := lt_trichotomy p q
  · exact pushRightMorph_mul_moveTerm_comm_of_lt θ ha hap hp hq h Y₂
  · exact absurd (StrandData.black.inj (hp.1.symm.trans hq.1)) hij
  · exact (pushRightMorph_mul_moveTerm_comm_of_lt θ ha haq hq hp h Y₂).symm

/-- The term of the label `j` after the move of a strand with a far label `i` is zero if the last
block of `Y` has no free position with the label `j`. -/
lemma moveTerm_pullLeft_eq_zero (ha : Y.IsLastRed a) (haq : a < q) (hq : Y.IsRightFree i q)
    (hij : i ≠ j) (hadj : ¬ Γ.Adj i j)
    (hj : ∀ a q, Y.IsLastRed a → a < q → ¬ Y.IsRightFree j q) (Y₂ : KLRWObject P) :
    moveTerm θ (Y.pullLeft a q) j Y₂ = 0 := by
  refine moveTerm_eq_zero θ (fun a' q' ha' haq' hq' => ?_) Y₂
  have h := congrArg Fin.val (ha'.eq (ha.pullLeft_add_one haq))
  obtain ⟨p, hap, hp⟩ := hq.exists_isRightFree_of_pullLeft haq h haq' hq' hij hadj
  exact hj a p ha hap hp

end Far

/-! ## The square of the differential -/

section Square

variable (θ : KLRWParams S Γ) {Y : KLRWObject P} {i j : V} {a q : Fin P.numStrands}
variable {s : Finset (KLRWObject P)}

/-- **The sum over the far classes.** Let `s` contain exactly one state of the far class of
`Y.pullLeft a q`, where `q` is the free position with the label `i`, and let the family `f` be
natural for the far morphisms. Then the sum over `s` of the products `moveTerm θ Y i Y₁ * f Y₁` is
the diagram of the move times `f (Y.pullLeft a q)`. -/
lemma sum_moveTerm_mul (ha : Y.IsLastRed a) (haq : a < q) (hq : Y.IsRightFree i q)
    (hs : ∃! Y₁, Y₁ ∈ s ∧ Y₁.IsFarReachable (Y.pullLeft a q)) {f : KLRWObject P → KLRWAlg θ P}
    (hf : ∀ {W Z : KLRWObject P}, W.IsFarReachable Z → farMorph θ W Z * f Z = f W) :
    ∑ Y₁ ∈ s, moveTerm θ Y i Y₁ * f Y₁ = pushRightMorph θ Y a q * f (Y.pullLeft a q) := by
  obtain ⟨Y₁, ⟨hY₁, h⟩, huniq⟩ := hs
  rw [Finset.sum_eq_single_of_mem Y₁ hY₁ fun Z hZ hne => ?_, moveTerm_eq θ ha haq hq, mul_assoc,
    hf h.symm]
  rw [moveTerm_eq_zero_of_not_isFarReachable θ ha haq hq fun h' => hne (huniq Z ⟨hZ, h'.symm⟩),
    zero_mul]

variable [LinearOrder V]

/-- The part of the square of the differential for two labels, the label `i` first. -/
lemma sum_moveTerm_mul_moveTerm (ha : Y.IsLastRed a) (haq : a < q) (hq : Y.IsRightFree i q)
    (hs : ∃! Y₁, Y₁ ∈ s ∧ Y₁.IsFarReachable (Y.pullLeft a q)) (j : V) (Y₂ : KLRWObject P) :
    ∑ Y₁ ∈ s, (Y.moveSign i • moveTerm θ Y i Y₁) * (Y₁.moveSign j • moveTerm θ Y₁ j Y₂) =
      (Y.moveSign i * (Y.pullLeft a q).moveSign j) •
        (pushRightMorph θ Y a q * moveTerm θ (Y.pullLeft a q) j Y₂) := by
  simp only [smul_mul_assoc]
  rw [← Finset.smul_sum, sum_moveTerm_mul θ ha haq hq hs fun h =>
    farMorph_mul_moveSign_smul_moveTerm θ h j Y₂, mul_smul_comm, smul_smul]

/-- The part of the square for two far labels is zero if the last block of `Y` has no free position
with the second label. -/
lemma sum_moveTerm_mul_moveTerm_eq_zero
    (hs : ∀ a q, Y.IsLastRed a → a < q → Y.IsRightFree i q →
      ∃! Y₁, Y₁ ∈ s ∧ Y₁.IsFarReachable (Y.pullLeft a q))
    (hij : i ≠ j) (hadj : ¬ Γ.Adj i j)
    (hj : ∀ a q, Y.IsLastRed a → a < q → ¬ Y.IsRightFree j q) (Y₂ : KLRWObject P) :
    ∑ Y₁ ∈ s, (Y.moveSign i • moveTerm θ Y i Y₁) * (Y₁.moveSign j • moveTerm θ Y₁ j Y₂) = 0 := by
  by_cases hi : ∃ a q, Y.IsLastRed a ∧ a < q ∧ Y.IsRightFree i q
  · obtain ⟨a, q, ha, haq, hq⟩ := hi
    rw [sum_moveTerm_mul_moveTerm θ ha haq hq (hs a q ha haq hq),
      moveTerm_pullLeft_eq_zero θ ha haq hq hij hadj hj, mul_zero, smul_zero]
  · refine Finset.sum_eq_zero fun Y₁ _ => ?_
    rw [moveTerm_eq_zero_of_not_exists θ hi, smul_zero, zero_mul]

/-- The parts of two far labels cancel if the last block of `Y` has no free position with the
second label: both are zero. -/
lemma sum_moveTerm_mul_moveTerm_add_eq_zero_of_not_exists
    (hs : ∀ a q, Y.IsLastRed a → a < q → Y.IsRightFree i q →
      ∃! Y₁, Y₁ ∈ s ∧ Y₁.IsFarReachable (Y.pullLeft a q))
    (hij : i ≠ j) (hadj : ¬ Γ.Adj i j)
    (hj : ¬ ∃ a q, Y.IsLastRed a ∧ a < q ∧ Y.IsRightFree j q) (Y₂ : KLRWObject P) :
    (∑ Y₁ ∈ s, (Y.moveSign i • moveTerm θ Y i Y₁) * (Y₁.moveSign j • moveTerm θ Y₁ j Y₂)) +
      ∑ Y₁ ∈ s, (Y.moveSign j • moveTerm θ Y j Y₁) * (Y₁.moveSign i • moveTerm θ Y₁ i Y₂) = 0 := by
  rw [sum_moveTerm_mul_moveTerm_eq_zero θ hs hij hadj
    fun a q ha haq hq => hj ⟨a, q, ha, haq, hq⟩, zero_add]
  exact Finset.sum_eq_zero fun Y₁ _ => by
    rw [moveTerm_eq_zero_of_not_exists θ hj, smul_zero, zero_mul]

/-- **The parts of two far labels cancel**: the pairs `(i, j)` and `(j, i)` give the same diagram
with opposite signs. -/
theorem sum_moveTerm_mul_moveTerm_add_eq_zero
    (hs : ∀ i a q, Y.IsLastRed a → a < q → Y.IsRightFree i q →
      ∃! Y₁, Y₁ ∈ s ∧ Y₁.IsFarReachable (Y.pullLeft a q))
    (hij : i ≠ j) (hadj : ¬ Γ.Adj i j) (Y₂ : KLRWObject P) :
    (∑ Y₁ ∈ s, (Y.moveSign i • moveTerm θ Y i Y₁) * (Y₁.moveSign j • moveTerm θ Y₁ j Y₂)) +
      ∑ Y₁ ∈ s, (Y.moveSign j • moveTerm θ Y j Y₁) * (Y₁.moveSign i • moveTerm θ Y₁ i Y₂) = 0 := by
  by_cases hi : ∃ a q, Y.IsLastRed a ∧ a < q ∧ Y.IsRightFree i q
  swap
  · rw [add_comm]
    exact sum_moveTerm_mul_moveTerm_add_eq_zero_of_not_exists θ (hs j) hij.symm
      (fun h => hadj h.symm) hi Y₂
  by_cases hj : ∃ a q, Y.IsLastRed a ∧ a < q ∧ Y.IsRightFree j q
  swap
  · exact sum_moveTerm_mul_moveTerm_add_eq_zero_of_not_exists θ (hs i) hij hadj hj Y₂
  obtain ⟨a, p, ha, hap, hp⟩ := hi
  obtain ⟨a', q, ha', haq, hq⟩ := hj
  obtain rfl := ha.eq ha'
  rw [sum_moveTerm_mul_moveTerm θ ha hap hp (hs i a p ha hap hp),
    sum_moveTerm_mul_moveTerm θ ha haq hq (hs j a q ha haq hq),
    pushRightMorph_mul_moveTerm_comm θ ha hap haq hp hq hij, ← add_smul,
    ha.moveSign_mul_moveSign hap haq hp.1 hq.1 hij, neg_add_cancel, zero_smul]

end Square

section SquareIdeal

variable [DecidableRel Γ.Adj] [LinearOrder V] {P : KLRWStructure Γ 2} {θ : KLRWParams S Γ}
variable {Y : KLRWObject P} {i j : V} {s : Finset (KLRWObject P)}

/-- The part of the square for two labels that are not far lies in the ideal. -/
theorem sum_moveTerm_mul_moveTerm_mem_standardIdeal (hY : Y.IsBlockMinuscule)
    (hw : P.weight = 0) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (hs : ∀ a q, Y.IsLastRed a → a < q → Y.IsRightFree i q →
      ∃! Y₁, Y₁ ∈ s ∧ Y₁.IsFarReachable (Y.pullLeft a q))
    (hij : j = i ∨ Γ.Adj i j) (Y₂ : KLRWObject P) :
    ∑ Y₁ ∈ s, (Y.moveSign i • moveTerm θ Y i Y₁) * (Y₁.moveSign j • moveTerm θ Y₁ j Y₂) ∈
      standardIdeal θ Y₂ := by
  by_cases hi : ∃ a q, Y.IsLastRed a ∧ a < q ∧ Y.IsRightFree i q
  · obtain ⟨a, q, ha, haq, hq⟩ := hi
    rw [sum_moveTerm_mul_moveTerm θ ha haq hq (hs a q ha haq hq)]
    exact zsmul_mem
      (pushRightMorph_mul_moveTerm_mem_standardIdeal hY hw ht hu ha haq hq hij Y₂) _
  · refine sum_mem fun Y₁ _ => ?_
    rw [moveTerm_eq_zero_of_not_exists θ hi, smul_zero, zero_mul]
    exact zero_mem _

/-- **The square of the differential is zero.** Let the blocks of `Y` be minuscule words, in a
structure with two red strands and weight zero, and let `s` be a finite set of states that contains
exactly one state of each far class of such states. Then the sum over `Y₁ ∈ s` of the products
of the elements of the differential from `Y` to `Y₁` and from `Y₁` to `Y₂` lies in the left ideal of
the standard module of `Y₂`. -/
theorem sum_moveElt_mul_moveElt_mem_standardIdeal (hY : Y.IsBlockMinuscule) (hw : P.weight = 0)
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (hs : ∀ Z : KLRWObject P, Z.IsBlockMinuscule → ∃! Y₁, Y₁ ∈ s ∧ Y₁.IsFarReachable Z)
    (Y₂ : KLRWObject P) :
    ∑ Y₁ ∈ s, moveElt θ Y Y₁ * moveElt θ Y₁ Y₂ ∈ standardIdeal θ Y₂ := by
  have hs' (i a q) (ha : Y.IsLastRed a) (haq : a < q) (hq : Y.IsRightFree i q) :=
    hs _ (hY.pullLeft hw ha.1 ha.2 hq haq)
  simp only [moveElt, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (s := s)]
  refine sum_sum_mem_of_add_swap_mem (N := (standardIdeal θ Y₂).toAddSubgroup)
    (fun i => sum_moveTerm_mul_moveTerm_mem_standardIdeal hY hw ht hu (hs' i) (.inl rfl) Y₂)
    fun i j => ?_
  by_cases hij : j = i ∨ Γ.Adj i j
  · exact add_mem (sum_moveTerm_mul_moveTerm_mem_standardIdeal hY hw ht hu (hs' i) hij Y₂)
      (sum_moveTerm_mul_moveTerm_mem_standardIdeal hY hw ht hu (hs' j)
        (hij.imp Eq.symm SimpleGraph.Adj.symm) Y₂)
  · rw [not_or] at hij
    rw [sum_moveTerm_mul_moveTerm_add_eq_zero θ hs' (Ne.symm hij.1) hij.2]
    exact zero_mem _

omit [LinearOrder V] in
/-- The far class of a state whose blocks are minuscule words contains exactly one chosen state, and
the blocks of the chosen state are minuscule words as well. -/
lemma KLRWObject.IsBlockMinuscule.existsUnique_farRep {numRed : ℕ} {P : KLRWStructure Γ numRed}
    {Z : KLRWObject P} (hZ : Z.IsBlockMinuscule) :
    ∃! Y : KLRWObject P, (Y.farRep = Y ∧ Y.IsBlockMinuscule) ∧ Y.IsFarReachable Z :=
  have h := Z.isFarReachable_farRep
  ⟨Z.farRep, ⟨⟨Z.farRep_farRep, h.isBlockMinuscule hZ⟩, h⟩,
    fun _ hY => hY.1.1.symm.trans hY.2.farRep_eq⟩

open Classical in
/-- **The square of the differential is zero**, for the sum over the chosen states of the far
classes of the states whose blocks are minuscule words. -/
theorem sum_farRep_moveElt_mul_moveElt_mem_standardIdeal (hY : Y.IsBlockMinuscule)
    (hw : P.weight = 0) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (Y₂ : KLRWObject P) :
    ∑ Y₁ : KLRWObject P with Y₁.farRep = Y₁ ∧ Y₁.IsBlockMinuscule,
      moveElt θ Y Y₁ * moveElt θ Y₁ Y₂ ∈ standardIdeal θ Y₂ := by
  exact sum_moveElt_mul_moveElt_mem_standardIdeal hY hw ht hu
    (fun Z hZ => by simpa using hZ.existsUnique_farRep) Y₂

end SquareIdeal

end KLRW
