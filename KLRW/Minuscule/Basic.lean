/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.WordRelations
public import KLRW.ViolatedIdempotents

/-! # Minuscule states and far crossings

An object of a KLRW structure is a sequence of strands. Reading it from the left, every strand
changes a weight: the red strand `m` adds its label `λₘ`, and a black strand with label `i`
subtracts the simple root `αᵢ`. This file defines the pairing of this weight with the simple
coroots, and the objects in which every black strand subtracts a simple root that has pairing `1`
with the weight to its left: the *minuscule* states. For a minuscule dominant weight `λ` these
are the states `λ, i₁, …, iₗ, λ'` for which `s_{iₗ} ⋯ s_{i₁}` is a reduced word that takes `λ`
to the weight `λ - α_{i₁} - ⋯ - α_{iₗ}` of its orbit. No root system is used: the definitions are
stated for every simple graph and all labels of the red strands.

## Main definitions

* `KLRW.StrandData.pairing P j d`: the pairing `⟨αⱼ^∨, μ⟩` with the weight `μ` that the strand
  `d` adds.
* `KLRW.KLRWObject.pairingBefore M p j`: the pairing `⟨αⱼ^∨, μ⟩` with the weight `μ` of the
  strands of `M` to the left of the position `p`.
* `KLRW.KLRWObject.IsMinusculeBefore M p`: the strands strictly between the first strand and the
  position `p` are black, with pairing `1`.
* `KLRW.KLRWObject.IsMinuscule M`: the first and the last strand of `M` are its red strands, and
  every black strand has pairing `1`.
* `KLRW.KLRWObject.IsFarCross M k`: the crossing `k` of `M` crosses two black strands with
  distinct labels that are not adjacent. Such a crossing is invertible: its square is the
  identity (`KLRW.wordMorph_bigon_far`).
* `KLRW.KLRWObject.IsFarWord M w`: every crossing of the word `w`, applied to `M`, is far.

## Main statements

* `KLRW.KLRWObject.pairingBefore_adjRight`: the pairing one position further to the right.
* `KLRW.KLRWObject.pairingBefore_afterCross_of_ne`,
  `KLRW.KLRWObject.pairingBefore_afterCross_adjRight`: the pairings after a crossing.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-! ## The pairing with a simple coroot -/

section Pairing

variable [DecidableRel Γ.Adj]

variable (P) in
/-- The pairing `⟨αⱼ^∨, μ⟩` of the simple coroot of `j` with the weight `μ` that a strand adds to
the weight of the strands to its left: `μ = -αᵢ` for a black strand with label `i`, and `μ = λₘ`
for the red strand `m`. -/
def StrandData.pairing (j : V) : StrandData V numRed → ℤ
  | .black i => -Γ.cartanMatrix i j
  | .red m => (P.redStrands m j : ℕ)

section StrandPairing

omit [Fintype V]

@[simp] lemma StrandData.pairing_red (j : V) (m : Fin numRed) :
    (StrandData.red m).pairing P j = (P.redStrands m j : ℕ) := rfl

/-- The pairing of a black strand: `-2` for the same label, `1` for an adjacent label and `0`
otherwise. -/
lemma StrandData.pairing_black (i j : V) :
    (StrandData.black i : StrandData V numRed).pairing P j =
      if i = j then -2 else if Γ.Adj i j then 1 else 0 := by
  rw [StrandData.pairing, Γ.cartanMatrix_apply]
  split_ifs <;> rfl

@[simp] lemma StrandData.pairing_black_self (i : V) :
    (StrandData.black i : StrandData V numRed).pairing P i = -2 := by
  simp [StrandData.pairing_black]

lemma StrandData.pairing_black_of_adj {i j : V} (h : Γ.Adj i j) :
    (StrandData.black i : StrandData V numRed).pairing P j = 1 := by
  simp [StrandData.pairing_black, h.ne, h]

lemma StrandData.pairing_black_of_far {i j : V} (hij : i ≠ j) (hadj : ¬ Γ.Adj i j) :
    (StrandData.black i : StrandData V numRed).pairing P j = 0 := by
  simp [StrandData.pairing_black, hij, hadj]

/-- The pairing with the weight of a red strand is not negative. -/
lemma StrandData.pairing_nonneg_of_color_eq_red {d : StrandData V numRed} (h : d.color = .red)
    (j : V) : 0 ≤ d.pairing P j := by
  rw [d.eq_red_redIndex h, StrandData.pairing_red]
  exact Int.natCast_nonneg _

end StrandPairing

namespace KLRWObject

variable (M : KLRWObject P)

/-- The pairing `⟨αⱼ^∨, μ⟩` of the simple coroot of `j` with the weight `μ` of the strands of `M`
to the left of the position `p`: the sum of the labels of the red strands minus the sum of the
simple roots of the black strands. -/
def pairingBefore (p : Fin P.numStrands) (j : V) : ℤ :=
  ∑ q ∈ Finset.Iio p, (M.strandSeq q).pairing P j

/-- There is no strand to the left of the first position. -/
lemma pairingBefore_of_val_eq_zero {p : Fin P.numStrands} (hp : p.val = 0) (j : V) :
    M.pairingBefore p j = 0 := by
  rw [pairingBefore, Finset.sum_eq_zero]
  intro q hq
  exact absurd (Finset.mem_Iio.1 hq) (by rw [Fin.lt_def]; omega)

omit [DecidableEq V] [DecidableRel Γ.Adj] in
/-- The positions to the left of the right strand of a crossing are those to the left of its left
strand, and its left strand. -/
lemma Iio_adjRight (k : Fin (P.numStrands - 1)) :
    Finset.Iio (adjRight k) = insert (adjLeft k) (Finset.Iio (adjLeft k)) := by
  ext q
  simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, val_adjLeft,
    val_adjRight]
  omega

/-- The pairing at the right strand of a crossing is the pairing at its left strand plus the
pairing of the left strand. -/
lemma pairingBefore_adjRight (k : Fin (P.numStrands - 1)) (j : V) :
    M.pairingBefore (adjRight k) j =
      M.pairingBefore (adjLeft k) j + (M.strandSeq (adjLeft k)).pairing P j := by
  rw [pairingBefore, pairingBefore, Iio_adjRight,
    Finset.sum_insert (by simp), add_comm]

/-- The pairing at the second position is the pairing of the first strand. -/
lemma pairingBefore_adjRight_of_val_eq_zero {k : Fin (P.numStrands - 1)} (hk : k.val = 0)
    (j : V) : M.pairingBefore (adjRight k) j = (M.strandSeq (adjLeft k)).pairing P j := by
  rw [pairingBefore_adjRight, M.pairingBefore_of_val_eq_zero (p := adjLeft k) hk, zero_add]

omit [DecidableEq V] [DecidableRel Γ.Adj] in
/-- A crossing permutes the positions to the left of `p`, unless `p` is its right strand. -/
lemma image_adjSwap_Iio {k : Fin (P.numStrands - 1)} {p : Fin P.numStrands}
    (hp : p ≠ adjRight k) : (Finset.Iio p).image (adjSwap k) = Finset.Iio p := by
  have hp' : p.val ≠ k.val + 1 := fun h => hp (Fin.ext h)
  refine Finset.eq_of_subset_of_card_le (fun q hq => ?_)
    (Finset.card_image_of_injective _ (adjSwap k).injective).ge
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
  rw [Finset.mem_Iio, Fin.lt_def] at hq' ⊢
  rw [adjSwap_val]
  split_ifs <;> omega

/-- A crossing does not change the pairing at a position other than its right strand. -/
lemma pairingBefore_afterCross_of_ne {k : Fin (P.numStrands - 1)} {p : Fin P.numStrands}
    (hp : p ≠ adjRight k) (j : V) : (M.afterCross k).pairingBefore p j = M.pairingBefore p j := by
  by_cases hred : M.BothRed k
  · rw [M.afterCross_of_bothRed hred]
  · rw [pairingBefore, pairingBefore, M.afterCross_strandSeq hred]
    conv_rhs => rw [← image_adjSwap_Iio hp,
      Finset.sum_image fun _ _ _ _ h => (adjSwap k).injective h]
    rfl

/-- After a crossing of two strands that are not both red, the pairing at the right strand is
the pairing at the left strand before the crossing plus the pairing of the strand that was on the
right. -/
lemma pairingBefore_afterCross_adjRight {k : Fin (P.numStrands - 1)} (hred : ¬ M.BothRed k)
    (j : V) : (M.afterCross k).pairingBefore (adjRight k) j =
      M.pairingBefore (adjLeft k) j + (M.strandSeq (adjRight k)).pairing P j := by
  rw [pairingBefore_adjRight,
    M.pairingBefore_afterCross_of_ne (adjLeft_ne_adjRight k) j, M.afterCross_strandSeq hred,
    Function.comp_apply, adjSwap_adjLeft]

/-- The strands strictly between the first strand of `M` and the position `p` are black, and
each of them subtracts a simple root that has pairing `1` with the weight to its left. Nothing is
asked of the first strand: if it is black, then `M` is violated. -/
def IsMinusculeBefore (p : Fin P.numStrands) : Prop :=
  ∀ q < p, 0 < q.val → ∃ i, M.strandSeq q = .black i ∧ M.pairingBefore q i = 1

/-- A *minuscule* state: the first and the last strand are the red strands, and every black
strand subtracts a simple root that has pairing `1` with the weight to its left. If the first
red strand has the label `λ` and the black strands have the labels `i₁, …, iₗ`, this says that
`s_{iₗ} ⋯ s_{i₁}` is a `λ`-minuscule word in the sense of Stembridge. -/
structure IsMinuscule : Prop where
  /-- The red strands are the first and the last strand. -/
  color_eq_red_iff : ∀ p : Fin P.numStrands,
    (M.strandSeq p).color = .red ↔ p.val = 0 ∨ p.val + 1 = P.numStrands
  /-- Every black strand has pairing `1` with the weight to its left. -/
  pairingBefore_eq_one : ∀ (p : Fin P.numStrands) (i : V),
    M.strandSeq p = .black i → M.pairingBefore p i = 1

variable {M}

/-- A minuscule state is minuscule before every position. -/
lemma IsMinuscule.isMinusculeBefore (hM : M.IsMinuscule) (p : Fin P.numStrands) :
    M.IsMinusculeBefore p := by
  intro q hq hq0
  have hblack : (M.strandSeq q).color ≠ .red := fun h => by
    rcases (hM.color_eq_red_iff q).1 h with h0 | h1
    · omega
    · exact absurd hq (by rw [Fin.lt_def]; omega)
  rcases hs : M.strandSeq q with i | m
  · exact ⟨i, rfl, hM.pairingBefore_eq_one q i hs⟩
  · exact absurd (by rw [hs]; rfl) hblack

/-- A state that is minuscule before `p` is minuscule before every position to the left. -/
lemma IsMinusculeBefore.of_le {p q : Fin P.numStrands} (hM : M.IsMinusculeBefore p)
    (hqp : q ≤ p) : M.IsMinusculeBefore q :=
  fun s hs hs0 => hM s (hs.trans_le hqp) hs0

/-- A minuscule state is not violated. -/
lemma IsMinuscule.not_isViolated (hM : M.IsMinuscule) : ¬ IsViolated M := by
  rintro (⟨h, hb⟩ | ⟨h, hb⟩)
  · rw [(hM.color_eq_red_iff _).2 (Or.inr (by simp only; omega))] at hb
    exact absurd hb (by decide)
  · rw [(hM.color_eq_red_iff _).2 (Or.inl rfl)] at hb
    exact absurd hb (by decide)

end KLRWObject

end Pairing

/-! ## Far crossings -/

namespace KLRWObject

variable (M : KLRWObject P)

/-- The crossing `k` of `M` is *far*: it crosses two black strands with distinct labels that are
not adjacent. In the KLRW algebra the square of such a crossing is the identity, dots slide
through it, and it satisfies the braid relation without correction. -/
def IsFarCross (k : Fin (P.numStrands - 1)) : Prop :=
  ∃ i j, M.AtCross k (.black i) (.black j) ∧ i ≠ j ∧ ¬ Γ.Adj i j

/-- Every crossing of the word `w`, applied to `N` from the right to the left, is far. -/
def IsFarWord (N : KLRWObject P) : List (Fin (P.numStrands - 1)) → Prop
  | [] => True
  | k :: w => IsFarWord N w ∧ (strandGenSeqEnd N (w.map .cross)).IsFarCross k

@[simp] lemma isFarWord_nil : M.IsFarWord [] := trivial

@[simp] lemma isFarWord_cons (k : Fin (P.numStrands - 1)) (w : List (Fin (P.numStrands - 1))) :
    M.IsFarWord (k :: w) ↔
      M.IsFarWord w ∧ (strandGenSeqEnd M (w.map .cross)).IsFarCross k :=
  Iff.rfl

variable {M}

/-- A far crossing does not cross two red strands. -/
lemma IsFarCross.not_bothRed {k : Fin (P.numStrands - 1)} (h : M.IsFarCross k) :
    ¬ M.BothRed k := by
  obtain ⟨i, j, hij, -⟩ := h
  simp [BothRed, hij.1]

/-- A far crossing does not cross two black strands with the same label. -/
lemma IsFarCross.not_sameBlack {k : Fin (P.numStrands - 1)} (h : M.IsFarCross k) (i : V) :
    ¬ M.SameBlack k i := by
  obtain ⟨i', j', hij, hne, -⟩ := h
  rintro ⟨h₁, h₂⟩
  exact hne (StrandData.black.inj (hij.1.symm.trans h₁) |>.trans
    (StrandData.black.inj (hij.2.symm.trans h₂)).symm)

/-- After a far crossing, the same crossing is far. -/
lemma IsFarCross.afterCross {k : Fin (P.numStrands - 1)} (h : M.IsFarCross k) :
    (M.afterCross k).IsFarCross k := by
  obtain ⟨i, j, hij, hne, hadj⟩ := h
  have hred : ¬ M.BothRed k := by simp [BothRed, hij.1]
  refine ⟨j, i, ⟨?_, ?_⟩, hne.symm, fun h => hadj h.symm⟩
  · rw [M.afterCross_strandSeq hred, Function.comp_apply, adjSwap_adjLeft, hij.2]
  · rw [M.afterCross_strandSeq hred, Function.comp_apply, adjSwap_adjRight, hij.1]

end KLRWObject

end KLRW
