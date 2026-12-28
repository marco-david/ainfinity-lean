/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.Crossing
public import KLRW.ViolatedIdempotents

/-! # Minuscule states and far crossings

An object of a KLRW structure is a sequence of strands. Reading it from the left, every strand
changes a weight: the red strand `m` adds its label `λₘ`, and a black strand with label `i`
subtracts the simple root `αᵢ`. This file defines the pairing of this weight with the simple
coroots, and the objects in which every black strand subtracts a simple root that has pairing `1`
with the weight to its left: the *minuscule* states. For a minuscule dominant weight `λ` these
are the states `λ, i₁, …, iₗ` and `λ, i₁, …, iₗ, λ'` for which `s_{iₗ} ⋯ s_{i₁}` is a reduced word
that takes `λ` to the weight `λ - α_{i₁} - ⋯ - α_{iₗ}` of its orbit. No root
system is used: the definitions are stated for every simple graph and all labels of the red strands.

## Main definitions

* `KLRW.StrandData.pairing P j d`: the pairing `⟨αⱼ^∨, μ⟩` with the weight `μ` that the strand
  `d` adds.
* `KLRW.KLRWObject.pairingBefore M p j`: the pairing `⟨αⱼ^∨, μ⟩` with the weight `μ` of the
  strands of `M` to the left of the position `p`.
* `KLRW.KLRWObject.IsMinusculeBefore M p`: the strands strictly between the first strand and the
  position `p` are black, with pairing `1`.
* `KLRW.KLRWObject.IsMinuscule M`: the first strand of `M` is red, a red strand is the first or the
  last strand, and every black strand has pairing `1`. So there are two shapes: one red strand on
  the left, or two red strands at the two ends.
* `KLRW.StrandData.IsFar Γ s t`: the strands `s` and `t` are black with distinct labels that are
  not adjacent.
* `KLRW.KLRWObject.IsFarCross M k`: the crossing `k` of `M` crosses two black strands with
  distinct labels that are not adjacent. Such a crossing is invertible: its square is the
  identity (`KLRW.wordMorph_bigon_far`).
* `KLRW.KLRWObject.IsFarWord M w`: every crossing of the word `w`, applied to `M`, is far.

## Main statements

* `KLRW.KLRWObject.pairingBefore_adjRight`: the pairing one position further to the right.
* `KLRW.KLRWObject.pairingBefore_afterCross_of_ne`,
  `KLRW.KLRWObject.pairingBefore_afterCross_adjRight`: the pairings after a crossing.
* `KLRW.KLRWObject.isMinuscule_iff_of_not_isRightViolated`: if the last strand is red, a state is
  minuscule if and only if its red strands are the first and the last strand and every black strand
  has pairing `1`.
* `KLRW.KLRWObject.isMinuscule_iff_of_numRed_eq_one`: if there is one red strand, a state is
  minuscule if and only if its first strand is red and every black strand has pairing `1`.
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
lemma _root_.KLRW.Iio_adjRight (k : Fin (P.numStrands - 1)) :
    Finset.Iio (adjRight k) = insert (adjLeft k) (Finset.Iio (adjLeft k)) := by
  ext q
  simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, val_adjLeft,
    val_adjRight]
  omega

@[deprecated (since := "2026-12-28")]
alias Iio_adjRight := KLRW.Iio_adjRight

/-- The pairing at the right strand of a crossing is the pairing at its left strand plus the
pairing of the left strand. -/
lemma pairingBefore_adjRight (k : Fin (P.numStrands - 1)) (j : V) :
    M.pairingBefore (adjRight k) j =
      M.pairingBefore (adjLeft k) j + (M.strandSeq (adjLeft k)).pairing P j := by
  rw [pairingBefore, pairingBefore, KLRW.Iio_adjRight,
    Finset.sum_insert (by simp), add_comm]

/-- The pairing at the second position is the pairing of the first strand. -/
lemma pairingBefore_adjRight_of_val_eq_zero {k : Fin (P.numStrands - 1)} (hk : k.val = 0)
    (j : V) : M.pairingBefore (adjRight k) j = (M.strandSeq (adjLeft k)).pairing P j := by
  rw [pairingBefore_adjRight, M.pairingBefore_of_val_eq_zero (p := adjLeft k) hk, zero_add]

omit [DecidableEq V] [DecidableRel Γ.Adj] in
/-- A crossing permutes the positions to the left of `p`, unless `p` is its right strand. -/
lemma _root_.KLRW.image_adjSwap_Iio {k : Fin (P.numStrands - 1)} {p : Fin P.numStrands}
    (hp : p ≠ adjRight k) : (Finset.Iio p).image (adjSwap k) = Finset.Iio p := by
  have hp' : p.val ≠ k.val + 1 := fun h => hp (Fin.ext h)
  refine Finset.eq_of_subset_of_card_le (fun q hq => ?_)
    (Finset.card_image_of_injective _ (adjSwap k).injective).ge
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
  rw [Finset.mem_Iio, Fin.lt_def] at hq' ⊢
  rw [adjSwap_val]
  split_ifs <;> omega

@[deprecated (since := "2026-12-28")]
alias image_adjSwap_Iio := KLRW.image_adjSwap_Iio

/-- A crossing does not change the pairing at a position other than its right strand. -/
lemma pairingBefore_afterCross_of_ne {k : Fin (P.numStrands - 1)} {p : Fin P.numStrands}
    (hp : p ≠ adjRight k) (j : V) : (M.afterCross k).pairingBefore p j = M.pairingBefore p j := by
  by_cases hred : M.BothRed k
  · rw [M.afterCross_of_bothRed hred]
  · rw [pairingBefore, pairingBefore, M.afterCross_strandSeq hred]
    conv_rhs => rw [← KLRW.image_adjSwap_Iio hp,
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

/-- A *minuscule* state: the first strand is red, a red strand is the first or the last strand, and
every black strand subtracts a simple root that has pairing `1` with the weight to its left. If the
first red strand has the label `λ` and the black strands have the labels `i₁, …, iₗ`, this says
that `s_{iₗ} ⋯ s_{i₁}` is a `λ`-minuscule word in the sense of Stembridge. The state has one red
strand, on the left, or two red strands, at the two ends. -/
structure IsMinuscule : Prop where
  /-- The first strand is red. -/
  color_eq_red_of_val_eq_zero : ∀ p : Fin P.numStrands, p.val = 0 → (M.strandSeq p).color = .red
  /-- A red strand is the first or the last strand. -/
  val_eq_zero_or_of_color_eq_red : ∀ p : Fin P.numStrands,
    (M.strandSeq p).color = .red → p.val = 0 ∨ p.val + 1 = P.numStrands
  /-- Every black strand has pairing `1` with the weight to its left. -/
  pairingBefore_eq_one : ∀ (p : Fin P.numStrands) (i : V),
    M.strandSeq p = .black i → M.pairingBefore p i = 1

variable {M}

omit [DecidableRel Γ.Adj] in
/-- If there is one red strand, two positions with red strands are equal. -/
lemma eq_of_color_eq_red (h : numRed = 1) {p q : Fin P.numStrands}
    (hp : (M.strandSeq p).color = .red) (hq : (M.strandSeq q).color = .red) : p = q := by
  subst h
  exact M.eq_of_strandSeq_eq_red (StrandData.eq_red_redIndex _ hp)
    ((StrandData.eq_red_redIndex _ hq).trans (congrArg _ (Subsingleton.elim _ _)))

omit [DecidableRel Γ.Adj] in
/-- An object is not right violated if and only if its last strand is red. -/
lemma not_isRightViolated_iff :
    ¬ IsRightViolated M ↔ ∀ p : Fin P.numStrands,
      p.val + 1 = P.numStrands → (M.strandSeq p).color = .red := by
  refine ⟨fun h p hp => (StrandColor.eq_black_or_eq_red _).resolve_left fun hb => h ⟨p.pos, ?_⟩,
    fun h ⟨h0, hb⟩ => ?_⟩
  · rwa [show (⟨P.numStrands - 1, _⟩ : Fin P.numStrands) = p from Fin.ext (by dsimp only; omega)]
  · rw [h _ (Nat.sub_add_cancel h0)] at hb
    exact absurd hb (by decide)

omit [DecidableRel Γ.Adj] in
/-- An object is not left violated if and only if its first strand is red. -/
lemma not_isLeftViolated_iff :
    ¬ IsLeftViolated M ↔ ∀ p : Fin P.numStrands, p.val = 0 → (M.strandSeq p).color = .red := by
  refine ⟨fun h p hp => (StrandColor.eq_black_or_eq_red _).resolve_left fun hb => h ⟨p.pos, ?_⟩,
    fun h ⟨h0, hb⟩ => ?_⟩
  · rwa [show (⟨0, _⟩ : Fin P.numStrands) = p from Fin.ext hp.symm]
  · rw [h _ rfl] at hb
    exact absurd hb (by decide)

/-- If there is not exactly one red strand, the last strand of a minuscule state is red. -/
lemma IsMinuscule.not_isRightViolated (hM : M.IsMinuscule) (h : numRed ≠ 1) :
    ¬ IsRightViolated M := by
  refine not_isRightViolated_iff.2 fun p hp => ?_
  have h0 := StrandData.eq_red_redIndex _ (hM.color_eq_red_of_val_eq_zero ⟨0, p.pos⟩ rfl)
  generalize (M.strandSeq ⟨0, p.pos⟩).redIndex _ = m at h0
  have : Nontrivial (Fin numRed) := Fin.nontrivial_iff_two_le.2 (by have := m.pos; omega)
  obtain ⟨m', hm'⟩ := exists_ne m
  obtain ⟨q, hq⟩ := M.red_mem m'
  rcases hM.val_eq_zero_or_of_color_eq_red q (by rw [hq]; rfl) with h1 | h1
  · rw [show q = ⟨0, p.pos⟩ from Fin.ext h1, h0] at hq
    exact absurd (StrandData.red.inj hq).symm hm'
  · rw [show p = q from Fin.ext (by omega), hq]
    rfl

/-- If the last strand is red, a state is minuscule if and only if its red strands are the first
and the last strand and every black strand has pairing `1` with the weight to its left. -/
theorem isMinuscule_iff_of_not_isRightViolated (h : ¬ IsRightViolated M) :
    M.IsMinuscule ↔
      (∀ p, (M.strandSeq p).color = .red ↔ p.val = 0 ∨ p.val + 1 = P.numStrands) ∧
        ∀ p i, M.strandSeq p = .black i → M.pairingBefore p i = 1 :=
  ⟨fun hM => ⟨fun p => ⟨hM.val_eq_zero_or_of_color_eq_red p, fun hp =>
      hp.elim (hM.color_eq_red_of_val_eq_zero p) (not_isRightViolated_iff.1 h p)⟩,
    hM.pairingBefore_eq_one⟩,
    fun hM => ⟨fun p hp => (hM.1 p).2 (.inl hp), fun p => (hM.1 p).1, hM.2⟩⟩

/-- If there is one red strand, a state is minuscule if and only if its first strand is red and
every black strand has pairing `1`. -/
theorem isMinuscule_iff_of_numRed_eq_one (h : numRed = 1) :
    M.IsMinuscule ↔
      (∀ p, p.val = 0 → (M.strandSeq p).color = .red) ∧
        ∀ p i, M.strandSeq p = .black i → M.pairingBefore p i = 1 :=
  ⟨fun hM => ⟨hM.color_eq_red_of_val_eq_zero, hM.pairingBefore_eq_one⟩, fun hM =>
    ⟨hM.1, fun p hp => .inl (Fin.ext_iff.1
      (eq_of_color_eq_red h hp (hM.1 ⟨0, p.pos⟩ rfl))), hM.2⟩⟩

/-- A minuscule state is minuscule before every position. -/
lemma IsMinuscule.isMinusculeBefore (hM : M.IsMinuscule) (p : Fin P.numStrands) :
    M.IsMinusculeBefore p := by
  intro q hq hq0
  rcases hs : M.strandSeq q with i | m
  · exact ⟨i, rfl, hM.pairingBefore_eq_one q i hs⟩
  · have h := hM.val_eq_zero_or_of_color_eq_red q (by rw [hs]; rfl)
    rw [Fin.lt_def] at hq
    omega

/-- A state that is minuscule before `p` is minuscule before every position to the left. -/
lemma IsMinusculeBefore.of_le {p q : Fin P.numStrands} (hM : M.IsMinusculeBefore p)
    (hqp : q ≤ p) : M.IsMinusculeBefore q :=
  fun s hs hs0 => hM s (hs.trans_le hqp) hs0

/-- A minuscule state whose last strand is red is not violated. -/
lemma IsMinuscule.not_isViolated (hM : M.IsMinuscule) (hlast : ¬ IsRightViolated M) :
    ¬ IsViolated M := by
  rintro (h | ⟨h, hb⟩)
  · exact hlast h
  · rw [hM.color_eq_red_of_val_eq_zero _ rfl] at hb
    exact absurd hb (by decide)

end KLRWObject

end Pairing

/-! ## Far strands -/

omit [DecidableEq V] [Fintype V] in
/-- Two strands are *far* if they are black with distinct labels that are not adjacent. Two such
strands that are neighbours cross by a far crossing. -/
def StrandData.IsFar (Γ : SimpleGraph V) (s t : StrandData V numRed) : Prop :=
  ∃ i j, (s = .black i ∧ t = .black j) ∧ i ≠ j ∧ ¬ Γ.Adj i j

omit [DecidableEq V] [Fintype V] in
/-- Being far is a symmetric relation. -/
lemma StrandData.IsFar.symm {s t : StrandData V numRed} (h : StrandData.IsFar Γ s t) :
    StrandData.IsFar Γ t s := by
  obtain ⟨i, j, ⟨hs, ht⟩, hne, hadj⟩ := h
  exact ⟨j, i, ⟨ht, hs⟩, hne.symm, fun h => hadj h.symm⟩

variable [DecidableRel Γ.Adj] in
omit [DecidableEq V] [Fintype V] in
/-- A strand that is far from a black strand with label `i` has pairing `0` with the simple coroot
of `i`. -/
lemma StrandData.IsFar.pairing_eq_zero [DecidableEq V] {i : V}
    {d : StrandData V numRed} (h : StrandData.IsFar Γ (.black i) d) : d.pairing P i = 0 := by
  obtain ⟨i', j, ⟨hi, rfl⟩, hne, hadj⟩ := h
  obtain rfl := StrandData.black.inj hi
  exact StrandData.pairing_black_of_far hne.symm fun h => hadj h.symm

section FarPairing

variable {i : V} [DecidableRel Γ.Adj]

omit [Fintype V] in
/-- A strand that is not black with the label `i` does not lower the pairing with the coroot of
`i`. -/
lemma StrandData.pairing_nonneg_of_ne {d : StrandData V numRed}
    (h : d ≠ .black i) : 0 ≤ d.pairing P i := by
  cases d with
  | black j =>
    rw [StrandData.pairing_black, ite_eq_right fun hj => h (congrArg _ hj)]
    split_ifs <;> simp
  | red m => simp

omit [Fintype V] in
/-- A black strand with a label other than `i` and pairing `0` with the simple coroot of `i` is far
from the strands with label `i`. This is the converse of `KLRW.StrandData.IsFar.pairing_eq_zero`. -/
lemma StrandData.isFar_of_pairing_eq_zero {j : V}
    (hne : (.black j : StrandData V numRed) ≠ .black i)
    (h : (.black j : StrandData V numRed).pairing P i = 0) :
    StrandData.IsFar Γ (.black i) (.black j : StrandData V numRed) := by
  refine ⟨i, j, ⟨rfl, rfl⟩, fun hij => hne (congrArg _ hij.symm), fun hadj => ?_⟩
  rw [StrandData.pairing_black_of_adj hadj.symm] at h
  exact one_ne_zero h

end FarPairing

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

/-- A crossing is far if and only if its two strands are far. -/
lemma isFarCross_iff_isFar {k : Fin (P.numStrands - 1)} :
    M.IsFarCross k ↔
      StrandData.IsFar Γ (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) :=
  Iff.rfl

/-- A far crossing does not cross two red strands. -/
lemma IsFarCross.not_bothRed {k : Fin (P.numStrands - 1)} (h : M.IsFarCross k) :
    ¬ M.BothRed k := by
  obtain ⟨i, j, hij, -⟩ := h
  simp [BothRed, hij.1]

/-- The left strand of a far crossing is black. -/
lemma IsFarCross.color_adjLeft {k : Fin (P.numStrands - 1)} (h : M.IsFarCross k) :
    (M.strandSeq (adjLeft k)).color = .black := by
  obtain ⟨i, j, hij, -⟩ := h
  exact congrArg StrandData.color hij.1

/-- The right strand of a far crossing is black. -/
lemma IsFarCross.color_adjRight {k : Fin (P.numStrands - 1)} (h : M.IsFarCross k) :
    (M.strandSeq (adjRight k)).color = .black := by
  obtain ⟨i, j, hij, -⟩ := h
  exact congrArg StrandData.color hij.2

/-- The strands after a far crossing, position by position. -/
lemma IsFarCross.strandSeq_afterCross {k : Fin (P.numStrands - 1)} (h : M.IsFarCross k)
    (p : Fin P.numStrands) : (M.afterCross k).strandSeq p = M.strandSeq (adjSwap k p) :=
  congrFun (M.afterCross_strandSeq h.not_bothRed) p

/-- A far crossing crosses two different strands. -/
lemma IsFarCross.strandSeq_ne {k : Fin (P.numStrands - 1)} (h : M.IsFarCross k) :
    M.strandSeq (adjLeft k) ≠ M.strandSeq (adjRight k) := by
  obtain ⟨i, j, ⟨hi, hj⟩, hne, -⟩ := h
  rw [hi, hj]
  exact fun h => hne (StrandData.black.inj h)

/-- A far crossing does not cross two black strands with the same label. -/
lemma IsFarCross.not_sameBlack {k : Fin (P.numStrands - 1)} (h : M.IsFarCross k) (i : V) :
    ¬ M.SameBlack k i :=
  fun hs => h.strandSeq_ne (hs.1.trans hs.2.symm)

/-- A far crossing does not change whether an object is right violated. -/
lemma IsFarCross.isRightViolated_afterCross_iff {k : Fin (P.numStrands - 1)}
    (h : M.IsFarCross k) : IsRightViolated (M.afterCross k) ↔ IsRightViolated M := by
  by_cases hk : k.val + 2 = P.numStrands
  · obtain ⟨i, j, hij, -⟩ := h
    rw [isRightViolated_afterCross_iff_of_add_two_eq M hk, hij.1]
    refine iff_of_true rfl ⟨by omega, ?_⟩
    rw [show (⟨P.numStrands - 1, _⟩ : Fin P.numStrands) = adjRight k from
      Fin.ext (by rw [val_adjRight]; dsimp only; omega), hij.2]
    rfl
  · exact isRightViolated_afterCross_iff_of_add_two_ne M hk

/-- After a far crossing, the same crossing is far. -/
lemma IsFarCross.afterCross {k : Fin (P.numStrands - 1)} (h : M.IsFarCross k) :
    (M.afterCross k).IsFarCross k := by
  rw [isFarCross_iff_isFar, h.strandSeq_afterCross, h.strandSeq_afterCross, adjSwap_adjLeft,
    adjSwap_adjRight]
  exact StrandData.IsFar.symm h

/-- Whether a crossing is far depends only on the two strands that it crosses. -/
lemma isFarCross_congr {k l : Fin (P.numStrands - 1)} {M' : KLRWObject P}
    (hl : M.strandSeq (adjLeft k) = M'.strandSeq (adjLeft l))
    (hr : M.strandSeq (adjRight k) = M'.strandSeq (adjRight l)) :
    M.IsFarCross k ↔ M'.IsFarCross l := by
  simp only [IsFarCross, AtCross, hl, hr]

/-! ### A red strand and a far crossing -/

section RedStrand

variable {W : KLRWObject P} {a q : Fin P.numStrands} {k : Fin (P.numStrands - 1)}

/-- The strands of a far crossing are not red. -/
lemma IsFarCross.ne_of_color_eq_red (hk : W.IsFarCross k) (ha : (W.strandSeq a).color = .red) :
    a ≠ adjLeft k ∧ a ≠ adjRight k := by
  obtain ⟨j, j', ⟨hj, hj'⟩, -⟩ := hk
  constructor <;> rintro rfl
  · simp [hj] at ha
  · simp [hj'] at ha

/-- A far crossing keeps the strands to the right of a red strand on this side. -/
lemma IsFarCross.lt_adjSwap (hk : W.IsFarCross k) (ha : (W.strandSeq a).color = .red)
    (haq : a < q) : a < adjSwap k q := by
  obtain ⟨hl, hr⟩ := hk.ne_of_color_eq_red ha
  simpa only [adjSwap_apply_of_ne k hl hr] using adjSwap_lt_adjSwap k haq fun h => hl h.1

end RedStrand

end KLRWObject

end KLRW
