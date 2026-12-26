/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.Basic

/-! # Idempotents and dots that vanish modulo the violated idempotent

Let `A` be the KLRW algebra and `f` the violated idempotent. The parameters are units, except
in the last statement. This file shows that modulo the two-sided ideal `A f A` the dots on a
minuscule state vanish, and so do the idempotents of the states that a crossing reaches when it
leaves the minuscule states. Here `e_M` is the idempotent of the object `M`, and the pairing of a
black strand with label `j` is the pairing `KLRW.KLRWObject.pairingBefore` of the simple coroot
of `j` with the weight to the left of the strand.

## Main statements

* `KLRW.idemMorph_mem_span_violatedIdem_of_pairingBefore_nonpos`: if the strands to the left of
  a black strand are minuscule and its pairing is at most `0`, then `e_M ∈ A f A`.
* `KLRW.wordMorph_dot_mem_span_violatedIdem_of_pairingBefore_eq_one`: if its pairing is `1`, then
  the dot on this strand lies in `A f A`.
* `KLRW.KLRWObject.IsMinuscule.afterCross`: far crossings preserve minuscule states.
* `KLRW.KLRWObject.IsMinuscule.wordMorph_dot_mem_span_violatedIdem`: every dot on a minuscule
  state lies in `A f A`.
* `KLRW.KLRWObject.IsMinuscule.idemMorph_afterCross_mem_span_violatedIdem`: a crossing of a
  minuscule state that is not far, and not a crossing of two red strands, leads to a state whose
  idempotent lies in `A f A`.
* `KLRW.idemMorph_mem_span_violatedIdem_of_forall_lt`: if a black strand crosses every strand to
  its left with trivial bigon relation, then `e_M ∈ A f A` (for all parameters).

## Proof sketch

The first two statements are proved together, by strong induction on the position `p` of the black
strand (`KLRW.idemMorph_mem_and_dot_mem_of_isMinusculeBefore`), for every two-sided ideal `I` that
contains the idempotents of the left violated objects. If the first strand is black, then
`e_M ∈ I`. Otherwise, let `j` be the label of the strand at `p`, and consider its left neighbour.

* It is the first strand, which is red: crossing the two strands gives a left violated object, and
  the red bigon relation expresses `e_M` or the dot by a word through this object.
* It is black with the label `j`: then the pairing at `p` is `-1`. The dot on the neighbour lies
  in `I` by induction, and the nilHecke relations give `e_M ∈ I`.
* It is black with a label far from `j`: the crossing is invertible and moves the strand `j` to
  the left, without a change of its pairing.
* It is black with a label `i` adjacent to `j`, and the pairing at `p` is `1`: the bigon relation
  expresses the dot at `p` by the dot on the neighbour and a word through the crossed object. Both
  lie in `I` by induction.
* It is black with a label `i` adjacent to `j`, and the pairing at `p` is at most `0`: then the
  pairing of `j` one position to the left is `-1`, and this forces an earlier strand with the
  label `j`, followed by strands far from `j` only
  (`KLRW.KLRWObject.IsMinusculeBefore.neg_one_le_pairingBefore`). Far crossings move this strand
  next to `i`. The braid relation of `j`, `i`, `j` then expresses `e_M` by two words through
  objects whose idempotents lie in `I` by induction.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}

/-! ## Two-sided ideals of the KLRW algebra -/

section Ideals

variable {I : TwoSidedIdeal (KLRWAlg θ P)} {M : KLRWObject P}

/-- A unit scalar does not affect membership in a two-sided ideal. -/
lemma mem_of_isUnit_smul_mem {c : S} (hc : IsUnit c) {x : KLRWAlg θ P} (h : c • x ∈ I) :
    x ∈ I := by
  obtain ⟨d, hd⟩ := hc.exists_left_inv
  rw [← one_smul S x, ← hd, mul_smul, Algebra.smul_def]
  exact TwoSidedIdeal.mul_mem_left _ _ _ h

/-- A word lies in a two-sided ideal if a word in the middle of it does. -/
lemma wordMorph_append_append_mem (pre mid post : List (StrandGenOp P))
    (h : wordMorph θ (strandGenSeqEnd M post) mid ∈ I) :
    wordMorph θ M (pre ++ mid ++ post) ∈ I := by
  rw [wordMorph_append_append]
  exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ h)

/-- The idempotent of a violated object lies in the two-sided ideal of the violated
idempotent. -/
lemma idemMorph_mem_span_violatedIdem_of_isViolated (hM : IsViolated M) :
    idemMorph θ M ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  rw [← idemMorph_mul_violatedIdem_of_isViolated hM]
  exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl)

end Ideals

variable {S : Type*} [CommRing S] {numRed : ℕ} {P : KLRWStructure Γ numRed}
  {θ : KLRWParams S Γ} {Y : KLRWObject P} {ℓ : Fin P.numStrands} in
open KLRWObject in
/-- If the last strand of `Y` is black, the idempotent of `Y` lies in the ideal of the violated
idempotent. -/
theorem idemMorph_mem_span_violatedIdem_of_color_last_eq_black (hℓ : ℓ.val + 1 = P.numStrands)
    (hY : (Y.strandSeq ℓ).color = .black) :
    idemMorph θ Y ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  refine idemMorph_mem_span_violatedIdem_of_isViolated (.inl (by_contra fun h => ?_))
  exact absurd (hY.symm.trans (not_isRightViolated_iff.1 h ℓ hℓ)) (by decide)

/-! ## Transfer along one relation

Let `I` be a two-sided ideal. Each lemma uses one relation at a crossing or a braid of `M` to show
that `e_M`, or a dot on `M`, lies in `I`. -/

section Transfer

variable {I : TwoSidedIdeal (KLRWAlg θ P)} {M : KLRWObject P} {k : Fin (P.numStrands - 1)}

/-- A far crossing is invertible, so `e_M ∈ I` if the crossed object has its idempotent in
`I`. -/
lemma idemMorph_mem_of_isFarCross (hk : M.IsFarCross k)
    (h : idemMorph θ (M.afterCross k) ∈ I) : idemMorph θ M ∈ I := by
  obtain ⟨i, j, hij, hne, hadj⟩ := hk
  rw [← wordMorph_nil, ← wordMorph_bigon_far θ hij hne hadj]
  exact wordMorph_append_append_mem [.cross k] [] [.cross k] h

/-- The red analogue of `idemMorph_mem_of_isFarCross`: the crossing of a red strand and a black
strand whose label pairs to zero with the red weight is invertible, so `e_M ∈ I` if the crossed
object has its idempotent in `I`. -/
lemma idemMorph_mem_of_atCross_red {m : Fin numRed} {j : V}
    (hk : M.AtCross k (.red m) (.black j)) (hm : P.redStrands m j = 0)
    (h : idemMorph θ (M.afterCross k) ∈ I) : idemMorph θ M ∈ I := by
  have hbigon := wordMorph_bigon_red_left θ hk
  rw [hm, pow_zero, one_smul, List.replicate_zero, wordMorph_nil] at hbigon
  rw [← hbigon]
  exact wordMorph_append_append_mem [.cross k] [] [.cross k] h

/-- The dot on the right strand of a far crossing is conjugate to the dot on the left strand of
the crossed object. -/
lemma wordMorph_dot_adjRight_eq_of_isFarCross (hk : M.IsFarCross k) :
    wordMorph θ M [.dot (adjRight k)] =
      wordMorph θ M [.cross k, .dot (adjLeft k), .cross k] := by
  have hslide := wordMorph_dot_slide_right θ hk.afterCross.not_sameBlack
  obtain ⟨i, j, hij, hne, hadj⟩ := hk
  rw [← wordMorph_mul_idemMorph, ← wordMorph_nil, ← wordMorph_bigon_far θ hij hne hadj,
    wordMorph_mul_wordMorph θ M M (by simp)]
  change wordMorph θ M ([.dot (adjRight k), .cross k] ++ [.cross k]) =
    wordMorph θ M ([.cross k, .dot (adjLeft k)] ++ [.cross k])
  rw [wordMorph_append, wordMorph_append]
  exact congrArg (· * _) hslide

/-- At a far crossing, the dot on the right strand lies in `I` if the dot on the left strand of
the crossed object does. -/
lemma wordMorph_dot_mem_of_isFarCross (hk : M.IsFarCross k)
    (h : wordMorph θ (M.afterCross k) [.dot (adjLeft k)] ∈ I) :
    wordMorph θ M [.dot (adjRight k)] ∈ I := by
  rw [wordMorph_dot_adjRight_eq_of_isFarCross hk]
  exact wordMorph_append_append_mem [.cross k] [.dot (adjLeft k)] [.cross k] h

/-- At a crossing of black strands with adjacent labels, the bigon relation expresses the dot on
the right strand by the dot on the left strand and a word through the crossed object. -/
lemma wordMorph_dot_mem_of_adj (ht : ∀ d, IsUnit (θ.t d)) {i j : V} (hij : Γ.Adj i j)
    (hk : M.AtCross k (.black i) (.black j)) (h : idemMorph θ (M.afterCross k) ∈ I)
    (hdot : wordMorph θ M [.dot (adjLeft k)] ∈ I) : wordMorph θ M [.dot (adjRight k)] ∈ I := by
  refine mem_of_isUnit_smul_mem (ht ⟨(j, i), hij.symm⟩) ?_
  rw [eq_sub_of_add_eq' (wordMorph_bigon_adjacent θ hij hk).symm, Algebra.smul_def]
  exact sub_mem (wordMorph_append_append_mem [.cross k] [] [.cross k] h)
    (TwoSidedIdeal.mul_mem_left _ _ _ hdot)

/-- At a crossing of a red strand and a black strand, the power of the dot in the bigon relation
lies in `I` if the idempotent of the crossed object does. -/
lemma wordMorph_replicate_dot_mem_of_red (hu : ∀ i, IsUnit (θ.u i)) {m : Fin numRed} {j : V}
    (hk : M.AtCross k (.red m) (.black j)) (h : idemMorph θ (M.afterCross k) ∈ I) :
    wordMorph θ M (List.replicate (P.redStrands m j) (.dot (adjRight k))) ∈ I := by
  refine mem_of_isUnit_smul_mem ((hu j).pow (P.redStrands m j)) ?_
  rw [← wordMorph_bigon_red_left θ hk]
  exact wordMorph_append_append_mem [.cross k] [] [.cross k] h

/-- If the dot on the left one of two black strands with the same label lies in `I`, then so does
their crossing. -/
lemma wordMorph_cross_mem_of_sameBlack (hr : ∀ i, IsUnit (θ.r i)) {j : V} (hk : M.SameBlack k j)
    (h : wordMorph θ M [.dot (adjLeft k)] ∈ I) : wordMorph θ M [.cross k] ∈ I := by
  have hend : strandGenSeqEnd M [.cross k] = M := M.afterCross_of_sameBlack hk
  have hrel := congrArg (· * wordMorph θ M [.cross k]) (wordMorph_dot_cross_right θ hk)
  simp only [sub_mul, smul_mul_assoc, wordMorph_mul_wordMorph θ M M hend, List.cons_append,
    List.nil_append] at hrel
  rw [wordMorph_cons, wordMorph_bigon_same θ hk, mul_zero] at hrel
  refine mem_of_isUnit_smul_mem (hr j) ?_
  rw [← sub_eq_zero.1 hrel.symm]
  exact wordMorph_append_append_mem [.cross k] [.dot (adjLeft k)] [.cross k] (hend.symm ▸ h)

/-- The nilHecke relations: if the dot on the left one of two black strands with the same label
lies in `I`, then `e_M ∈ I`. -/
lemma idemMorph_mem_of_sameBlack (hr : ∀ i, IsUnit (θ.r i)) {j : V} (hk : M.SameBlack k j)
    (h : wordMorph θ M [.dot (adjLeft k)] ∈ I) : idemMorph θ M ∈ I := by
  have hcross := wordMorph_cross_mem_of_sameBlack hr hk h
  refine mem_of_isUnit_smul_mem (hr j) ?_
  rw [← wordMorph_nil, ← sub_eq_of_eq_add' (sub_eq_iff_eq_add.1
    (wordMorph_dot_cross_right θ hk).symm)]
  exact sub_mem (wordMorph_append_append_mem [.cross k] [.dot (adjLeft k)] [] h)
    (wordMorph_append_append_mem [.dot (adjRight k)] [.cross k] [] hcross)

/-- The braid relation of black strands `j`, `i`, `j` with adjacent labels expresses `e_M` by two
words, through the two objects reached by one crossing of the braid. -/
lemma idemMorph_mem_of_braidAdjacent (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d))
    {b : Fin (P.numStrands - 2)} {i j : V} (hb : M.BraidAdjacent b j i)
    (hleft : idemMorph θ (M.afterCross (braidCrossLeft b)) ∈ I)
    (hright : idemMorph θ (M.afterCross (braidCrossRight b)) ∈ I) : idemMorph θ M ∈ I := by
  refine mem_of_isUnit_smul_mem ((hr j).mul (ht ⟨(j, i), hb.1⟩)) ?_
  rw [← wordMorph_nil, ← sub_eq_of_eq_add' (wordMorph_braid_adjacent' θ hb)]
  exact sub_mem
    (wordMorph_append_append_mem [.cross _, .cross _] [] [.cross (braidCrossLeft b)] hleft)
    (wordMorph_append_append_mem [.cross _, .cross _] [] [.cross (braidCrossRight b)] hright)

end Transfer

/-! ## The pairing and crossings -/

/-- Every position except the first one is the right strand of a crossing. -/
lemma exists_adjRight_eq {n : ℕ} {p : Fin n} (hp : 0 < p.val) :
    ∃ k : Fin (n - 1), adjRight k = p :=
  ⟨⟨p.val - 1, by omega⟩, Fin.ext (Nat.sub_add_cancel hp)⟩

namespace KLRWObject

variable {M : KLRWObject P} {k : Fin (P.numStrands - 1)} {p : Fin P.numStrands}

/-- A crossing does not move the other strands. -/
lemma afterCross_strandSeq_of_ne (h₁ : p ≠ adjLeft k) (h₂ : p ≠ adjRight k) :
    (M.afterCross k).strandSeq p = M.strandSeq p := by
  rw [afterCross_strandSeq_apply, adjSwap_apply_of_ne k h₁ h₂, ite_self]

/-- A crossing does not move the strands to its right. -/
lemma afterCross_strandSeq_of_lt (h : adjRight k < p) :
    (M.afterCross k).strandSeq p = M.strandSeq p :=
  have hk : adjLeft k < p := (Nat.lt_succ_self k.val).trans h
  afterCross_strandSeq_of_ne hk.ne' h.ne'

/-- After a crossing whose right strand is black, this strand is the left one. -/
lemma afterCross_strandSeq_adjLeft {j : V} (h : M.strandSeq (adjRight k) = .black j) :
    (M.afterCross k).strandSeq (adjLeft k) = .black j := by
  rw [M.afterCross_strandSeq (by simp [BothRed, h]), Function.comp_apply, adjSwap_adjLeft, h]

variable [DecidableRel Γ.Adj]

/-- A far crossing does not change the pairing of the strands: the pairing of the strand at `q`
after the crossing is its pairing before the crossing, at its previous position. -/
lemma IsFarCross.pairingBefore_afterCross (hk : M.IsFarCross k) {q : Fin P.numStrands} {i : V}
    (hq : M.strandSeq (adjSwap k q) = .black i) :
    (M.afterCross k).pairingBefore q i = M.pairingBefore (adjSwap k q) i := by
  have hred := hk.not_bothRed
  obtain ⟨a, b, ⟨hL, hR⟩, hne, hadj⟩ := hk
  rcases eq_or_ne q (adjRight k) with rfl | hqR
  · rw [adjSwap_adjRight, hL] at hq
    rw [M.pairingBefore_afterCross_adjRight hred, adjSwap_adjRight, hR, ← StrandData.black.inj hq,
      StrandData.pairing_black_of_far hne.symm (fun h => hadj h.symm), add_zero]
  rw [M.pairingBefore_afterCross_of_ne hqR]
  rcases eq_or_ne q (adjLeft k) with rfl | hqL
  · rw [adjSwap_adjLeft, hR] at hq
    rw [adjSwap_adjLeft, pairingBefore_adjRight, hL, ← StrandData.black.inj hq,
      StrandData.pairing_black_of_far hne hadj, add_zero]
  · rw [adjSwap_apply_of_ne k hqL hqR]

namespace IsMinusculeBefore

/-- A crossing to the right of the strands before `p` does not change that they are minuscule. -/
lemma afterCross_of_le (hM : M.IsMinusculeBefore p) (hp : p ≤ adjLeft k) :
    (M.afterCross k).IsMinusculeBefore p := by
  intro q hq hq0
  have hqk : q.val < k.val := hq.trans_le hp
  have hqR : q ≠ adjRight k := Fin.ne_of_val_ne (by rw [val_adjRight]; omega)
  rw [afterCross_strandSeq_of_ne (Fin.ne_of_val_ne hqk.ne) hqR]
  simpa only [M.pairingBefore_afterCross_of_ne hqR] using hM q hq hq0

/-- A far crossing of two strands before `p`, not of the first strand, preserves that the strands
before `p` are minuscule. -/
lemma afterCross_of_isFarCross (hM : M.IsMinusculeBefore p) (hk : M.IsFarCross k)
    (hk0 : 0 < k.val) (hp : adjRight k < p) : (M.afterCross k).IsMinusculeBefore p := by
  intro q hq hq0
  rw [Fin.lt_def, val_adjRight] at hp
  have hval := adjSwap_val k q
  obtain ⟨i, hi, hi1⟩ := hM (adjSwap k q) (by rw [Fin.lt_def] at hq ⊢; split_ifs at hval <;> omega)
    (by split_ifs at hval <;> omega)
  refine ⟨i, ?_, (hk.pairingBefore_afterCross hi).trans hi1⟩
  rw [M.afterCross_strandSeq hk.not_bothRed, Function.comp_apply, hi]

/-- One step of `neg_one_le_pairingBefore`, past a black strand. -/
lemma neg_one_le_pairingBefore_adjRight {i j : V} (hi : M.strandSeq (adjLeft k) = .black i)
    (hi1 : M.pairingBefore (adjLeft k) i = 1) (hk0 : 0 < k.val)
    (h : -1 ≤ M.pairingBefore (adjLeft k) j ∧ (M.pairingBefore (adjLeft k) j = -1 →
      ∃ q < adjLeft k, 0 < q.val ∧ M.strandSeq q = .black j ∧ ∀ s, q < s → s < adjLeft k →
        ∃ a, M.strandSeq s = .black a ∧ a ≠ j ∧ ¬ Γ.Adj a j)) :
    -1 ≤ M.pairingBefore (adjRight k) j ∧ (M.pairingBefore (adjRight k) j = -1 →
      ∃ q < adjRight k, 0 < q.val ∧ M.strandSeq q = .black j ∧ ∀ s, q < s → s < adjRight k →
        ∃ a, M.strandSeq s = .black a ∧ a ≠ j ∧ ¬ Γ.Adj a j) := by
  have hlt (s : Fin P.numStrands) : s < adjRight k ↔ s < adjLeft k ∨ s = adjLeft k := by
    simp only [Fin.lt_def, Fin.ext_iff, val_adjLeft, val_adjRight]; omega
  rw [pairingBefore_adjRight, hi]
  rcases eq_or_ne i j with rfl | hij
  · rw [hi1, StrandData.pairing_black_self]
    exact ⟨by decide, fun _ => ⟨adjLeft k, (hlt _).2 (.inr rfl), hk0, hi, fun s h₁ h₂ =>
      (((hlt s).1 h₂).elim h₁.not_gt h₁.ne').elim⟩⟩
  by_cases hadj : Γ.Adj i j
  · rw [StrandData.pairing_black_of_adj hadj]
    exact ⟨by omega, fun h' => by omega⟩
  rw [StrandData.pairing_black_of_far hij hadj, add_zero]
  refine ⟨h.1, fun h' => ?_⟩
  obtain ⟨q, hq, hq0, hqj, hfar⟩ := h.2 h'
  exact ⟨q, (hlt q).2 (.inl hq), hq0, hqj, fun s h₁ h₂ => ((hlt s).1 h₂).elim (hfar s h₁)
    fun e => ⟨i, e ▸ hi, hij, hadj⟩⟩

/-- Let the first strand of `M` be red, and let the strands before `p` be minuscule. Then every
simple coroot has pairing at least `-1` with the weight before `p`. If the pairing for `j` is
`-1`, then some strand before `p` is black with label `j`, and all the strands between it and `p`
are black with labels far from `j`. -/
lemma neg_one_le_pairingBefore (hM : M.IsMinusculeBefore p)
    (h0 : ∀ q : Fin P.numStrands, q.val = 0 → (M.strandSeq q).color = .red) (j : V) :
    -1 ≤ M.pairingBefore p j ∧ (M.pairingBefore p j = -1 →
      ∃ q < p, 0 < q.val ∧ M.strandSeq q = .black j ∧ ∀ s, q < s → s < p →
        ∃ a, M.strandSeq s = .black a ∧ a ≠ j ∧ ¬ Γ.Adj a j) := by
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    rcases Nat.eq_zero_or_pos p.val with hp | hp
    · rw [M.pairingBefore_of_val_eq_zero hp]
      exact ⟨by decide, fun h => absurd h (by decide)⟩
    obtain ⟨k, rfl⟩ := exists_adjRight_eq hp
    have hlt : adjLeft k < adjRight k := Nat.lt_succ_self k.val
    rcases Nat.eq_zero_or_pos k.val with hk | hk
    · have := StrandData.pairing_nonneg_of_color_eq_red (P := P) (h0 (adjLeft k) hk) j
      rw [M.pairingBefore_adjRight_of_val_eq_zero hk]
      exact ⟨by omega, fun h => by omega⟩
    obtain ⟨i, hi, hi1⟩ := hM (adjLeft k) hlt hk
    exact neg_one_le_pairingBefore_adjRight hi hi1 hk (ih _ hlt (hM.of_le hlt.le))

end IsMinusculeBefore

end KLRWObject

/-! ## The induction -/

section Induction

variable [DecidableRel Γ.Adj] {I : TwoSidedIdeal (KLRWAlg θ P)} {M : KLRWObject P}
variable {k : Fin (P.numStrands - 1)}

/-- The braid step of the induction: the strands `j`, `i`, `j` with adjacent labels are
neighbours, and the pairing of `j` before the middle strand is at most `0`. -/
lemma idemMorph_mem_of_braidAdjacent_of_pairingBefore_nonpos (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) {b : Fin (P.numStrands - 2)} {i j : V}
    (ih : ∀ q < braidRight b, ∀ (N : KLRWObject P) (a : V), N.IsMinusculeBefore q →
      N.strandSeq q = .black a → N.pairingBefore q a ≤ 0 → idemMorph θ N ∈ I)
    (hM : M.IsMinusculeBefore (braidRight b)) (hb : M.BraidAdjacent b j i)
    (hj : M.pairingBefore (braidMid b) j ≤ 0) : idemMorph θ M ∈ I := by
  have hLM : braidLeft b < braidMid b := Nat.lt_succ_self b.val
  have hMR : braidMid b < braidRight b := Nat.lt_succ_self (b.val + 1)
  obtain ⟨hadj, hL, hmid, hR⟩ := hb
  obtain ⟨a, ha, ha1⟩ := hM _ hMR (Nat.succ_pos b.val)
  obtain rfl := StrandData.black.inj (hmid.symm.trans ha)
  have hi := M.pairingBefore_adjRight (braidCrossLeft b) i
  rw [adjRight_braidCrossLeft, adjLeft_braidCrossLeft, ha1, hL,
    StrandData.pairing_black_of_adj hadj] at hi
  refine idemMorph_mem_of_braidAdjacent hr ht ⟨hadj, hL, hmid, hR⟩
    (ih _ (hLM.trans hMR) _ i ((hM.of_le (hLM.trans hMR).le).afterCross_of_le le_rfl)
      (KLRWObject.afterCross_strandSeq_adjLeft hmid) ?_)
    (ih _ hMR _ j ((hM.of_le hMR.le).afterCross_of_le le_rfl)
      (KLRWObject.afterCross_strandSeq_adjLeft hR) ?_)
  · rw [M.pairingBefore_afterCross_of_ne hLM.ne]
    omega
  · rwa [M.pairingBefore_afterCross_of_ne hMR.ne]

/-- The case of the induction in which the strand `j` at the right of the crossing `k` has an
adjacent label `i` on its left and pairing at most `0`: an earlier strand `j`, at the position
`q`, is moved to the right by `d` far crossings, until the braid relation applies. -/
lemma idemMorph_mem_of_adj_of_far_between (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d))
    {i j : V} (hij : Γ.Adj i j)
    (ih : ∀ q < adjRight k, ∀ (N : KLRWObject P) (a : V), N.IsMinusculeBefore q →
      N.strandSeq q = .black a → N.pairingBefore q a ≤ 0 → idemMorph θ N ∈ I)
    (d : ℕ) {q : Fin P.numStrands} (hd : q.val + d + 1 = k.val) (hq0 : 0 < q.val)
    (hM : M.IsMinusculeBefore (adjRight k)) (hk : M.AtCross k (.black i) (.black j))
    (hq : M.strandSeq q = .black j) (hj : M.pairingBefore (adjLeft k) j ≤ 0)
    (hfar : ∀ s, q < s → s < adjLeft k →
      ∃ a, M.strandSeq s = .black a ∧ a ≠ j ∧ ¬ Γ.Adj a j) : idemMorph θ M ∈ I := by
  induction d generalizing M q with
  | zero =>
    obtain ⟨b, rfl⟩ : ∃ b : Fin (P.numStrands - 2), braidCrossRight b = k :=
      ⟨⟨q.val, by omega⟩, Fin.ext hd⟩
    obtain rfl : q = braidLeft b := Fin.ext (Nat.succ.inj hd)
    exact idemMorph_mem_of_braidAdjacent_of_pairingBefore_nonpos hr ht ih hM
      ⟨hij.symm, hq, hk.1, hk.2⟩ hj
  | succ d ihd =>
    obtain ⟨l, rfl⟩ : ∃ l : Fin (P.numStrands - 1), adjLeft l = q := ⟨⟨q.val, by omega⟩, rfl⟩
    rw [val_adjLeft] at hd hq0
    have hlL : adjRight l < adjLeft k := by rw [Fin.lt_def, val_adjRight, val_adjLeft]; omega
    have hlR : adjRight l < adjRight k := hlL.trans (Nat.lt_succ_self k.val)
    obtain ⟨a, ha, haj, hadj⟩ := hfar (adjRight l) (Nat.lt_succ_self l.val) hlL
    have hl : M.IsFarCross l := ⟨j, a, ⟨hq, ha⟩, haj.symm, fun h => hadj h.symm⟩
    refine idemMorph_mem_of_isFarCross hl (ihd (q := adjRight l) (by rw [val_adjRight]; omega)
      (Nat.succ_pos l.val) (hM.afterCross_of_isFarCross hl hq0 hlR) ⟨?_, ?_⟩ ?_ ?_
      fun s h₁ h₂ => ?_)
    · rw [KLRWObject.afterCross_strandSeq_of_lt hlL, hk.1]
    · rw [KLRWObject.afterCross_strandSeq_of_lt hlR, hk.2]
    · rw [M.afterCross_strandSeq hl.not_bothRed, Function.comp_apply, adjSwap_adjRight, hq]
    · rwa [M.pairingBefore_afterCross_of_ne hlL.ne']
    · rw [KLRWObject.afterCross_strandSeq_of_lt h₁]
      exact hfar s ((Nat.lt_succ_self l.val).trans h₁) h₂

/-- The case of the induction in which the left neighbour of the strand is the first strand, which
is red. If the pairing of the strand is at most `0`, then `e_M ∈ I`; if it is `1`, then its dot
lies in `I`. -/
lemma mem_of_red_of_val_eq_zero (hu : ∀ i, IsUnit (θ.u i))
    (hI : ∀ N : KLRWObject P, IsLeftViolated N → idemMorph θ N ∈ I) {j : V} (hk : k.val = 0)
    (hL : (M.strandSeq (adjLeft k)).color = .red) (hR : M.strandSeq (adjRight k) = .black j) :
    (M.pairingBefore (adjRight k) j ≤ 0 → idemMorph θ M ∈ I) ∧
      (M.pairingBefore (adjRight k) j = 1 → wordMorph θ M [.dot (adjRight k)] ∈ I) := by
  have hL' := StrandData.eq_red_redIndex _ hL
  have h := wordMorph_replicate_dot_mem_of_red hu ⟨hL', hR⟩
    (hI _ ((isLeftViolated_afterCross_iff_of_eq_zero M hk).2 (by rw [hR]; rfl)))
  rw [M.pairingBefore_adjRight_of_val_eq_zero hk, hL', StrandData.pairing_red]
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · rwa [show P.redStrands _ j = 0 by omega] at h
  · rwa [show P.redStrands _ j = 1 by omega] at h

/-- The case of the induction in which the left neighbour of the strand is black with an adjacent
label. If the pairing of the strand is at most `0`, then `e_M ∈ I`; if it is `1`, then its dot
lies in `I`. -/
lemma mem_of_adj (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) {i j : V}
    (hij : Γ.Adj i j)
    (ih : ∀ q < adjRight k, ∀ (N : KLRWObject P) (a : V), N.IsMinusculeBefore q →
      N.strandSeq q = .black a → (N.pairingBefore q a ≤ 0 → idemMorph θ N ∈ I) ∧
        (N.pairingBefore q a = 1 → wordMorph θ N [.dot q] ∈ I))
    (h0 : ∀ q : Fin P.numStrands, q.val = 0 → (M.strandSeq q).color = .red)
    (hM : M.IsMinusculeBefore (adjRight k)) (hk : M.AtCross k (.black i) (.black j))
    (hi1 : M.pairingBefore (adjLeft k) i = 1) :
    (M.pairingBefore (adjRight k) j ≤ 0 → idemMorph θ M ∈ I) ∧
      (M.pairingBefore (adjRight k) j = 1 → wordMorph θ M [.dot (adjRight k)] ∈ I) := by
  have hlt : adjLeft k < adjRight k := Nat.lt_succ_self k.val
  have hML := hM.of_le hlt.le
  rw [M.pairingBefore_adjRight, hk.1, StrandData.pairing_black_of_adj hij]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hge, hrun⟩ := hML.neg_one_le_pairingBefore h0 j
    obtain ⟨q, hq, hq0, hqj, hfar⟩ := hrun (by omega)
    rw [Fin.lt_def, val_adjLeft] at hq
    exact idemMorph_mem_of_adj_of_far_between hr ht hij
      (fun q hq N a h₁ h₂ => (ih q hq N a h₁ h₂).1) (k.val - q.val - 1) (by omega) hq0 hM hk hqj
      (by omega) hfar
  · refine wordMorph_dot_mem_of_adj ht hij hk ?_ ((ih _ hlt M i hML hk.1).2 hi1)
    refine (ih _ hlt _ j (hML.afterCross_of_le le_rfl)
      (KLRWObject.afterCross_strandSeq_adjLeft hk.2)).1 ?_
    rw [M.pairingBefore_afterCross_of_ne hlt.ne]
    omega

/-- The case of the induction in which the left neighbour of the strand is black. If the pairing
of the strand is at most `0`, then `e_M ∈ I`; if it is `1`, then its dot lies in `I`. -/
lemma mem_of_black (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) {i j : V}
    (ih : ∀ q < adjRight k, ∀ (N : KLRWObject P) (a : V), N.IsMinusculeBefore q →
      N.strandSeq q = .black a → (N.pairingBefore q a ≤ 0 → idemMorph θ N ∈ I) ∧
        (N.pairingBefore q a = 1 → wordMorph θ N [.dot q] ∈ I))
    (h0 : ∀ q : Fin P.numStrands, q.val = 0 → (M.strandSeq q).color = .red)
    (hM : M.IsMinusculeBefore (adjRight k)) (hk : M.AtCross k (.black i) (.black j))
    (hi1 : M.pairingBefore (adjLeft k) i = 1) :
    (M.pairingBefore (adjRight k) j ≤ 0 → idemMorph θ M ∈ I) ∧
      (M.pairingBefore (adjRight k) j = 1 → wordMorph θ M [.dot (adjRight k)] ∈ I) := by
  have hlt : adjLeft k < adjRight k := Nat.lt_succ_self k.val
  have hML := hM.of_le hlt.le
  by_cases hadj : Γ.Adj i j
  · exact mem_of_adj hr ht hadj ih h0 hM hk hi1
  rcases eq_or_ne i j with rfl | hij
  · refine ⟨fun _ => idemMorph_mem_of_sameBlack hr hk ((ih _ hlt M i hML hk.1).2 hi1), ?_⟩
    rw [M.pairingBefore_adjRight, hk.1, hi1, StrandData.pairing_black_self]
    exact fun h => absurd h (by decide)
  · have hfar : M.IsFarCross k := ⟨i, j, hk, hij, hadj⟩
    have h := ih _ hlt _ j (hML.afterCross_of_le le_rfl)
      (KLRWObject.afterCross_strandSeq_adjLeft hk.2)
    rw [M.pairingBefore_afterCross_of_ne hlt.ne] at h
    rw [M.pairingBefore_adjRight, hk.1, StrandData.pairing_black_of_far hij hadj, add_zero]
    exact ⟨fun h' => idemMorph_mem_of_isFarCross hfar (h.1 h'),
      fun h' => wordMorph_dot_mem_of_isFarCross hfar (h.2 h')⟩

/-- **The main induction.** Let `I` be a two-sided ideal that contains the idempotents of the left
violated objects. Let the strands of `M` to the left of the position `p` be minuscule, and let the
strand at `p` be black with label `j`. If its pairing is at most `0`, then `e_M ∈ I`; if it is
`1`, then the dot on this strand lies in `I`. -/
theorem idemMorph_mem_and_dot_mem_of_isMinusculeBefore (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (hI : ∀ N : KLRWObject P, IsLeftViolated N → idemMorph θ N ∈ I) (p : Fin P.numStrands)
    (M : KLRWObject P) (j : V) (hM : M.IsMinusculeBefore p) (hp : M.strandSeq p = .black j) :
    (M.pairingBefore p j ≤ 0 → idemMorph θ M ∈ I) ∧
      (M.pairingBefore p j = 1 → wordMorph θ M [.dot p] ∈ I) := by
  induction p using WellFoundedLT.induction generalizing M j with
  | ind p ih =>
    by_cases hv : IsLeftViolated M
    · exact ⟨fun _ => hI M hv, fun _ => wordMorph_append_append_mem [.dot p] [] [] (hI M hv)⟩
    have h0 (q : Fin P.numStrands) (hq : q.val = 0) : (M.strandSeq q).color = .red :=
      (StrandColor.eq_black_or_eq_red _).resolve_left fun h =>
        hv ⟨q.pos, by rwa [show (⟨0, q.pos⟩ : Fin P.numStrands) = q from Fin.ext hq.symm]⟩
    obtain ⟨k, rfl⟩ := exists_adjRight_eq (Nat.pos_of_ne_zero fun h => by
      simpa [hp] using h0 p h)
    rcases Nat.eq_zero_or_pos k.val with hk | hk
    · exact mem_of_red_of_val_eq_zero hu hI hk (h0 (adjLeft k) hk) hp
    · obtain ⟨i, hi, hi1⟩ := hM (adjLeft k) (Nat.lt_succ_self k.val) hk
      exact mem_of_black hr ht ih h0 hM ⟨hi, hp⟩ hi1

end Induction

/-! ## The vanishing theorems -/

variable [DecidableRel Γ.Adj]
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

include hr ht hu in
/-- **Vanishing of an idempotent.** Let the strands of `M` to the left of the position `p` be
minuscule, and let the strand at `p` be black with label `j` and pairing at most `0`. Then `e_M`
lies in the two-sided ideal `A f A` of the violated idempotent. -/
theorem idemMorph_mem_span_violatedIdem_of_pairingBefore_nonpos {M : KLRWObject P}
    {p : Fin P.numStrands} {j : V} (hM : M.IsMinusculeBefore p) (hp : M.strandSeq p = .black j)
    (h : M.pairingBefore p j ≤ 0) : idemMorph θ M ∈ TwoSidedIdeal.span {violatedIdem θ P} :=
  (idemMorph_mem_and_dot_mem_of_isMinusculeBefore hr ht hu
    (fun _ hN => idemMorph_mem_span_violatedIdem_of_isViolated (.inr hN)) p M j hM hp).1 h

include hr ht hu in
/-- **Vanishing of a dot.** Let the strands of `M` to the left of the position `p` be minuscule,
and let the strand at `p` be black with label `j` and pairing `1`. Then the dot on this strand
lies in the two-sided ideal `A f A` of the violated idempotent. -/
theorem wordMorph_dot_mem_span_violatedIdem_of_pairingBefore_eq_one {M : KLRWObject P}
    {p : Fin P.numStrands} {j : V} (hM : M.IsMinusculeBefore p) (hp : M.strandSeq p = .black j)
    (h : M.pairingBefore p j = 1) :
    wordMorph θ M [.dot p] ∈ TwoSidedIdeal.span {violatedIdem θ P} :=
  (idemMorph_mem_and_dot_mem_of_isMinusculeBefore hr ht hu
    (fun _ hN => idemMorph_mem_span_violatedIdem_of_isViolated (.inr hN)) p M j hM hp).2 h

/-! ## Minuscule states -/

namespace KLRWObject.IsMinuscule

variable {M : KLRWObject P}

/-- A far crossing of a minuscule state leads to a minuscule state. -/
lemma afterCross (hM : M.IsMinuscule) {k : Fin (P.numStrands - 1)} (hk : M.IsFarCross k) :
    (M.afterCross k).IsMinuscule := by
  have hseq (p) : (M.afterCross k).strandSeq p = M.strandSeq (adjSwap k p) := by
    rw [M.afterCross_strandSeq hk.not_bothRed, Function.comp_apply]
  obtain ⟨i, j, ⟨hL, hR⟩, -⟩ := id hk
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p i hp => ?_⟩
  · have hk0 : k.val ≠ 0 := fun h => by
      simpa [hL] using hM.color_eq_red_of_val_eq_zero (adjLeft k) h
    rw [hseq, adjSwap_apply_of_ne k (Fin.ne_of_val_ne (by rw [val_adjLeft]; omega))
      (Fin.ne_of_val_ne (by rw [val_adjRight]; omega))]
    exact hM.color_eq_red_of_val_eq_zero p hp
  · rw [hseq] at hp
    have h₁ : p ≠ adjLeft k := by rintro rfl; simp [hR] at hp
    have h₂ : p ≠ adjRight k := by rintro rfl; simp [hL] at hp
    rw [adjSwap_apply_of_ne k h₁ h₂] at hp
    exact hM.val_eq_zero_or_of_color_eq_red p hp
  · rw [hseq] at hp
    rw [hk.pairingBefore_afterCross hp, hM.pairingBefore_eq_one _ i hp]

/-- A word of far crossings of a minuscule state leads to a minuscule state. -/
lemma strandGenSeqEnd (hM : M.IsMinuscule) {w : List (Fin (P.numStrands - 1))}
    (hw : M.IsFarWord w) : (strandGenSeqEnd M (w.map .cross)).IsMinuscule := by
  induction w with
  | nil => exact hM
  | cons k w ih => exact (ih hw.1).afterCross hw.2

/-- Two neighbouring black strands of a minuscule state have distinct labels. -/
lemma not_sameBlack (hM : M.IsMinuscule) (k : Fin (P.numStrands - 1)) (i : V) :
    ¬ M.SameBlack k i := by
  rintro ⟨hL, hR⟩
  have h := hM.pairingBefore_eq_one _ i hR
  rw [M.pairingBefore_adjRight, hM.pairingBefore_eq_one _ i hL, hL,
    StrandData.pairing_black_self] at h
  exact absurd h (by decide)

include hr ht hu in
/-- Every dot on a minuscule state lies in the two-sided ideal `A f A`. -/
theorem wordMorph_dot_mem_span_violatedIdem (hM : M.IsMinuscule) (p : Fin P.numStrands) :
    wordMorph θ M [.dot p] ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  rcases hs : M.strandSeq p with i | m
  · exact wordMorph_dot_mem_span_violatedIdem_of_pairingBefore_eq_one hr ht hu
      (hM.isMinusculeBefore p) hs (hM.pairingBefore_eq_one p i hs)
  · rw [wordMorph_dot_on_red θ (by rw [hs]; rfl)]
    exact zero_mem _

/-- A crossing of a red and a black strand of a minuscule state leads to a violated state, because
a red strand of a minuscule state is the first or the last strand. -/
lemma isViolated_afterCross (hM : M.IsMinuscule) {k : Fin (P.numStrands - 1)}
    (h : (M.strandSeq (adjLeft k)).color ≠ (M.strandSeq (adjRight k)).color) :
    IsViolated (M.afterCross k) := by
  have hL := hM.val_eq_zero_or_of_color_eq_red (adjLeft k)
  have hR := hM.val_eq_zero_or_of_color_eq_red (adjRight k)
  rw [val_adjLeft] at hL
  rw [val_adjRight] at hR
  rcases StrandColor.eq_black_or_eq_red (M.strandSeq (adjLeft k)).color with hc | hc
  · have hred := (StrandColor.eq_black_or_eq_red _).resolve_left (hc ▸ h).symm
    exact .inl ((isRightViolated_afterCross_iff_of_add_two_eq M (by have := hR hred; omega)).2 hc)
  · have hblack := (StrandColor.eq_black_or_eq_red _).resolve_right (hc ▸ h).symm
    exact .inr ((isLeftViolated_afterCross_iff_of_eq_zero M (by have := hL hc; omega)).2 hblack)

include hr ht hu in
/-- **The exits of a minuscule state.** A crossing of a minuscule state that is not far, and
does not cross two red strands, leads to a state whose idempotent lies in the two-sided ideal
`A f A`: the state is violated, or the left strand of the crossing has pairing `0` in it. -/
theorem idemMorph_afterCross_mem_span_violatedIdem (hM : M.IsMinuscule)
    {k : Fin (P.numStrands - 1)} (hk : ¬ M.IsFarCross k) (hred : ¬ M.BothRed k) :
    idemMorph θ (M.afterCross k) ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  by_cases hc : (M.strandSeq (adjLeft k)).color = (M.strandSeq (adjRight k)).color
  swap
  · exact idemMorph_mem_span_violatedIdem_of_isViolated (hM.isViolated_afterCross hc)
  rcases hL : M.strandSeq (adjLeft k) with i | m <;>
    rcases hR : M.strandSeq (adjRight k) with j | m' <;>
    simp only [BothRed, hL, hR, StrandData.color_black, StrandData.color_red, reduceCtorEq,
      and_self, not_true_eq_false] at hc hred
  have hij : i ≠ j := fun h => hM.not_sameBlack k i ⟨hL, h ▸ hR⟩
  have hadj : Γ.Adj i j := by_contra fun h => hk ⟨i, j, ⟨hL, hR⟩, hij, h⟩
  have h1 := hM.pairingBefore_eq_one _ j hR
  rw [M.pairingBefore_adjRight, hL, StrandData.pairing_black_of_adj hadj] at h1
  refine idemMorph_mem_span_violatedIdem_of_pairingBefore_nonpos hr ht hu
    ((hM.isMinusculeBefore _).afterCross_of_le le_rfl) (afterCross_strandSeq_adjLeft hR) ?_
  rw [M.pairingBefore_afterCross_of_ne (adjLeft_ne_adjRight k)]
  omega

end KLRWObject.IsMinuscule

/-! ## A black strand that crosses freely -/

omit [DecidableRel Γ.Adj] in
/-- **A black strand that crosses freely to the left end.** If every strand left of the black
strand labeled `j` at the position `p` of `M` is black with a label different from and not
adjacent to `j`, or red with a weight that pairs to zero with `j`, then the idempotent of `M`
lies in the two-sided ideal of the violated idempotent. -/
theorem idemMorph_mem_span_violatedIdem_of_forall_lt {M : KLRWObject P} {p : Fin P.numStrands}
    {j : V} (hp : M.strandSeq p = .black j)
    (h : ∀ q < p, (∃ i, M.strandSeq q = .black i ∧ i ≠ j ∧ ¬ Γ.Adj i j) ∨
      ∃ m, M.strandSeq q = .red m ∧ P.redStrands m j = 0) :
    idemMorph θ M ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  induction p using WellFoundedLT.induction generalizing M with
  | ind p ih =>
    rcases Nat.eq_zero_or_pos p.val with h0 | h0
    · refine idemMorph_mem_span_violatedIdem_of_isViolated (.inr ⟨h0 ▸ p.isLt, ?_⟩)
      rw [← show p = ⟨0, h0 ▸ p.isLt⟩ from Fin.ext h0, hp]
      rfl
    obtain ⟨k, rfl⟩ := exists_adjRight_eq h0
    have hlt : adjLeft k < adjRight k := Nat.lt_succ_self k.val
    have hcross := ih _ hlt (KLRWObject.afterCross_strandSeq_adjLeft hp) fun q hq => by
      rw [KLRWObject.afterCross_strandSeq_of_ne hq.ne (hq.trans hlt).ne]
      exact h q (hq.trans hlt)
    obtain ⟨i, hi, hij, hadj⟩ | ⟨m, hm, hm0⟩ := h _ hlt
    · exact idemMorph_mem_of_isFarCross ⟨i, j, ⟨hi, hp⟩, hij, hadj⟩ hcross
    · exact idemMorph_mem_of_atCross_red ⟨hm, hp⟩ hm0 hcross

end KLRW
