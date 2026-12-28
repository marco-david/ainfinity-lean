/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.PairingCross
public import KLRW.Minuscule.Transfer

/-! # Idempotents and dots that vanish modulo the violated idempotent

Let `A` be the KLRW algebra and `f` the violated idempotent. The parameters are units. This file
shows that modulo the two-sided ideal `A f A` the dots on a minuscule state vanish, and so do the
idempotents of the states that a crossing reaches when it leaves the minuscule states. Here `e_M` is
the idempotent of the object `M`, and the pairing of a black strand with label `j` is the pairing
`KLRW.KLRWObject.pairingBefore` of the simple coroot of `j` with the weight to the left of the
strand.

## Main statements

* `KLRW.idemMorph_mem_span_violatedIdem_of_pairingBefore_nonpos`: if the strands to the left of
  a black strand are minuscule and its pairing is at most `0`, then `e_M ∈ A f A`.
* `KLRW.wordMorph_dot_mem_span_violatedIdem_of_pairingBefore_eq_one`: if its pairing is `1`, then
  the dot on this strand lies in `A f A`.
* `KLRW.KLRWObject.IsMinuscule.wordMorph_dot_mem_span_violatedIdem`: every dot on a minuscule
  state lies in `A f A`.
* `KLRW.KLRWObject.IsMinuscule.idemMorph_afterCross_mem_span_violatedIdem`: a crossing of a
  minuscule state that is not far, and not a crossing of two red strands, leads to a state whose
  idempotent lies in `A f A`.

The relations that these proofs use are in `KLRW/Minuscule/Transfer.lean`, and the pairings after a
crossing in `KLRW/Minuscule/PairingCross.lean`.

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
    have hlR : adjRight l < adjRight k := hlL.trans (adjLeft_lt_adjRight k)
    obtain ⟨a, ha, haj, hadj⟩ := hfar (adjRight l) (adjLeft_lt_adjRight l) hlL
    have hl : M.IsFarCross l := ⟨j, a, ⟨hq, ha⟩, haj.symm, fun h => hadj h.symm⟩
    refine idemMorph_mem_of_isFarCross hl (ihd (q := adjRight l) (by rw [val_adjRight]; omega)
      (Nat.succ_pos l.val) (hM.afterCross_of_isFarCross hl hq0 hlR) ⟨?_, ?_⟩ ?_ ?_
      fun s h₁ h₂ => ?_)
    · rw [KLRWObject.afterCross_strandSeq_of_lt hlL, hk.1]
    · rw [KLRWObject.afterCross_strandSeq_of_lt hlR, hk.2]
    · rw [hl.strandSeq_afterCross, adjSwap_adjRight, hq]
    · rwa [M.pairingBefore_afterCross_of_ne hlL.ne']
    · rw [KLRWObject.afterCross_strandSeq_of_lt h₁]
      exact hfar s ((adjLeft_lt_adjRight l).trans h₁) h₂

/-- The case of the induction in which the left neighbour of the strand is the first strand, which
is red. If the pairing of the strand is at most `0`, then `e_M ∈ I`; if it is `1`, then its dot
lies in `I`. -/
lemma idemMorph_mem_and_dot_mem_of_red_of_val_eq_zero (hu : ∀ i, IsUnit (θ.u i))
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

@[deprecated (since := "2026-12-28")]
alias mem_of_red_of_val_eq_zero := idemMorph_mem_and_dot_mem_of_red_of_val_eq_zero

/-- The case of the induction in which the left neighbour of the strand is black with an adjacent
label. If the pairing of the strand is at most `0`, then `e_M ∈ I`; if it is `1`, then its dot
lies in `I`. -/
lemma idemMorph_mem_and_dot_mem_of_adj (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) {i j : V} (hij : Γ.Adj i j)
    (ih : ∀ q < adjRight k, ∀ (N : KLRWObject P) (a : V), N.IsMinusculeBefore q →
      N.strandSeq q = .black a → (N.pairingBefore q a ≤ 0 → idemMorph θ N ∈ I) ∧
        (N.pairingBefore q a = 1 → wordMorph θ N [.dot q] ∈ I))
    (h0 : ∀ q : Fin P.numStrands, q.val = 0 → (M.strandSeq q).color = .red)
    (hM : M.IsMinusculeBefore (adjRight k)) (hk : M.AtCross k (.black i) (.black j))
    (hi1 : M.pairingBefore (adjLeft k) i = 1) :
    (M.pairingBefore (adjRight k) j ≤ 0 → idemMorph θ M ∈ I) ∧
      (M.pairingBefore (adjRight k) j = 1 → wordMorph θ M [.dot (adjRight k)] ∈ I) := by
  have hlt := adjLeft_lt_adjRight k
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

@[deprecated (since := "2026-12-28")]
alias mem_of_adj := idemMorph_mem_and_dot_mem_of_adj

/-- The case of the induction in which the left neighbour of the strand is black. If the pairing
of the strand is at most `0`, then `e_M ∈ I`; if it is `1`, then its dot lies in `I`. -/
lemma idemMorph_mem_and_dot_mem_of_black (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) {i j : V}
    (ih : ∀ q < adjRight k, ∀ (N : KLRWObject P) (a : V), N.IsMinusculeBefore q →
      N.strandSeq q = .black a → (N.pairingBefore q a ≤ 0 → idemMorph θ N ∈ I) ∧
        (N.pairingBefore q a = 1 → wordMorph θ N [.dot q] ∈ I))
    (h0 : ∀ q : Fin P.numStrands, q.val = 0 → (M.strandSeq q).color = .red)
    (hM : M.IsMinusculeBefore (adjRight k)) (hk : M.AtCross k (.black i) (.black j))
    (hi1 : M.pairingBefore (adjLeft k) i = 1) :
    (M.pairingBefore (adjRight k) j ≤ 0 → idemMorph θ M ∈ I) ∧
      (M.pairingBefore (adjRight k) j = 1 → wordMorph θ M [.dot (adjRight k)] ∈ I) := by
  have hlt := adjLeft_lt_adjRight k
  have hML := hM.of_le hlt.le
  by_cases hadj : Γ.Adj i j
  · exact idemMorph_mem_and_dot_mem_of_adj hr ht hadj ih h0 hM hk hi1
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

@[deprecated (since := "2026-12-28")]
alias mem_of_black := idemMorph_mem_and_dot_mem_of_black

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
    have h0 := KLRWObject.not_isLeftViolated_iff.1 hv
    obtain ⟨k, rfl⟩ := exists_adjRight_eq (Nat.pos_of_ne_zero fun h => by
      simpa [hp] using h0 p h)
    rcases Nat.eq_zero_or_pos k.val with hk | hk
    · exact idemMorph_mem_and_dot_mem_of_red_of_val_eq_zero hu hI hk (h0 (adjLeft k) hk) hp
    · obtain ⟨i, hi, hi1⟩ := hM (adjLeft k) (adjLeft_lt_adjRight k) hk
      exact idemMorph_mem_and_dot_mem_of_black hr ht ih h0 hM ⟨hi, hp⟩ hi1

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

include hr ht hu in
/-- Every dot on a minuscule state lies in the two-sided ideal `A f A`. -/
theorem wordMorph_dot_mem_span_violatedIdem (hM : M.IsMinuscule) (p : Fin P.numStrands) :
    wordMorph θ M [.dot p] ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  rcases hs : M.strandSeq p with i | m
  · exact wordMorph_dot_mem_span_violatedIdem_of_pairingBefore_eq_one hr ht hu
      (hM.isMinusculeBefore p) hs (hM.pairingBefore_eq_one p i hs)
  · rw [wordMorph_dot_on_red θ (by rw [hs]; rfl)]
    exact zero_mem _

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

end KLRW
