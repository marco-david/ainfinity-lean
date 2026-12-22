/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.Vanishing
public import KLRW.SlOmega1.Structure

/-! # Objects with one reversed edge factor through violated objects

Let `f` be the sum of the idempotents of the violated objects of a KLRW algebra `A`. If a black
strand of an object `M` crosses every strand to its left with trivial bigon relation (the other
strand is black with a different, not adjacent label, or red with a weight that pairs to zero
with the label), then it can be moved to the left end, and the idempotent of `M` lies in `A f A`
(`KLRW.idemMorph_mem_span_violatedIdem_of_forall_lt`).

For `sl_{n+2}` and `ω₁` this applies to the objects with exactly one reversed edge
(`KLRW.SlOmega1.idemMorph_mem_span_violatedIdem_of_card_eq_one`): these are the objects of the
summands of homological degree one of the resolution of the cup module.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}

/-- The red analogue of `idemMorph_mem_of_isFarCross`: the crossing of a red strand and a black
strand whose label pairs to zero with the red weight is invertible, so `e_M ∈ I` if the crossed
object has its idempotent in `I`. -/
lemma idemMorph_mem_of_atCross_red {I : TwoSidedIdeal (KLRWAlg θ P)} {M : KLRWObject P}
    {k : Fin (P.numStrands - 1)} {m : Fin numRed} {j : V}
    (hk : M.AtCross k (.red m) (.black j)) (hm : P.redStrands m j = 0)
    (h : idemMorph θ (M.afterCross k) ∈ I) : idemMorph θ M ∈ I := by
  have hbigon := wordMorph_bigon_red_left θ hk
  rw [hm, pow_zero, one_smul, List.replicate_zero, wordMorph_nil] at hbigon
  rw [← hbigon]
  exact wordMorph_append_append_mem [.cross k] [] [.cross k] h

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

namespace SlOmega1

variable {n : ℕ} {θ : KLRWParams S (SimpleGraph.pathGraph (n + 1))}

/-! ## The order of the strands along edges that are not reversed -/

/-- If no edge between the vertices `a < b` of the path is reversed, then `a` is left of `b`. -/
lemma before_pathStrand_of_forall_notMem {M : KLRWObject (structureA n)} {a b : Fin (n + 3)}
    (hab : a < b) (h : ∀ e : Fin (n + 2), a ≤ e.castSucc → e.succ ≤ b → e ∉ reversedEdges M) :
    M.Before (pathStrand n a) (pathStrand n b) := by
  induction b using Fin.induction with
  | zero => exact absurd hab (Fin.not_lt_zero a)
  | succ c ih =>
    have hc := notMem_reversedEdges.1 (h c (Fin.le_castSucc_iff.2 hab) le_rfl)
    rcases (Fin.le_castSucc_iff.2 hab).eq_or_lt with rfl | hac
    · exact hc
    · exact (ih hac fun e h₁ h₂ => h e h₁ (h₂.trans c.castSucc_lt_succ.le)).trans
        (blackStrands_structureA_le_one n) hc

/-- If `e` is the only reversed edge, then only vertices before `e` are left of the vertex
`e + 1`. -/
lemma lt_castSucc_of_before_succ {M : KLRWObject (structureA n)} {e : Fin (n + 2)}
    (hM : reversedEdges M = {e}) {a : Fin (n + 3)}
    (ha : M.Before (pathStrand n a) (pathStrand n e.succ)) : a < e.castSucc := by
  have he : e ∈ reversedEdges M := hM ▸ Finset.mem_singleton_self e
  by_contra! hea
  rcases hea.eq_or_lt with rfl | hea
  · exact ha.asymm (blackStrands_structureA_le_one n) (mem_reversedEdges.1 he)
  rcases (Fin.castSucc_lt_iff_succ_le.1 hea).eq_or_lt with rfl | hea
  · exact M.not_before_self (blackStrands_structureA_le_one n) _ ha
  refine ha.asymm (blackStrands_structureA_le_one n) (before_pathStrand_of_forall_notMem hea ?_)
  rintro f hf - hfe
  obtain rfl := Finset.mem_singleton.1 (hM ▸ hfe)
  exact hf.not_gt f.castSucc_lt_succ

/-- If `e` is the only reversed edge, then only vertices after `e + 1` are right of the vertex
`e`. -/
lemma succ_lt_of_castSucc_before {M : KLRWObject (structureA n)} {e : Fin (n + 2)}
    (hM : reversedEdges M = {e}) {a : Fin (n + 3)}
    (ha : M.Before (pathStrand n e.castSucc) (pathStrand n a)) : e.succ < a := by
  have he : e ∈ reversedEdges M := hM ▸ Finset.mem_singleton_self e
  by_contra! hea
  rcases hea.eq_or_lt with rfl | hea
  · exact ha.asymm (blackStrands_structureA_le_one n) (mem_reversedEdges.1 he)
  rcases (Fin.le_castSucc_iff.2 hea).eq_or_lt with rfl | hea
  · exact M.not_before_self (blackStrands_structureA_le_one n) _ ha
  refine ha.asymm (blackStrands_structureA_le_one n) (before_pathStrand_of_forall_notMem hea ?_)
  rintro f - hf hfe
  obtain rfl := Finset.mem_singleton.1 (hM ▸ hfe)
  exact hf.not_gt f.castSucc_lt_succ

/-! ## Objects with one reversed edge -/

/-- The vertices of the path before the left neighbour of the black strand `i` cross this strand
with trivial bigon relation. -/
lemma pathStrand_far_of_lt {a : Fin (n + 3)} {i : Fin (n + 1)} (h : a.val < i.val) :
    (∃ i', pathStrand n a = .black i' ∧ i' ≠ i ∧ ¬ (SimpleGraph.pathGraph (n + 1)).Adj i' i) ∨
      ∃ m, pathStrand n a = .red m ∧ (structureA n).redStrands m i = 0 := by
  rcases Nat.eq_zero_or_pos a.val with ha | ha
  · refine .inr ⟨0, ite_eq_left ha, ?_⟩
    rw [redStrands_structureA_zero, ite_eq_right fun hi => by simp [hi] at h]
  · refine .inl ⟨⟨a.val - 1, by omega⟩, ?_, Fin.ne_of_val_ne (by dsimp only; omega), ?_⟩
    · rw [pathStrand, ite_eq_right ha.ne', dite_eq_left (by omega)]
    · rw [SimpleGraph.pathGraph_adj]
      simp only [not_or]
      omega

/-- If only the last edge is reversed, then the last black strand is at the right end. -/
lemma isRightViolated_of_reversedEdges_eq_last {M : KLRWObject (structureA n)}
    (hM : reversedEdges M = {Fin.last (n + 1)}) : IsRightViolated M := by
  have hpos : 0 < (structureA n).numStrands := by rw [numStrands_structureA]; omega
  obtain ⟨p, hp⟩ := exists_strandSeq_eq_pathStrand M (Fin.last (n + 1)).castSucc
  obtain ⟨a, ha⟩ := exists_pathStrand_eq M ⟨_, Nat.sub_one_lt_of_lt hpos⟩
  have hlast : p = ⟨_, Nat.sub_one_lt_of_lt hpos⟩ := by
    refine (Fin.le_def.2 (Nat.le_sub_one_of_lt p.isLt)).eq_of_not_lt fun hlt => ?_
    exact (succ_lt_of_castSucc_before hM ⟨p, _, hlt, hp, ha.symm⟩).not_ge (Fin.le_last a)
  refine ⟨hpos, ?_⟩
  rw [← hlast, hp, ← Fin.succ_last, pathStrand_succ_castSucc]
  rfl

/-- If only the edge `i`, which ends at the black strand `i`, is reversed, then this strand
crosses freely to the left end. -/
lemma idemMorph_mem_span_violatedIdem_of_reversedEdges_eq {M : KLRWObject (structureA n)}
    {i : Fin (n + 1)} (hM : reversedEdges M = {i.castSucc}) :
    idemMorph θ M ∈ TwoSidedIdeal.span {violatedIdem θ (structureA n)} := by
  obtain ⟨p, hp⟩ := exists_strandSeq_eq_pathStrand M i.castSucc.succ
  refine idemMorph_mem_span_violatedIdem_of_forall_lt (p := p) (j := i) ?_ fun q hq => ?_
  · rw [hp, Fin.succ_castSucc, pathStrand_succ_castSucc]
  · obtain ⟨a, ha⟩ := exists_pathStrand_eq M q
    rw [← ha]
    exact pathStrand_far_of_lt (lt_castSucc_of_before_succ hM ⟨q, p, hq, ha.symm, hp⟩)

/-- **An object with exactly one reversed edge factors through violated objects**: its idempotent
lies in the two-sided ideal of the violated idempotent. -/
theorem idemMorph_mem_span_violatedIdem_of_card_eq_one {M : KLRWObject (structureA n)}
    (hM : (reversedEdges M).card = 1) :
    idemMorph θ M ∈ TwoSidedIdeal.span {violatedIdem θ (structureA n)} := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 hM
  induction e using Fin.lastCases with
  | last =>
    exact idemMorph_mem_span_violatedIdem_of_isViolated
      (.inl (isRightViolated_of_reversedEdges_eq_last he))
  | cast i => exact idemMorph_mem_span_violatedIdem_of_reversedEdges_eq he

end SlOmega1

end KLRW
