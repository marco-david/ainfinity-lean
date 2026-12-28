/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.Ideal
public import KLRW.Standard.CycleSlide

/-! # Correction terms for a strand that moves to the right

Let `W` be a state and `a ≤ q` two positions, and consider the diagram `KLRW.pushRightMorph θ W a q`
in which a strand moves to the right, from the position `a` to the position `q` of `W`. This file
moves crossings and dots from the top of this diagram to its bottom in the cases in which the
relations of the KLRW algebra have a correction term. In every correction term, the moving strand
stops early, and another strand with the same label moves right to `q` in its place. So the
correction terms are left multiples of the diagrams
`conormalMorph θ (W.pullLeft a q) [] (cycleWord s q)` with `a < s`. For a red strand, only the
pairing `1` is treated; this is the case that standard states need.

## Main statements

* `KLRW.wordMorph_cross_mul_pushRightMorph_sub_of_adj`,
  `KLRW.wordMorph_cross_mul_pushRightMorph_sub_of_red`: the correction term for a crossing of two
  strands that the moving strand has passed, as an exact identity.
* `KLRW.wordMorph_cross_mul_pushRightMorph_sub_mem_span`: this correction term is a left multiple
  of the diagram in which the strand at the position `k + 2` of `W.pullLeft a q` moves right to
  `q`.
* `KLRW.wordMorph_dot_mul_pushRightMorph_sub_mem_span`: a dot on the moving strand slides to the
  bottom, up to left multiples of the diagrams in which another strand with the same label moves
  right to `q`.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]

/-! ## The correction term of a crossing above the moving strand -/

section Corrections

variable (θ : KLRWParams S Γ) {W : KLRWObject P} {a : ℕ} {k k' : Fin (P.numStrands - 1)}

/-- If the braid relation at the state `N`, in which the moving strand is at the position `b`, has
the correction term `c • e_N`, then the crossing `b` above the moving strand has the correction term
`c` times the diagram without the two crossings of the moving strand with the strands of the
crossing `b`. -/
lemma wordMorph_cross_mul_pushRightMorph_sub_of_braid {q : ℕ} {b : Fin (P.numStrands - 2)}
    (hab : a ≤ b.val) (hbq : b.val + 1 < q) {c : S}
    (hend : strandGenSeqEnd (W.pullLeft b.val q) [.cross (braidCrossLeft b),
      .cross (braidCrossRight b), .cross (braidCrossLeft b)] = W.pullLeft b.val q)
    (hbraid : wordMorph θ (W.pullLeft b.val q) [.cross (braidCrossLeft b),
        .cross (braidCrossRight b), .cross (braidCrossLeft b)] =
      wordMorph θ (W.pullLeft b.val q) [.cross (braidCrossRight b), .cross (braidCrossLeft b),
        .cross (braidCrossRight b)] + c • wordMorph θ (W.pullLeft b.val q) []) :
    wordMorph θ W [.cross (braidCrossLeft b)] * pushRightMorph θ W a q -
        pushRightMorph θ (W.afterCross (braidCrossLeft b)) a q *
          wordMorph θ (W.pullLeft a q) [.cross (braidCrossRight b)] =
      c • conormalMorph θ (W.pullLeft a q) [] (cycleWord (b.val + 2) q ++ cycleWord a b.val) := by
  have hcomm := wordMorph_map_cross_append_comm (u := (cycleWord a b.val).reverse)
    (v := (cycleWord (b.val + 2) q).reverse) θ (W.pullLeft a q) (by
      simp only [List.mem_reverse, mem_cycleWord]
      omega)
  rw [wordMorph_cross_mul_pushRightMorph_sub θ W hab hbq, hend, hbraid, add_sub_cancel_left,
    mul_smul_comm, smul_mul_assoc, wordMorph_nil, wordMorph_mul_idemMorph,
    wordMorph_mul_wordMorph θ _ _ (W.strandGenSeqEnd_pullLeft_of_le hab (by omega)), ← hcomm,
    conormalMorph_nil_eq_wordMorph, List.reverse_append, List.map_append]

variable {q : Fin P.numStrands}

/-- **The correction term for a black strand with an adjacent label.** The moving strand and the
strand at the position `k + 1` of `W` have the label `i`, and the strand at `k` has a label `j`
that is adjacent to `i`. In the correction term, the moving strand stops at the position `k`, and
the strand at `k + 1`, which is at the position `k + 2` of `W.pullLeft a q`, moves right to `q` in
its place. -/
theorem wordMorph_cross_mul_pushRightMorph_sub_of_adj {i j : V} (hij : Γ.Adj i j)
    (hq : W.strandSeq q = .black i) (hkR : W.strandSeq (adjRight k) = .black i)
    (hkL : W.strandSeq (adjLeft k) = .black j) (hk : k'.val = k.val + 1) (hak : a ≤ k.val)
    (hkq : k.val + 1 < q.val) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a q.val -
        pushRightMorph θ (W.afterCross k) a q.val *
          wordMorph θ (W.pullLeft a q.val) [.cross k'] =
      (θ.r i * θ.t ⟨(i, j), hij⟩) • conormalMorph θ (W.pullLeft a q.val) []
        (cycleWord (k.val + 2) q.val ++ cycleWord a k.val) := by
  obtain ⟨b, rfl, rfl⟩ := exists_braidCross_eq hk.symm
  have hb := KLRWObject.atBraid_pullLeft (by rw [hq, StrandData.color_black]) hkq
  rw [hq, ← adjLeft_braidCrossLeft, hkL, ← adjRight_braidCrossLeft, hkR] at hb
  exact wordMorph_cross_mul_pushRightMorph_sub_of_braid θ hak hkq
    (KLRWObject.afterCross_braid_eq_self _ hb) (wordMorph_braid_adjacent' θ ⟨hij, hb⟩)

/-- **The correction term for a red strand.** The moving strand and the strand at the position
`k + 1` of `W` have the label `i`, and the strand at `k` is a red strand whose label has pairing
`1` with `i`. In the correction term, the moving strand stops at the position `k`, and the strand
at `k + 1`, which is at the position `k + 2` of `W.pullLeft a q`, moves right to `q` in its
place. -/
theorem wordMorph_cross_mul_pushRightMorph_sub_of_red {i : V} {m : Fin numRed}
    (hm : P.redStrands m i = 1)
    (hq : W.strandSeq q = .black i) (hkR : W.strandSeq (adjRight k) = .black i)
    (hkL : W.strandSeq (adjLeft k) = .red m) (hk : k'.val = k.val + 1) (hak : a ≤ k.val)
    (hkq : k.val + 1 < q.val) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a q.val -
        pushRightMorph θ (W.afterCross k) a q.val *
          wordMorph θ (W.pullLeft a q.val) [.cross k'] =
      (θ.r i * θ.u i) • conormalMorph θ (W.pullLeft a q.val) []
        (cycleWord (k.val + 2) q.val ++ cycleWord a k.val) := by
  obtain ⟨b, rfl, rfl⟩ := exists_braidCross_eq hk.symm
  have hb := KLRWObject.atBraid_pullLeft (by rw [hq, StrandData.color_black]) hkq
  rw [hq, ← adjLeft_braidCrossLeft, hkL, ← adjRight_braidCrossLeft, hkR] at hb
  have hbraid := wordMorph_braid_red' θ (k := b) (m := m) (i := i) hb
  simp only [hm, pow_one, Finset.sum_range_one, Nat.sub_self, List.replicate_zero,
    List.append_nil] at hbraid
  exact wordMorph_cross_mul_pushRightMorph_sub_of_braid θ hak hkq
    (KLRWObject.afterCross_braid_eq_self _ hb) hbraid

/-- **A crossing of two strands that the moving strand has passed, with correction.** The moving
strand and the strand at the position `k + 1` of `W` have the label `i`, and the strand at `k` is
black with an adjacent label, or red with pairing `1`. Moving the crossing to the bottom gives a
correction term that is a left multiple of the diagram in which the strand at `k + 1`, which is at
the position `k + 2` of `W.pullLeft a q`, moves right to `q`. -/
theorem wordMorph_cross_mul_pushRightMorph_sub_mem_span {i : V}
    (hq : W.strandSeq q = .black i) (hkR : W.strandSeq (adjRight k) = .black i)
    (hkL : (∃ j, W.strandSeq (adjLeft k) = .black j ∧ Γ.Adj i j) ∨
      ∃ m, W.strandSeq (adjLeft k) = .red m ∧ P.redStrands m i = 1)
    (hk : k'.val = k.val + 1) (hak : a ≤ k.val) (hkq : k.val + 1 < q.val) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a q.val -
        pushRightMorph θ (W.afterCross k) a q.val *
          wordMorph θ (W.pullLeft a q.val) [.cross k'] ∈
      Ideal.span {conormalMorph θ (W.pullLeft a q.val) [] (cycleWord (k.val + 2) q.val)} := by
  obtain ⟨j, hj, hij⟩ | ⟨m, hm, hmi⟩ := hkL
  · rw [wordMorph_cross_mul_pushRightMorph_sub_of_adj θ hij hq hkR hj hk hak hkq]
    exact Submodule.smul_of_tower_mem _ _ (conormalMorph_append_mem_span θ _ _ _)
  · rw [wordMorph_cross_mul_pushRightMorph_sub_of_red θ hmi hq hkR hm hk hak hkq]
    exact Submodule.smul_of_tower_mem _ _ (conormalMorph_append_mem_span θ _ _ _)

end Corrections

/-! ## A dot on the moving strand -/

section Dots

variable (θ : KLRWParams S Γ) (W : KLRWObject P)

/-- The first crossing of the moving strand. -/
lemma pushRightMorph_eq_mul_cross {k : Fin (P.numStrands - 1)} {q : ℕ} (hkq : k.val < q) :
    pushRightMorph θ W k.val q =
      pushRightMorph θ W (k.val + 1) q * wordMorph θ (W.pullLeft k.val q) [.cross k] := by
  rw [pushRightMorph_mul_wordMorph θ _ (M := W.pullLeft k.val q) (ops := [.cross k])
    (W.pullLeft_afterCross hkq),
    pushRightMorph_eq_wordMorph, cycleWord_eq_cons hkq, List.reverse_cons, List.map_append]
  rfl

/-- The first crossing of the moving strand commutes with the diagram in which another strand
moves from a position `s > k + 1` to `q`. -/
lemma conormalMorph_mul_cross_mem_span {k : Fin (P.numStrands - 1)} {q s : ℕ} (hkq : k.val < q)
    (hks : k.val + 1 < s) :
    conormalMorph θ (W.pullLeft (k.val + 1) q) [] (cycleWord s q) *
        wordMorph θ (W.pullLeft k.val q) [.cross k] ∈
      Ideal.span {conormalMorph θ (W.pullLeft k.val q) [] (cycleWord s q)} := by
  have hcomm := wordMorph_map_cross_append_comm (u := (cycleWord s q).reverse) (v := [k]) θ
    (W.pullLeft k.val q) (by
      simp only [List.mem_reverse, mem_cycleWord, List.mem_singleton, forall_eq]
      omega)
  rw [conormalMorph_nil_eq_wordMorph θ (W.pullLeft (k.val + 1) q),
    wordMorph_mul_wordMorph θ (W.pullLeft k.val q) _ (ops₂ := [.cross k])
      (W.pullLeft_afterCross hkq)]
  refine hcomm ▸ ?_
  rw [wordMorph_append, ← conormalMorph_nil_eq_wordMorph θ (W.pullLeft k.val q)]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

variable {W}

/-- The difference between `d` above `x * ψ` and a dot below it, for the crossing `ψ` at `k`, is
the sum of the difference for `x` and the difference for `ψ`. -/
lemma mul_cross_sub_eq {M N : KLRWObject P} {k : Fin (P.numStrands - 1)} (h : M.afterCross k = N)
    (d x : KLRWAlg θ P) (p p' : Fin P.numStrands) :
    d * (x * wordMorph θ M [.cross k]) - x * wordMorph θ M [.cross k] * wordMorph θ M [.dot p'] =
      (d * x - x * wordMorph θ N [.dot p]) * wordMorph θ M [.cross k] +
        x * (wordMorph θ M [.dot p, .cross k] - wordMorph θ M [.cross k, .dot p']) := by
  have h₁ : wordMorph θ N [.dot p] * wordMorph θ M [.cross k] =
      wordMorph θ M [.dot p, .cross k] := wordMorph_mul_wordMorph θ _ _ h
  have h₂ : wordMorph θ M [.cross k] * wordMorph θ M [.dot p'] =
      wordMorph θ M [.cross k, .dot p'] := wordMorph_mul_wordMorph θ _ _ rfl
  rw [← h₁, ← h₂]
  noncomm_ring

/-- The dot on the moving strand slides through its first crossing. If the other strand has the
same label, there is a correction term without the crossing. -/
lemma pushRightMorph_mul_dot_cross_sub {k : Fin (P.numStrands - 1)} {q : Fin P.numStrands}
    (hq : (W.strandSeq q).color = .black) (hkq : k.val < q.val) :
    pushRightMorph θ W (k.val + 1) q.val *
        (wordMorph θ (W.pullLeft k.val q.val) [.dot (adjRight k), .cross k] -
          wordMorph θ (W.pullLeft k.val q.val) [.cross k, .dot (adjLeft k)]) = 0 ∨
      W.strandSeq (adjLeft k) = W.strandSeq q ∧ ∃ c : S,
        pushRightMorph θ W (k.val + 1) q.val *
          (wordMorph θ (W.pullLeft k.val q.val) [.dot (adjRight k), .cross k] -
            wordMorph θ (W.pullLeft k.val q.val) [.cross k, .dot (adjLeft k)]) =
          c • conormalMorph θ (W.pullLeft k.val q.val) [] (cycleWord (k.val + 1) q.val) := by
  have hL := KLRWObject.strandSeq_pullLeft_of_eq hq hkq.le (val_adjLeft k)
  have hR := KLRWObject.strandSeq_pullLeft_of_mem hq (le_refl (adjLeft k).val) hkq
    (val_adjRight k)
  rw [val_adjLeft] at hR
  by_cases h : ∃ i, (W.pullLeft k.val q.val).SameBlack k i
  · obtain ⟨i, hi⟩ := h
    have hs : W.pullLeft (k.val + 1) q.val = W.pullLeft k.val q.val :=
      (W.pullLeft_afterCross hkq).symm.trans (KLRWObject.afterCross_of_sameBlack _ hi)
    refine .inr ⟨hR.symm.trans (hi.2.trans (hi.1.symm.trans hL)), -θ.r i, ?_⟩
    rw [wordMorph_dot_cross_right θ hi, sub_sub_cancel_left, pushRightMorph, hs, wordMorph_nil,
      mul_neg, mul_smul_comm, neg_smul, conormalMorph_nil_eq_wordMorph, wordMorph_mul_idemMorph]
  · rw [wordMorph_dot_slide_right θ (not_exists.mp h), sub_self, mul_zero]
    exact .inl rfl

/-- The induction step for `KLRW.wordMorph_dot_mul_pushRightMorph_sub_mem_span`: one more crossing
at the beginning of the path. -/
lemma wordMorph_dot_mul_pushRightMorph_sub_mem_span_of_succ {k : Fin (P.numStrands - 1)}
    {q : Fin P.numStrands} (hq : (W.strandSeq q).color = .black) (hkq : k.val < q.val)
    (ih : wordMorph θ W [.dot q] * pushRightMorph θ W (k.val + 1) q.val -
        pushRightMorph θ W (k.val + 1) q.val *
          wordMorph θ (W.pullLeft (k.val + 1) q.val) [.dot (adjRight k)] ∈
      Ideal.span {y | ∃ s : Fin P.numStrands, k.val + 1 ≤ s.val ∧ s.val < q.val ∧
        W.strandSeq s = W.strandSeq q ∧
        y = conormalMorph θ (W.pullLeft (k.val + 1) q.val) [] (cycleWord (s.val + 1) q.val)}) :
    wordMorph θ W [.dot q] * pushRightMorph θ W k.val q.val -
        pushRightMorph θ W k.val q.val *
          wordMorph θ (W.pullLeft k.val q.val) [.dot (adjLeft k)] ∈
      Ideal.span {y | ∃ s : Fin P.numStrands, k.val ≤ s.val ∧ s.val < q.val ∧
        W.strandSeq s = W.strandSeq q ∧
        y = conormalMorph θ (W.pullLeft k.val q.val) [] (cycleWord (s.val + 1) q.val)} := by
  rw [pushRightMorph_eq_mul_cross θ W hkq,
    mul_cross_sub_eq θ (W.pullLeft_afterCross hkq) _ _ (adjRight k)]
  refine add_mem (Ideal.mul_mem_of_mem_span ?_ ih) ?_
  · rintro _ ⟨s, hks, hsq, hs, rfl⟩
    refine Ideal.span_mono ?_ (conormalMorph_mul_cross_mem_span θ W hkq (by omega))
    exact Set.singleton_subset_iff.mpr ⟨s, by omega, hsq, hs, rfl⟩
  · obtain h | ⟨hs, c, h⟩ := pushRightMorph_mul_dot_cross_sub θ hq hkq <;> rw [h]
    · exact zero_mem _
    · exact Submodule.smul_of_tower_mem _ c (Ideal.subset_span ⟨adjLeft k, le_rfl, hkq, hs, rfl⟩)

/-- **A dot on the moving strand** slides to the bottom, up to left multiples of the diagrams in
which another strand with the same label moves right to `q`: the strand at the position `s` of `W`,
which is at the position `s + 1` of `W.pullLeft a q`. -/
theorem wordMorph_dot_mul_pushRightMorph_sub_mem_span {a : ℕ} {p q : Fin P.numStrands}
    (hq : (W.strandSeq q).color = .black) (hp : p.val = a) (haq : a ≤ q.val) :
    wordMorph θ W [.dot q] * pushRightMorph θ W a q.val -
        pushRightMorph θ W a q.val * wordMorph θ (W.pullLeft a q.val) [.dot p] ∈
      Ideal.span {y | ∃ s : Fin P.numStrands, a ≤ s.val ∧ s.val < q.val ∧
        W.strandSeq s = W.strandSeq q ∧
        y = conormalMorph θ (W.pullLeft a q.val) [] (cycleWord (s.val + 1) q.val)} := by
  subst hp
  obtain ⟨n, hn⟩ : ∃ n, n = q.val - p.val := ⟨_, rfl⟩
  induction n generalizing p with
  | zero =>
    obtain rfl : p = q := Fin.ext (by omega)
    have h := idemMorph_mul_wordMorph θ W [.dot p]
    rw [strandGenSeqEnd_cons, strandGenSeqEnd_nil, StrandGenOp.apply_dot] at h
    simp [h]
  | succ n ih =>
    have hpq : p.val < q.val := by omega
    exact wordMorph_dot_mul_pushRightMorph_sub_mem_span_of_succ θ (k := ⟨p.val, by omega⟩) hq hpq
      (ih (p := ⟨p.val + 1, by omega⟩) hpq (by dsimp only; omega))

end Dots

end KLRW
