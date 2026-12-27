/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.Words

/-! # Local rewriting of words in the KLRW algebra

This file proves the defining relations of the KLRW algebra as rewriting rules on words
(`KLRW/Straightening/Words.lean`), the steps that the straightening engine
(`KLRW/Straightening/Normalize.lean`) performs.

* `strandGenSeqEnd_map_dot`: a word of dots ends at the object where it starts.
* `WordRule θ N lhs rhs`: the word `lhs` at `N` equals the combination `rhs`, and every word of
  `rhs` ends where `lhs` ends.
* `WordRule.context`: a rule may be applied inside a longer word `pre ++ lhs ++ post`. For a word
  equal to zero, `wordMorph_append_append_eq_zero` needs no condition on end objects.
* `WordRule.context_single`: the same for a rule with one term of coefficient `1`.
* `wordMorph_dot_on_red`, ..., `wordMorph_dot_cross_right`: the defining relations as equalities,
  except those about idempotents (`bad_comp`, `idem_left`, `idem_right`, `id_sum`).
* `wordRule_dot_on_red`, ..., `wordRule_dot_cross_right`: the same relations as rules.

## Orientation

* Braids: `[ψ_{k+1}, ψ_k, ψ_{k+1}]` is rewritten to `[ψ_k, ψ_{k+1}, ψ_k]` plus a defect, with
  `ψ_k = .cross (braidCrossLeft k)` and `ψ_{k+1} = .cross (braidCrossRight k)`. The primed
  lemmas are the relations with a defect in their original orientation.
* Dots: a dot applied after a crossing is moved before it, that is, towards the end of the list.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]

/-! ## Words of dots -/

/-- Dots do not move the strands. -/
@[simp] lemma strandGenSeqEnd_map_dot_append (M : KLRWObject P) (ds : List (Fin P.numStrands))
    (w : List (StrandGenOp P)) : strandGenSeqEnd M (ds.map .dot ++ w) = strandGenSeqEnd M w := by
  induction ds <;> simp_all

/-- A word of dots does not move the strands. -/
lemma strandGenSeqEnd_map_dot (M : KLRWObject P) (ds : List (Fin P.numStrands)) :
    strandGenSeqEnd M (ds.map .dot) = M := by
  simpa using strandGenSeqEnd_map_dot_append M ds []

/-! ## Rewriting inside a word -/

section Context

variable (θ : KLRWParams S Γ)

/-- **Rewriting inside a word.** If the word `mid`, started at the object `N` where `post` ends,
equals the combination `rhs`, all of whose words end where `mid` ends, then `mid` may be replaced
by `rhs` inside `pre ++ mid ++ post`. -/
theorem wordMorph_append_append_eq_wordSum (M : KLRWObject P) (pre mid post : List (StrandGenOp P))
    {rhs : List (S × List (StrandGenOp P))}
    (h : wordMorph θ (strandGenSeqEnd M post) mid = wordSum θ (strandGenSeqEnd M post) rhs)
    (hend : ∀ t ∈ rhs, strandGenSeqEnd (strandGenSeqEnd M post) t.2 =
      strandGenSeqEnd (strandGenSeqEnd M post) mid) :
    wordMorph θ M (pre ++ mid ++ post) =
      wordSum θ M (rhs.map fun t => (t.1, pre ++ t.2 ++ post)) := by
  rw [wordSum_map_append_append θ M pre post hend, wordMorph_append_append, h]

/-- **Rewriting inside a word, zero case.** If the word `mid`, started at the object where `post`
ends, is zero, then so is `pre ++ mid ++ post`. No condition on end objects is needed. -/
theorem wordMorph_append_append_eq_zero (M : KLRWObject P) (pre mid post : List (StrandGenOp P))
    (h : wordMorph θ (strandGenSeqEnd M post) mid = 0) :
    wordMorph θ M (pre ++ mid ++ post) = 0 := by
  rw [wordMorph_append_append, h, mul_zero, zero_mul]

/-- A local rewriting rule at the object `N`: the word `lhs`, started at `N`, equals the
combination `rhs` of words started at `N`, and every word of `rhs` ends where `lhs` ends. Such a
rule may be applied inside any longer word (`WordRule.context`). -/
structure WordRule (N : KLRWObject P) (lhs : List (StrandGenOp P))
    (rhs : List (S × List (StrandGenOp P))) : Prop where
  /-- The word `lhs` equals the combination `rhs`. -/
  wordMorph_eq : wordMorph θ N lhs = wordSum θ N rhs
  /-- Every word of `rhs` ends where `lhs` ends. -/
  strandGenSeqEnd_eq : ∀ t ∈ rhs, strandGenSeqEnd N t.2 = strandGenSeqEnd N lhs

variable {θ}

/-- **Applying a rule inside a word.** A rule for `lhs` at the object where `post` ends rewrites
`pre ++ lhs ++ post`. -/
theorem WordRule.context {M : KLRWObject P} {post lhs : List (StrandGenOp P)}
    {rhs : List (S × List (StrandGenOp P))} (h : WordRule θ (strandGenSeqEnd M post) lhs rhs)
    (pre : List (StrandGenOp P)) :
    wordMorph θ M (pre ++ lhs ++ post) =
      wordSum θ M (rhs.map fun t => (t.1, pre ++ t.2 ++ post)) :=
  wordMorph_append_append_eq_wordSum θ M pre lhs post h.wordMorph_eq h.strandGenSeqEnd_eq

/-- Applying a rule with one term of coefficient `1` inside a word. -/
lemma WordRule.context_single {M : KLRWObject P} {post lhs rhs : List (StrandGenOp P)}
    (h : WordRule θ (strandGenSeqEnd M post) lhs [(1, rhs)]) (pre : List (StrandGenOp P)) :
    wordMorph θ M (pre ++ lhs ++ post) = wordMorph θ M (pre ++ rhs ++ post) := by
  rw [h.context pre, List.map_singleton, wordSum_singleton, one_smul]

/-- A word equal to zero gives a rule with no terms. -/
lemma WordRule.of_eq_zero {N : KLRWObject P} {lhs : List (StrandGenOp P)}
    (h : wordMorph θ N lhs = 0) : WordRule θ N lhs [] :=
  ⟨h, by simp⟩

/-- Two equal words with the same end give a rule with one term. -/
lemma WordRule.single {N : KLRWObject P} {lhs rhs : List (StrandGenOp P)}
    (h : wordMorph θ N lhs = wordMorph θ N rhs)
    (hend : strandGenSeqEnd N rhs = strandGenSeqEnd N lhs) : WordRule θ N lhs [(1, rhs)] :=
  ⟨by simp [h], by simp [hend]⟩

end Context

/-! ## The defining relations as equalities of words

Each defining relation of the KLRW algebra, other than those for idempotents, as an equality of
words at an object `N`, solved for the word that a rewriting engine replaces. -/

section Relations

variable (θ : KLRWParams S Γ) {N : KLRWObject P}

/-- A dot on a red strand is zero. -/
lemma wordMorph_dot_on_red {p : Fin P.numStrands} (h : (N.strandSeq p).color = .red) :
    wordMorph θ N [.dot p] = 0 :=
  (mk'_eq_of_implicit (.dot_on_red N p h)).trans (map_zero _)

/-- A crossing of two red strands is zero. -/
lemma wordMorph_cross_two_red {k : Fin (P.numStrands - 1)} (h : N.BothRed k) :
    wordMorph θ N [.cross k] = 0 :=
  (mk'_eq_of_implicit (.cross_two_red N k h)).trans (map_zero _)

variable {θ} in
/-- The generator of a crossing of two red strands is zero in the KLRW algebra. -/
lemma mk'_ι_cross_eq_zero {M : KLRWObject P} {k : Fin (P.numStrands - 1)} (h : M.BothRed k) :
    (klrwRel θ P).mk' (FreeAlgebra.ι S ⟨M, .cross k⟩) = 0 := by
  rw [← generator_mul_idemMorph]
  exact wordMorph_cross_two_red θ h

/-- Two black strands with the same label crossing twice is zero. -/
lemma wordMorph_bigon_same {k : Fin (P.numStrands - 1)} {i : V} (h : N.SameBlack k i) :
    wordMorph θ N [.cross k, .cross k] = 0 :=
  (mk'_eq_of_explicit (.bigon_same N k i h)).trans (map_zero _)

/-- Dots commute. -/
lemma wordMorph_dot_dot_comm (N : KLRWObject P) (p q : Fin P.numStrands) :
    wordMorph θ N [.dot q, .dot p] = wordMorph θ N [.dot p, .dot q] :=
  mk'_eq_of_implicit (.dot_dot_comm N p q)

/-- Distant crossings commute. -/
lemma wordMorph_cross_cross_comm {k l : Fin (P.numStrands - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    wordMorph θ N [.cross l, .cross k] = wordMorph θ N [.cross k, .cross l] :=
  mk'_eq_of_implicit (.cross_cross_comm N k l h)

/-- A dot commutes with a crossing of two other strands. -/
lemma wordMorph_cross_dot_far_comm {k : Fin (P.numStrands - 1)} {p : Fin P.numStrands}
    (h₁ : p ≠ adjLeft k) (h₂ : p ≠ adjRight k) :
    wordMorph θ N [.dot p, .cross k] = wordMorph θ N [.cross k, .dot p] :=
  mk'_eq_of_implicit (.cross_dot_far_comm N k p h₁ h₂)

/-- Unless the crossed strands are black with the same label, a dot applied on the left strand
after the crossing slides to the right strand before it. -/
lemma wordMorph_dot_slide_left {k : Fin (P.numStrands - 1)} (h : ∀ i, ¬ N.SameBlack k i) :
    wordMorph θ N [.dot (adjLeft k), .cross k] = wordMorph θ N [.cross k, .dot (adjRight k)] :=
  mk'_eq_of_implicit (.dot_slide_left N k h)

/-- Unless the crossed strands are black with the same label, a dot applied on the right strand
after the crossing slides to the left strand before it. -/
lemma wordMorph_dot_slide_right {k : Fin (P.numStrands - 1)} (h : ∀ i, ¬ N.SameBlack k i) :
    wordMorph θ N [.dot (adjRight k), .cross k] = wordMorph θ N [.cross k, .dot (adjLeft k)] :=
  mk'_eq_of_implicit (.dot_slide_right N k h)

/-- Black strands with distinct, non-adjacent labels crossing twice is the identity. -/
lemma wordMorph_bigon_far {k : Fin (P.numStrands - 1)} {i j : V}
    (h : N.AtCross k (.black i) (.black j)) (hij : i ≠ j) (hadj : ¬ Γ.Adj i j) :
    wordMorph θ N [.cross k, .cross k] = wordMorph θ N [] :=
  mk'_eq_of_implicit (.bigon_far N k i j h hij hadj)

/-- Black strands with adjacent labels `i` (left) and `j` (right) crossing twice is
`t_{ij} y_left + t_{ji} y_right`. -/
lemma wordMorph_bigon_adjacent {k : Fin (P.numStrands - 1)} {i j : V} (hij : Γ.Adj i j)
    (h : N.AtCross k (.black i) (.black j)) :
    wordMorph θ N [.cross k, .cross k] =
      θ.t ⟨(i, j), hij⟩ • wordMorph θ N [.dot (adjLeft k)] +
        θ.t ⟨(j, i), hij.symm⟩ • wordMorph θ N [.dot (adjRight k)] :=
  (mk'_eq_of_explicit (.bigon_adjacent N k i j hij h)).trans (map_add _ _ _)

/-- Red strand `m` (left) and black strand `i` (right) crossing twice is `(u i)ⁿ yⁿ` on the black
strand, where `n = ⟨αᵢ^∨, λₘ⟩`. -/
lemma wordMorph_bigon_red_left {k : Fin (P.numStrands - 1)} {m : Fin numRed} {i : V}
    (h : N.AtCross k (.red m) (.black i)) :
    wordMorph θ N [.cross k, .cross k] = θ.u i ^ P.redStrands m i •
      wordMorph θ N (List.replicate (P.redStrands m i) (.dot (adjRight k))) :=
  mk'_eq_of_explicit (.bigon_red_left N k m i h)

/-- Black strand `i` (left) and red strand `m` (right) crossing twice is `(u i)ⁿ yⁿ` on the black
strand, where `n = ⟨αᵢ^∨, λₘ⟩`. -/
lemma wordMorph_bigon_red_right {k : Fin (P.numStrands - 1)} {m : Fin numRed} {i : V}
    (h : N.AtCross k (.black i) (.red m)) :
    wordMorph θ N [.cross k, .cross k] = θ.u i ^ P.redStrands m i •
      wordMorph θ N (List.replicate (P.redStrands m i) (.dot (adjLeft k))) :=
  mk'_eq_of_explicit (.bigon_red_right N k m i h)

/-- The braid relation without correction term. -/
lemma wordMorph_braid {k : Fin (P.numStrands - 2)} (h : ¬ N.BraidHasCorrection k) :
    wordMorph θ N [.cross (braidCrossRight k), .cross (braidCrossLeft k),
      .cross (braidCrossRight k)] =
      wordMorph θ N [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] :=
  (mk'_eq_of_implicit (.braid N k h)).symm

/-- The braid relation of black strands `i`, `j`, `i` with `i` and `j` adjacent, in the
orientation of the defining relation. -/
lemma wordMorph_braid_adjacent' {k : Fin (P.numStrands - 2)} {i j : V}
    (h : N.BraidAdjacent k i j) :
    wordMorph θ N [.cross (braidCrossLeft k), .cross (braidCrossRight k),
      .cross (braidCrossLeft k)] =
      wordMorph θ N [.cross (braidCrossRight k), .cross (braidCrossLeft k),
        .cross (braidCrossRight k)] + (θ.r i * θ.t ⟨(i, j), h.1⟩) • wordMorph θ N [] :=
  sub_eq_iff_eq_add'.mp
    ((map_sub _ _ _).symm.trans (mk'_eq_of_explicit (.braid_adjacent N k i j h)))

/-- The braid relation of black strands `i`, `j`, `i` with `i` and `j` adjacent. -/
lemma wordMorph_braid_adjacent {k : Fin (P.numStrands - 2)} {i j : V}
    (h : N.BraidAdjacent k i j) :
    wordMorph θ N [.cross (braidCrossRight k), .cross (braidCrossLeft k),
      .cross (braidCrossRight k)] =
      wordMorph θ N [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] - (θ.r i * θ.t ⟨(i, j), h.1⟩) • wordMorph θ N [] := by
  rw [wordMorph_braid_adjacent' θ h, add_sub_cancel_right]

/-- The sum `Σ_{a < n} y_left^a y_right^(n-1-a)` of the defect of the braid relation around a red
strand, as a sum of words. -/
lemma mk'_sum_dotMonomial (k : Fin (P.numStrands - 2)) (n : ℕ) :
    (klrwRel θ P).mk' (∑ a ∈ Finset.range n, dotMonomial S N (braidLeft k) a (braidRight k)
      (n - 1 - a)) = ∑ a ∈ Finset.range n, wordMorph θ N
        (List.replicate a (.dot (braidLeft k)) ++
          List.replicate (n - 1 - a) (.dot (braidRight k))) :=
  map_sum _ _ _

/-- The braid relation of black strands `i` around red strand `m`, in the orientation of the
defining relation. -/
lemma wordMorph_braid_red' {k : Fin (P.numStrands - 2)} {m : Fin numRed} {i : V}
    (h : N.BraidRed k m i) :
    wordMorph θ N [.cross (braidCrossLeft k), .cross (braidCrossRight k),
      .cross (braidCrossLeft k)] =
      wordMorph θ N [.cross (braidCrossRight k), .cross (braidCrossLeft k),
        .cross (braidCrossRight k)] + (θ.r i * θ.u i ^ P.redStrands m i) •
        ∑ a ∈ Finset.range (P.redStrands m i), wordMorph θ N
          (List.replicate a (.dot (braidLeft k)) ++
            List.replicate (P.redStrands m i - 1 - a) (.dot (braidRight k))) := by
  rw [← mk'_sum_dotMonomial, ← klrwRel_mk'_smul]
  exact sub_eq_iff_eq_add'.mp
    ((map_sub _ _ _).symm.trans (mk'_eq_of_explicit (.braid_red N k m i h)))

/-- The braid relation of black strands `i` around red strand `m`. -/
lemma wordMorph_braid_red {k : Fin (P.numStrands - 2)} {m : Fin numRed} {i : V}
    (h : N.BraidRed k m i) :
    wordMorph θ N [.cross (braidCrossRight k), .cross (braidCrossLeft k),
      .cross (braidCrossRight k)] =
      wordMorph θ N [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] - (θ.r i * θ.u i ^ P.redStrands m i) •
        ∑ a ∈ Finset.range (P.redStrands m i), wordMorph θ N
          (List.replicate a (.dot (braidLeft k)) ++
            List.replicate (P.redStrands m i - 1 - a) (.dot (braidRight k))) := by
  rw [wordMorph_braid_red' θ h, add_sub_cancel_right]

/-- For two black strands labeled `i`, a dot applied on the left strand after the crossing moves
to the right strand before it, with correction `r_i e_N`. -/
lemma wordMorph_dot_cross_left {k : Fin (P.numStrands - 1)} {i : V} (h : N.SameBlack k i) :
    wordMorph θ N [.dot (adjLeft k), .cross k] =
      wordMorph θ N [.cross k, .dot (adjRight k)] + θ.r i • wordMorph θ N [] :=
  sub_eq_iff_eq_add'.mp ((map_sub _ _ _).symm.trans (mk'_eq_of_explicit (.dot_cross_left N k i h)))

/-- For two black strands labeled `i`, a dot applied on the right strand after the crossing moves
to the left strand before it, with correction `-r_i e_N`. -/
lemma wordMorph_dot_cross_right {k : Fin (P.numStrands - 1)} {i : V} (h : N.SameBlack k i) :
    wordMorph θ N [.dot (adjRight k), .cross k] =
      wordMorph θ N [.cross k, .dot (adjLeft k)] - θ.r i • wordMorph θ N [] :=
  eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp
    ((map_sub _ _ _).symm.trans (mk'_eq_of_explicit (.dot_cross_right N k i h)))).symm

end Relations

/-! ## The defining relations as rewriting rules -/

section Rules

variable (θ : KLRWParams S Γ) {N : KLRWObject P}

lemma wordRule_dot_on_red {p : Fin P.numStrands} (h : (N.strandSeq p).color = .red) :
    WordRule θ N [.dot p] [] :=
  .of_eq_zero (wordMorph_dot_on_red θ h)

lemma wordRule_cross_two_red {k : Fin (P.numStrands - 1)} (h : N.BothRed k) :
    WordRule θ N [.cross k] [] :=
  .of_eq_zero (wordMorph_cross_two_red θ h)

lemma wordRule_bigon_same {k : Fin (P.numStrands - 1)} {i : V} (h : N.SameBlack k i) :
    WordRule θ N [.cross k, .cross k] [] :=
  .of_eq_zero (wordMorph_bigon_same θ h)

lemma wordRule_dot_dot_comm (N : KLRWObject P) (p q : Fin P.numStrands) :
    WordRule θ N [.dot q, .dot p] [(1, [.dot p, .dot q])] :=
  .single (wordMorph_dot_dot_comm θ N p q) rfl

lemma wordRule_cross_cross_comm {k l : Fin (P.numStrands - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    WordRule θ N [.cross l, .cross k] [(1, [.cross k, .cross l])] :=
  .single (wordMorph_cross_cross_comm θ h) (by simp [N.afterCross_comm h])

lemma wordRule_cross_dot_far_comm {k : Fin (P.numStrands - 1)} {p : Fin P.numStrands}
    (h₁ : p ≠ adjLeft k) (h₂ : p ≠ adjRight k) :
    WordRule θ N [.dot p, .cross k] [(1, [.cross k, .dot p])] :=
  .single (wordMorph_cross_dot_far_comm θ h₁ h₂) rfl

lemma wordRule_dot_slide_left {k : Fin (P.numStrands - 1)} (h : ∀ i, ¬ N.SameBlack k i) :
    WordRule θ N [.dot (adjLeft k), .cross k] [(1, [.cross k, .dot (adjRight k)])] :=
  .single (wordMorph_dot_slide_left θ h) rfl

lemma wordRule_dot_slide_right {k : Fin (P.numStrands - 1)} (h : ∀ i, ¬ N.SameBlack k i) :
    WordRule θ N [.dot (adjRight k), .cross k] [(1, [.cross k, .dot (adjLeft k)])] :=
  .single (wordMorph_dot_slide_right θ h) rfl

lemma wordRule_bigon_far {k : Fin (P.numStrands - 1)} {i j : V}
    (h : N.AtCross k (.black i) (.black j)) (hij : i ≠ j) (hadj : ¬ Γ.Adj i j) :
    WordRule θ N [.cross k, .cross k] [(1, [])] :=
  .single (wordMorph_bigon_far θ h hij hadj) (by simp)

lemma wordRule_bigon_adjacent {k : Fin (P.numStrands - 1)} {i j : V} (hij : Γ.Adj i j)
    (h : N.AtCross k (.black i) (.black j)) :
    WordRule θ N [.cross k, .cross k]
      [(θ.t ⟨(i, j), hij⟩, [.dot (adjLeft k)]), (θ.t ⟨(j, i), hij.symm⟩, [.dot (adjRight k)])] :=
  ⟨by simp [wordMorph_bigon_adjacent θ hij h], by simp⟩

lemma wordRule_bigon_red_left {k : Fin (P.numStrands - 1)} {m : Fin numRed} {i : V}
    (h : N.AtCross k (.red m) (.black i)) :
    WordRule θ N [.cross k, .cross k]
      [(θ.u i ^ P.redStrands m i, List.replicate (P.redStrands m i) (.dot (adjRight k)))] :=
  ⟨by simp [wordMorph_bigon_red_left θ h], by simp⟩

lemma wordRule_bigon_red_right {k : Fin (P.numStrands - 1)} {m : Fin numRed} {i : V}
    (h : N.AtCross k (.black i) (.red m)) :
    WordRule θ N [.cross k, .cross k]
      [(θ.u i ^ P.redStrands m i, List.replicate (P.redStrands m i) (.dot (adjLeft k)))] :=
  ⟨by simp [wordMorph_bigon_red_right θ h], by simp⟩

lemma wordRule_braid {k : Fin (P.numStrands - 2)} (h : ¬ N.BraidHasCorrection k) :
    WordRule θ N [.cross (braidCrossRight k), .cross (braidCrossLeft k), .cross (braidCrossRight k)]
      [(1, [.cross (braidCrossLeft k), .cross (braidCrossRight k), .cross (braidCrossLeft k)])] :=
  .single (wordMorph_braid θ h) (by simp [N.afterCross_braid])

lemma wordRule_braid_adjacent {k : Fin (P.numStrands - 2)} {i j : V} (h : N.BraidAdjacent k i j) :
    WordRule θ N [.cross (braidCrossRight k), .cross (braidCrossLeft k), .cross (braidCrossRight k)]
      [(1, [.cross (braidCrossLeft k), .cross (braidCrossRight k), .cross (braidCrossLeft k)]),
        (-(θ.r i * θ.t ⟨(i, j), h.1⟩), [])] :=
  ⟨by simp [wordMorph_braid_adjacent θ h, sub_eq_add_neg],
    by simp [← N.afterCross_braid, N.afterCross_braid_eq_self h.2]⟩

lemma wordRule_braid_red {k : Fin (P.numStrands - 2)} {m : Fin numRed} {i : V}
    (h : N.BraidRed k m i) :
    WordRule θ N [.cross (braidCrossRight k), .cross (braidCrossLeft k), .cross (braidCrossRight k)]
      ((1, [.cross (braidCrossLeft k), .cross (braidCrossRight k), .cross (braidCrossLeft k)]) ::
        (List.range (P.redStrands m i)).map fun a => (-(θ.r i * θ.u i ^ P.redStrands m i),
          List.replicate a (.dot (braidLeft k)) ++
            List.replicate (P.redStrands m i - 1 - a) (.dot (braidRight k)))) :=
  ⟨by simp [wordMorph_braid_red θ h, wordSum_map_range, sub_eq_add_neg,
      Finset.smul_sum],
    by simp [strandGenSeqEnd_append, ← N.afterCross_braid, N.afterCross_braid_eq_self h]⟩

lemma wordRule_dot_cross_left {k : Fin (P.numStrands - 1)} {i : V} (h : N.SameBlack k i) :
    WordRule θ N [.dot (adjLeft k), .cross k]
      [(1, [.cross k, .dot (adjRight k)]), (θ.r i, [])] :=
  ⟨by simp [wordMorph_dot_cross_left θ h], by simp [N.afterCross_of_sameBlack h]⟩

lemma wordRule_dot_cross_right {k : Fin (P.numStrands - 1)} {i : V} (h : N.SameBlack k i) :
    WordRule θ N [.dot (adjRight k), .cross k]
      [(1, [.cross k, .dot (adjLeft k)]), (-θ.r i, [])] :=
  ⟨by simp [wordMorph_dot_cross_right θ h, sub_eq_add_neg],
    by simp [N.afterCross_of_sameBlack h]⟩

end Rules

end KLRW
