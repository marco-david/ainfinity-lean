/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.KLRWCategory

/-! # Words in the KLRW algebra and local rewriting

A *word* is a list of local moves `ops : List (StrandGenOp P)` together with a starting object
`M`; its element of the KLRW algebra is `wordMorph θ M ops`, the class of `strandGenSeq S M ops`.
As for `strandGenSeq`, a word is read right to left: the last move of the list is applied first.
A formal linear combination of words with a common start `M`, a list of pairs
`(coefficient, word)`, has the value `wordSum θ M x`.

The KLRW algebra has no normal form, so equalities in it are checked by rewriting words. This file
proves that one rewriting step is sound:

* `WordRule θ N lhs rhs` says that the word `lhs` at `N` equals the combination `rhs` at `N`, and
  that every word of `rhs` ends at the same object as `lhs`.
* `WordRule.context` (or `wordMorph_append_append_eq_wordSum`, with unbundled hypotheses): a rule
  may be applied inside a longer word `pre ++ lhs ++ post`, provided `lhs` starts at the object
  where `post` ends. The end condition makes `pre` start at the same object in every term; it is
  vacuous for a rule with no terms, and `wordMorph_append_append_eq_zero` states that case
  without it.
* `wordRule_dot_on_red`, ..., `wordRule_dot_cross_right`: one rule for each defining relation of
  the KLRW algebra (except `bad_comp`, `idem_left`, `idem_right`, `id_sum`), in rewrite
  orientation. Each is also stated as a plain equality of algebra elements
  (`wordMorph_dot_on_red`, ...).
* `wordMorph_mul_wordMorph`, `wordMorph_mul_wordMorph_of_ne`: products of words.

## Design choices

* The rules are stated as `WordRule`, bundling the equality with the statement about end objects,
  so that a rewriting engine only has to check the side conditions of the relation (which strands
  meet at a crossing) and never has to compare objects. The end objects are compared here, once
  and for all (`KLRWObject.afterCross_afterCross`, `KLRWObject.afterCross_braid`, ...).
* Every rule has the form `WordRule θ N lhs rhs` with `rhs` an explicit list of pairs
  `(coefficient, word)`, even for an exact commutation (`[(1, word)]`); `WordRule.swap` reverses
  a rule with one term.
* The braid relations are solved for the word `[ψ_{k+1}, ψ_k, ψ_{k+1}]` (in list notation, with
  `ψ_k = .cross (braidCrossLeft k)` and `ψ_{k+1} = .cross (braidCrossRight k)`), which is
  rewritten to `[ψ_k, ψ_{k+1}, ψ_k]` plus a defect; the other orientation is the primed lemma.
* The relations `dot_cross_left` and `dot_cross_right` are solved for the word in which the dot
  is applied *after* the crossing (the dot comes first in the list): this moves dots to the end
  of the list, i.e. below the crossings. The same holds for `dot_slide_left`, `dot_slide_right`.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]

/-! ## Objects reached by crossings -/

section Objects

/-- A strand is black or red. -/
lemma StrandColor.eq_black_or_eq_red (c : StrandColor) : c = .black ∨ c = .red := by
  cases c <;> simp

/-! ### Swaps at distant crossings and at a braid -/

@[simp] lemma adjSwap_adjSwap {n : ℕ} (k : Fin (n - 1)) (p : Fin n) : adjSwap k (adjSwap k p) = p :=
  Equiv.swap_apply_self _ _ _

lemma adjSwap_adjLeft_of_far {n : ℕ} {k l : Fin (n - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) : adjSwap l (adjLeft k) = adjLeft k :=
  adjSwap_apply_of_ne l (by simp only [ne_eq, Fin.ext_iff, val_adjLeft]; omega)
    (by simp only [ne_eq, Fin.ext_iff, val_adjLeft, val_adjRight]; omega)

lemma adjSwap_adjRight_of_far {n : ℕ} {k l : Fin (n - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) : adjSwap l (adjRight k) = adjRight k :=
  adjSwap_apply_of_ne l (by simp only [ne_eq, Fin.ext_iff, val_adjLeft, val_adjRight]; omega)
    (by simp only [ne_eq, Fin.ext_iff, val_adjRight]; omega)

/-- Swaps at distant crossings commute. -/
lemma adjSwap_comm_of_far {n : ℕ} {k l : Fin (n - 1)} (h : k.val + 1 < l.val ∨ l.val + 1 < k.val)
    (p : Fin n) : adjSwap k (adjSwap l p) = adjSwap l (adjSwap k p) := by
  ext
  simp only [adjSwap_val]
  split_ifs <;> omega

/-- The swaps at a braid, evaluated at the three strands of the braid. -/
lemma adjSwap_braid_apply {n : ℕ} (k : Fin (n - 2)) :
    adjSwap (braidCrossLeft k) (braidLeft k) = braidMid k ∧
    adjSwap (braidCrossLeft k) (braidMid k) = braidLeft k ∧
    adjSwap (braidCrossLeft k) (braidRight k) = braidRight k ∧
    adjSwap (braidCrossRight k) (braidLeft k) = braidLeft k ∧
    adjSwap (braidCrossRight k) (braidMid k) = braidRight k ∧
    adjSwap (braidCrossRight k) (braidRight k) = braidMid k := by
  refine ⟨adjSwap_adjLeft (braidCrossLeft k), adjSwap_adjRight (braidCrossLeft k),
    adjSwap_apply_of_ne _ ?_ ?_, adjSwap_apply_of_ne _ ?_ ?_, adjSwap_adjLeft (braidCrossRight k),
    adjSwap_adjRight (braidCrossRight k)⟩ <;> simp [Fin.ext_iff]

/-- The swaps at a braid fix every strand outside the braid. -/
lemma adjSwap_braid_of_ne {n : ℕ} (k : Fin (n - 2)) {p : Fin n}
    (h : p.val ≠ k ∧ p.val ≠ k + 1 ∧ p.val ≠ k + 2) :
    adjSwap (braidCrossLeft k) p = p ∧ adjSwap (braidCrossRight k) p = p := by
  refine ⟨adjSwap_apply_of_ne _ ?_ ?_, adjSwap_apply_of_ne _ ?_ ?_⟩ <;>
    exact fun e => by
      simp only [Fin.ext_iff, adjLeft_braidCrossLeft, adjRight_braidCrossLeft, val_braidLeft,
        adjLeft_braidCrossRight, adjRight_braidCrossRight, val_braidMid, val_braidRight] at e
      omega

/-- A position of a braid is one of its three strands, or outside the braid. -/
lemma braid_cases {n : ℕ} (k : Fin (n - 2)) (p : Fin n) :
    p = braidLeft k ∨ p = braidMid k ∨ p = braidRight k ∨
      (p.val ≠ k ∧ p.val ≠ k + 1 ∧ p.val ≠ k + 2) := by
  simp only [Fin.ext_iff, val_braidLeft, val_braidMid, val_braidRight]
  omega

/-- The braid relation for the swaps at a braid. -/
lemma adjSwap_braid {n : ℕ} (k : Fin (n - 2)) (p : Fin n) :
    adjSwap (braidCrossLeft k) (adjSwap (braidCrossRight k) (adjSwap (braidCrossLeft k) p)) =
      adjSwap (braidCrossRight k) (adjSwap (braidCrossLeft k) (adjSwap (braidCrossRight k) p)) := by
  rcases braid_cases k p with rfl | rfl | rfl | hp
  · simp [adjSwap_braid_apply]
  · simp [adjSwap_braid_apply]
  · simp [adjSwap_braid_apply]
  · simp [adjSwap_braid_of_ne k hp]

namespace KLRWObject

variable (M : KLRWObject P)

/-- The strands after a crossing, position by position. -/
lemma afterCross_strandSeq_apply (k : Fin (P.numStrands - 1)) (p : Fin P.numStrands) :
    (M.afterCross k).strandSeq p =
      if M.BothRed k then M.strandSeq p else M.strandSeq (adjSwap k p) := by
  split_ifs with h
  · rw [M.afterCross_of_bothRed h]
  · rw [M.afterCross_strandSeq h, Function.comp_apply]

/-- Crossing at `k` does not change whether the strands at `k` are both red. -/
lemma bothRed_afterCross_iff (k : Fin (P.numStrands - 1)) :
    (M.afterCross k).BothRed k ↔ M.BothRed k := by
  simp only [BothRed, afterCross_strandSeq_apply, adjSwap_adjLeft, adjSwap_adjRight]
  split_ifs <;> tauto

/-- Crossing at `l` does not change whether the strands at a distant crossing `k` are both red. -/
lemma bothRed_afterCross_of_far {k l : Fin (P.numStrands - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) : (M.afterCross l).BothRed k ↔ M.BothRed k := by
  simp only [BothRed, afterCross_strandSeq_apply, adjSwap_adjLeft_of_far h,
    adjSwap_adjRight_of_far h, ite_self]

/-- Crossing twice at the same position returns to the starting object. -/
@[simp] lemma afterCross_afterCross (k : Fin (P.numStrands - 1)) :
    (M.afterCross k).afterCross k = M := by
  ext1
  funext p
  simp only [afterCross_strandSeq_apply, bothRed_afterCross_iff]
  split_ifs <;> simp [adjSwap]

/-- Crossing two black strands with the same label does not change the object. -/
lemma afterCross_of_sameBlack {k : Fin (P.numStrands - 1)} {i : V} (h : M.SameBlack k i) :
    M.afterCross k = M := by
  have hnot : ¬ M.BothRed k := by simp [BothRed, h.1]
  ext1
  funext p
  rw [M.afterCross_strandSeq hnot, Function.comp_apply]
  by_cases hl : p = adjLeft k
  · rw [hl, adjSwap_adjLeft, h.1, h.2]
  by_cases hr : p = adjRight k
  · rw [hr, adjSwap_adjRight, h.1, h.2]
  rw [adjSwap_apply_of_ne k hl hr]

/-- Crossings at distant positions commute. -/
lemma afterCross_comm {k l : Fin (P.numStrands - 1)} (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    (M.afterCross k).afterCross l = (M.afterCross l).afterCross k := by
  ext1
  funext p
  simp only [afterCross_strandSeq_apply, bothRed_afterCross_of_far _ h,
    bothRed_afterCross_of_far _ h.symm, adjSwap_comm_of_far h]
  split_ifs <;> rfl

/-- Applying the three crossings of a braid in either order reaches the same object. -/
lemma afterCross_braid (k : Fin (P.numStrands - 2)) :
    ((M.afterCross (braidCrossLeft k)).afterCross (braidCrossRight k)).afterCross
        (braidCrossLeft k) =
      ((M.afterCross (braidCrossRight k)).afterCross (braidCrossLeft k)).afterCross
        (braidCrossRight k) := by
  ext1
  funext p
  simp only [afterCross_strandSeq_apply, BothRed, adjLeft_braidCrossLeft, adjRight_braidCrossLeft,
    adjLeft_braidCrossRight, adjRight_braidCrossRight, adjSwap_braid_apply]
  rcases StrandColor.eq_black_or_eq_red (M.strandSeq (braidLeft k)).color with hA | hA <;>
  rcases StrandColor.eq_black_or_eq_red (M.strandSeq (braidMid k)).color with hB | hB <;>
  rcases StrandColor.eq_black_or_eq_red (M.strandSeq (braidRight k)).color with hC | hC <;>
  simp [hA, hB, hC, adjSwap_braid]

/-- A braid whose outer strands are black with the same label returns, after the three crossings,
to the starting object. -/
lemma afterCross_braid_eq_self {k : Fin (P.numStrands - 2)} {i : V} {d : StrandData V numRed}
    (h : M.AtBraid k (.black i) d (.black i)) :
    ((M.afterCross (braidCrossLeft k)).afterCross (braidCrossRight k)).afterCross
      (braidCrossLeft k) = M := by
  ext1
  funext p
  simp only [afterCross_strandSeq_apply, BothRed, adjLeft_braidCrossLeft, adjRight_braidCrossLeft,
    adjLeft_braidCrossRight, adjRight_braidCrossRight, adjSwap_braid_apply, h.1, h.2.1, h.2.2,
    StrandData.color_black, reduceCtorEq, false_and, and_false, ite_false]
  rcases braid_cases k p with rfl | rfl | rfl | hp
  · simp [adjSwap_braid_apply, h.1, h.2.2]
  · simp [adjSwap_braid_apply]
  · simp [adjSwap_braid_apply, h.1, h.2.2]
  · simp [adjSwap_braid_of_ne k hp]

end KLRWObject

/-- A word of dots on one strand does not move the strands. -/
@[simp] lemma strandGenSeqEnd_replicate_dot (M : KLRWObject P) (p : Fin P.numStrands) (n : ℕ) :
    strandGenSeqEnd M (List.replicate n (.dot p)) = M := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, strandGenSeqEnd_cons, ih, StrandGenOp.apply_dot]

end Objects

/-! ## Words and their values -/

section Words

variable (θ : KLRWParams S Γ) (M N : KLRWObject P)

/-- The element of the KLRW algebra given by the word `ops` started at `M`: the product of the
generators of the moves of `ops`, the last move applied first. It is a morphism from `M` to
`strandGenSeqEnd M ops`. -/
def wordMorph (ops : List (StrandGenOp P)) : KLRWAlg θ P :=
  (klrwRel θ P).mk' (strandGenSeq S M ops)

lemma mk'_strandGenSeq (ops : List (StrandGenOp P)) :
    (klrwRel θ P).mk' (strandGenSeq S M ops) = wordMorph θ M ops :=
  rfl

/-- Scalars pass through the quotient map onto the KLRW algebra. -/
lemma klrwRel_mk'_smul (c : S) (x : KLRWFreeAlg S P) :
    (klrwRel θ P).mk' (c • x) = c • (klrwRel θ P).mk' x :=
  rfl

/-- The empty word is the idempotent of its object. -/
lemma wordMorph_nil : wordMorph θ M [] = idemMorph θ M :=
  rfl

/-- Splitting a word: `ops₂` is applied first, from `M`, then `ops₁`, from where `ops₂` ends. -/
lemma wordMorph_append (ops₁ ops₂ : List (StrandGenOp P)) :
    wordMorph θ M (ops₁ ++ ops₂) =
      wordMorph θ (strandGenSeqEnd M ops₂) ops₁ * wordMorph θ M ops₂ :=
  strandGenSeq_append M ops₁ ops₂

lemma wordMorph_cons (op : StrandGenOp P) (ops : List (StrandGenOp P)) :
    wordMorph θ M (op :: ops) = wordMorph θ (strandGenSeqEnd M ops) [op] * wordMorph θ M ops :=
  wordMorph_append θ M [op] ops

/-- Splitting a word into three parts. -/
lemma wordMorph_append_append (pre mid post : List (StrandGenOp P)) :
    wordMorph θ M (pre ++ mid ++ post) =
      wordMorph θ (strandGenSeqEnd (strandGenSeqEnd M post) mid) pre *
        wordMorph θ (strandGenSeqEnd M post) mid * wordMorph θ M post := by
  rw [wordMorph_append, wordMorph_append]

/-- A word is a morphism from its start to its end. -/
lemma wordMorph_mem_klrwHom (ops : List (StrandGenOp P)) :
    wordMorph θ M ops ∈ klrwHom θ M (strandGenSeqEnd M ops) :=
  strandGenSeq_mem_klrwHom M ops

@[simp] lemma idemMorph_mul_wordMorph (ops : List (StrandGenOp P)) :
    idemMorph θ (strandGenSeqEnd M ops) * wordMorph θ M ops = wordMorph θ M ops :=
  idemMorph_mul_strandGenSeq M ops

@[simp] lemma wordMorph_mul_idemMorph (ops : List (StrandGenOp P)) :
    wordMorph θ M ops * idemMorph θ M = wordMorph θ M ops :=
  strandGenSeq_mul_idemMorph M ops

/-- The product of two words that fit together is their concatenation. -/
lemma wordMorph_mul_wordMorph {ops₁ ops₂ : List (StrandGenOp P)}
    (h : strandGenSeqEnd M ops₂ = N) :
    wordMorph θ N ops₁ * wordMorph θ M ops₂ = wordMorph θ M (ops₁ ++ ops₂) := by
  rw [wordMorph_append, h]

/-- The product of two words that do not fit together is zero. -/
lemma wordMorph_mul_wordMorph_of_ne {ops₁ ops₂ : List (StrandGenOp P)}
    (h : strandGenSeqEnd M ops₂ ≠ N) : wordMorph θ N ops₁ * wordMorph θ M ops₂ = 0 := by
  rw [← wordMorph_mul_idemMorph θ N ops₁, ← idemMorph_mul_wordMorph θ M ops₂, mul_assoc,
    ← mul_assoc (idemMorph θ N), completeOrthogonalIdempotents_idemMorph.ortho h.symm, zero_mul,
    mul_zero]

/-- The morphism of the KLRW category given by a word is the value of the word. -/
lemma KLRWCat.homOfOps_val_eq_wordMorph {X Y : KLRWCat θ P} (ops : List (StrandGenOp P))
    (h : strandGenSeqEnd X.toKLRWObject ops = Y.toKLRWObject) :
    (KLRWCat.homOfOps ops h).val = wordMorph θ X.toKLRWObject ops :=
  rfl

end Words

/-! ## Linear combinations of words -/

section WordSums

variable (θ : KLRWParams S Γ) (M : KLRWObject P)

/-- The value of a formal linear combination `x` of words started at `M`: the sum of
`c • wordMorph θ M ops` over the pairs `(c, ops)` of `x`. -/
def wordSum (x : List (S × List (StrandGenOp P))) : KLRWAlg θ P :=
  (x.map fun t => t.1 • wordMorph θ M t.2).sum

@[simp] lemma wordSum_nil : wordSum θ M [] = 0 :=
  rfl

@[simp] lemma wordSum_cons (t : S × List (StrandGenOp P)) (x : List (S × List (StrandGenOp P))) :
    wordSum θ M (t :: x) = t.1 • wordMorph θ M t.2 + wordSum θ M x := by
  simp [wordSum]

@[simp] lemma wordSum_append (x y : List (S × List (StrandGenOp P))) :
    wordSum θ M (x ++ y) = wordSum θ M x + wordSum θ M y := by
  simp [wordSum]

lemma wordSum_singleton (c : S) (ops : List (StrandGenOp P)) :
    wordSum θ M [(c, ops)] = c • wordMorph θ M ops := by
  simp

/-- Multiplying every coefficient by `c` multiplies the value by `c`. -/
lemma wordSum_map_smul (c : S) (x : List (S × List (StrandGenOp P))) :
    wordSum θ M (x.map fun t => (c * t.1, t.2)) = c • wordSum θ M x := by
  induction x with
  | nil => simp
  | cons t x ih => simp [ih, mul_smul]

/-- Negating every coefficient negates the value. -/
lemma wordSum_map_neg (x : List (S × List (StrandGenOp P))) :
    wordSum θ M (x.map fun t => (-t.1, t.2)) = -wordSum θ M x := by
  induction x with
  | nil => simp
  | cons t x ih => simp [ih, neg_add_rev, add_comm]

/-- A combination indexed by `List.range n` is a sum over `Finset.range n`. -/
lemma wordSum_map_range (n : ℕ) (c : ℕ → S) (f : ℕ → List (StrandGenOp P)) :
    wordSum θ M ((List.range n).map fun a => (c a, f a)) =
      ∑ a ∈ Finset.range n, c a • wordMorph θ M (f a) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

/-- A combination of words ending at `N` is a morphism from `M` to `N`. -/
lemma wordSum_mem_klrwHom {N : KLRWObject P} {x : List (S × List (StrandGenOp P))}
    (h : ∀ t ∈ x, strandGenSeqEnd M t.2 = N) : wordSum θ M x ∈ klrwHom θ M N := by
  induction x with
  | nil => exact zero_mem _
  | cons t x ih =>
      rw [wordSum_cons]
      refine add_mem (Submodule.smul_mem _ _ ?_) (ih fun s hs => h s (List.mem_cons_of_mem _ hs))
      exact h t List.mem_cons_self ▸ wordMorph_mem_klrwHom θ M t.2

/-- Putting every word of a combination in the context `pre ++ _ ++ post` multiplies the value by
the words `pre` and `post`, provided all the words end at the same object `N'`. -/
lemma wordSum_map_append_append (pre post : List (StrandGenOp P)) {N' : KLRWObject P}
    {x : List (S × List (StrandGenOp P))}
    (h : ∀ t ∈ x, strandGenSeqEnd (strandGenSeqEnd M post) t.2 = N') :
    wordSum θ M (x.map fun t => (t.1, pre ++ t.2 ++ post)) =
      wordMorph θ N' pre * wordSum θ (strandGenSeqEnd M post) x * wordMorph θ M post := by
  induction x with
  | nil => simp
  | cons t x ih =>
      rw [List.map_cons, wordSum_cons, wordSum_cons, ih fun s hs => h s (List.mem_cons_of_mem _ hs),
        wordMorph_append_append, h t List.mem_cons_self]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

end WordSums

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

/-- A word equal to zero gives a rule with no terms. -/
lemma WordRule.of_eq_zero {N : KLRWObject P} {lhs : List (StrandGenOp P)}
    (h : wordMorph θ N lhs = 0) : WordRule θ N lhs [] :=
  ⟨h, by simp⟩

/-- Two equal words with the same end give a rule with one term. -/
lemma WordRule.single {N : KLRWObject P} {lhs rhs : List (StrandGenOp P)}
    (h : wordMorph θ N lhs = wordMorph θ N rhs)
    (hend : strandGenSeqEnd N rhs = strandGenSeqEnd N lhs) : WordRule θ N lhs [(1, rhs)] :=
  ⟨by simp [h], by simp [hend]⟩

/-- A rule with one term can be reversed. -/
lemma WordRule.swap {N : KLRWObject P} {lhs rhs : List (StrandGenOp P)}
    (h : WordRule θ N lhs [(1, rhs)]) : WordRule θ N rhs [(1, lhs)] :=
  .single (by simpa using h.wordMorph_eq.symm) (h.strandGenSeqEnd_eq _ List.mem_cons_self).symm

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

lemma wordRule_braid_adjacent' {k : Fin (P.numStrands - 2)} {i j : V} (h : N.BraidAdjacent k i j) :
    WordRule θ N [.cross (braidCrossLeft k), .cross (braidCrossRight k), .cross (braidCrossLeft k)]
      [(1, [.cross (braidCrossRight k), .cross (braidCrossLeft k), .cross (braidCrossRight k)]),
        (θ.r i * θ.t ⟨(i, j), h.1⟩, [])] :=
  ⟨by simp [wordMorph_braid_adjacent' θ h],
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

lemma wordRule_braid_red' {k : Fin (P.numStrands - 2)} {m : Fin numRed} {i : V}
    (h : N.BraidRed k m i) :
    WordRule θ N [.cross (braidCrossLeft k), .cross (braidCrossRight k), .cross (braidCrossLeft k)]
      ((1, [.cross (braidCrossRight k), .cross (braidCrossLeft k), .cross (braidCrossRight k)]) ::
        (List.range (P.redStrands m i)).map fun a => (θ.r i * θ.u i ^ P.redStrands m i,
          List.replicate a (.dot (braidLeft k)) ++
            List.replicate (P.redStrands m i - 1 - a) (.dot (braidRight k)))) :=
  ⟨by simp [wordMorph_braid_red' θ h, wordSum_map_range, Finset.smul_sum],
    by simp [strandGenSeqEnd_append, N.afterCross_braid_eq_self h, ← N.afterCross_braid]⟩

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
