/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.WordRelations
public import KLRW.ViolatedIdempotents

/-! # The reflection anti-involution of the KLRW algebra

Reflecting a KLRW diagram in a horizontal line exchanges its top and bottom. On words it
reverses the order of the moves: the word `ops` started at `M` becomes the word `ops.reverse`
started at `strandGenSeqEnd M ops`. This is an anti-automorphism of the KLRW algebra, so it
turns right modules into left modules and vice versa.

## Main definitions

* `StrandGenerator.flip`: the reflection of a generator, the same move started at the object
  where the generator ends.
* `KLRWFreeAlg.flip θ`: the reflection on the free algebra, an algebra homomorphism
  `KLRWFreeAlg S P →ₐ[S] (KLRWAlg θ P)ᵐᵒᵖ`.
* `KLRWAlg.flipHom θ`: the induced algebra homomorphism `KLRWAlg θ P →ₐ[S] (KLRWAlg θ P)ᵐᵒᵖ`.
* `KLRWAlg.flip θ : KLRWAlg θ P ≃ₐ[S] (KLRWAlg θ P)ᵐᵒᵖ`: the reflection, as an equivalence.

## Main statements

* `KLRWFreeAlg.flip_strandGenSeq`, `KLRWAlg.flip_wordMorph`: the reflection reverses words.
* `KLRWFreeAlg.flip_eq_of_implicitConRel`, `KLRWFreeAlg.flip_eq_of_explicitConRel`: the
  reflection respects every defining relation. The reflection of a relation at `M` is a relation
  at the end object of its words; e.g. `dot_slide_left` and `dot_slide_right` are exchanged.
* `KLRWAlg.unop_flip_unop_flip`: reflecting twice is the identity.
* `KLRWAlg.unop_flip_mem_klrwHom`: the reflection of a morphism from `X` to `Y` is a morphism
  from `Y` to `X`.
* `KLRWAlg.flip_idemMorph`, `KLRWAlg.flip_violatedIdem`: idempotents are fixed.

## Implementation notes

The reflection of a generator `ι S g` is sent directly to the class of `ι S g.flip` in the
opposite of the *quotient*: in the free algebra, the idempotent generator that ends every
`strandGenSeq` would end up on the wrong side of the reflected word, and only in the quotient is
it absorbed (`wordMorph_mul_idemMorph`).
-/

@[expose] public section

namespace KLRW

open FreeAlgebra (ι)

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]

/-! ## Reflecting moves, objects and generators -/

/-- Applying a move twice returns to the starting object: dots and the identity do not move the
strands, and crossing twice at the same position undoes the crossing. -/
@[simp] lemma StrandGenOp.apply_apply (op : StrandGenOp P) (M : KLRWObject P) :
    op.apply (op.apply M) = M := by
  cases op <;> simp

/-- Running the reversed word from the end of a word returns to its start. -/
@[simp] lemma strandGenSeqEnd_reverse (M : KLRWObject P) (ops : List (StrandGenOp P)) :
    strandGenSeqEnd (strandGenSeqEnd M ops) ops.reverse = M := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [List.reverse_cons, strandGenSeqEnd_append_singleton, strandGenSeqEnd_cons,
      StrandGenOp.apply_apply, ih]

/-- If the strands crossed at `k` are black with the same label after the crossing, they were so
before it. -/
lemma KLRWObject.SameBlack.of_afterCross {M : KLRWObject P} {k : Fin (P.numStrands - 1)} {i : V}
    (h : (M.afterCross k).SameBlack k i) : M.SameBlack k i := by
  have hM := (M.afterCross k).afterCross_of_sameBlack h
  rw [KLRWObject.afterCross_afterCross] at hM
  rwa [hM]

/-- If the braid at `k` has a correction term after the three crossings of the braid, it has
one before them: the outer strands are black with the same label, so the three crossings
return to the starting object. -/
lemma KLRWObject.BraidHasCorrection.of_afterCross {M : KLRWObject P} {k : Fin (P.numStrands - 2)}
    (h : (((M.afterCross (braidCrossLeft k)).afterCross (braidCrossRight k)).afterCross
      (braidCrossLeft k)).BraidHasCorrection k) : M.BraidHasCorrection k := by
  obtain ⟨i, d, hd⟩ : ∃ i d, (((M.afterCross (braidCrossLeft k)).afterCross
      (braidCrossRight k)).afterCross (braidCrossLeft k)).AtBraid k (.black i) d (.black i) := by
    rcases h with ⟨i, j, -, hij⟩ | ⟨m, i, hmi⟩
    · exact ⟨i, _, hij⟩
    · exact ⟨i, _, hmi⟩
  have hM := KLRWObject.afterCross_braid_eq_self _ hd
  simp only [KLRWObject.afterCross_afterCross] at hM
  rwa [hM]

/-- The reflection of a generator: the same move, started at the object where the generator
ends. -/
def StrandGenerator.flip (g : StrandGenerator P) : StrandGenerator P := ⟨g.codomain, g.op⟩

@[simp] lemma StrandGenerator.flip_mk (M : KLRWObject P) (op : StrandGenOp P) :
    (StrandGenerator.mk M op).flip = ⟨op.apply M, op⟩ :=
  rfl

@[simp] lemma StrandGenerator.domain_flip (g : StrandGenerator P) : g.flip.domain = g.codomain :=
  rfl

@[simp] lemma StrandGenerator.codomain_flip (g : StrandGenerator P) :
    g.flip.codomain = g.domain :=
  g.op.apply_apply g.domain

/-- Reflecting a generator twice gives it back. -/
@[simp] lemma StrandGenerator.flip_flip (g : StrandGenerator P) : g.flip.flip = g :=
  congrArg (StrandGenerator.mk · g.op) g.codomain_flip

/-! ## Words of one move and words of dots -/

section Words

variable (θ : KLRWParams S Γ)

/-- A word with one move is the class of its generator. -/
lemma wordMorph_singleton (M : KLRWObject P) (op : StrandGenOp P) :
    wordMorph θ M [op] = (klrwRel θ P).mk' (ι S ⟨M, op⟩) :=
  (map_mul _ _ _).trans (generator_mul_idemMorph ⟨M, op⟩)

/-- The idempotent of `M` commutes with a word from `M` to `M`. -/
lemma commute_idemMorph_wordMorph {M : KLRWObject P} {ops : List (StrandGenOp P)}
    (h : strandGenSeqEnd M ops = M) : Commute (idemMorph θ M) (wordMorph θ M ops) := by
  have h₁ := idemMorph_mul_wordMorph θ M ops
  rw [h] at h₁
  exact h₁.trans (wordMorph_mul_idemMorph θ M ops).symm

lemma wordMorph_replicate_dot_succ (M : KLRWObject P) (p : Fin P.numStrands) (n : ℕ) :
    wordMorph θ M (List.replicate (n + 1) (.dot p)) =
      wordMorph θ M [.dot p] * wordMorph θ M (List.replicate n (.dot p)) := by
  rw [List.replicate_succ, wordMorph_cons, strandGenSeqEnd_replicate_dot]

/-- Dots at the same object commute. -/
lemma commute_wordMorph_dot (M : KLRWObject P) (p q : Fin P.numStrands) :
    Commute (wordMorph θ M [.dot p]) (wordMorph θ M [.dot q]) := by
  have h₁ := wordMorph_mul_wordMorph θ M M (ops₁ := [.dot p]) (ops₂ := [.dot q]) rfl
  have h₂ := wordMorph_mul_wordMorph θ M M (ops₁ := [.dot q]) (ops₂ := [.dot p]) rfl
  exact h₁.trans ((wordMorph_dot_dot_comm θ M q p).trans h₂.symm)

lemma commute_wordMorph_dot_replicate_dot (M : KLRWObject P) (p q : Fin P.numStrands) (n : ℕ) :
    Commute (wordMorph θ M [.dot p]) (wordMorph θ M (List.replicate n (.dot q))) := by
  induction n with
  | zero => exact (commute_idemMorph_wordMorph θ rfl).symm
  | succ n ih =>
    rw [wordMorph_replicate_dot_succ]
    exact (commute_wordMorph_dot θ M p q).mul_right ih

/-- Powers of dots at the same object commute. -/
lemma commute_wordMorph_replicate_dot (M : KLRWObject P) (p q : Fin P.numStrands) (a b : ℕ) :
    Commute (wordMorph θ M (List.replicate a (.dot p)))
      (wordMorph θ M (List.replicate b (.dot q))) := by
  induction a with
  | zero => exact commute_idemMorph_wordMorph θ (strandGenSeqEnd_replicate_dot M q b)
  | succ a ih =>
    rw [wordMorph_replicate_dot_succ]
    exact (commute_wordMorph_dot_replicate_dot θ M p q b).mul_left ih

/-- `y_p^a y_q^b = y_q^b y_p^a`. -/
lemma wordMorph_replicate_dot_append_comm (M : KLRWObject P) (p q : Fin P.numStrands)
    (a b : ℕ) :
    wordMorph θ M (List.replicate a (.dot p) ++ List.replicate b (.dot q)) =
      wordMorph θ M (List.replicate b (.dot q) ++ List.replicate a (.dot p)) := by
  rw [wordMorph_append, wordMorph_append, strandGenSeqEnd_replicate_dot,
    strandGenSeqEnd_replicate_dot]
  exact (commute_wordMorph_replicate_dot θ M p q a b).eq

end Words

/-! ## The reflection on the free algebra -/

namespace KLRWFreeAlg

variable (θ : KLRWParams S Γ)

open MulOpposite (op)

/-- The reflection of diagrams on the free algebra: the algebra homomorphism to the opposite of
the KLRW algebra sending each generator to the class of its reflection. -/
noncomputable def flip : KLRWFreeAlg S P →ₐ[S] (KLRWAlg θ P)ᵐᵒᵖ :=
  FreeAlgebra.lift S fun g => op ((klrwRel θ P).mk' (ι S g.flip))

@[simp] lemma flip_ι (g : StrandGenerator P) :
    KLRWFreeAlg.flip θ (ι S g) = op ((klrwRel θ P).mk' (ι S g.flip)) :=
  FreeAlgebra.lift_ι_apply _ _

/-- **The reflection reverses words.** The word `ops` from `M` becomes the reversed word, started
where `ops` ends. -/
theorem flip_strandGenSeq (M : KLRWObject P) (ops : List (StrandGenOp P)) :
    KLRWFreeAlg.flip θ (strandGenSeq S M ops) =
      op (wordMorph θ (strandGenSeqEnd M ops) ops.reverse) := by
  induction ops with
  | nil => exact flip_ι θ _
  | cons a ops ih =>
    rw [strandGenSeq_cons, map_mul, ih, flip_ι, ← MulOpposite.op_mul, List.reverse_cons,
      wordMorph_append, strandGenSeqEnd_cons, strandGenSeqEnd_cons, strandGenSeqEnd_nil,
      StrandGenOp.apply_apply, wordMorph_singleton, StrandGenerator.flip_mk]

lemma flip_strandGenSeq_nil (M : KLRWObject P) :
    KLRWFreeAlg.flip θ (strandGenSeq S M []) = op (wordMorph θ M []) :=
  flip_strandGenSeq θ M []

lemma flip_strandGenSeq_singleton (M : KLRWObject P) (a : StrandGenOp P) :
    KLRWFreeAlg.flip θ (strandGenSeq S M [a]) = op (wordMorph θ (a.apply M) [a]) :=
  flip_strandGenSeq θ M [a]

lemma flip_strandGenSeq_pair (M : KLRWObject P) (a b : StrandGenOp P) :
    KLRWFreeAlg.flip θ (strandGenSeq S M [a, b]) =
      op (wordMorph θ (a.apply (b.apply M)) [b, a]) :=
  flip_strandGenSeq θ M [a, b]

lemma flip_strandGenSeq_triple (M : KLRWObject P) (a b c : StrandGenOp P) :
    KLRWFreeAlg.flip θ (strandGenSeq S M [a, b, c]) =
      op (wordMorph θ (a.apply (b.apply (c.apply M))) [c, b, a]) :=
  flip_strandGenSeq θ M [a, b, c]

lemma flip_dotPow (M : KLRWObject P) (p : Fin P.numStrands) (n : ℕ) :
    KLRWFreeAlg.flip θ (dotPow S M p n) = op (wordMorph θ M (List.replicate n (.dot p))) := by
  rw [dotPow, flip_strandGenSeq, strandGenSeqEnd_replicate_dot, List.reverse_replicate]

lemma flip_dotMonomial (M : KLRWObject P) (p : Fin P.numStrands) (a : ℕ) (q : Fin P.numStrands)
    (b : ℕ) :
    KLRWFreeAlg.flip θ (dotMonomial S M p a q b) =
      op (wordMorph θ M (List.replicate a (.dot p) ++ List.replicate b (.dot q))) := by
  rw [dotMonomial, flip_strandGenSeq, strandGenSeqEnd_append, strandGenSeqEnd_replicate_dot,
    strandGenSeqEnd_replicate_dot, List.reverse_append, List.reverse_replicate,
    List.reverse_replicate, wordMorph_replicate_dot_append_comm]

/-! ### The reflections of the relations without parameters -/

variable {M : KLRWObject P}

lemma flip_dot_on_red {p : Fin P.numStrands} (h : (M.strandSeq p).color = .red) :
    KLRWFreeAlg.flip θ (strandGenSeq S M [.dot p]) = 0 := by
  rw [flip_strandGenSeq_singleton, StrandGenOp.apply_dot, wordMorph_dot_on_red θ h,
    MulOpposite.op_zero]

lemma flip_cross_two_red {k : Fin (P.numStrands - 1)} (h : M.BothRed k) :
    KLRWFreeAlg.flip θ (strandGenSeq S M [.cross k]) = 0 := by
  rw [flip_strandGenSeq_singleton, StrandGenOp.apply_cross, M.afterCross_of_bothRed h,
    wordMorph_cross_two_red θ h, MulOpposite.op_zero]

/-- The reflection of a composition with mismatched objects has mismatched objects. -/
lemma flip_bad_comp {f g : StrandGenerator P} (h : f.codomain ≠ g.domain) :
    KLRWFreeAlg.flip θ (ι S g * ι S f) = 0 := by
  have hfg : g.flip.codomain ≠ f.flip.domain := by
    rw [StrandGenerator.codomain_flip, StrandGenerator.domain_flip]
    exact h.symm
  rw [map_mul, flip_ι, flip_ι, ← MulOpposite.op_mul, ← map_mul,
    mk'_eq_of_implicit (.bad_comp g.flip f.flip hfg), map_zero, MulOpposite.op_zero]

/-- The reflection of `idem_left` is `idem_right`. -/
lemma flip_idem_left {f : StrandGenerator P} (h : f.codomain = M) :
    KLRWFreeAlg.flip θ (ι S (StrandGenerator.mk M .idem) * ι S f) = KLRWFreeAlg.flip θ (ι S f) := by
  rw [map_mul, flip_ι, flip_ι, ← MulOpposite.op_mul, StrandGenerator.flip_mk M,
    StrandGenOp.apply_idem, ← h]
  exact congrArg op (generator_mul_idemMorph f.flip)

/-- The reflection of `idem_right` is `idem_left`. -/
lemma flip_idem_right {f : StrandGenerator P} (h : f.domain = M) :
    KLRWFreeAlg.flip θ (ι S f * ι S (StrandGenerator.mk M .idem)) = KLRWFreeAlg.flip θ (ι S f) := by
  rw [map_mul, flip_ι, flip_ι, ← MulOpposite.op_mul, StrandGenerator.flip_mk M,
    StrandGenOp.apply_idem, ← h, ← f.codomain_flip]
  exact congrArg op (idemMorph_mul_generator f.flip)

lemma flip_id_sum :
    KLRWFreeAlg.flip θ (∑ M : KLRWObject P, ι S (StrandGenerator.mk M .idem)) = 1 := by
  simp only [map_sum, flip_ι, StrandGenerator.flip_mk, StrandGenOp.apply_idem]
  rw [← Finset.op_sum, ← map_sum, mk'_eq_of_implicit .id_sum, map_one, MulOpposite.op_one]

lemma flip_cross_cross_comm {k l : Fin (P.numStrands - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    KLRWFreeAlg.flip θ (strandGenSeq S M [.cross l, .cross k]) =
      KLRWFreeAlg.flip θ (strandGenSeq S M [.cross k, .cross l]) := by
  simp only [flip_strandGenSeq_pair, StrandGenOp.apply_cross]
  rw [M.afterCross_comm h, wordMorph_cross_cross_comm θ h.symm]

lemma flip_dot_dot_comm (p q : Fin P.numStrands) :
    KLRWFreeAlg.flip θ (strandGenSeq S M [.dot q, .dot p]) =
      KLRWFreeAlg.flip θ (strandGenSeq S M [.dot p, .dot q]) := by
  simp only [flip_strandGenSeq_pair, StrandGenOp.apply_dot]
  rw [wordMorph_dot_dot_comm θ M q p]

lemma flip_cross_dot_far_comm {k : Fin (P.numStrands - 1)} {p : Fin P.numStrands}
    (h₁ : p ≠ adjLeft k) (h₂ : p ≠ adjRight k) :
    KLRWFreeAlg.flip θ (strandGenSeq S M [.dot p, .cross k]) =
      KLRWFreeAlg.flip θ (strandGenSeq S M [.cross k, .dot p]) := by
  simp only [flip_strandGenSeq_pair, StrandGenOp.apply_cross, StrandGenOp.apply_dot]
  rw [wordMorph_cross_dot_far_comm θ h₁ h₂]

/-- The reflection of `dot_slide_left` is `dot_slide_right`. -/
lemma flip_dot_slide_left {k : Fin (P.numStrands - 1)} (h : ∀ i, ¬ M.SameBlack k i) :
    KLRWFreeAlg.flip θ (strandGenSeq S M [.dot (adjLeft k), .cross k]) =
      KLRWFreeAlg.flip θ (strandGenSeq S M [.cross k, .dot (adjRight k)]) := by
  simp only [flip_strandGenSeq_pair, StrandGenOp.apply_cross, StrandGenOp.apply_dot]
  rw [wordMorph_dot_slide_right θ fun i hi => h i (KLRWObject.SameBlack.of_afterCross hi)]

/-- The reflection of `dot_slide_right` is `dot_slide_left`. -/
lemma flip_dot_slide_right {k : Fin (P.numStrands - 1)} (h : ∀ i, ¬ M.SameBlack k i) :
    KLRWFreeAlg.flip θ (strandGenSeq S M [.dot (adjRight k), .cross k]) =
      KLRWFreeAlg.flip θ (strandGenSeq S M [.cross k, .dot (adjLeft k)]) := by
  simp only [flip_strandGenSeq_pair, StrandGenOp.apply_cross, StrandGenOp.apply_dot]
  rw [wordMorph_dot_slide_left θ fun i hi => h i (KLRWObject.SameBlack.of_afterCross hi)]

lemma flip_bigon_far {k : Fin (P.numStrands - 1)} {i j : V}
    (h : M.AtCross k (.black i) (.black j)) (hij : i ≠ j) (hadj : ¬ Γ.Adj i j) :
    KLRWFreeAlg.flip θ (strandGenSeq S M [.cross k, .cross k]) =
      KLRWFreeAlg.flip θ (strandGenSeq S M []) := by
  rw [flip_strandGenSeq_pair, flip_strandGenSeq_nil, StrandGenOp.apply_apply,
    wordMorph_bigon_far θ h hij hadj]

/-- The reflection of the braid relation at `M` is the braid relation at the end object. -/
lemma flip_braid {k : Fin (P.numStrands - 2)} (h : ¬ M.BraidHasCorrection k) :
    KLRWFreeAlg.flip θ (strandGenSeq S M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)]) =
      KLRWFreeAlg.flip θ (strandGenSeq S M [.cross (braidCrossRight k),
        .cross (braidCrossLeft k), .cross (braidCrossRight k)]) := by
  simp only [flip_strandGenSeq_triple, StrandGenOp.apply_cross]
  rw [← M.afterCross_braid, wordMorph_braid θ fun hN => h hN.of_afterCross]

/-! ### The reflections of the relations with parameters -/

lemma flip_bigon_same {k : Fin (P.numStrands - 1)} {i : V} (h : M.SameBlack k i) :
    KLRWFreeAlg.flip θ (strandGenSeq S M [.cross k, .cross k]) = 0 := by
  rw [flip_strandGenSeq_pair, StrandGenOp.apply_apply,
    wordMorph_bigon_same θ h, MulOpposite.op_zero]

lemma flip_bigon_adjacent {k : Fin (P.numStrands - 1)} {i j : V} (hij : Γ.Adj i j)
    (h : M.AtCross k (.black i) (.black j)) :
    KLRWFreeAlg.flip θ (strandGenSeq S M [.cross k, .cross k]) =
      KLRWFreeAlg.flip θ (θ.t ⟨(i, j), hij⟩ • strandGenSeq S M [.dot (adjLeft k)] +
        θ.t ⟨(j, i), hij.symm⟩ • strandGenSeq S M [.dot (adjRight k)]) := by
  rw [map_add, map_smul, map_smul, flip_strandGenSeq_pair, flip_strandGenSeq_singleton,
    flip_strandGenSeq_singleton, StrandGenOp.apply_apply,
    StrandGenOp.apply_dot, StrandGenOp.apply_dot, wordMorph_bigon_adjacent θ hij h,
    MulOpposite.op_add, MulOpposite.op_smul, MulOpposite.op_smul]

lemma flip_bigon_red_left {k : Fin (P.numStrands - 1)} {m : Fin numRed} {i : V}
    (h : M.AtCross k (.red m) (.black i)) :
    KLRWFreeAlg.flip θ (strandGenSeq S M [.cross k, .cross k]) =
      KLRWFreeAlg.flip θ
        (θ.u i ^ P.redStrands m i • dotPow S M (adjRight k) (P.redStrands m i)) := by
  rw [map_smul, flip_dotPow, flip_strandGenSeq_pair, StrandGenOp.apply_apply,
    wordMorph_bigon_red_left θ h, MulOpposite.op_smul]

lemma flip_bigon_red_right {k : Fin (P.numStrands - 1)} {m : Fin numRed} {i : V}
    (h : M.AtCross k (.black i) (.red m)) :
    KLRWFreeAlg.flip θ (strandGenSeq S M [.cross k, .cross k]) =
      KLRWFreeAlg.flip θ
        (θ.u i ^ P.redStrands m i • dotPow S M (adjLeft k) (P.redStrands m i)) := by
  rw [map_smul, flip_dotPow, flip_strandGenSeq_pair, StrandGenOp.apply_apply,
    wordMorph_bigon_red_right θ h, MulOpposite.op_smul]

lemma flip_braid_adjacent {k : Fin (P.numStrands - 2)} {i j : V} (h : M.BraidAdjacent k i j) :
    KLRWFreeAlg.flip θ
      (strandGenSeq S M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
          .cross (braidCrossLeft k)] -
        strandGenSeq S M [.cross (braidCrossRight k), .cross (braidCrossLeft k),
          .cross (braidCrossRight k)]) =
      KLRWFreeAlg.flip θ ((θ.r i * θ.t ⟨(i, j), h.1⟩) • strandGenSeq S M []) := by
  simp only [map_sub, map_smul, flip_strandGenSeq_triple, flip_strandGenSeq_nil,
    StrandGenOp.apply_cross]
  rw [← M.afterCross_braid, M.afterCross_braid_eq_self h.2, wordMorph_braid_adjacent' θ h,
    ← MulOpposite.op_sub, ← MulOpposite.op_smul, add_sub_cancel_left]

lemma flip_braid_red {k : Fin (P.numStrands - 2)} {m : Fin numRed} {i : V}
    (h : M.BraidRed k m i) :
    KLRWFreeAlg.flip θ
      (strandGenSeq S M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
          .cross (braidCrossLeft k)] -
        strandGenSeq S M [.cross (braidCrossRight k), .cross (braidCrossLeft k),
          .cross (braidCrossRight k)]) =
      KLRWFreeAlg.flip θ ((θ.r i * θ.u i ^ P.redStrands m i) •
        ∑ a ∈ Finset.range (P.redStrands m i),
          dotMonomial S M (braidLeft k) a (braidRight k) (P.redStrands m i - 1 - a)) := by
  simp only [map_sub, map_smul, map_sum, flip_strandGenSeq_triple, flip_dotMonomial,
    StrandGenOp.apply_cross]
  rw [← M.afterCross_braid, M.afterCross_braid_eq_self h, wordMorph_braid_red' θ h,
    ← Finset.op_sum, ← MulOpposite.op_sub, ← MulOpposite.op_smul, add_sub_cancel_left]

/-- The reflection of `dot_cross_left` is `dot_cross_right`. -/
lemma flip_dot_cross_left {k : Fin (P.numStrands - 1)} {i : V} (h : M.SameBlack k i) :
    KLRWFreeAlg.flip θ (strandGenSeq S M [.dot (adjLeft k), .cross k] -
        strandGenSeq S M [.cross k, .dot (adjRight k)]) =
      KLRWFreeAlg.flip θ (θ.r i • strandGenSeq S M []) := by
  simp only [map_sub, map_smul, flip_strandGenSeq_pair, flip_strandGenSeq_nil,
    StrandGenOp.apply_cross, StrandGenOp.apply_dot]
  rw [M.afterCross_of_sameBlack h, wordMorph_dot_cross_right θ h, ← MulOpposite.op_sub,
    ← MulOpposite.op_smul, sub_sub_cancel]

/-- The reflection of `dot_cross_right` is `dot_cross_left`. -/
lemma flip_dot_cross_right {k : Fin (P.numStrands - 1)} {i : V} (h : M.SameBlack k i) :
    KLRWFreeAlg.flip θ (strandGenSeq S M [.cross k, .dot (adjLeft k)] -
        strandGenSeq S M [.dot (adjRight k), .cross k]) =
      KLRWFreeAlg.flip θ (θ.r i • strandGenSeq S M []) := by
  simp only [map_sub, map_smul, flip_strandGenSeq_pair, flip_strandGenSeq_nil,
    StrandGenOp.apply_cross, StrandGenOp.apply_dot]
  rw [M.afterCross_of_sameBlack h, wordMorph_dot_cross_left θ h, ← MulOpposite.op_sub,
    ← MulOpposite.op_smul, add_sub_cancel_left]

/-! ### The reflection respects the relations -/

variable {x y : KLRWFreeAlg S P}

/-- The reflection respects the relations without parameters. -/
theorem flip_eq_of_implicitConRel (h : KLRWImplicitConRel x y) :
    KLRWFreeAlg.flip θ x = KLRWFreeAlg.flip θ y := by
  cases h with
  | dot_on_red M p hp => rw [flip_dot_on_red θ hp, map_zero]
  | cross_two_red M k hk => rw [flip_cross_two_red θ hk, map_zero]
  | bad_comp f g hfg => rw [flip_bad_comp θ hfg, map_zero]
  | idem_left M f hf => exact flip_idem_left θ hf
  | idem_right M f hf => exact flip_idem_right θ hf
  | id_sum => rw [flip_id_sum, map_one]
  | cross_cross_comm M k l hkl => exact flip_cross_cross_comm θ hkl
  | dot_dot_comm M p q => exact flip_dot_dot_comm θ p q
  | cross_dot_far_comm M k p h₁ h₂ => exact flip_cross_dot_far_comm θ h₁ h₂
  | dot_slide_left M k hk => exact flip_dot_slide_left θ hk
  | dot_slide_right M k hk => exact flip_dot_slide_right θ hk
  | bigon_far M k i j hk hij hadj => exact flip_bigon_far θ hk hij hadj
  | braid M k hk => exact flip_braid θ hk

/-- The reflection respects the relations with parameters. -/
theorem flip_eq_of_explicitConRel (h : KLRWExplicitConRel θ x y) :
    KLRWFreeAlg.flip θ x = KLRWFreeAlg.flip θ y := by
  cases h with
  | bigon_same M k i hk => rw [flip_bigon_same θ hk, map_zero]
  | bigon_adjacent M k i j hij hk => exact flip_bigon_adjacent θ hij hk
  | bigon_red_left M k m i hk => exact flip_bigon_red_left θ hk
  | bigon_red_right M k m i hk => exact flip_bigon_red_right θ hk
  | braid_adjacent M k i j hk => exact flip_braid_adjacent θ hk
  | braid_red M k m i hk => exact flip_braid_red θ hk
  | dot_cross_left M k i hk => exact flip_dot_cross_left θ hk
  | dot_cross_right M k i hk => exact flip_dot_cross_right θ hk

/-- The KLRW congruence is contained in the kernel of the reflection. -/
theorem klrwRel_le_ker_flip : klrwRel θ P ≤ RingCon.ker (KLRWFreeAlg.flip θ).toRingHom :=
  RingCon.ringConGen_le.2 fun _ _ h =>
    h.elim (flip_eq_of_implicitConRel θ) (flip_eq_of_explicitConRel θ)

end KLRWFreeAlg

/-! ## The reflection of the KLRW algebra -/

namespace KLRWAlg

variable (θ : KLRWParams S Γ)

open MulOpposite (op unop)

/-- The reflection of diagrams in a horizontal line, as an algebra homomorphism from the KLRW
algebra to its opposite. It reverses words (`KLRWAlg.flip_wordMorph`). -/
noncomputable def flipHom : KLRWAlg θ P →ₐ[S] (KLRWAlg θ P)ᵐᵒᵖ :=
  (klrwRel θ P).liftₐ (KLRWFreeAlg.flip θ) (KLRWFreeAlg.klrwRel_le_ker_flip θ)

@[simp] lemma flipHom_mk' (x : KLRWFreeAlg S P) :
    flipHom θ ((klrwRel θ P).mk' x) = KLRWFreeAlg.flip θ x :=
  rfl

/-- Reflecting twice is the identity. -/
theorem unop_flipHom_unop_flipHom (a : KLRWAlg θ P) :
    (flipHom θ (flipHom θ a).unop).unop = a := by
  obtain ⟨x, rfl⟩ := (klrwRel θ P).mk'_surjective a
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [flipHom_mk', AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
      AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]
    exact (RingCon.coe_algebraMap _ c).symm
  | grade1 g =>
    rw [flipHom_mk', KLRWFreeAlg.flip_ι, MulOpposite.unop_op, flipHom_mk', KLRWFreeAlg.flip_ι,
      MulOpposite.unop_op, StrandGenerator.flip_flip]
  | mul x y hx hy => simp only [map_mul, MulOpposite.unop_mul, hx, hy]
  | add x y hx hy => simp only [map_add, MulOpposite.unop_add, hx, hy]

/-- The anti-involution of the KLRW algebra that reflects diagrams in a horizontal line. -/
noncomputable def flip : KLRWAlg θ P ≃ₐ[S] (KLRWAlg θ P)ᵐᵒᵖ :=
  { flipHom θ with
    invFun a := (flipHom θ a.unop).unop
    left_inv := unop_flipHom_unop_flipHom θ
    right_inv a := MulOpposite.unop_injective (unop_flipHom_unop_flipHom θ a.unop) }

@[simp] lemma flip_mk' (x : KLRWFreeAlg S P) :
    KLRWAlg.flip θ ((klrwRel θ P).mk' x) = KLRWFreeAlg.flip θ x :=
  rfl

/-- **The reflection reverses words.** The word `ops` from `M` becomes the reversed word, started
where `ops` ends. -/
theorem flip_wordMorph (M : KLRWObject P) (ops : List (StrandGenOp P)) :
    KLRWAlg.flip θ (wordMorph θ M ops) =
      op (wordMorph θ (strandGenSeqEnd M ops) ops.reverse) :=
  KLRWFreeAlg.flip_strandGenSeq θ M ops

@[simp] theorem flip_idemMorph (X : KLRWObject P) :
    KLRWAlg.flip θ (idemMorph θ X) = op (idemMorph θ X) :=
  flip_wordMorph θ X []

/-- Reflecting twice is the identity. -/
theorem unop_flip_unop_flip (a : KLRWAlg θ P) :
    (KLRWAlg.flip θ (KLRWAlg.flip θ a).unop).unop = a :=
  unop_flipHom_unop_flipHom θ a

/-- The reflection of a morphism from `X` to `Y` is a morphism from `Y` to `X`. -/
theorem unop_flip_mem_klrwHom {X Y : KLRWObject P} {a : KLRWAlg θ P}
    (ha : a ∈ klrwHom θ X Y) : (KLRWAlg.flip θ a).unop ∈ klrwHom θ Y X := by
  rw [mem_klrwHom_iff] at ha ⊢
  conv_rhs => rw [← ha]
  simp only [map_mul, MulOpposite.unop_mul, flip_idemMorph, MulOpposite.unop_op, mul_assoc]

/-- The violated idempotent is fixed by the reflection. -/
@[simp] theorem flip_violatedIdem :
    KLRWAlg.flip θ (violatedIdem θ P) = op (violatedIdem θ P) := by
  rw [violatedIdem, map_sum, Finset.op_sum]
  simp only [flip_idemMorph]

end KLRWAlg

end KLRW
