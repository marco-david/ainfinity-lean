/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.PolynomialRep.CrossIdentities
public import KLRW.Straightening.Strands

/-! # The operators of the words in the relations

The operators `wordAction` (`KLRW/PolynomialRep/Operator.lean`) of the words that occur in the
defining relations of the KLRW algebra: dots, double crossings and braids. They are given by the
operators `crossOp` and `dotOp` of the strands of the object at which the word starts.

## Main statements

* `KLRW.wordAction_replicate_dot`, `KLRW.wordAction_dotMonomial`: dots on black strands multiply
  by a monomial.
* `KLRW.wordAction_cross_cross`: a double crossing.
* `KLRW.apply_opAction_cross_congr`: after a crossing, two operators need to agree only if the
  crossing is not red–red.
* `KLRW.wordAction_braid_left`, `KLRW.wordAction_braid_right`: the two words of a braid.
-/

@[expose] public section

namespace KLRW

open MvPolynomial

variable {V : Type*} [LinearOrder V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ} {S : Type*}
  [CommRing S] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}

/-! ## Operators of short words -/

section Words

variable (M : KLRWObject P)

@[simp] lemma wordAction_singleton (op : StrandGenOp P) (f : MvPolynomial (Fin P.numStrands) S) :
    wordAction θ M [op] f = opAction θ M op f :=
  rfl

/-- The operator of a word of two moves. -/
lemma wordAction_pair (op₁ op₂ : StrandGenOp P) (f : MvPolynomial (Fin P.numStrands) S) :
    wordAction θ M [op₁, op₂] f = opAction θ (op₂.apply M) op₁ (opAction θ M op₂ f) :=
  rfl

/-- The operator of a word of three moves. -/
lemma wordAction_triple (op₁ op₂ op₃ : StrandGenOp P) (f : MvPolynomial (Fin P.numStrands) S) :
    wordAction θ M [op₁, op₂, op₃] f =
      opAction θ (op₂.apply (op₃.apply M)) op₁
        (opAction θ (op₃.apply M) op₂ (opAction θ M op₃ f)) :=
  rfl

/-- `n` dots on a black strand multiply by the `n`-th power of its variable. -/
lemma wordAction_replicate_dot {p : Fin P.numStrands} {i : V} (h : M.strandSeq p = .black i)
    (n : ℕ) (f : MvPolynomial (Fin P.numStrands) S) :
    wordAction θ M (List.replicate n (.dot p)) f = X p ^ n * f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, wordAction_cons, LinearMap.comp_apply, ih,
      strandGenSeqEnd_replicate_dot, opAction_dot, h, dotOp_black]
    ring

/-- `a` dots on a black strand `p` and `b` dots on a black strand `q` multiply by
`X_p^a X_q^b`. -/
lemma wordAction_dotMonomial {p q : Fin P.numStrands} {i j : V} (hp : M.strandSeq p = .black i)
    (hq : M.strandSeq q = .black j) (a b : ℕ) (f : MvPolynomial (Fin P.numStrands) S) :
    wordAction θ M (List.replicate a (.dot p) ++ List.replicate b (.dot q)) f =
      X p ^ a * X q ^ b * f := by
  rw [wordAction_append, LinearMap.comp_apply, strandGenSeqEnd_replicate_dot,
    wordAction_replicate_dot θ M hq, wordAction_replicate_dot θ M hp, mul_assoc]

variable {M}

/-- A dot on a red strand acts by zero. -/
lemma opAction_dot_of_red {p : Fin P.numStrands} (h : (M.strandSeq p).color = .red) :
    opAction θ M (.dot p) = 0 := by
  rw [opAction_dot, StrandData.eq_red_redIndex _ h, dotOp_red]

/-- A crossing of two red strands acts by zero. -/
lemma opAction_cross_of_bothRed {k : Fin (P.numStrands - 1)} (h : M.BothRed k) :
    opAction θ M (.cross k) = 0 := by
  rw [opAction_cross, crossOp_eq_zero_of_color h.1 h.2]

end Words

/-! ## Crossings -/

section Crossings

variable {M : KLRWObject P} {k : Fin (P.numStrands - 1)}

/-- A double crossing. For two red strands both sides are zero. -/
lemma wordAction_cross_cross (f : MvPolynomial (Fin P.numStrands) S) :
    wordAction θ M [.cross k, .cross k] f =
      crossOp θ P (M.strandSeq (adjRight k)) (M.strandSeq (adjLeft k)) (adjLeft k) (adjRight k)
        (crossOp θ P (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) (adjLeft k) (adjRight k)
          f) := by
  by_cases h : M.BothRed k
  · rw [wordAction_pair, opAction_cross_of_bothRed θ h, crossOp_eq_zero_of_color h.1 h.2]
    simp only [LinearMap.zero_apply, map_zero]
  rw [wordAction_pair, StrandGenOp.apply_cross, opAction_cross, opAction_cross,
    strandSeq_afterCross_adjLeft h, strandSeq_afterCross_adjRight h]

/-- After a crossing, two operators need to agree only if the crossing is not red–red, since a
red–red crossing acts by zero. -/
lemma apply_opAction_cross_congr
    {F G : MvPolynomial (Fin P.numStrands) S →ₗ[S] MvPolynomial (Fin P.numStrands) S}
    (h : ¬ M.BothRed k → F = G) (f : MvPolynomial (Fin P.numStrands) S) :
    F (opAction θ M (.cross k) f) = G (opAction θ M (.cross k) f) := by
  by_cases hr : M.BothRed k
  · simp only [opAction_cross_of_bothRed θ hr, LinearMap.zero_apply, map_zero]
  · rw [h hr]

end Crossings

/-! ## Braids -/

section Braids

variable {M : KLRWObject P} {k : Fin (P.numStrands - 2)} {a b c : StrandData V numRed}

/-- The operator of the left crossing of a braid. -/
lemma opAction_braidCrossLeft (h : M.AtBraid k a b c) :
    opAction θ M (.cross (braidCrossLeft k)) = crossOp θ P a b (braidLeft k) (braidMid k) := by
  rw [opAction_cross, adjLeft_braidCrossLeft, adjRight_braidCrossLeft, h.1, h.2.1]

/-- The operator of the right crossing of a braid. -/
lemma opAction_braidCrossRight (h : M.AtBraid k a b c) :
    opAction θ M (.cross (braidCrossRight k)) = crossOp θ P b c (braidMid k) (braidRight k) := by
  rw [opAction_cross, adjLeft_braidCrossRight, adjRight_braidCrossRight, h.2.1, h.2.2]

/-- The operator of the braid word `[L, R, L]` of the strands `a`, `b`, `c`. If a crossing in
it is red–red, both sides are zero. -/
lemma wordAction_braid_left (h : M.AtBraid k a b c) (f : MvPolynomial (Fin P.numStrands) S) :
    wordAction θ M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] f =
      crossOp θ P b c (braidLeft k) (braidMid k) (crossOp θ P a c (braidMid k) (braidRight k)
        (crossOp θ P a b (braidLeft k) (braidMid k) f)) := by
  rw [wordAction_triple, ← opAction_braidCrossLeft θ h]
  refine apply_opAction_cross_congr θ (F := _ ∘ₗ _) (G := _ ∘ₗ _) (fun hab => ?_) f
  have h₁ := atBraid_afterCross_left h hab
  rw [← opAction_braidCrossRight θ h₁]
  exact LinearMap.ext <| apply_opAction_cross_congr θ fun hac =>
    opAction_braidCrossLeft θ (atBraid_afterCross_right h₁ hac)

/-- The operator of the braid word `[R, L, R]` of the strands `a`, `b`, `c`. -/
lemma wordAction_braid_right (h : M.AtBraid k a b c) (f : MvPolynomial (Fin P.numStrands) S) :
    wordAction θ M [.cross (braidCrossRight k), .cross (braidCrossLeft k),
        .cross (braidCrossRight k)] f =
      crossOp θ P a b (braidMid k) (braidRight k) (crossOp θ P a c (braidLeft k) (braidMid k)
        (crossOp θ P b c (braidMid k) (braidRight k) f)) := by
  rw [wordAction_triple, ← opAction_braidCrossRight θ h]
  refine apply_opAction_cross_congr θ (F := _ ∘ₗ _) (G := _ ∘ₗ _) (fun hbc => ?_) f
  have h₁ := atBraid_afterCross_right h hbc
  rw [← opAction_braidCrossLeft θ h₁]
  exact LinearMap.ext <| apply_opAction_cross_congr θ fun hac =>
    opAction_braidCrossRight θ (atBraid_afterCross_left h₁ hac)

end Braids

end KLRW
