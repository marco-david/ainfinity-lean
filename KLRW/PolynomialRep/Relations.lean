/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.PolynomialRep.CrossIdentities
public import KLRW.Straightening.WordRelations

/-! # The polynomial representation of the KLRW algebra

The KLRW algebra of `P` acts on `KLRWObject P → MvPolynomial (Fin P.numStrands) S`, one
polynomial ring for each object: a generator at the object `M` maps the `M`-component by the
operator of its move (`opAction`, `KLRW/PolynomialRep/Operator.lean`) to the component of the
object it ends at, and kills all other components. This file proves that these operators satisfy
the defining relations of the KLRW algebra, and so define an algebra homomorphism.

## Main definitions

* `KLRW.genAction θ g`: the action of the generator `g`.
* `KLRW.polyRepFree θ`: the action of the free algebra on the generators.
* `KLRW.polyRep θ`: the polynomial representation
  `KLRWAlg θ P →ₐ[S] Module.End S (KLRWObject P → MvPolynomial (Fin P.numStrands) S)`.

## Main statements

* `KLRW.polyRepFree_strandGenSeq`: a word acts by its operator `wordAction`, from the component
  of its start to the component of its end.
* `KLRW.polyRepFree_eq_of_implicitConRel`, `KLRW.polyRepFree_eq_of_explicitConRel`: the
  operators satisfy the defining relations of the KLRW algebra.
* `KLRW.polyRep_wordMorph`: the polynomial representation of a word.

## Implementation notes

Each relation between words is reduced to an equality of end objects (from
`KLRW/Straightening/WordRelations.lean`) and an identity between the operators of dots and
crossings (from `KLRW/PolynomialRep/CrossIdentities.lean`). When an operator is zero (a dot on a
red strand, a crossing of two red strands), the end object does not matter.
-/

@[expose] public section

namespace KLRW

open MvPolynomial FreeAlgebra

variable {V : Type*} [LinearOrder V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ} {S : Type*}
  [CommRing S] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}

/-! ## The action of the free algebra -/

section Free

/-- The action of a generator: the `g.domain`-component is mapped by `opAction` to the
`g.codomain`-component; all other components are killed. -/
noncomputable def genAction (g : StrandGenerator P) :
    Module.End S (KLRWObject P → MvPolynomial (Fin P.numStrands) S) :=
  LinearMap.single S _ g.codomain ∘ₗ opAction θ g.domain g.op ∘ₗ LinearMap.proj g.domain

lemma genAction_apply (g : StrandGenerator P)
    (v : KLRWObject P → MvPolynomial (Fin P.numStrands) S) :
    genAction θ g v = Pi.single g.codomain (opAction θ g.domain g.op (v g.domain)) :=
  rfl

/-- The action of the free algebra on the strand generators: each generator acts by
`genAction`. -/
noncomputable def polyRepFree :
    KLRWFreeAlg S P →ₐ[S] Module.End S (KLRWObject P → MvPolynomial (Fin P.numStrands) S) :=
  FreeAlgebra.lift S (genAction θ)

@[simp] lemma polyRepFree_ι (g : StrandGenerator P) : polyRepFree θ (ι S g) = genAction θ g :=
  FreeAlgebra.lift_ι_apply _ _

/-- A word acts by its operator `wordAction`, from the component of its start to the component
of its end. -/
theorem polyRepFree_strandGenSeq (M : KLRWObject P) (ops : List (StrandGenOp P))
    (v : KLRWObject P → MvPolynomial (Fin P.numStrands) S) :
    polyRepFree θ (strandGenSeq S M ops) v =
      Pi.single (strandGenSeqEnd M ops) (wordAction θ M ops (v M)) := by
  induction ops with
  | nil =>
    rw [show strandGenSeq S M [] = ι S ⟨M, .idem⟩ from rfl, polyRepFree_ι]
    rfl
  | cons op ops ih =>
    rw [strandGenSeq_cons, map_mul, Module.End.mul_apply, ih, polyRepFree_ι, genAction_apply,
      Pi.single_eq_same]
    rfl

end Free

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

/-! ## Strands after a crossing -/

section Strands

variable {M : KLRWObject P} {k : Fin (P.numStrands - 1)}

/-- After a crossing that is not red–red, the right strand is on the left. -/
lemma strandSeq_afterCross_adjLeft (h : ¬ M.BothRed k) :
    (M.afterCross k).strandSeq (adjLeft k) = M.strandSeq (adjRight k) := by
  rw [KLRWObject.afterCross_strandSeq_apply, ite_eq_right h, adjSwap_adjLeft]

/-- After a crossing that is not red–red, the left strand is on the right. -/
lemma strandSeq_afterCross_adjRight (h : ¬ M.BothRed k) :
    (M.afterCross k).strandSeq (adjRight k) = M.strandSeq (adjLeft k) := by
  rw [KLRWObject.afterCross_strandSeq_apply, ite_eq_right h, adjSwap_adjRight]

/-- A crossing does not move the other strands. -/
lemma strandSeq_afterCross_of_ne {p : Fin P.numStrands} (hl : p ≠ adjLeft k)
    (hr : p ≠ adjRight k) : (M.afterCross k).strandSeq p = M.strandSeq p := by
  rw [KLRWObject.afterCross_strandSeq_apply, adjSwap_apply_of_ne k hl hr, ite_self]

/-- Two strands crossing at `k` that are not both red, nor black with the same label, are
distinct. -/
lemma strandSeq_adjLeft_ne (h : ∀ i, ¬ M.SameBlack k i) (hr : ¬ M.BothRed k) :
    M.strandSeq (adjLeft k) ≠ M.strandSeq (adjRight k) := by
  intro e
  cases hd : M.strandSeq (adjLeft k) with
  | black i => exact h i ⟨hd, e ▸ hd⟩
  | red m => exact hr ⟨by rw [hd]; rfl, by rw [← e, hd]; rfl⟩

/-- A double crossing of two strands that are not both red. -/
lemma wordAction_cross_cross (h : ¬ M.BothRed k) (f : MvPolynomial (Fin P.numStrands) S) :
    wordAction θ M [.cross k, .cross k] f =
      crossOp θ P (M.strandSeq (adjRight k)) (M.strandSeq (adjLeft k)) (adjLeft k) (adjRight k)
        (crossOp θ P (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) (adjLeft k) (adjRight k)
          f) := by
  rw [wordAction_pair, StrandGenOp.apply_cross, opAction_cross, opAction_cross,
    strandSeq_afterCross_adjLeft h, strandSeq_afterCross_adjRight h]

end Strands

/-! ## Strands of a braid -/

section BraidStrands

variable {M : KLRWObject P} {k : Fin (P.numStrands - 2)} {a b c : StrandData V numRed}

/-- The left crossing of a braid of `a`, `b`, `c` is red–red iff `a` and `b` are red. -/
lemma bothRed_braidCrossLeft_iff (h : M.AtBraid k a b c) :
    M.BothRed (braidCrossLeft k) ↔ a.color = .red ∧ b.color = .red := by
  rw [KLRWObject.BothRed, adjLeft_braidCrossLeft, adjRight_braidCrossLeft, h.1, h.2.1]

/-- The right crossing of a braid of `a`, `b`, `c` is red–red iff `b` and `c` are red. -/
lemma bothRed_braidCrossRight_iff (h : M.AtBraid k a b c) :
    M.BothRed (braidCrossRight k) ↔ b.color = .red ∧ c.color = .red := by
  rw [KLRWObject.BothRed, adjLeft_braidCrossRight, adjRight_braidCrossRight, h.2.1, h.2.2]

/-- Crossing the left two strands of a braid. -/
lemma atBraid_afterCross_left (h : M.AtBraid k a b c) (hab : ¬ M.BothRed (braidCrossLeft k)) :
    (M.afterCross (braidCrossLeft k)).AtBraid k b a c := by
  simp only [KLRWObject.AtBraid, KLRWObject.afterCross_strandSeq_apply, ite_eq_right hab,
    adjSwap_braid_apply]
  exact ⟨h.2.1, h.1, h.2.2⟩

/-- Crossing the right two strands of a braid. -/
lemma atBraid_afterCross_right (h : M.AtBraid k a b c) (hbc : ¬ M.BothRed (braidCrossRight k)) :
    (M.afterCross (braidCrossRight k)).AtBraid k a c b := by
  simp only [KLRWObject.AtBraid, KLRWObject.afterCross_strandSeq_apply, ite_eq_right hbc,
    adjSwap_braid_apply]
  exact ⟨h.1, h.2.2, h.2.1⟩

/-- The operator of the braid word `[L, R, L]` of the strands `a`, `b`, `c`. If a crossing in
it is red–red, both sides are zero. -/
lemma wordAction_braid_left (h : M.AtBraid k a b c) (f : MvPolynomial (Fin P.numStrands) S) :
    wordAction θ M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] f =
      crossOp θ P b c (braidLeft k) (braidMid k) (crossOp θ P a c (braidMid k) (braidRight k)
        (crossOp θ P a b (braidLeft k) (braidMid k) f)) := by
  simp only [wordAction_triple, StrandGenOp.apply_cross, opAction_cross, adjLeft_braidCrossLeft,
    adjRight_braidCrossLeft, adjLeft_braidCrossRight, adjRight_braidCrossRight, h.1, h.2.1]
  by_cases hab : M.BothRed (braidCrossLeft k)
  · rw [bothRed_braidCrossLeft_iff h] at hab
    simp only [crossOp_eq_zero_of_color hab.1 hab.2, LinearMap.zero_apply, map_zero]
  have h₁ := atBraid_afterCross_left h hab
  rw [h₁.2.1, h₁.2.2]
  by_cases hac : (M.afterCross (braidCrossLeft k)).BothRed (braidCrossRight k)
  · rw [bothRed_braidCrossRight_iff h₁] at hac
    simp only [crossOp_eq_zero_of_color hac.1 hac.2, LinearMap.zero_apply, map_zero]
  have h₂ := atBraid_afterCross_right h₁ hac
  rw [h₂.1, h₂.2.1]

/-- The operator of the braid word `[R, L, R]` of the strands `a`, `b`, `c`. -/
lemma wordAction_braid_right (h : M.AtBraid k a b c) (f : MvPolynomial (Fin P.numStrands) S) :
    wordAction θ M [.cross (braidCrossRight k), .cross (braidCrossLeft k),
        .cross (braidCrossRight k)] f =
      crossOp θ P a b (braidMid k) (braidRight k) (crossOp θ P a c (braidLeft k) (braidMid k)
        (crossOp θ P b c (braidMid k) (braidRight k) f)) := by
  simp only [wordAction_triple, StrandGenOp.apply_cross, opAction_cross, adjLeft_braidCrossLeft,
    adjRight_braidCrossLeft, adjLeft_braidCrossRight, adjRight_braidCrossRight, h.2.1, h.2.2]
  by_cases hbc : M.BothRed (braidCrossRight k)
  · rw [bothRed_braidCrossRight_iff h] at hbc
    simp only [crossOp_eq_zero_of_color hbc.1 hbc.2, LinearMap.zero_apply, map_zero]
  have h₁ := atBraid_afterCross_right h hbc
  rw [h₁.1, h₁.2.1]
  by_cases hac : (M.afterCross (braidCrossRight k)).BothRed (braidCrossLeft k)
  · rw [bothRed_braidCrossLeft_iff h₁] at hac
    simp only [crossOp_eq_zero_of_color hac.1 hac.2, LinearMap.zero_apply, map_zero]
  have h₂ := atBraid_afterCross_left h₁ hac
  rw [h₂.2.1, h₂.2.2]

end BraidStrands

/-! ## The relations without parameters -/

section Implicit

variable {M : KLRWObject P}

/-- A dot on a red strand acts by zero (`dot_on_red`). -/
lemma polyRepFree_dot_on_red {p : Fin P.numStrands} (h : (M.strandSeq p).color = .red) :
    polyRepFree θ (strandGenSeq S M [.dot p]) = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [polyRepFree_strandGenSeq, wordAction_singleton, opAction_dot_of_red θ h,
    LinearMap.zero_apply, Pi.single_zero, LinearMap.zero_apply]

/-- A crossing of two red strands acts by zero (`cross_two_red`). -/
lemma polyRepFree_cross_two_red {k : Fin (P.numStrands - 1)} (h : M.BothRed k) :
    polyRepFree θ (strandGenSeq S M [.cross k]) = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [polyRepFree_strandGenSeq, wordAction_singleton, opAction_cross_of_bothRed θ h,
    LinearMap.zero_apply, Pi.single_zero, LinearMap.zero_apply]

/-- A composite of generators with mismatched objects acts by zero (`bad_comp`). -/
lemma polyRepFree_bad_comp {f g : StrandGenerator P} (h : f.codomain ≠ g.domain) :
    polyRepFree θ (ι S g * ι S f) = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [map_mul, Module.End.mul_apply, polyRepFree_ι, polyRepFree_ι, genAction_apply,
    genAction_apply, Pi.single_eq_of_ne h.symm, map_zero, Pi.single_zero, LinearMap.zero_apply]

/-- Idempotents are left identities (`idem_left`). -/
lemma polyRepFree_idem_left {f : StrandGenerator P} (h : f.codomain = M) :
    polyRepFree θ (ι S ⟨M, .idem⟩ * ι S f) = polyRepFree θ (ι S f) := by
  refine LinearMap.ext fun v => ?_
  subst h
  rw [map_mul, Module.End.mul_apply, polyRepFree_ι, polyRepFree_ι, genAction_apply,
    genAction_apply θ f, Pi.single_eq_same]
  rfl

/-- Idempotents are right identities (`idem_right`). -/
lemma polyRepFree_idem_right {f : StrandGenerator P} (h : f.domain = M) :
    polyRepFree θ (ι S f * ι S ⟨M, .idem⟩) = polyRepFree θ (ι S f) := by
  refine LinearMap.ext fun v => ?_
  subst h
  simp [genAction_apply]

/-- The idempotents sum to the identity (`id_sum`). -/
lemma polyRepFree_id_sum :
    polyRepFree θ (∑ M : KLRWObject P, ι S ⟨M, .idem⟩) = 1 := by
  refine LinearMap.ext fun v => ?_
  simp only [map_sum, polyRepFree_ι, LinearMap.sum_apply, genAction_apply,
    StrandGenerator.codomain_mk, StrandGenOp.apply_idem, opAction_idem, LinearMap.id_apply,
    Finset.univ_sum_single, Module.End.one_apply]

/-- The positions of two distant crossings are distinct. -/
lemma adj_positions_ne_of_far {n : ℕ} {k l : Fin (n - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    adjLeft k ≠ adjLeft l ∧ adjLeft k ≠ adjRight l ∧ adjRight k ≠ adjLeft l ∧
      adjRight k ≠ adjRight l := by
  simp only [ne_eq, Fin.ext_iff, val_adjLeft, val_adjRight]
  omega

/-- Distant crossings commute (`cross_cross_comm`). -/
lemma polyRepFree_cross_cross_comm {k l : Fin (P.numStrands - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    polyRepFree θ (strandGenSeq S M [.cross l, .cross k]) =
      polyRepFree θ (strandGenSeq S M [.cross k, .cross l]) := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := adj_positions_ne_of_far h
  obtain ⟨h₁', h₂', h₃', h₄'⟩ := adj_positions_ne_of_far h.symm
  simp only [polyRepFree_strandGenSeq, strandGenSeqEnd_cons, strandGenSeqEnd_nil,
    StrandGenOp.apply_cross, wordAction_pair, opAction_cross, strandSeq_afterCross_of_ne h₁' h₂',
    strandSeq_afterCross_of_ne h₃' h₄', strandSeq_afterCross_of_ne h₁ h₂,
    strandSeq_afterCross_of_ne h₃ h₄, KLRWObject.afterCross_comm M h,
    crossOp_comm (adjLeft_ne_adjRight l) (adjLeft_ne_adjRight k) h₁ h₂ h₃ h₄]

/-- Dots commute (`dot_dot_comm`). -/
lemma polyRepFree_dot_dot_comm (p q : Fin P.numStrands) :
    polyRepFree θ (strandGenSeq S M [.dot q, .dot p]) =
      polyRepFree θ (strandGenSeq S M [.dot p, .dot q]) := by
  refine LinearMap.ext fun v => ?_
  simp only [polyRepFree_strandGenSeq, strandGenSeqEnd_cons, strandGenSeqEnd_nil,
    StrandGenOp.apply_dot, wordAction_pair, opAction_dot, dotOp_comm]

/-- A dot commutes with a crossing of two other strands (`cross_dot_far_comm`). -/
lemma polyRepFree_cross_dot_far_comm {k : Fin (P.numStrands - 1)} {p : Fin P.numStrands}
    (hl : p ≠ adjLeft k) (hr : p ≠ adjRight k) :
    polyRepFree θ (strandGenSeq S M [.dot p, .cross k]) =
      polyRepFree θ (strandGenSeq S M [.cross k, .dot p]) := by
  refine LinearMap.ext fun v => ?_
  simp only [polyRepFree_strandGenSeq, strandGenSeqEnd_cons, strandGenSeqEnd_nil,
    StrandGenOp.apply_dot, StrandGenOp.apply_cross, wordAction_pair, opAction_dot, opAction_cross,
    strandSeq_afterCross_of_ne hl hr, crossOp_dotOp_of_ne _ hl hr]

/-- Unless the strands are black with the same label, a dot slides from the right to the left
strand (`dot_slide_left`). -/
lemma polyRepFree_dot_slide_left {k : Fin (P.numStrands - 1)} (h : ∀ i, ¬ M.SameBlack k i) :
    polyRepFree θ (strandGenSeq S M [.dot (adjLeft k), .cross k]) =
      polyRepFree θ (strandGenSeq S M [.cross k, .dot (adjRight k)]) := by
  refine LinearMap.ext fun v => ?_
  simp only [polyRepFree_strandGenSeq, strandGenSeqEnd_cons, strandGenSeqEnd_nil,
    StrandGenOp.apply_dot, StrandGenOp.apply_cross, wordAction_pair]
  by_cases hr : M.BothRed k
  · simp only [opAction_cross_of_bothRed θ hr, LinearMap.zero_apply, map_zero]
  rw [opAction_dot, opAction_dot, opAction_cross, strandSeq_afterCross_adjLeft hr,
    dotOp_crossOp_left (strandSeq_adjLeft_ne h hr)]

/-- Unless the strands are black with the same label, a dot slides from the left to the right
strand (`dot_slide_right`). -/
lemma polyRepFree_dot_slide_right {k : Fin (P.numStrands - 1)} (h : ∀ i, ¬ M.SameBlack k i) :
    polyRepFree θ (strandGenSeq S M [.dot (adjRight k), .cross k]) =
      polyRepFree θ (strandGenSeq S M [.cross k, .dot (adjLeft k)]) := by
  refine LinearMap.ext fun v => ?_
  simp only [polyRepFree_strandGenSeq, strandGenSeqEnd_cons, strandGenSeqEnd_nil,
    StrandGenOp.apply_dot, StrandGenOp.apply_cross, wordAction_pair]
  by_cases hr : M.BothRed k
  · simp only [opAction_cross_of_bothRed θ hr, LinearMap.zero_apply, map_zero]
  rw [opAction_dot, opAction_dot, opAction_cross, strandSeq_afterCross_adjRight hr,
    dotOp_crossOp_right (strandSeq_adjLeft_ne h hr)]

/-- A crossing whose left strand is black is not red–red. -/
lemma not_bothRed_of_atCross_black_left {k : Fin (P.numStrands - 1)} {i : V}
    {d : StrandData V numRed} (h : M.AtCross k (.black i) d) : ¬ M.BothRed k := fun hr => by
  simpa [h.1] using hr.1

/-- A bigon of black strands with distinct, non-adjacent labels (`bigon_far`). -/
lemma polyRepFree_bigon_far {k : Fin (P.numStrands - 1)} {i j : V}
    (h : M.AtCross k (.black i) (.black j)) (hij : i ≠ j) (hadj : ¬ Γ.Adj i j) :
    polyRepFree θ (strandGenSeq S M [.cross k, .cross k]) =
      polyRepFree θ (strandGenSeq S M []) := by
  refine LinearMap.ext fun v => ?_
  rw [polyRepFree_strandGenSeq, polyRepFree_strandGenSeq,
    wordAction_cross_cross θ (not_bothRed_of_atCross_black_left h), h.1, h.2,
    crossOp_crossOp_of_ne (by simpa using hij), crossFactor_mul_crossFactor_black_black_of_not_adj
      hadj, one_mul]
  simp

/-- The positions of a braid are distinct. -/
lemma braid_positions_ne {n : ℕ} (k : Fin (n - 2)) :
    braidLeft k ≠ braidMid k ∧ braidLeft k ≠ braidRight k ∧ braidMid k ≠ braidRight k := by
  simp [Fin.ext_iff]

/-- The end of the braid word `[L, R, L]`. -/
lemma strandGenSeqEnd_braid_left (k : Fin (P.numStrands - 2)) :
    strandGenSeqEnd M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] =
      ((M.afterCross (braidCrossLeft k)).afterCross (braidCrossRight k)).afterCross
        (braidCrossLeft k) :=
  rfl

/-- The braid word `[R, L, R]` ends where `[L, R, L]` ends. -/
lemma strandGenSeqEnd_braid_right (k : Fin (P.numStrands - 2)) :
    strandGenSeqEnd M [.cross (braidCrossRight k), .cross (braidCrossLeft k),
        .cross (braidCrossRight k)] =
      ((M.afterCross (braidCrossLeft k)).afterCross (braidCrossRight k)).afterCross
        (braidCrossLeft k) :=
  (M.afterCross_braid k).symm

/-- The braid relation without correction term (`braid`). -/
lemma polyRepFree_braid {k : Fin (P.numStrands - 2)} (h : ¬ M.BraidHasCorrection k) :
    polyRepFree θ (strandGenSeq S M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)]) =
      polyRepFree θ (strandGenSeq S M [.cross (braidCrossRight k), .cross (braidCrossLeft k),
        .cross (braidCrossRight k)]) := by
  refine LinearMap.ext fun v => ?_
  have hM : M.AtBraid k _ _ _ := ⟨rfl, rfl, rfl⟩
  obtain ⟨hpq, hpr, hqr⟩ := braid_positions_ne k
  rw [polyRepFree_strandGenSeq, polyRepFree_strandGenSeq, strandGenSeqEnd_braid_left,
    strandGenSeqEnd_braid_right, wordAction_braid_left θ hM, wordAction_braid_right θ hM,
    crossOp_braid hpq hpr hqr (fun i j ha hb hc hadj => h (.inl ⟨i, j, hadj, ha, hb, hc⟩))
      (fun i m ha hb hc => h (.inr ⟨m, i, ha, hb, hc⟩))]

end Implicit

/-! ## The relations with parameters -/

section Explicit

variable {M : KLRWObject P}

/-- Crossing twice returns to the start. -/
@[simp] lemma strandGenSeqEnd_cross_cross (k : Fin (P.numStrands - 1)) :
    strandGenSeqEnd M [.cross k, .cross k] = M :=
  M.afterCross_afterCross k

/-- A bigon of black strands with the same label is zero (`bigon_same`). -/
lemma polyRepFree_bigon_same {k : Fin (P.numStrands - 1)} {i : V} (h : M.SameBlack k i) :
    polyRepFree θ (strandGenSeq S M [.cross k, .cross k]) = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [polyRepFree_strandGenSeq, wordAction_cross_cross θ (not_bothRed_of_atCross_black_left h),
    h.1, h.2, crossOp_crossOp_black_self, Pi.single_zero, LinearMap.zero_apply]

/-- A bigon of black strands with adjacent labels (`bigon_adjacent`). -/
lemma polyRepFree_bigon_adjacent {k : Fin (P.numStrands - 1)} {i j : V} (hij : Γ.Adj i j)
    (h : M.AtCross k (.black i) (.black j)) :
    polyRepFree θ (strandGenSeq S M [.cross k, .cross k]) =
      polyRepFree θ (θ.t ⟨(i, j), hij⟩ • strandGenSeq S M [.dot (adjLeft k)] +
        θ.t ⟨(j, i), hij.symm⟩ • strandGenSeq S M [.dot (adjRight k)]) := by
  refine LinearMap.ext fun v => ?_
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, polyRepFree_strandGenSeq,
    strandGenSeqEnd_cons, strandGenSeqEnd_nil, StrandGenOp.apply_dot, StrandGenOp.apply_cross,
    KLRWObject.afterCross_afterCross, wordAction_singleton, opAction_dot,
    wordAction_cross_cross θ (not_bothRed_of_atCross_black_left h), h.1, h.2, dotOp_black,
    crossOp_crossOp_of_ne (show StrandData.black i ≠ .black j by simpa using hij.ne),
    crossFactor_mul_crossFactor_black_black_of_adj hij, ← Pi.single_smul', ← Pi.single_add]
  congr 1
  simp only [smul_eq_C_mul]
  ring

/-- A bigon of a red strand (left) and a black strand (`bigon_red_left`). -/
lemma polyRepFree_bigon_red_left {k : Fin (P.numStrands - 1)} {m : Fin numRed} {i : V}
    (h : M.AtCross k (.red m) (.black i)) :
    polyRepFree θ (strandGenSeq S M [.cross k, .cross k]) =
      polyRepFree θ (θ.u i ^ P.redStrands m i • dotPow S M (adjRight k) (P.redStrands m i)) := by
  refine LinearMap.ext fun v => ?_
  have hr : ¬ M.BothRed k := fun hr => by simpa [h.2] using hr.2
  rw [map_smul, LinearMap.smul_apply, dotPow, polyRepFree_strandGenSeq, polyRepFree_strandGenSeq,
    strandGenSeqEnd_replicate_dot, wordAction_replicate_dot θ M h.2,
    wordAction_cross_cross θ hr, h.1, h.2, crossOp_crossOp_of_ne (by simp),
    crossFactor_mul_crossFactor_red_black, ← Pi.single_smul', smul_eq_C_mul, ← mul_assoc,
    map_pow, strandGenSeqEnd_cross_cross]

/-- A bigon of a black strand and a red strand (right) (`bigon_red_right`). -/
lemma polyRepFree_bigon_red_right {k : Fin (P.numStrands - 1)} {m : Fin numRed} {i : V}
    (h : M.AtCross k (.black i) (.red m)) :
    polyRepFree θ (strandGenSeq S M [.cross k, .cross k]) =
      polyRepFree θ (θ.u i ^ P.redStrands m i • dotPow S M (adjLeft k) (P.redStrands m i)) := by
  refine LinearMap.ext fun v => ?_
  rw [map_smul, LinearMap.smul_apply, dotPow, polyRepFree_strandGenSeq, polyRepFree_strandGenSeq,
    strandGenSeqEnd_replicate_dot, wordAction_replicate_dot θ M h.1,
    wordAction_cross_cross θ (not_bothRed_of_atCross_black_left h), h.1, h.2,
    crossOp_crossOp_of_ne (by simp), crossFactor_mul_crossFactor_black_red, ← Pi.single_smul',
    smul_eq_C_mul, ← mul_assoc, map_pow, strandGenSeqEnd_cross_cross]

/-- For two black strands with the same label `i`, `[y_left, ψ] - [ψ, y_right]` acts by `r_i`
(`dot_cross_left`). -/
lemma polyRepFree_dot_cross_left {k : Fin (P.numStrands - 1)} {i : V} (h : M.SameBlack k i) :
    polyRepFree θ (strandGenSeq S M [.dot (adjLeft k), .cross k] -
        strandGenSeq S M [.cross k, .dot (adjRight k)]) =
      polyRepFree θ (θ.r i • strandGenSeq S M []) := by
  refine LinearMap.ext fun v => ?_
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, polyRepFree_strandGenSeq,
    strandGenSeqEnd_cons, strandGenSeqEnd_nil, StrandGenOp.apply_dot, StrandGenOp.apply_cross,
    wordAction_pair, wordAction_nil, LinearMap.id_apply, M.afterCross_of_sameBlack h, opAction_dot,
    opAction_cross, h.1, h.2, dotOp_black, ← Pi.single_sub, ← Pi.single_smul',
    X_mul_crossOp_sub_crossOp_X_mul i (adjLeft_ne_adjRight k)]

/-- For two black strands with the same label `i`, `[ψ, y_left] - [y_right, ψ]` acts by `r_i`
(`dot_cross_right`). -/
lemma polyRepFree_dot_cross_right {k : Fin (P.numStrands - 1)} {i : V} (h : M.SameBlack k i) :
    polyRepFree θ (strandGenSeq S M [.cross k, .dot (adjLeft k)] -
        strandGenSeq S M [.dot (adjRight k), .cross k]) =
      polyRepFree θ (θ.r i • strandGenSeq S M []) := by
  refine LinearMap.ext fun v => ?_
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, polyRepFree_strandGenSeq,
    strandGenSeqEnd_cons, strandGenSeqEnd_nil, StrandGenOp.apply_dot, StrandGenOp.apply_cross,
    wordAction_pair, wordAction_nil, LinearMap.id_apply, M.afterCross_of_sameBlack h, opAction_dot,
    opAction_cross, h.1, h.2, dotOp_black, ← Pi.single_sub, ← Pi.single_smul',
    crossOp_X_mul_sub_X_mul_crossOp i (adjLeft_ne_adjRight k)]

/-- The braid of black strands `i`, `j`, `i` with adjacent labels (`braid_adjacent`). -/
lemma polyRepFree_braid_adjacent {k : Fin (P.numStrands - 2)} {i j : V}
    (h : M.BraidAdjacent k i j) :
    polyRepFree θ (strandGenSeq S M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
          .cross (braidCrossLeft k)] -
        strandGenSeq S M [.cross (braidCrossRight k), .cross (braidCrossLeft k),
          .cross (braidCrossRight k)]) =
      polyRepFree θ ((θ.r i * θ.t ⟨(i, j), h.1⟩) • strandGenSeq S M []) := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨hpq, hpr, hqr⟩ := braid_positions_ne k
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, polyRepFree_strandGenSeq,
    polyRepFree_strandGenSeq, polyRepFree_strandGenSeq, strandGenSeqEnd_braid_left,
    strandGenSeqEnd_braid_right, M.afterCross_braid_eq_self h.2, ← Pi.single_sub,
    wordAction_braid_left θ h.2, wordAction_braid_right θ h.2,
    crossOp_braid_sub_of_outer_eq hpq hpr hqr i (by simpa using h.1.ne),
    braid_defect_black_of_adj hpq hpr hqr h.1, strandGenSeqEnd_nil, wordAction_nil,
    LinearMap.id_apply, ← Pi.single_smul', smul_eq_C_mul, smul_eq_C_mul, C_mul, mul_assoc]

/-- The braid of black strands `i` around a red strand (`braid_red`). -/
lemma polyRepFree_braid_red {k : Fin (P.numStrands - 2)} {m : Fin numRed} {i : V}
    (h : M.BraidRed k m i) :
    polyRepFree θ (strandGenSeq S M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
          .cross (braidCrossLeft k)] -
        strandGenSeq S M [.cross (braidCrossRight k), .cross (braidCrossLeft k),
          .cross (braidCrossRight k)]) =
      polyRepFree θ ((θ.r i * θ.u i ^ P.redStrands m i) •
        ∑ a ∈ Finset.range (P.redStrands m i),
          dotMonomial S M (braidLeft k) a (braidRight k) (P.redStrands m i - 1 - a)) := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨hpq, hpr, hqr⟩ := braid_positions_ne k
  rw [map_sub, LinearMap.sub_apply, polyRepFree_strandGenSeq, polyRepFree_strandGenSeq,
    strandGenSeqEnd_braid_left, strandGenSeqEnd_braid_right, M.afterCross_braid_eq_self h,
    ← Pi.single_sub, wordAction_braid_left θ h, wordAction_braid_right θ h,
    crossOp_braid_sub_of_outer_eq hpq hpr hqr i (by simp), braid_defect_red _ hpr]
  simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, dotMonomial,
    polyRepFree_strandGenSeq, strandGenSeqEnd_append, strandGenSeqEnd_replicate_dot,
    wordAction_dotMonomial θ M h.1 h.2.2]
  simp only [← LinearMap.single_apply S, ← map_sum, ← map_smul]
  congr 1
  simp only [← Finset.sum_mul, smul_eq_C_mul, C_mul, map_pow]
  ring

end Explicit

/-! ## The polynomial representation -/

section Descent

/-- The action of the free algebra satisfies the relations without parameters. -/
theorem polyRepFree_eq_of_implicitConRel {x y : KLRWFreeAlg S P}
    (h : KLRWImplicitConRel x y) : polyRepFree θ x = polyRepFree θ y := by
  cases h with
  | dot_on_red M p hp => rw [polyRepFree_dot_on_red θ hp, map_zero]
  | cross_two_red M k hk => rw [polyRepFree_cross_two_red θ hk, map_zero]
  | bad_comp f g h => rw [polyRepFree_bad_comp θ h, map_zero]
  | idem_left M f h => exact polyRepFree_idem_left θ h
  | idem_right M f h => exact polyRepFree_idem_right θ h
  | id_sum => rw [polyRepFree_id_sum, map_one]
  | cross_cross_comm M k l h => exact polyRepFree_cross_cross_comm θ h
  | dot_dot_comm M p q => exact polyRepFree_dot_dot_comm θ p q
  | cross_dot_far_comm M k p hl hr => exact polyRepFree_cross_dot_far_comm θ hl hr
  | dot_slide_left M k h => exact polyRepFree_dot_slide_left θ h
  | dot_slide_right M k h => exact polyRepFree_dot_slide_right θ h
  | bigon_far M k i j h hij hadj => exact polyRepFree_bigon_far θ h hij hadj
  | braid M k h => exact polyRepFree_braid θ h

/-- The action of the free algebra satisfies the relations with parameters. -/
theorem polyRepFree_eq_of_explicitConRel {x y : KLRWFreeAlg S P}
    (h : KLRWExplicitConRel θ x y) : polyRepFree θ x = polyRepFree θ y := by
  cases h with
  | bigon_same M k i h => rw [polyRepFree_bigon_same θ h, map_zero]
  | bigon_adjacent M k i j hij h => exact polyRepFree_bigon_adjacent θ hij h
  | bigon_red_left M k m i h => exact polyRepFree_bigon_red_left θ h
  | bigon_red_right M k m i h => exact polyRepFree_bigon_red_right θ h
  | braid_adjacent M k i j h => exact polyRepFree_braid_adjacent θ h
  | braid_red M k m i h => exact polyRepFree_braid_red θ h
  | dot_cross_left M k i h => exact polyRepFree_dot_cross_left θ h
  | dot_cross_right M k i h => exact polyRepFree_dot_cross_right θ h

/-- The KLRW relations hold in the action of the free algebra. -/
theorem klrwRel_le_ker_polyRepFree :
    klrwRel θ P ≤ RingCon.ker (polyRepFree θ (P := P)).toRingHom :=
  RingCon.ringConGen_le.2 fun _ _ h => (RingCon.ker_apply _).2 <|
    h.elim (polyRepFree_eq_of_implicitConRel θ) (polyRepFree_eq_of_explicitConRel θ)

/-- The polynomial representation of the KLRW algebra. -/
noncomputable def polyRep :
    KLRWAlg θ P →ₐ[S] Module.End S (KLRWObject P → MvPolynomial (Fin P.numStrands) S) :=
  (klrwRel θ P).liftₐ (polyRepFree θ) (klrwRel_le_ker_polyRepFree θ)

@[simp] lemma polyRep_mk' (x : KLRWFreeAlg S P) :
    polyRep θ ((klrwRel θ P).mk' x) = polyRepFree θ x :=
  rfl

/-- A word acts by its operator `wordAction`, from the component of its start to the component
of its end. -/
theorem polyRep_wordMorph (M : KLRWObject P) (ops : List (StrandGenOp P))
    (v : KLRWObject P → MvPolynomial (Fin P.numStrands) S) :
    polyRep θ (wordMorph θ M ops) v =
      Pi.single (strandGenSeqEnd M ops) (wordAction θ M ops (v M)) :=
  polyRepFree_strandGenSeq θ M ops v

end Descent

end KLRW
