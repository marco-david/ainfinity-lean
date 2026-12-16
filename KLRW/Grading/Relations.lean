/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Grading.Degree
public import KLRW.Straightening.WordRelations

/-! # The defining relations of the KLRW algebra are homogeneous

For the `q`-degrees of `KLRW/Grading/Degree.lean` (a dot has degree `2`, a crossing the degree
`crossDegree` of the two strands it crosses), every defining relation `x ~ y` of the KLRW algebra
(`KLRWImplicitConRel`, `KLRWExplicitConRel θ`) relates homogeneous elements `x` and `y` of the
same degree, with one exception that does not matter: if `x` is zero in the KLRW algebra, the
degrees may differ. This is the hypothesis under which the quotient of the free algebra by the
relations inherits the grading.

## The exception

The braid relation without correction term (`KLRWImplicitConRel.braid`) holds for every braid
whose strands are not black `i`, black `j`, black `i` with `i` and `j` adjacent, or black `i`, red,
black `i`. For a braid red `m`, black `i`, red `m'`, the two sides have degrees
`2 ⟨αᵢ^∨, λₘ⟩` and `2 ⟨αᵢ^∨, λₘ'⟩`, which differ in general: a crossing of two red strands does
not move the strands, so in the two words the black strand meets different red strands. Both sides
are zero in the algebra, since their middle crossing is a crossing of two red strands
(`KLRWImplicitConRel.cross_two_red`). In every other case the two sides of the braid relation
have the same degree (`strandGenSeqDegree_braid`).

## Main results

* `KLRWImplicitConRel.exists_mem_weightedHomogeneousSubmodule`,
  `KLRWExplicitConRel.exists_mem_weightedHomogeneousSubmodule`: the two sides of a relation are
  homogeneous, of the same degree or with the left side zero in the KLRW algebra.
* `klrwRel_exists_mem_weightedHomogeneousSubmodule`: the same for the relations generating
  `klrwRel θ P`.
-/

@[expose] public section

namespace KLRW

open FreeAlgebra

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {numRed : ℕ} {P : KLRWStructure Γ numRed} {S : Type*} [CommRing S]

/-! ## The degree of a crossing after another crossing -/

section Crossings

variable (M : KLRWObject P)

/-- Crossing again at `k` crosses the same two strands, in the other order. -/
@[simp] lemma StrandGenOp.degree_cross_afterCross_self (k : Fin (P.numStrands - 1)) :
    (StrandGenOp.cross k).degree (M.afterCross k) = (StrandGenOp.cross k).degree M := by
  simp only [StrandGenOp.degree_cross, KLRWObject.afterCross_strandSeq_apply, adjSwap_adjLeft,
    adjSwap_adjRight]
  split_ifs
  · rfl
  · exact crossDegree_comm _ _ _

/-- A crossing does not change the strands of a distant crossing. -/
lemma StrandGenOp.degree_cross_afterCross_of_far {k l : Fin (P.numStrands - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    (StrandGenOp.cross l).degree (M.afterCross k) = (StrandGenOp.cross l).degree M := by
  simp only [StrandGenOp.degree_cross, KLRWObject.afterCross_strandSeq_apply,
    adjSwap_adjLeft_of_far h.symm, adjSwap_adjRight_of_far h.symm, ite_self]

omit [DecidableRel Γ.Adj] in
/-- If the left strand of a braid is black, then the middle crossing of the word
`[ψ_k, ψ_{k+1}, ψ_k]` is not a crossing of two red strands. -/
lemma KLRWObject.not_bothRed_afterCross_braidCrossLeft {k : Fin (P.numStrands - 2)} {i : V}
    (h : M.strandSeq (braidLeft k) = .black i) :
    ¬ (M.afterCross (braidCrossLeft k)).BothRed (braidCrossRight k) := by
  simp [KLRWObject.BothRed, KLRWObject.afterCross_strandSeq_apply, adjSwap_braid_apply, h]

end Crossings

/-! ## The degrees of the two sides of each relation -/

section Degrees

variable (M : KLRWObject P)

/-- Crossing twice at `k` has twice the degree of the crossing. -/
lemma strandGenSeqDegree_bigon (k : Fin (P.numStrands - 1)) :
    strandGenSeqDegree M [.cross k, .cross k] = 2 * (StrandGenOp.cross k).degree M := by
  simp only [strandGenSeqDegree_cons, strandGenSeqDegree_nil, strandGenSeqEnd_cons,
    strandGenSeqEnd_nil, StrandGenOp.apply_cross, StrandGenOp.degree_cross_afterCross_self]
  ring

/-- The bigon of black strands with distinct, non-adjacent labels has degree `0`. -/
lemma strandGenSeqDegree_bigon_far {k : Fin (P.numStrands - 1)} {i j : V}
    (h : M.AtCross k (.black i) (.black j)) (hij : i ≠ j) (hadj : ¬ Γ.Adj i j) :
    strandGenSeqDegree M [.cross k, .cross k] = 0 := by
  rw [strandGenSeqDegree_bigon, StrandGenOp.degree_cross, h.1, h.2,
    crossDegree_black_black_of_not_adj P hij hadj, mul_zero]

/-- The bigon of black strands with adjacent labels has degree `2`. -/
lemma strandGenSeqDegree_bigon_adjacent {k : Fin (P.numStrands - 1)} {i j : V}
    (h : M.AtCross k (.black i) (.black j)) (hij : Γ.Adj i j) :
    strandGenSeqDegree M [.cross k, .cross k] = 2 := by
  rw [strandGenSeqDegree_bigon, StrandGenOp.degree_cross, h.1, h.2,
    crossDegree_black_black_of_adj P hij, mul_one]

/-- The bigon of the red strand `m` (left) and a black strand `i` has degree `2 ⟨αᵢ^∨, λₘ⟩`. -/
lemma strandGenSeqDegree_bigon_red_left {k : Fin (P.numStrands - 1)} {m : Fin numRed} {i : V}
    (h : M.AtCross k (.red m) (.black i)) :
    strandGenSeqDegree M [.cross k, .cross k] = 2 * (P.redStrands m i : ℤ) := by
  rw [strandGenSeqDegree_bigon, StrandGenOp.degree_cross, h.1, h.2, crossDegree_red_black]

/-- The bigon of a black strand `i` and the red strand `m` (right) has degree `2 ⟨αᵢ^∨, λₘ⟩`. -/
lemma strandGenSeqDegree_bigon_red_right {k : Fin (P.numStrands - 1)} {m : Fin numRed} {i : V}
    (h : M.AtCross k (.black i) (.red m)) :
    strandGenSeqDegree M [.cross k, .cross k] = 2 * (P.redStrands m i : ℤ) := by
  rw [strandGenSeqDegree_bigon, StrandGenOp.degree_cross, h.1, h.2, crossDegree_black_red]

/-- Distant crossings commute, and so do their degrees. -/
lemma strandGenSeqDegree_cross_cross_comm {k l : Fin (P.numStrands - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    strandGenSeqDegree M [.cross l, .cross k] = strandGenSeqDegree M [.cross k, .cross l] := by
  simp only [strandGenSeqDegree_cons, strandGenSeqDegree_nil, strandGenSeqEnd_cons,
    strandGenSeqEnd_nil, StrandGenOp.apply_cross,
    StrandGenOp.degree_cross_afterCross_of_far M h,
    StrandGenOp.degree_cross_afterCross_of_far M h.symm]
  ring

/-- A dot does not move the strands, so a dot before or after a crossing gives the same degree,
whatever strands the dots are on. -/
lemma strandGenSeqDegree_dot_cross (p q : Fin P.numStrands) (k : Fin (P.numStrands - 1)) :
    strandGenSeqDegree M [.dot p, .cross k] = strandGenSeqDegree M [.cross k, .dot q] := by
  simp only [strandGenSeqDegree_cons, strandGenSeqDegree_nil, strandGenSeqEnd_cons,
    strandGenSeqEnd_nil, StrandGenOp.apply_dot, StrandGenOp.degree_dot]
  ring

/-- A dot and a crossing of two black strands with the same label have degree `0`. -/
lemma strandGenSeqDegree_dot_cross_of_sameBlack (p : Fin P.numStrands)
    {k : Fin (P.numStrands - 1)} {i : V} (h : M.SameBlack k i) :
    strandGenSeqDegree M [.dot p, .cross k] = 0 := by
  simp only [strandGenSeqDegree_cons, strandGenSeqDegree_nil, strandGenSeqEnd_cons,
    strandGenSeqEnd_nil, StrandGenOp.apply_cross, StrandGenOp.degree_dot,
    StrandGenOp.degree_cross, h.1, h.2, crossDegree_black_self]
  norm_num

/-- The two sides of a braid relation have the same degree, unless the middle crossing of the
word `[ψ_k, ψ_{k+1}, ψ_k]` is a crossing of two red strands. -/
lemma strandGenSeqDegree_braid {k : Fin (P.numStrands - 2)}
    (h : ¬ (M.afterCross (braidCrossLeft k)).BothRed (braidCrossRight k)) :
    strandGenSeqDegree M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] =
      strandGenSeqDegree M [.cross (braidCrossRight k), .cross (braidCrossLeft k),
        .cross (braidCrossRight k)] := by
  simp only [strandGenSeqDegree_cons, strandGenSeqDegree_nil, strandGenSeqEnd_cons,
    strandGenSeqEnd_nil, StrandGenOp.apply_cross, StrandGenOp.degree_cross,
    KLRWObject.afterCross_strandSeq_apply, KLRWObject.BothRed, adjLeft_braidCrossLeft,
    adjRight_braidCrossLeft, adjLeft_braidCrossRight, adjRight_braidCrossRight,
    adjSwap_braid_apply] at h ⊢
  rcases ha : M.strandSeq (braidLeft k) with i | m <;>
  rcases hb : M.strandSeq (braidMid k) with j | m' <;>
  rcases hc : M.strandSeq (braidRight k) with l | m'' <;>
  simp only [ha, hb, hc, StrandData.color_black, StrandData.color_red, reduceCtorEq, and_self,
    and_true, and_false, ↓reduceIte, not_false_eq_true, not_true_eq_false, crossDegree_black_red,
    crossDegree_red_black, crossDegree_red_red, add_zero, zero_add] at h ⊢ <;> ring

/-- The word `[ψ_k, ψ_{k+1}, ψ_k]` of a braid whose outer strands are black. -/
lemma strandGenSeqDegree_braid_of_black {k : Fin (P.numStrands - 2)} {i j : V}
    {d : StrandData V numRed} (h : M.AtBraid k (.black i) d (.black j)) :
    strandGenSeqDegree M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] =
      crossDegree P (.black i) d + crossDegree P (.black i) (.black j) +
        crossDegree P d (.black j) := by
  simp only [strandGenSeqDegree_cons, strandGenSeqDegree_nil, strandGenSeqEnd_cons,
    strandGenSeqEnd_nil, StrandGenOp.apply_cross, StrandGenOp.degree_cross,
    KLRWObject.afterCross_strandSeq_apply, KLRWObject.BothRed, adjLeft_braidCrossLeft,
    adjRight_braidCrossLeft, adjLeft_braidCrossRight, adjRight_braidCrossRight,
    adjSwap_braid_apply, h.1, h.2.1, h.2.2, StrandData.color_black, reduceCtorEq, false_and,
    and_false, ite_false]
  ring

/-- The braid of black strands `i`, `j`, `i` with `i` and `j` adjacent has degree `0`. -/
lemma strandGenSeqDegree_braid_adjacent {k : Fin (P.numStrands - 2)} {i j : V}
    (h : M.BraidAdjacent k i j) :
    strandGenSeqDegree M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
      .cross (braidCrossLeft k)] = 0 := by
  rw [strandGenSeqDegree_braid_of_black M h.2, crossDegree_black_black_of_adj P h.1,
    crossDegree_black_self, crossDegree_black_black_of_adj P h.1.symm]
  norm_num

/-- The braid of black strands `i` around the red strand `m` has degree `2 ⟨αᵢ^∨, λₘ⟩ - 2`. -/
lemma strandGenSeqDegree_braid_red {k : Fin (P.numStrands - 2)} {m : Fin numRed} {i : V}
    (h : M.BraidRed k m i) :
    strandGenSeqDegree M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
      .cross (braidCrossLeft k)] = 2 * (P.redStrands m i : ℤ) - 2 := by
  rw [strandGenSeqDegree_braid_of_black M h, crossDegree_black_red, crossDegree_black_self,
    crossDegree_red_black]
  ring

end Degrees

/-! ## The braid relation between red strands -/

omit [DecidableRel Γ.Adj] in
/-- If the middle crossing of the word `[ψ_k, ψ_{k+1}, ψ_k]` is a crossing of two red strands,
the word is zero in the KLRW algebra. -/
lemma wordMorph_braid_eq_zero (θ : KLRWParams S Γ) {M : KLRWObject P}
    {k : Fin (P.numStrands - 2)}
    (h : (M.afterCross (braidCrossLeft k)).BothRed (braidCrossRight k)) :
    wordMorph θ M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
      .cross (braidCrossLeft k)] = 0 :=
  wordMorph_append_append_eq_zero θ M [.cross (braidCrossLeft k)] [.cross (braidCrossRight k)]
    [.cross (braidCrossLeft k)] (wordMorph_cross_two_red θ h)

/-! ## The relations are homogeneous -/

section Homogeneous

variable (θ : KLRWParams S Γ)

/-- Homogeneous elements of the same degree satisfy the hypothesis of the grading. -/
lemma exists_mem_weightedHomogeneousSubmodule_of_mem {x y : KLRWFreeAlg S P} {d : ℤ}
    (hx : x ∈ weightedHomogeneousSubmodule S StrandGenerator.degree d)
    (hy : y ∈ weightedHomogeneousSubmodule S StrandGenerator.degree d) :
    ∃ m n, x ∈ weightedHomogeneousSubmodule S StrandGenerator.degree m ∧
      y ∈ weightedHomogeneousSubmodule S StrandGenerator.degree n ∧
      (m = n ∨ (klrwRel θ P).mk' x = 0) :=
  ⟨d, d, hx, hy, .inl rfl⟩

/-- A homogeneous element and `0` satisfy the hypothesis of the grading. -/
lemma exists_mem_weightedHomogeneousSubmodule_zero {x : KLRWFreeAlg S P} {d : ℤ}
    (hx : x ∈ weightedHomogeneousSubmodule S StrandGenerator.degree d) :
    ∃ m n, x ∈ weightedHomogeneousSubmodule S StrandGenerator.degree m ∧
      (0 : KLRWFreeAlg S P) ∈ weightedHomogeneousSubmodule S StrandGenerator.degree n ∧
      (m = n ∨ (klrwRel θ P).mk' x = 0) :=
  exists_mem_weightedHomogeneousSubmodule_of_mem θ hx (zero_mem _)

/-- Two words of the same degree satisfy the hypothesis of the grading. -/
lemma exists_mem_weightedHomogeneousSubmodule_strandGenSeq (M : KLRWObject P)
    {ops ops' : List (StrandGenOp P)} (h : strandGenSeqDegree M ops = strandGenSeqDegree M ops') :
    ∃ m n, strandGenSeq S M ops ∈ weightedHomogeneousSubmodule S StrandGenerator.degree m ∧
      strandGenSeq S M ops' ∈ weightedHomogeneousSubmodule S StrandGenerator.degree n ∧
      (m = n ∨ (klrwRel θ P).mk' (strandGenSeq S M ops) = 0) :=
  exists_mem_weightedHomogeneousSubmodule_of_mem θ
    (strandGenSeq_mem_weightedHomogeneousSubmodule M ops)
    (h ▸ strandGenSeq_mem_weightedHomogeneousSubmodule M ops')

/-- The two sides of the braid relation without correction term satisfy the hypothesis of the
grading: they have the same degree, or the left side is zero. -/
lemma exists_mem_weightedHomogeneousSubmodule_braid (M : KLRWObject P)
    (k : Fin (P.numStrands - 2)) :
    ∃ m n, strandGenSeq S M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] ∈ weightedHomogeneousSubmodule S StrandGenerator.degree m ∧
      strandGenSeq S M [.cross (braidCrossRight k), .cross (braidCrossLeft k),
        .cross (braidCrossRight k)] ∈ weightedHomogeneousSubmodule S StrandGenerator.degree n ∧
      (m = n ∨ (klrwRel θ P).mk' (strandGenSeq S M [.cross (braidCrossLeft k),
        .cross (braidCrossRight k), .cross (braidCrossLeft k)]) = 0) := by
  by_cases h : (M.afterCross (braidCrossLeft k)).BothRed (braidCrossRight k)
  · exact ⟨_, _, strandGenSeq_mem_weightedHomogeneousSubmodule M _,
      strandGenSeq_mem_weightedHomogeneousSubmodule M _, .inr (wordMorph_braid_eq_zero θ h)⟩
  · exact exists_mem_weightedHomogeneousSubmodule_strandGenSeq θ M (strandGenSeqDegree_braid M h)

/-- A single dot has degree `2`. -/
lemma strandGenSeq_dot_mem_weightedHomogeneousSubmodule (M : KLRWObject P) (p : Fin P.numStrands) :
    strandGenSeq S M [.dot p] ∈ weightedHomogeneousSubmodule S StrandGenerator.degree 2 :=
  strandGenSeq_mem_weightedHomogeneousSubmodule M [.dot p]

/-- The sum `Σ_{a < n} y_p^a y_q^(n-1-a)` (the defect of the braid relation around a red strand)
is homogeneous of degree `2 n - 2`. For `n = 0` it is the empty sum. -/
lemma sum_dotMonomial_mem_weightedHomogeneousSubmodule (M : KLRWObject P)
    (p q : Fin P.numStrands) (n : ℕ) :
    ∑ a ∈ Finset.range n, dotMonomial S M p a q (n - 1 - a) ∈
      weightedHomogeneousSubmodule S StrandGenerator.degree (2 * (n : ℤ) - 2) := by
  refine Submodule.sum_mem _ fun a ha => mem_weightedHomogeneousSubmodule_of_eq
    (dotMonomial_mem_weightedHomogeneousSubmodule M p a q _) ?_
  have := Finset.mem_range.mp ha
  omega

/-- The difference of the two sides of a braid relation whose middle crossing is not a crossing of
two red strands is homogeneous. -/
lemma braid_sub_mem_weightedHomogeneousSubmodule (M : KLRWObject P) {k : Fin (P.numStrands - 2)}
    (h : ¬ (M.afterCross (braidCrossLeft k)).BothRed (braidCrossRight k)) :
    strandGenSeq S M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] -
      strandGenSeq S M [.cross (braidCrossRight k), .cross (braidCrossLeft k),
        .cross (braidCrossRight k)] ∈
      weightedHomogeneousSubmodule S StrandGenerator.degree
        (strandGenSeqDegree M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
          .cross (braidCrossLeft k)]) :=
  sub_mem (strandGenSeq_mem_weightedHomogeneousSubmodule M _)
    (mem_weightedHomogeneousSubmodule_of_eq (strandGenSeq_mem_weightedHomogeneousSubmodule M _)
      (strandGenSeqDegree_braid M h).symm)

/-- A dot after a crossing of two black strands with the same label has degree `0`. -/
lemma strandGenSeq_dot_cross_mem_of_sameBlack (M : KLRWObject P) (p : Fin P.numStrands)
    {k : Fin (P.numStrands - 1)} {i : V} (h : M.SameBlack k i) :
    strandGenSeq S M [.dot p, .cross k] ∈ weightedHomogeneousSubmodule S StrandGenerator.degree 0 :=
  mem_weightedHomogeneousSubmodule_of_eq (strandGenSeq_mem_weightedHomogeneousSubmodule M _)
    (strandGenSeqDegree_dot_cross_of_sameBlack M p h)

/-- A dot before a crossing of two black strands with the same label has degree `0`. -/
lemma strandGenSeq_cross_dot_mem_of_sameBlack (M : KLRWObject P) (q : Fin P.numStrands)
    {k : Fin (P.numStrands - 1)} {i : V} (h : M.SameBlack k i) :
    strandGenSeq S M [.cross k, .dot q] ∈ weightedHomogeneousSubmodule S StrandGenerator.degree 0 :=
  mem_weightedHomogeneousSubmodule_of_eq (strandGenSeq_mem_weightedHomogeneousSubmodule M _)
    ((strandGenSeqDegree_dot_cross M q q k).symm.trans
      (strandGenSeqDegree_dot_cross_of_sameBlack M q h))

/-- The two sides of a relation of `KLRWImplicitConRel` are homogeneous, of the same degree or
with the left side zero in the KLRW algebra. -/
theorem KLRWImplicitConRel.exists_mem_weightedHomogeneousSubmodule {x y : KLRWFreeAlg S P}
    (h : KLRWImplicitConRel x y) :
    ∃ m n, x ∈ weightedHomogeneousSubmodule S StrandGenerator.degree m ∧
      y ∈ weightedHomogeneousSubmodule S StrandGenerator.degree n ∧
      (m = n ∨ (klrwRel θ P).mk' x = 0) := by
  cases h with
  | dot_on_red M p _ | cross_two_red M p _ =>
    exact exists_mem_weightedHomogeneousSubmodule_zero θ
      (strandGenSeq_mem_weightedHomogeneousSubmodule M _)
  | bad_comp f g _ =>
    exact exists_mem_weightedHomogeneousSubmodule_zero θ (mul_mem_weightedHomogeneousSubmodule
      (ι_mem_weightedHomogeneousSubmodule g) (ι_mem_weightedHomogeneousSubmodule f))
  | idem_left M f _ =>
    exact exists_mem_weightedHomogeneousSubmodule_of_mem θ (mem_weightedHomogeneousSubmodule_of_eq
      (mul_mem_weightedHomogeneousSubmodule (ι_mem_weightedHomogeneousSubmodule _)
        (ι_mem_weightedHomogeneousSubmodule f)) (zero_add _)) (ι_mem_weightedHomogeneousSubmodule f)
  | idem_right M f _ =>
    exact exists_mem_weightedHomogeneousSubmodule_of_mem θ (mem_weightedHomogeneousSubmodule_of_eq
      (mul_mem_weightedHomogeneousSubmodule (ι_mem_weightedHomogeneousSubmodule f)
        (ι_mem_weightedHomogeneousSubmodule _)) (add_zero _)) (ι_mem_weightedHomogeneousSubmodule f)
  | id_sum =>
    exact exists_mem_weightedHomogeneousSubmodule_of_mem θ
      (Submodule.sum_mem _ fun M _ => mem_weightedHomogeneousSubmodule_of_eq
        (ι_mem_weightedHomogeneousSubmodule (StrandGenerator.mk M .idem))
        (StrandGenOp.degree_idem M)) one_mem_weightedHomogeneousSubmodule
  | cross_cross_comm M k l h =>
    exact exists_mem_weightedHomogeneousSubmodule_strandGenSeq θ M
      (strandGenSeqDegree_cross_cross_comm M h)
  | dot_dot_comm M p q =>
    exact exists_mem_weightedHomogeneousSubmodule_strandGenSeq θ M (by simp)
  | cross_dot_far_comm M k p _ _ | dot_slide_left M k _ | dot_slide_right M k _ =>
    exact exists_mem_weightedHomogeneousSubmodule_strandGenSeq θ M
      (strandGenSeqDegree_dot_cross M _ _ k)
  | bigon_far M k i j h hij hadj =>
    exact exists_mem_weightedHomogeneousSubmodule_strandGenSeq θ M
      (strandGenSeqDegree_bigon_far M h hij hadj)
  | braid M k _ => exact exists_mem_weightedHomogeneousSubmodule_braid θ M k

/-- The two sides of a relation of `KLRWExplicitConRel θ` are homogeneous, of the same degree or
with the left side zero in the KLRW algebra. -/
theorem KLRWExplicitConRel.exists_mem_weightedHomogeneousSubmodule {x y : KLRWFreeAlg S P}
    (h : KLRWExplicitConRel θ x y) :
    ∃ m n, x ∈ weightedHomogeneousSubmodule S StrandGenerator.degree m ∧
      y ∈ weightedHomogeneousSubmodule S StrandGenerator.degree n ∧
      (m = n ∨ (klrwRel θ P).mk' x = 0) := by
  cases h with
  | bigon_same M k i _ =>
    exact exists_mem_weightedHomogeneousSubmodule_zero θ
      (strandGenSeq_mem_weightedHomogeneousSubmodule M _)
  | bigon_adjacent M k i j hij h =>
    exact exists_mem_weightedHomogeneousSubmodule_of_mem θ (mem_weightedHomogeneousSubmodule_of_eq
      (strandGenSeq_mem_weightedHomogeneousSubmodule M _)
        (strandGenSeqDegree_bigon_adjacent M h hij))
      (add_mem (Submodule.smul_mem _ _ (strandGenSeq_dot_mem_weightedHomogeneousSubmodule M _))
        (Submodule.smul_mem _ _ (strandGenSeq_dot_mem_weightedHomogeneousSubmodule M _)))
  | bigon_red_left M k m i h =>
    exact exists_mem_weightedHomogeneousSubmodule_of_mem θ (mem_weightedHomogeneousSubmodule_of_eq
      (strandGenSeq_mem_weightedHomogeneousSubmodule M _) (strandGenSeqDegree_bigon_red_left M h))
      (Submodule.smul_mem _ _ (dotPow_mem_weightedHomogeneousSubmodule M _ _))
  | bigon_red_right M k m i h =>
    exact exists_mem_weightedHomogeneousSubmodule_of_mem θ (mem_weightedHomogeneousSubmodule_of_eq
      (strandGenSeq_mem_weightedHomogeneousSubmodule M _) (strandGenSeqDegree_bigon_red_right M h))
      (Submodule.smul_mem _ _ (dotPow_mem_weightedHomogeneousSubmodule M _ _))
  | braid_adjacent M k i j h =>
    exact exists_mem_weightedHomogeneousSubmodule_of_mem θ (mem_weightedHomogeneousSubmodule_of_eq
      (braid_sub_mem_weightedHomogeneousSubmodule M
        (M.not_bothRed_afterCross_braidCrossLeft h.2.1)) (strandGenSeqDegree_braid_adjacent M h))
      (Submodule.smul_mem _ _ (strandGenSeq_mem_weightedHomogeneousSubmodule M []))
  | braid_red M k m i h =>
    exact exists_mem_weightedHomogeneousSubmodule_of_mem θ (mem_weightedHomogeneousSubmodule_of_eq
      (braid_sub_mem_weightedHomogeneousSubmodule M (M.not_bothRed_afterCross_braidCrossLeft h.1))
      (strandGenSeqDegree_braid_red M h))
      (Submodule.smul_mem _ _ (sum_dotMonomial_mem_weightedHomogeneousSubmodule M _ _ _))
  | dot_cross_left M k i h =>
    exact exists_mem_weightedHomogeneousSubmodule_of_mem θ
      (sub_mem (strandGenSeq_dot_cross_mem_of_sameBlack M _ h)
        (strandGenSeq_cross_dot_mem_of_sameBlack M _ h))
      (Submodule.smul_mem _ _ (strandGenSeq_mem_weightedHomogeneousSubmodule M []))
  | dot_cross_right M k i h =>
    exact exists_mem_weightedHomogeneousSubmodule_of_mem θ
      (sub_mem (strandGenSeq_cross_dot_mem_of_sameBlack M _ h)
        (strandGenSeq_dot_cross_mem_of_sameBlack M _ h))
      (Submodule.smul_mem _ _ (strandGenSeq_mem_weightedHomogeneousSubmodule M []))

/-- The two sides of a relation generating `klrwRel θ P` are homogeneous, of the same degree or
with the left side zero in the KLRW algebra: the hypothesis under which the KLRW algebra inherits
the grading of the free algebra. -/
theorem klrwRel_exists_mem_weightedHomogeneousSubmodule {x y : KLRWFreeAlg S P}
    (h : KLRWImplicitConRel x y ∨ KLRWExplicitConRel θ x y) :
    ∃ m n, x ∈ weightedHomogeneousSubmodule S StrandGenerator.degree m ∧
      y ∈ weightedHomogeneousSubmodule S StrandGenerator.degree n ∧
      (m = n ∨ (klrwRel θ P).mk' x = 0) :=
  h.elim (KLRWImplicitConRel.exists_mem_weightedHomogeneousSubmodule θ)
    (KLRWExplicitConRel.exists_mem_weightedHomogeneousSubmodule θ)

end Homogeneous

end KLRW
