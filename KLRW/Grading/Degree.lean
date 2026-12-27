/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.WeightedFreeAlgebra
public import KLRW.KLRWStrandGens

/-! # The `q`-degrees of the generators of the KLRW algebra

The KLRW algebra is graded by `ℤ` (the `q`-grading). This file defines the degree of every
generator of the free algebra `KLRWFreeAlg S P` and shows that every word of generators
(`strandGenSeq`) is homogeneous.

## Convention

This is the convention of the literature (for a simply laced Dynkin diagram `Γ`):

* a dot has degree `2`, on any strand;
* the crossing of the strands `a` (left) and `b` (right) has degree `crossDegree P a b`:
  for black strands labeled `i` and `j` it is `-(Γ.cartanMatrix i j)`, i.e. `-2` if `i = j`, `1`
  if `i` and `j` are adjacent and `0` otherwise; for a black strand labeled `i` and the red strand
  `m` (in either order) it is `⟨αᵢ^∨, λₘ⟩ = P.redStrands m i`; for two red strands it is `0`;
* an idempotent has degree `0`.

The base ring sits in degree `0`.

## Main definitions

* `KLRW.crossDegree P a b`: the degree of the crossing of the strands `a` and `b`.
* `KLRW.StrandGenOp.degree M op`, `KLRW.StrandGenerator.degree g`: the degree of a generator.
* `KLRW.strandGenSeqDegree M ops`: the degree of the word `strandGenSeq S M ops`.

## Main results

* `KLRW.strandGenSeq_mem_weightedHomogeneousSubmodule`: `strandGenSeq S M ops` is homogeneous of
  degree `strandGenSeqDegree M ops`.
-/

@[expose] public section

namespace KLRW

open FreeAlgebra

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {numRed : ℕ}

/-! ## The degree of a crossing -/

section CrossDegree

variable (P : KLRWStructure Γ numRed)

/-- The `q`-degree of the crossing of the strands `a` (left) and `b` (right): for black strands
labeled `i` and `j`, minus the Cartan matrix entry, i.e. `-2` if `i = j`, `1` if `i` and `j` are
adjacent and `0` otherwise; `⟨αᵢ^∨, λₘ⟩` for a black strand labeled `i` and the red strand `m`, in
either order; `0` for two red strands. -/
def crossDegree : StrandData V numRed → StrandData V numRed → ℤ
  | .black i, .black j => if i = j then -2 else if Γ.Adj i j then 1 else 0
  | .black i, .red m => P.redStrands m i
  | .red m, .black i => P.redStrands m i
  | .red _, .red _ => 0

/-- The degree of a crossing of two black strands is minus the Cartan matrix entry. -/
lemma crossDegree_black_black (i j : V) :
    crossDegree P (.black i) (.black j) = -Γ.cartanMatrix i j := by
  rw [SimpleGraph.cartanMatrix_apply]
  by_cases h : i = j
  · simp [crossDegree, h]
  · by_cases hA : Γ.Adj i j <;> simp [crossDegree, h, hA]

@[simp] lemma crossDegree_black_self (i : V) : crossDegree P (.black i) (.black i) = -2 := by
  simp [crossDegree]

@[simp] lemma crossDegree_black_black_of_adj {i j : V} (h : Γ.Adj i j) :
    crossDegree P (.black i) (.black j) = 1 := by
  simp [crossDegree, h.ne, h]

lemma crossDegree_black_black_of_not_adj {i j : V} (hij : i ≠ j) (h : ¬ Γ.Adj i j) :
    crossDegree P (.black i) (.black j) = 0 := by
  simp [crossDegree, hij, h]

@[simp] lemma crossDegree_black_red (i : V) (m : Fin numRed) :
    crossDegree P (.black i) (.red m) = P.redStrands m i := rfl

@[simp] lemma crossDegree_red_black (m : Fin numRed) (i : V) :
    crossDegree P (.red m) (.black i) = P.redStrands m i := rfl

@[simp] lemma crossDegree_red_red (m m' : Fin numRed) :
    crossDegree P (.red m) (.red m') = 0 := rfl

/-- The degree of a crossing does not depend on the order of the two strands. -/
lemma crossDegree_comm (a b : StrandData V numRed) : crossDegree P a b = crossDegree P b a := by
  cases a <;> cases b <;> simp only [crossDegree, eq_comm, Γ.adj_comm]

end CrossDegree

/-! ## The degree of a generator and of a word -/

variable [Fintype V] {P : KLRWStructure Γ numRed}

/-- The `q`-degree of the move `op` applied at the object `M`: `2` for a dot, the degree of the
crossing of the two strands for a crossing (`crossDegree`), and `0` for the identity. -/
def StrandGenOp.degree (M : KLRWObject P) : StrandGenOp P → ℤ
  | .dot _ => 2
  | .cross k => crossDegree P (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k))
  | .idem => 0

@[simp] lemma StrandGenOp.degree_dot (M : KLRWObject P) (p : Fin P.numStrands) :
    (StrandGenOp.dot p).degree M = 2 := rfl

@[simp] lemma StrandGenOp.degree_cross (M : KLRWObject P) (k : Fin (P.numStrands - 1)) :
    (StrandGenOp.cross k).degree M =
      crossDegree P (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) := rfl

@[simp] lemma StrandGenOp.degree_idem (M : KLRWObject P) :
    (StrandGenOp.idem : StrandGenOp P).degree M = 0 := rfl

/-- The `q`-degree of a generator of the KLRW algebra: the degree of its move at its domain. -/
def StrandGenerator.degree (g : StrandGenerator P) : ℤ :=
  g.op.degree g.domain

@[simp] lemma StrandGenerator.degree_mk (M : KLRWObject P) (op : StrandGenOp P) :
    (StrandGenerator.mk M op).degree = op.degree M := rfl

/-- The `q`-degree of the word `strandGenSeq S M ops`: the sum of the degrees of its moves, each
evaluated at the object where it is applied (the moves are applied right to left). -/
def strandGenSeqDegree (M : KLRWObject P) : List (StrandGenOp P) → ℤ
  | [] => 0
  | op :: ops => op.degree (strandGenSeqEnd M ops) + strandGenSeqDegree M ops

@[simp] lemma strandGenSeqDegree_nil (M : KLRWObject P) : strandGenSeqDegree M [] = 0 := rfl

@[simp] lemma strandGenSeqDegree_cons (M : KLRWObject P) (op : StrandGenOp P)
    (ops : List (StrandGenOp P)) :
    strandGenSeqDegree M (op :: ops) =
      op.degree (strandGenSeqEnd M ops) + strandGenSeqDegree M ops :=
  rfl

/-- The degree of `ops₁ ++ ops₂`: `ops₂` is applied first, from `M`, then `ops₁`. -/
lemma strandGenSeqDegree_append (M : KLRWObject P) (ops₁ ops₂ : List (StrandGenOp P)) :
    strandGenSeqDegree M (ops₁ ++ ops₂) =
      strandGenSeqDegree (strandGenSeqEnd M ops₂) ops₁ + strandGenSeqDegree M ops₂ := by
  induction ops₁ with
  | nil => simp
  | cons op ops ih =>
    rw [List.cons_append, strandGenSeqDegree_cons, strandGenSeqDegree_cons, ih,
      strandGenSeqEnd_append, add_assoc]

/-- `n` dots have degree `2 * n`, on any strands. -/
lemma strandGenSeqDegree_map_dot (M : KLRWObject P) (ds : List (Fin P.numStrands)) :
    strandGenSeqDegree M (ds.map .dot) = 2 * ds.length := by
  induction ds with
  | nil => rfl
  | cons p ds ih =>
    rw [List.map_cons, strandGenSeqDegree_cons, ih, StrandGenOp.degree_dot, List.length_cons]
    push_cast
    ring

/-- `n` dots on one strand have degree `2 * n`. -/
@[simp] lemma strandGenSeqDegree_replicate_dot (M : KLRWObject P) (p : Fin P.numStrands) (n : ℕ) :
    strandGenSeqDegree M (List.replicate n (.dot p)) = 2 * n := by
  rw [← List.map_replicate, strandGenSeqDegree_map_dot, List.length_replicate]

/-! ## Words are homogeneous -/

variable {S : Type*} [CommRing S]

/-- The word `strandGenSeq S M ops` is homogeneous of degree `strandGenSeqDegree M ops`. -/
theorem strandGenSeq_mem_weightedHomogeneousSubmodule (M : KLRWObject P)
    (ops : List (StrandGenOp P)) :
    strandGenSeq S M ops ∈
      weightedHomogeneousSubmodule S StrandGenerator.degree (strandGenSeqDegree M ops) := by
  induction ops with
  | nil => exact ι_mem_weightedHomogeneousSubmodule (StrandGenerator.mk M .idem)
  | cons op ops ih =>
    exact mul_mem_weightedHomogeneousSubmodule
      (ι_mem_weightedHomogeneousSubmodule (StrandGenerator.mk _ op)) ih

/-- `y_pⁿ` is homogeneous of degree `2 * n`. -/
lemma dotPow_mem_weightedHomogeneousSubmodule (M : KLRWObject P) (p : Fin P.numStrands) (n : ℕ) :
    dotPow S M p n ∈ weightedHomogeneousSubmodule S StrandGenerator.degree (2 * n : ℤ) :=
  mem_weightedHomogeneousSubmodule_of_eq
    (strandGenSeq_mem_weightedHomogeneousSubmodule M _) (strandGenSeqDegree_replicate_dot M p n)

/-- `y_p^a y_q^b` is homogeneous of degree `2 * (a + b)`. -/
lemma dotMonomial_mem_weightedHomogeneousSubmodule (M : KLRWObject P) (p : Fin P.numStrands)
    (a : ℕ) (q : Fin P.numStrands) (b : ℕ) :
    dotMonomial S M p a q b ∈
      weightedHomogeneousSubmodule S StrandGenerator.degree (2 * (a + b : ℕ) : ℤ) := by
  refine mem_weightedHomogeneousSubmodule_of_eq
    (strandGenSeq_mem_weightedHomogeneousSubmodule M _) ?_
  rw [strandGenSeqDegree_append, strandGenSeqDegree_replicate_dot,
    strandGenSeqDegree_replicate_dot]
  push_cast
  ring

end KLRW
