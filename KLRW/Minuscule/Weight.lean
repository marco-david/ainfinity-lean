/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.Basic

/-! # The pairings of the strands and the weight of the structure

The pairings of all strands of a state with a simple coroot add up to the pairing with the weight of
the KLRW structure, which is the same for all states.

## Main statements

* `KLRW.KLRWObject.sum_content_apply`: the contents of the strands add up to the content of the
  structure.
* `KLRW.KLRWObject.sum_pairing`: the pairings of all strands add up to the pairing with the weight.
* `KLRW.KLRWObject.pairingBefore_add_pairing_of_last`: the same, split at the last strand.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}

omit [Fintype V] in
/-- A strand that is not black with the label `i` does not contribute the simple root of `i` to the
content. -/
lemma StrandData.content_apply_eq_zero_of_ne {numRed : ℕ} {i : V} {d : StrandData V numRed}
    (h : d ≠ .black i) : d.content Γ i = 0 := by
  cases d with
  | black j =>
    rw [StrandData.content_black, simpleRoot, BasisSpan.single_apply,
      ite_eq_right fun hj => h (congrArg _ hj.symm)]
  | red m => rfl

namespace KLRWObject

variable [DecidableRel Γ.Adj] {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-- The pairing of a strand is the label of its red strand minus the pairing with its content. -/
lemma pairing_eq_sum_sub_sum (d : StrandData V numRed) (j : V) :
    d.pairing P j = ∑ m, (if d = .red m then ((P.redStrands m j : ℕ) : ℤ) else 0) -
      ∑ i, Γ.cartanMatrix j i * (d.content Γ i : ℤ) := by
  cases d with
  | black i =>
    simp [StrandData.pairing, simpleRoot, BasisSpan.single_apply, Γ.isSymm_cartanMatrix.apply i j]
  | red m => simp

omit [DecidableRel Γ.Adj] in
/-- A sum over the strands of a function supported on the red strand `m` has one term. -/
lemma sum_ite_strandSeq_eq_red (M : KLRWObject P) (m : Fin numRed) (a : ℤ) :
    ∑ q, (if M.strandSeq q = .red m then a else 0) = a := by
  obtain ⟨p, hp⟩ := M.red_mem m
  rw [Finset.sum_eq_single p (fun q _ hq => ite_eq_right fun h =>
    hq (M.eq_of_strandSeq_eq_red h hp)) (by simp), ite_eq_left hp]

omit [DecidableRel Γ.Adj] in
/-- The coefficients of the contents of the strands add up to those of the content of the
structure. -/
lemma sum_content_apply (M : KLRWObject P) (i : V) :
    ∑ q, ((M.strandSeq q).content Γ i : ℤ) = P.blackStrands i := by
  rw [← M.content_eq, content, BasisSpan.sum_apply, Nat.cast_sum]

/-- The pairings of all strands of a state add up to the pairing with the weight of the
structure. -/
theorem sum_pairing (M : KLRWObject P) (j : V) :
    ∑ q, (M.strandSeq q).pairing P j = P.weight j := by
  simp only [pairing_eq_sum_sub_sum, Finset.sum_sub_distrib]
  rw [KLRWStructure.weight, weightOf_apply]
  refine congrArg₂ _ (Finset.sum_comm.trans ?_) (Finset.sum_comm.trans ?_)
  · simp only [sum_ite_strandSeq_eq_red]
  · simp only [← Finset.mul_sum, sum_content_apply]
    rfl

/-- The pairing at the last strand and the pairing of this strand add up to the pairing with the
weight of the structure. -/
lemma pairingBefore_add_pairing_of_last (M : KLRWObject P) {p : Fin P.numStrands}
    (hp : p.val + 1 = P.numStrands) (j : V) :
    M.pairingBefore p j + (M.strandSeq p).pairing P j = P.weight j := by
  have huniv : Finset.Iic p = Finset.univ :=
    Finset.eq_univ_of_forall fun q => Finset.mem_Iic.2 (Fin.le_def.2 (by omega))
  rw [← M.sum_pairing, ← huniv, ← Finset.Iio_insert, Finset.sum_insert (by simp), add_comm,
    pairingBefore]

/-- If the right strand of the crossing `k` is the last strand, the pairings at this strand and
of this strand add up to the pairing with the weight of the structure. -/
lemma pairingBefore_adjRight_add_pairing (M : KLRWObject P) {k : Fin (P.numStrands - 1)}
    (hk : k.val + 2 = P.numStrands) (j : V) :
    M.pairingBefore (adjRight k) j + (M.strandSeq (adjRight k)).pairing P j = P.weight j :=
  M.pairingBefore_add_pairing_of_last hk j

end KLRWObject

end KLRW
