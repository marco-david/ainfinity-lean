/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.RawMatrix
public import KLRW.Straightening.Interpretation

/-! # The entries of a product of raw matrices

A raw matrix (`KLRW/Certificate/RawMatrix.lean`) is a list of components. This file computes the
interpretation of the entries of a product of raw matrices in the KLRW algebra: they are the
entries of the product of matrices. It is used for `d ≫ d = 0` of a raw certificate
(`KLRW/Certificate/Soundness.lean`) and for the checks of rigidity and of retracts
(`KLRW/Certificate/RawMatrixSoundness.lean`).

## Main statements

* `RawMatrix.interp_entry_mul_eq_sum`: **the entries of a product** of raw matrices.
* `RawMatrix.interp_entry_rowComp`: the same for a row of a composite.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

/-! ## Sums over the elements of a list with a given index -/

lemma sum_map_filter_cons_eq {α M : Type*} [AddCommMonoid M] {n : ℕ} (t : α → ℕ)
    (f : α → M) (y : α) (l : List α) (hy : t y < n) (b : Fin n) :
    (((y :: l).filter fun x => t x = b).map f).sum =
      (if (⟨t y, hy⟩ : Fin n) = b then f y else 0) +
        ((l.filter fun x => t x = b).map f).sum := by
  by_cases hb : t y = b <;> simp [hb, Fin.ext_iff]

/-- Splitting a sum over a list according to the value `t x < n` of each element, and summing
the pieces over `b : Fin n`, gives back the sum over the whole list. -/
lemma sum_fin_sum_map_filter {α M : Type*} [AddCommMonoid M] {n : ℕ} (t : α → ℕ)
    (f : α → M) {l : List α} (ht : ∀ x ∈ l, t x < n) :
    ∑ b : Fin n, ((l.filter fun x => t x = b).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [sum_map_filter_cons_eq t f y l (ht y List.mem_cons_self),
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, List.map_cons,
      ih fun x hx => ht x (List.mem_cons_of_mem y hx), List.sum_cons]

/-! ## The entries of raw matrices -/

section Entries

variable {S V : Type*} [DecidableEq V] [Fintype V] {numRed : ℕ} {Γ : SimpleGraph V}
variable [CommRing S] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- The value of an entry is the sum of the values of its components. -/
lemma RawMatrix.interp_entry (x : RawMatrix S V numRed) (a b : ℕ) :
    RawElt.interp θ P (x.entry a b) =
      (((x.filter fun u => u.src = a).filter fun u => u.tgt = b).map
        fun u => RawElt.interp θ P u.elt).sum := by
  rw [entry, RawElt.interp_flatMap, List.filter_filter]
  simp only [Bool.and_comm, Bool.decide_and]

/-- The entry from `a` to `c` of "first `x`, then `y`" as a sum over the components of `x`, if all
of them have the source `a`. -/
lemma RawMatrix.interp_entry_mul (y : RawMatrix S V numRed) {x : RawMatrix S V numRed} {a : ℕ}
    (hx : ∀ u ∈ x, u.src = a) (c : ℕ) : RawElt.interp θ P ((y.mul x).entry a c) =
      (x.map fun u => RawElt.interp θ P (y.entry u.tgt c) * RawElt.interp θ P u.elt).sum := by
  induction x with
  | nil => rfl
  | cons u x ih =>
    rw [List.map_cons, List.sum_cons, ← ih fun v hv => hx v (List.mem_cons_of_mem u hv),
      interp_entry θ P y, ← List.sum_map_mul_right, mul, List.flatMap_cons, entry,
      List.filter_append, List.flatMap_append, RawElt.interp_append]
    simp [RawElt.interp_flatMap, RawElt.interp_comp, List.filter_map, List.flatMap_map,
      Function.comp_def, entry, mul, hx u List.mem_cons_self]

/-- **The row of a composite.** The entry from `a` to `c` of "first `x`, then `y`" is the sum of the
products of the entries, if the targets of `x` are below `n`. -/
lemma RawMatrix.interp_entry_rowComp {x : RawMatrix S V numRed} {n : ℕ} (hx : ∀ u ∈ x, u.tgt < n)
    (y : RawMatrix S V numRed) (a c : ℕ) : RawElt.interp θ P ((x.rowComp y a).entry a c) =
      ∑ b : Fin n, RawElt.interp θ P (y.entry b c) * RawElt.interp θ P (x.entry a b) := by
  rw [rowComp, interp_entry_mul θ P y fun u hu => of_decide_eq_true (List.mem_filter.1 hu).2,
    ← sum_fin_sum_map_filter (·.tgt) _ fun u hu => hx u (List.mem_filter.1 hu).1]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [interp_entry θ P x, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun u hu =>
    by rw [of_decide_eq_true (List.mem_filter.1 hu).2])

/-- **The entries of a product.** The entry from `a` to `c` of "first `x`, then `y`" is the sum of
the products of the entries, if the targets of `x` are below `n`. -/
lemma RawMatrix.interp_entry_mul_eq_sum {x : RawMatrix S V numRed} {n : ℕ}
    (hx : ∀ u ∈ x, u.tgt < n) (y : RawMatrix S V numRed) (a c : ℕ) :
    RawElt.interp θ P ((y.mul x).entry a c) =
      ∑ b : Fin n, RawElt.interp θ P (y.entry b c) * RawElt.interp θ P (x.entry a b) := by
  rw [← entry_rowComp, interp_entry_rowComp θ P hx]

end Entries

end KLRW.Certificate
