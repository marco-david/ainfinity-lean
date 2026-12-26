/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.WordRelations

/-! # Normal words

The basis theorem for the KLRW algebra says that the elements $y^a ψ_v e_X$ form a basis of
$A e_X$, where $v$ runs over one reduced word for each permutation of the strands that does not
cross two red strands, and $a$ over the exponents of the dots on the black strands. This file
fixes the reduced words.

A crossing word is a list `v : List (Fin (n - 1))` of positions of crossings. As for
`strandGenSeq`, it is read from right to left: the last crossing of the list is applied first.

## Main definitions

* `KLRW.cycleWord j m`: the word `[j, j + 1, …, m - 1]`. It moves the strand at position `m`
  to position `j`, across the strands at the positions `j, …, m - 1`, each of which moves one
  step to the right.
* `KLRW.IsNormalWord m v`: `v` is a normal word on the first `m` strands. A normal word on the
  first `m + 1` strands is a normal word on the first `m` strands, followed by a cycle word that
  moves the strand at position `m` to a position `j ≤ m`. So a normal word on `m` strands is
  given by its code `(j₁, …, j_{m-1})` with `j_i ≤ i`, and there are `m!` of them: one for each
  permutation of the first `m` strands, the code being the Lehmer code of the permutation.
* `KLRW.dotsWord a`: the word of dots with `a p` dots on the strand at position `p`.
* `KLRW.normalMorph θ X a v`: the element $y^a ψ_v e_X$ of the KLRW algebra.
* `KLRW.KLRWObject.IsCrossable X v`: the word `v`, applied to `X`, never crosses two red strands.
* `KLRW.normalIndexSet X Y`: the pairs `(a, v)` that index the basis of the morphisms from `X`
  to `Y`.

## Implementation notes

The normal words are chosen so that left multiplication by a crossing is easy to describe: for
a normal word `cycleWord j m ++ v` and a crossing `ψ_k`, either `k + 1 < j` and `ψ_k` commutes
with the cycle word, or `k + 1 = j` and `ψ_k` extends it, or `k = j` and `ψ_k` meets its own
square, or `j < k` and one braid relation moves `ψ_k` through the cycle word, where it becomes
`ψ_{k-1}`. This is the induction that proves that the normal words span.
-/

@[expose] public section

namespace KLRW

/-- The word `[j, j + 1, …, m - 1]`, read from right to left: the strand at position `m` moves
left to position `j`, crossing the strands at the positions `m - 1, …, j` in turn. It is empty if
`m ≤ j`. Positions that do not exist are left out. -/
def cycleWord {n : ℕ} (j m : ℕ) : List (Fin (n - 1)) :=
  (List.finRange (n - 1)).filter fun k => j ≤ k.val ∧ k.val < m

lemma mem_cycleWord {n : ℕ} {j m : ℕ} {k : Fin (n - 1)} :
    k ∈ cycleWord j m ↔ j ≤ k.val ∧ k.val < m := by
  simp [cycleWord]

/-- The letters of a cycle word are letters of every cycle word that contains its range. -/
lemma mem_cycleWord_of_le {n a b j m : ℕ} {l : Fin (n - 1)} (hl : l ∈ cycleWord a b)
    (hj : j ≤ a) (hm : b ≤ m) : l ∈ cycleWord j m := by
  rw [mem_cycleWord] at hl ⊢
  omega

/-- If the letters of `cycleWord j m ++ w` are in `K`, then so are those of `cycleWord a b ++ w`
for a smaller range. -/
lemma forall_mem_cycleWord_append_of_le {n a b j m : ℕ} {w : List (Fin (n - 1))}
    {K : Set (Fin (n - 1))} (hK : ∀ l ∈ cycleWord j m ++ w, l ∈ K) (hj : j ≤ a) (hm : b ≤ m) :
    ∀ l ∈ cycleWord a b ++ w, l ∈ K := fun l hl =>
  hK l ((List.mem_append.mp hl).elim
    (fun h => List.mem_append_left _ (mem_cycleWord_of_le h hj hm)) (List.mem_append_right _))

lemma cycleWord_eq_nil_of_le {n : ℕ} {j m : ℕ} (h : m ≤ j) :
    (cycleWord j m : List (Fin (n - 1))) = [] :=
  List.filter_eq_nil_iff.mpr fun k _ => by
    simp only [decide_eq_true_eq, not_and, not_lt]
    omega

@[simp] lemma cycleWord_self {n : ℕ} (m : ℕ) : (cycleWord m m : List (Fin (n - 1))) = [] :=
  cycleWord_eq_nil_of_le le_rfl

/-- A cycle word is strictly increasing. -/
lemma pairwise_lt_cycleWord {n : ℕ} (j m : ℕ) :
    (cycleWord j m : List (Fin (n - 1))).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange _).filter _

/-- Two cycle words that meet concatenate to a cycle word. -/
lemma cycleWord_append {n : ℕ} {j a m : ℕ} (hja : j ≤ a) (ham : a ≤ m) :
    (cycleWord j a ++ cycleWord a m : List (Fin (n - 1))) = cycleWord j m := by
  refine List.Pairwise.eq_of_mem_iff ?_ (pairwise_lt_cycleWord j m) fun k => ?_
  · refine List.pairwise_append.mpr ⟨pairwise_lt_cycleWord _ _, pairwise_lt_cycleWord _ _, ?_⟩
    intro x hx y hy
    rw [mem_cycleWord] at hx hy
    exact Fin.lt_def.mpr (by omega)
  · simp only [List.mem_append, mem_cycleWord]
    omega

/-- A nonempty cycle word starts with the crossing at its first position. -/
lemma cycleWord_eq_cons {n m : ℕ} {k : Fin (n - 1)} (hk : k.val < m) :
    cycleWord k.val m = k :: cycleWord (k.val + 1) m := by
  refine List.Pairwise.eq_of_mem_iff (pairwise_lt_cycleWord _ _) ?_ fun l => ?_
  · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, pairwise_lt_cycleWord _ _⟩
    rw [mem_cycleWord] at hx
    exact Fin.lt_def.mpr (by omega)
  · simp only [List.mem_cons, mem_cycleWord, Fin.ext_iff]
    omega

/-- A crossing just left of a cycle word extends it. -/
lemma cons_cycleWord {n j m : ℕ} {k : Fin (n - 1)} (hkj : k.val + 1 = j) (hj : j ≤ m) :
    k :: cycleWord j m = cycleWord k.val m := by
  rw [cycleWord_eq_cons (by omega : k.val < m), hkj]

/-- The reversed cycle word up to `k + 1` applies the crossing `k` last. -/
lemma reverse_cycleWord_succ {n j : ℕ} {k : Fin (n - 1)} (hjk : j ≤ k.val) :
    (cycleWord j (k.val + 1)).reverse = k :: (cycleWord j k.val).reverse := by
  rw [← cycleWord_append hjk (Nat.le_succ _), cycleWord_eq_cons (Nat.lt_succ_self _),
    cycleWord_self, List.reverse_append, List.reverse_singleton, List.singleton_append]

/-- Splitting a cycle word around the crossings at `k'` and `k = k' + 1`. -/
lemma cycleWord_eq_append_cons_cons {n m j : ℕ} {k' k : Fin (n - 1)} (hk : k'.val + 1 = k.val)
    (hj : j ≤ k'.val) (hkm : k.val < m) :
    cycleWord j m = cycleWord j k'.val ++ k' :: k :: cycleWord (k.val + 1) m := by
  rw [← cycleWord_append hj (by omega), cycleWord_eq_cons (by omega : k'.val < m), hk,
    cycleWord_eq_cons hkm]

/-- Two adjacent crossings are the two crossings of a braid. -/
lemma exists_braidCross_eq {n : ℕ} {k l : Fin (n - 1)} (h : l.val + 1 = k.val) :
    ∃ b : Fin (n - 2), braidCrossLeft b = l ∧ braidCrossRight b = k :=
  ⟨⟨l.val, by omega⟩, rfl, Fin.ext h⟩

/-- Two crossings at consecutive positions are the two crossings of a braid. -/
lemma exists_eq_braidCross {n : ℕ} {k k' : Fin (n - 1)} (hk : k'.val = k.val + 1) :
    ∃ b : Fin (n - 2), k = braidCrossLeft b ∧ k' = braidCrossRight b :=
  (exists_braidCross_eq hk.symm).imp fun _ h => ⟨h.1.symm, h.2.symm⟩

/-- Splitting a cycle word around the two crossings of a braid. -/
lemma cycleWord_eq_append_braidCross {n a q : ℕ} (b : Fin (n - 2)) (hab : a ≤ b.val)
    (hbq : b.val + 1 < q) :
    cycleWord a q =
      cycleWord a b.val ++ braidCrossLeft b :: braidCrossRight b :: cycleWord (b.val + 2) q :=
  cycleWord_eq_append_cons_cons (k' := braidCrossLeft b) (k := braidCrossRight b) rfl hab hbq

/-- `IsNormalWord m v`: the crossing word `v` is a normal word on the first `m` strands, i.e.
`v = cycleWord j_{m-1} (m - 1) ++ ⋯ ++ cycleWord j₁ 1 ++ cycleWord j₀ 0` with `j_i ≤ i`. The
`i`-th cycle word moves the strand at position `i` to position `j_i`, after the strands to its
left have been permuted. -/
inductive IsNormalWord {n : ℕ} : ℕ → List (Fin (n - 1)) → Prop
  /-- The empty word is the normal word on no strands. -/
  | zero : IsNormalWord 0 []
  /-- A normal word on the first `m` strands, followed by the cycle word that moves the strand
  at position `m` to position `j`, is a normal word on the first `m + 1` strands. -/
  | succ {m : ℕ} {v : List (Fin (n - 1))} (j : ℕ) (hj : j ≤ m) (hm : m < n)
      (hv : IsNormalWord m v) : IsNormalWord (m + 1) (cycleWord j m ++ v)

namespace IsNormalWord

variable {n m : ℕ} {v : List (Fin (n - 1))}

/-- Normal words exist on at most `n` strands. -/
lemma le (h : IsNormalWord m v) : m ≤ n := by
  induction h with
  | zero => exact Nat.zero_le n
  | succ j hj hm hv ih => exact hm

/-- A normal word on the first `m` strands only crosses strands among the first `m`. -/
lemma val_add_one_lt (h : IsNormalWord m v) {k : Fin (n - 1)} (hk : k ∈ v) : k.val + 1 < m := by
  induction h with
  | zero => simp at hk
  | succ j hj hm hv ih =>
    rcases List.mem_append.mp hk with hk | hk
    · have := (mem_cycleWord.mp hk).2
      omega
    · have := ih hk
      omega

/-- The empty word is a normal word on the first `m` strands: no strand moves. -/
lemma nil (hm : m ≤ n) : IsNormalWord m ([] : List (Fin (n - 1))) := by
  induction m with
  | zero => exact zero
  | succ m ih => simpa using succ m le_rfl hm (ih (Nat.le_of_succ_le hm))

/-- A normal word on the first `m` strands is a normal word on more strands. -/
lemma mono {m' : ℕ} (h : IsNormalWord m v) (hm : m ≤ m') (hm' : m' ≤ n) : IsNormalWord m' v := by
  induction m', hm using Nat.le_induction with
  | base => exact h
  | succ m' _ ih => simpa using (ih (by omega)).succ m' le_rfl hm'

lemma eq_nil_of_zero (h : IsNormalWord 0 v) : v = [] := by
  cases h
  rfl

/-- A normal word on `m + 1` strands is a cycle word followed by a normal word on `m` strands. -/
lemma exists_cycleWord_append (h : IsNormalWord (m + 1) v) :
    ∃ j w, j ≤ m ∧ m < n ∧ IsNormalWord m w ∧ v = cycleWord j m ++ w := by
  cases h with
  | succ j hj hm hw => exact ⟨j, _, hj, hm, hw, rfl⟩

end IsNormalWord

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]

/-- The word of dots $y^a$: `a p` dots on the strand at position `p`, for each position. -/
def dotsWord (a : Fin P.numStrands → ℕ) : List (StrandGenOp P) :=
  (List.finRange P.numStrands).flatMap fun p => List.replicate (a p) (.dot p)

omit [DecidableEq V] in
/-- The word of dots `dotsWord a` is a list of dots. -/
lemma dotsWord_eq_map (a : Fin P.numStrands → ℕ) :
    dotsWord a =
      ((List.finRange P.numStrands).flatMap fun p => List.replicate (a p) p).map .dot := by
  simp [dotsWord, List.map_flatMap, List.map_replicate]

/-- Dots do not move the strands. -/
@[simp] lemma strandGenSeqEnd_map_dot_append (M : KLRWObject P) (ds : List (Fin P.numStrands))
    (w : List (StrandGenOp P)) : strandGenSeqEnd M (ds.map .dot ++ w) = strandGenSeqEnd M w := by
  induction ds <;> simp_all

/-- A word of dots does not move the strands. -/
lemma strandGenSeqEnd_map_dot (M : KLRWObject P) (ds : List (Fin P.numStrands)) :
    strandGenSeqEnd M (ds.map .dot) = M := by
  simpa using strandGenSeqEnd_map_dot_append M ds []

/-- The word of dots `dotsWord a` does not move the strands. -/
@[simp] lemma strandGenSeqEnd_dotsWord_append (M : KLRWObject P) (a : Fin P.numStrands → ℕ)
    (w : List (StrandGenOp P)) : strandGenSeqEnd M (dotsWord a ++ w) = strandGenSeqEnd M w := by
  rw [dotsWord_eq_map, strandGenSeqEnd_map_dot_append]

/-- The element $y^a ψ_v e_X$ of the KLRW algebra: the crossings of the word `v` applied to the
object `X`, followed by `a p` dots on the strand at position `p`, for each position. -/
def normalMorph (θ : KLRWParams S Γ) (X : KLRWObject P) (a : Fin P.numStrands → ℕ)
    (v : List (Fin (P.numStrands - 1))) : KLRWAlg θ P :=
  wordMorph θ X (dotsWord a ++ v.map .cross)

/-- The crossing word `v`, applied to the object `X`, never crosses two red strands. A word that
does is zero in the KLRW algebra. -/
def KLRWObject.IsCrossable (X : KLRWObject P) : List (Fin (P.numStrands - 1)) → Prop
  | [] => True
  | k :: v => X.IsCrossable v ∧ ¬ (strandGenSeqEnd X (v.map .cross)).BothRed k

@[simp] lemma KLRWObject.isCrossable_nil (X : KLRWObject P) : X.IsCrossable [] := trivial

@[simp] lemma KLRWObject.isCrossable_cons (X : KLRWObject P) (k : Fin (P.numStrands - 1))
    (v : List (Fin (P.numStrands - 1))) :
    X.IsCrossable (k :: v) ↔
      X.IsCrossable v ∧ ¬ (strandGenSeqEnd X (v.map .cross)).BothRed k :=
  Iff.rfl

/-- `u ++ v` is crossable from `X` if and only if `v` is, and `u` is crossable from the object
that `v` leads to. -/
lemma KLRWObject.isCrossable_append (X : KLRWObject P) (u v : List (Fin (P.numStrands - 1))) :
    X.IsCrossable (u ++ v) ↔
      X.IsCrossable v ∧ (strandGenSeqEnd X (v.map .cross)).IsCrossable u := by
  induction u with
  | nil => simp
  | cons k u ih =>
    have hend : strandGenSeqEnd X ((u ++ v).map .cross) =
        strandGenSeqEnd (strandGenSeqEnd X (v.map .cross)) (u.map .cross) := by
      rw [List.map_append, strandGenSeqEnd_append]
    rw [List.cons_append, KLRWObject.isCrossable_cons, KLRWObject.isCrossable_cons, ih, hend,
      and_assoc]

lemma KLRWObject.isCrossable_of_append {X : KLRWObject P}
    {u v : List (Fin (P.numStrands - 1))} (h : X.IsCrossable (u ++ v)) : X.IsCrossable v :=
  ((X.isCrossable_append u v).mp h).1

/-- The indices `(a, v)` of the basis elements $y^a ψ_v e_X$ of the morphisms from `X` to `Y`:
`v` is a normal word that never crosses two red strands and takes `X` to `Y`, and `a` puts no
dots on the red strands of `Y`. -/
def normalIndexSet (X Y : KLRWObject P) :
    Set ((Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))) :=
  {i | IsNormalWord P.numStrands i.2 ∧ X.IsCrossable i.2 ∧
    strandGenSeqEnd X (i.2.map .cross) = Y ∧ ∀ p, (Y.strandSeq p).color = .red → i.1 p = 0}

end KLRW
