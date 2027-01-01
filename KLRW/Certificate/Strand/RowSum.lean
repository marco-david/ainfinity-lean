/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.RawMatrixEntries
public import KLRW.Certificate.RetractCone
public import KLRW.Certificate.RowStrandTreeSoundness
public import KLRW.Certificate.Strand.RawPlacement

/-! # The comparison of sums of products of raw matrices

The tests of the strand variant compare raw matrices that are sums of single matrices and of
products of two matrices, for example `f ≫ d = d' ≫ f`. This file tests such an equation for one row
at a time. The products are not multiplied out: the difference of the two sides has the form of a
row of `d ≫ d`, so the test `checkRowByStrands` can be used. To tell the summands apart, the test
numbers the index `b` in the middle of the `i`-th of `m` summands as `m * b + i`.

## Main definitions

* `RawTerm`: a raw matrix, or a product "first `x`, then `y`".
* `RawTerm.rows`: the row of a sum of such terms.
* `checkRowsEq`, `checkZeroRowsEq`: the comparison of all rows, and of the rows of degree zero.

## Main statements

* `leftEntry_eq_of_checkRowsEq`, `leftEntry_eq_of_checkZeroRowsEq`: soundness.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {S V : Type*} [DecidableEq V] {n : ℕ}

/-! ## Tables of rows -/

variable (S V n) in
/-- A raw matrix with the table of its rows. -/
structure TabledMatrix where
  /-- The matrix. -/
  matrix : RawMatrix S V n
  /-- The components, sorted by their sources. -/
  table : Array (List (RawComponent S V n))

/-- A raw matrix with a table that holds all its rows. -/
def RawMatrix.tabled (x : RawMatrix S V n) : TabledMatrix S V n :=
  ⟨x, x.rowTable (x.foldr (fun u m => max (u.src + 1) m) 0)⟩

/-- The components with the source `a`, read from the table. -/
def TabledMatrix.rows (x : TabledMatrix S V n) (a : ℕ) : List (RawComponent S V n) :=
  x.matrix.rowsFrom x.table a

omit [DecidableEq V] in
/-- The table gives the components with a source. -/
lemma RawMatrix.rows_tabled (x : RawMatrix S V n) (a : ℕ) :
    x.tabled.rows a = x.filter fun u => u.src = a :=
  congrFun (x.rowsFrom_rowTable _) a

/-! ## Sums of products -/

variable (S V n) in
/-- A summand of a side of an equation between raw matrices. -/
inductive RawTerm where
  /-- A single raw matrix. -/
  | single (x : RawMatrix S V n)
  /-- The product "first `x`, then `y`" of two raw matrices. -/
  | comp (x y : RawMatrix S V n)

/-- The row `a` of a summand. -/
def RawTerm.row [CommRing S] : RawTerm S V n → ℕ → RawMatrix S V n
  | single x, _ => x
  | comp x y, a => x.rowComp y a

/-- The row `a` of a sum. -/
def RawTerm.rows [CommRing S] (p : List (RawTerm S V n)) (a : ℕ) : RawMatrix S V n :=
  p.flatMap (·.row a)

@[simp] lemma RawTerm.rows_single [CommRing S] (x : RawMatrix S V n) (a : ℕ) :
    rows [single x] a = x := List.flatMap_singleton _ _

@[simp] lemma RawTerm.rows_comp [CommRing S] (x y : RawMatrix S V n) (a : ℕ) :
    rows [comp x y] a = x.rowComp y a := List.flatMap_singleton _ _

lemma RawTerm.rows_cons [CommRing S] (t : RawTerm S V n) (p : List (RawTerm S V n)) (a : ℕ) :
    rows (t :: p) a = t.row a ++ rows p a := rfl

variable (S V n) in
/-- A summand with a coefficient and with tables of the rows of its matrices. A single matrix is the
second factor of a product whose first factor is the identity, which is not stored. -/
structure TabledTerm where
  /-- The coefficient. -/
  coeff : S
  /-- The first factor, or `none` for the identity. -/
  first : Option (TabledMatrix S V n)
  /-- The second factor. -/
  second : TabledMatrix S V n

/-- A summand with its tables. -/
def RawTerm.tabled (c : S) : RawTerm S V n → TabledTerm S V n
  | single x => ⟨c, none, x.tabled⟩
  | comp x y => ⟨c, some x.tabled, y.tabled⟩

/-- The row `a` of the first factor, times the coefficient. The words start at the state `st`. -/
def TabledTerm.firstRow [CommRing S] (t : TabledTerm S V n) (st : List (StrandData V n)) (a : ℕ) :
    List (RawComponent S V n) :=
  match t.first with
  | none => [⟨a, a, [(t.coeff, ⟨st, []⟩)]⟩]
  | some x => (x.rows a).map fun u => { u with elt := u.elt.smul t.coeff }

/-- The test that the words of a single matrix in the row `a` start at the state `st`. -/
def TabledTerm.checkStart (t : TabledTerm S V n) (st : List (StrandData V n)) (a : ℕ) : Bool :=
  t.first.isSome || (t.second.rows a).all fun u => u.elt.all fun w => w.2.src = st

/-! ## The test -/

section Check

variable [CommRing S] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [DecidableEq S]

/-- The test that the row `a` of a sum is zero. The words of the row start at the state `st`. -/
def checkRowSum (θ : KLRWParams S Γ) (P : KLRWStructure Γ n) (T : Array (TabledTerm S V n))
    (st : List (StrandData V n)) (a : ℕ) : Bool :=
  (T.all fun t => t.checkStart st a) && checkRowByStrands θ P st
    (T.toList.zipIdx.flatMap fun t => (t.1.firstRow st a).map fun u =>
      { u with tgt := T.size * u.tgt + t.2 })
    fun k => ((T[k % T.size]?).map fun t => t.second.rows (k / T.size)).getD []

/-- The summands of the difference of two sums, with their tables. -/
def differenceTables (p q : List (RawTerm S V n)) : Array (TabledTerm S V n) :=
  (p.map (·.tabled 1) ++ q.map (·.tabled (-1))).toArray

/-- The test that two sums have the same rows, for every summand of `A`. The words of the row `a`
start at the state of the summand `a`. -/
def checkRowsEq (θ : KLRWParams S Γ) (P : KLRWStructure Γ n) (A : List (RawSummand S V n))
    (p q : List (RawTerm S V n)) : Bool :=
  let T := differenceTables p q
  A.zipIdx.all fun s => checkRowSum θ P T s.1.state s.2

/-- The comparison of the rows whose summands have degree zero. -/
def checkZeroRowsEq (θ : KLRWParams S Γ) (P : KLRWStructure Γ n) (A : List (RawSummand S V n))
    (p q : List (RawTerm S V n)) : Bool :=
  let T := differenceTables p q
  A.zipIdx.all fun s => decide (s.1.hdeg ≠ 0) || checkRowSum θ P T s.1.state s.2

/-! ## Soundness -/

variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ n} {st : List (StrandData V n)} {a : ℕ}

/-- The product of the row of the first factor with the column `c` of the second one. -/
noncomputable def TabledTerm.value (θ : KLRWParams S Γ) (P : KLRWStructure Γ n)
    (t : TabledTerm S V n) (st : List (StrandData V n)) (a c : ℕ) : KLRWAlg θ P :=
  ((t.firstRow st a).map fun u => (((t.second.rows u.tgt).filter fun v => v.tgt = c).map
    fun v => RawElt.interp θ P v.elt).sum * RawElt.interp θ P u.elt).sum

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- The value of a single matrix. -/
lemma RawTerm.value_tabled_single {x : RawMatrix S V n} {k : S}
    (h : ((single x).tabled k).checkStart st a = true) (c : ℕ) :
    ((single x).tabled k).value θ P st a c = k • RawElt.interp θ P (x.entry a c) := by
  have h₁ : ((single x).tabled k).value θ P st a c =
      ([(⟨a, a, [(k, ⟨st, []⟩)]⟩ : RawComponent S V n)].map fun u => (((x.tabled.rows u.tgt).filter
        fun v => v.tgt = c).map fun v => RawElt.interp θ P v.elt).sum *
          RawElt.interp θ P u.elt).sum := rfl
  rw [h₁, List.map_singleton, List.sum_singleton, x.rows_tabled, ← RawMatrix.interp_entry,
    RawElt.interp_singleton, mul_smul_comm]
  refine congrArg _ (interp_mul_gensValue_nil fun w hw => ?_)
  obtain ⟨u, hu, hw⟩ := List.mem_flatMap.1 hw
  simp only [tabled, TabledTerm.checkStart, Option.isSome_none, Bool.false_or,
    RawMatrix.rows_tabled, List.all_eq_true, decide_eq_true_eq, List.mem_filter] at h hu
  exact h u ⟨hu.1, hu.2.1⟩ w hw

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- The value of a product. -/
lemma RawTerm.value_tabled_comp (x y : RawMatrix S V n) (k : S) (c : ℕ) :
    ((comp x y).tabled k).value θ P st a c =
      k • RawElt.interp θ P ((x.rowComp y a).entry a c) := by
  have h₁ : ((comp x y).tabled k).value θ P st a c = (((x.tabled.rows a).map fun u =>
    { u with elt := u.elt.smul k }).map fun u =>
      (((y.tabled.rows u.tgt).filter fun v => v.tgt = c).map fun v =>
        RawElt.interp θ P v.elt).sum * RawElt.interp θ P u.elt).sum := rfl
  rw [h₁, RawMatrix.rowComp, RawMatrix.interp_entry_mul θ P y fun u hu =>
    of_decide_eq_true (List.mem_filter.1 hu).2, x.rows_tabled, List.map_map, List.smul_sum,
    List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  simp only [Function.comp_apply, y.rows_tabled, RawElt.interp_smul, mul_smul_comm,
    RawMatrix.interp_entry]

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- The value of a summand is the entry of its row. -/
lemma RawTerm.value_tabled {t : RawTerm S V n} {k : S}
    (h : (t.tabled k).checkStart st a = true) (c : ℕ) :
    (t.tabled k).value θ P st a c = k • RawElt.interp θ P ((t.row a).entry a c) := by
  cases t with
  | single x => exact value_tabled_single h c
  | comp x y => exact value_tabled_comp x y k c

/-- A row that passes the test is zero. -/
lemma sum_value_eq_zero_of_checkRowSum {T : Array (TabledTerm S V n)}
    (h : checkRowSum θ P T st a = true) (c : ℕ) :
    (T.toList.map fun t => t.value θ P st a c).sum = 0 := by
  have h := sum_interp_eq_zero_of_checkRowByStrands θ (Bool.and_eq_true_iff.1 h).2 c
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map] at h
  nth_rw 1 [← h, ← T.toList.zipIdx_map_fst 0, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  obtain ⟨ht, hT⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 ht)
  rw [Array.length_toList] at ht
  rw [Function.comp_apply, Function.comp_apply, List.map_map, TabledTerm.value]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  simp only [Function.comp_apply, Nat.mul_add_mod, Nat.mod_eq_of_lt ht,
    Nat.mul_add_div (Nat.zero_lt_of_lt ht), Nat.div_eq_of_lt ht, add_zero]
  rw [Array.getElem?_eq_getElem ht, ← Array.getElem_toList, hT, Option.map_some, Option.getD_some]

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- The entry of a row of a sum. -/
lemma RawTerm.interp_entry_rows (p : List (RawTerm S V n)) (a c : ℕ) :
    RawElt.interp θ P ((rows p a).entry a c) =
      (p.map fun t => RawElt.interp θ P ((t.row a).entry a c)).sum := by
  rw [rows, RawMatrix.entry, List.filter_flatMap, List.flatMap_assoc, RawElt.interp_flatMap]
  rfl

/-- **Soundness of the comparison of one row.** -/
lemma leftEntry_eq_of_checkRowSum {p q : List (RawTerm S V n)}
    (h : checkRowSum θ P (differenceTables p q) st a = true) (c : ℕ) :
    (RawTerm.rows p a).leftEntry θ P a c = (RawTerm.rows q a).leftEntry θ P a c := by
  have h₀ := sum_value_eq_zero_of_checkRowSum h c
  have h₁ := Array.all_eq_true_iff_forall_mem.1 (Bool.and_eq_true_iff.1 h).1
  simp only [differenceTables, List.mem_toArray, List.mem_append, List.mem_map] at h₀ h₁
  have hp := List.map_congr_left fun t ht =>
    RawTerm.value_tabled (θ := θ) (P := P) (h₁ _ (.inl ⟨t, ht, rfl⟩)) c
  have hq := List.map_congr_left fun t ht =>
    RawTerm.value_tabled (θ := θ) (P := P) (h₁ _ (.inr ⟨t, ht, rfl⟩)) c
  have hs := (List.smul_sum (r := (-1 : S)) (l := q.map fun t =>
    RawElt.interp θ P ((t.row a).entry a c))).symm
  rw [List.map_map, Function.comp_def] at hs
  rw [List.map_append, List.sum_append, List.map_map, List.map_map, Function.comp_def,
    Function.comp_def, hp, hq, hs] at h₀
  simp only [one_smul, neg_smul, ← RawTerm.interp_entry_rows, add_neg_eq_zero] at h₀
  rw [RawMatrix.leftEntry, RawElt.leftInterp, h₀]
  rfl

/-- **Soundness of the comparison of rows.** -/
lemma leftEntry_eq_of_checkRowsEq {A : List (RawSummand S V n)} {p q : List (RawTerm S V n)}
    (h : checkRowsEq θ P A p q = true) (ha : a < A.length) (c : ℕ) :
    (RawTerm.rows p a).leftEntry θ P a c = (RawTerm.rows q a).leftEntry θ P a c :=
  leftEntry_eq_of_checkRowSum (List.all_eq_true.1 h (A[a], a) (List.mk_mem_zipIdx_iff_getElem?.2
    (List.getElem?_eq_getElem ha))) c

/-- **Soundness of the comparison of the rows of degree zero.** -/
lemma leftEntry_eq_of_checkZeroRowsEq {A : List (RawSummand S V n)} {p q : List (RawTerm S V n)}
    (h : checkZeroRowsEq θ P A p q = true) {s : RawSummand S V n} (ha : A[a]? = some s)
    (hs : s.hdeg = 0) (c : ℕ) :
    (RawTerm.rows p a).leftEntry θ P a c = (RawTerm.rows q a).leftEntry θ P a c := by
  have := List.all_eq_true.1 h (s, a) (List.mk_mem_zipIdx_iff_getElem?.2 ha)
  rw [Bool.or_eq_true, decide_eq_true_eq] at this
  exact leftEntry_eq_of_checkRowSum (this.resolve_left (not_not.2 hs)) c

end Check

end KLRW.Certificate
