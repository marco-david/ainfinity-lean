/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.List
public import KLRW.Straightening.GeneratorValue
public import KLRW.Straightening.Insertion

/-! # The values of the data of the insertion algorithm

This file gives the data of `KLRW/Straightening/Insertion.lean` values in the KLRW algebra, and
computes the values of the operations on them.

## Main definitions

* `gensValue θ P src w`: the value of the generators `w`, applied at the state `src`.
* `GenComb.value`, `InsertResult.value`: the values of a combination of words and of a result.
* `InsertsDot θ P src f`: the function `f` inserts a dot without changing the value.

## Main statements

* `gensValue_cons`: the value of `g :: w` is the product of the element `interpGen θ P g` with the
  value of `w`.
* `InsertResult.value_bind`: replacing every word by a result, if this multiplies the values of the
  words by a fixed element.
* `InsertsDot.value_addProducts`, `InsertsDot.value_addCorrections`: the values of the results that
  the algorithm builds with a function that inserts a dot.
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} {numRed : ℕ} {S : Type*} [CommRing S]

/-! ## Values -/

section Values

variable [Fintype V] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)
variable (src : List (StrandData V numRed))

/-- The value in the KLRW algebra of the generators `w`, applied at the state `src`. It is zero if
`src` is not an object of `P` or a generator is out of range. -/
noncomputable def gensValue (w : List RawGen) : KLRWAlg θ P :=
  (⟨src, w⟩ : RawWord V numRed).interp θ P

/-- The value of a combination of words from the state `src`. -/
noncomputable def GenComb.value (x : GenComb S) : KLRWAlg θ P :=
  (x.map fun t => t.1 • gensValue θ P src t.2).sum

/-- The value of a result, for words from the state `src`. -/
noncomputable def InsertResult.value : InsertResult S → KLRWAlg θ P
  | .word w => gensValue θ P src w
  | .comb x => GenComb.value θ P src x

/-- The product of the elements of the generators `gens`. -/
noncomputable def gensProd (gens : List RawGen) : KLRWAlg θ P :=
  (gens.map (interpGen θ P)).prod

lemma interp_eq_gensValue (w : RawWord V numRed) :
    w.interp θ P = gensValue θ P w.src w.gens := by
  rw [gensValue]

/-- The value of a word followed by a generator. -/
lemma gensValue_cons (g : RawGen) (w : List RawGen) :
    gensValue θ P src (g :: w) = interpGen θ P g * gensValue θ P src w :=
  (interpGen_mul_interp θ g ⟨src, w⟩).symm

/-- The value of the word `w` followed by the word `gens`. -/
lemma gensValue_append (gens w : List RawGen) :
    gensValue θ P src (gens ++ w) = gensProd θ P gens * gensValue θ P src w := by
  induction gens with
  | nil => simp [gensProd]
  | cons g gens ih => rw [List.cons_append, gensValue_cons, ih]; simp [gensProd, mul_assoc]

variable {src} in
/-- A word after a word with the value zero has the value zero. -/
lemma gensValue_append_eq_zero (gens : List RawGen) {w : List RawGen}
    (h : gensValue θ P src w = 0) : gensValue θ P src (gens ++ w) = 0 := by
  rw [gensValue_append, h, mul_zero]

/-- A word with generators out of range has the value zero. -/
lemma gensValue_append_eq_zero_of_toOps?_eq_none {gens : List RawGen}
    (h : toOps? P gens = none) (w : List RawGen) : gensValue θ P src (gens ++ w) = 0 :=
  RawWord.interp_of_toOps?_eq_none θ (toOps?_append_eq_none_iff.2 (.inl h))

namespace GenComb

@[simp] lemma value_nil : value θ P src [] = 0 := by simp [value]

@[simp] lemma value_cons (t : S × List RawGen) (x : GenComb S) :
    value θ P src (t :: x) = t.1 • gensValue θ P src t.2 + value θ P src x := by
  simp [value]

lemma value_addTerm (c : S) (w : List RawGen) (x : GenComb S) :
    value θ P src (addTerm c w x) = c • gensValue θ P src w + value θ P src x := by
  induction x with
  | nil => simp [addTerm]
  | cons u x ih =>
    simp only [addTerm]
    split_ifs with h
    · rw [value_cons, value_cons, add_smul, h]; abel
    · rw [value_cons, value_cons, ih]; abel

lemma value_addSMul (c : S) (x acc : GenComb S) :
    value θ P src (addSMul c x acc) = c • value θ P src x + value θ P src acc := by
  induction x generalizing acc with
  | nil => simp [addSMul]
  | cons u x ih =>
    rw [addSMul, List.foldl_cons, ← addSMul, ih, value_addTerm, value_cons, smul_add, mul_smul]
    abel

variable {θ P src} in
/-- A combination of words with vanishing values has the value zero. -/
lemma value_eq_zero {x : GenComb S} (h : ∀ t ∈ x, t.1 • gensValue θ P src t.2 = 0) :
    value θ P src x = 0 := by
  rw [value, List.map_congr_left h, List.sum_map_zero]

variable {θ P src} in
/-- A combination of products with `w` that all vanish has the value zero. -/
lemma value_map_append_eq_zero {x : GenComb S} {w : List RawGen}
    (h : ∀ t ∈ x, gensValue θ P src (t.2 ++ w) = 0) :
    value θ P src (x.map fun t => (t.1, t.2 ++ w)) = 0 :=
  value_eq_zero (List.forall_mem_map.2 fun t ht => by rw [h t ht, smul_zero])

end GenComb

namespace InsertResult

lemma value_word (w : List RawGen) :
    (word w : InsertResult S).value θ P src = gensValue θ P src w := by
  rw [value]

lemma value_comb (x : GenComb S) : (comb x).value θ P src = GenComb.value θ P src x := by
  rw [value]

lemma value_terms (r : InsertResult S) :
    GenComb.value θ P src r.terms = r.value θ P src := by
  cases r with
  | word w => rw [terms, GenComb.value_cons, GenComb.value_nil, add_zero, one_smul, value_word]
  | comb x => rw [terms, value_comb]

lemma value_addTo (c : S) (acc : GenComb S) (r : InsertResult S) :
    GenComb.value θ P src (r.addTo c acc) = c • r.value θ P src + GenComb.value θ P src acc := by
  cases r with
  | word w => exact GenComb.value_addTerm θ P src c w acc
  | comb x => exact GenComb.value_addSMul θ P src c x acc

/-- `InsertResult.cons` multiplies the value by the element of the generator. -/
lemma value_cons (g : RawGen) (r : InsertResult S) :
    (r.cons g).value θ P src = interpGen θ P g * r.value θ P src := by
  cases r with
  | word w => exact gensValue_cons θ P src g w
  | comb x =>
    simp only [cons, value]
    induction x with
    | nil => simp
    | cons t x ih =>
      simp only [List.map_cons, GenComb.value_cons, gensValue_cons, ih, mul_add, mul_smul_comm]

variable [DecidableEq S]

variable {θ P src} in
/-- If `f` multiplies the values of words by `A`, then `InsertResult.bind` multiplies the value
by `A`. -/
lemma value_bind {p : List RawGen → Prop} {f : ∀ w, p w → InsertResult S} {A : KLRWAlg θ P}
    (hf : ∀ w hw, (f w hw).value θ P src = A * gensValue θ P src w) (r : InsertResult S)
    (hr : r.Forall p) : (r.bind hr f).value θ P src = A * r.value θ P src := by
  cases r with
  | word w => exact hf w hr
  | comb x =>
    suffices h : ∀ acc, GenComb.value θ P src (bindTerms f x hr acc) =
        A * GenComb.value θ P src x + GenComb.value θ P src acc by
      simpa [bind, value] using h []
    induction x with
    | nil => simp [bindTerms]
    | cons t x ih =>
      intro acc
      refine (ih (fun u hu => hr u (List.mem_cons_of_mem _ hu)) _).trans ?_
      rw [GenComb.value_cons, mul_add, mul_smul_comm]
      split_ifs with h0
      · rw [h0, zero_smul, zero_add]
      · rw [value_addTo, hf]; abel

end InsertResult

namespace BoundedResult

variable {m m' : ℕ}

lemma value_cons (g : RawGen) (r : BoundedResult S m)
    (h : ∀ w, numCrossings w ≤ m → numCrossings (g :: w) ≤ m') :
    (r.cons g h).1.value θ P src = interpGen θ P g * r.1.value θ P src :=
  InsertResult.value_cons θ P src g r.1

variable {θ P src} in
/-- If `f` inserts the generator `g`, then `BoundedResult.bind` multiplies the value by the element
of `g`. -/
lemma value_bind [DecidableEq S] {g : RawGen}
    {f : ∀ w, numCrossings w ≤ m → BoundedResult S m'}
    (hf : ∀ w hw, (f w hw).1.value θ P src = gensValue θ P src (g :: w))
    (r : BoundedResult S m) :
    (r.bind f).1.value θ P src = interpGen θ P g * r.1.value θ P src :=
  InsertResult.value_bind (fun w hw => (hf w hw).trans (gensValue_cons θ P src g w)) r.1 r.2

variable {θ P src} in
/-- If `r` has the value of `w` and `f` inserts `g`, then `r.bind f` has the value of `g :: w`. -/
lemma value_bind_eq_gensValue_cons [DecidableEq S] {g : RawGen} {w : List RawGen}
    {f : ∀ w, numCrossings w ≤ m → BoundedResult S m'} {r : BoundedResult S m}
    (hf : ∀ w hw, (f w hw).1.value θ P src = gensValue θ P src (g :: w))
    (hr : r.1.value θ P src = gensValue θ P src w) :
    (r.bind f).1.value θ P src = gensValue θ P src (g :: w) := by
  rw [value_bind hf, hr, gensValue_cons]

end BoundedResult

end Values

/-! ## Functions that insert a dot -/

section InsertsDot

variable [Fintype V] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {src : List (StrandData V numRed)} {m m' : ℕ}

variable (θ P src) in
/-- The function `f` inserts dots: `f p w` has the value of `.dot p :: w`. -/
def InsertsDot (f : (p : ℕ) → (w : List RawGen) → numCrossings w ≤ m → BoundedResult S m) : Prop :=
  ∀ p w hw, (f p w hw).1.value θ P src = gensValue θ P src (.dot p :: w)

namespace InsertsDot

variable [DecidableEq S]
variable {f : (p : ℕ) → (w : List RawGen) → numCrossings w ≤ m → BoundedResult S m}
variable (hf : InsertsDot θ P src f)
include hf

lemma value_insertDots (ps : List ℕ) (r : BoundedResult S m) :
    (insertDots f ps r).1.value θ P src = gensProd θ P (ps.map .dot) * r.1.value θ P src := by
  induction ps with
  | nil => simp [insertDots, gensProd]
  | cons p ps ih =>
    refine (BoundedResult.value_bind (hf p) _).trans ?_
    exact (congrArg _ ih).trans (by simp [gensProd, mul_assoc])

lemma value_addProducts (hm : m ≤ m') (ts : DotComb S) (w : List RawGen)
    (hw : numCrossings w ≤ m) (acc : BoundedComb S m') :
    GenComb.value θ P src (addProducts f hm ts w hw acc).1 =
      GenComb.value θ P src (ts.toGenComb.map fun t => (t.1, t.2 ++ w)) +
        GenComb.value θ P src acc.1 := by
  refine (List.map_foldl_eq_sum_add (fun acc => GenComb.value θ P src acc.1)
    (g := fun t : S × List ℕ => t.1 • gensValue θ P src (t.2.map .dot ++ w))
    (fun t _ acc => ?_) acc).trans ?_
  · refine (InsertResult.value_addTo θ P src _ _ _).trans (congrArg (_ • · + _) ?_)
    exact (hf.value_insertDots _ _).trans (gensValue_append θ P src _ w).symm
  · simp [GenComb.value, DotComb.toGenComb, Function.comp_def]

lemma value_addCorrections (hm : m ≤ m') (ts : DotComb S) (w : List RawGen)
    (hw : numCrossings w ≤ m) (main : BoundedResult S m') :
    (addCorrections f hm ts w hw main).1.value θ P src = main.1.value θ P src +
      GenComb.value θ P src (ts.toGenComb.map fun t => (t.1, t.2 ++ w)) := by
  cases ts with
  | nil => simp [addCorrections, DotComb.toGenComb]
  | cons t ts =>
    refine (hf.value_addProducts hm (t :: ts) w hw main.terms).trans ?_
    rw [add_comm, BoundedResult.terms, InsertResult.value_terms]

end InsertsDot

end InsertsDot

end KLRW.Straightening
