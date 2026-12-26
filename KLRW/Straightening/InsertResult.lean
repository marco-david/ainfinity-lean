/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.Termination

/-! # The results of inserting generators

The data on which the insertion algorithm (`KLRW/Straightening/Insertion.lean`) computes: linear
combinations of words, with a fast form for a single word, and the bound for the number of crossings
of their words from which the termination of the algorithm follows.

## Main definitions

* `GenComb`: a linear combination of lists of generators, applied at one source state.
* `InsertResult`: a single word or a linear combination.
* `InsertResult.bind`: replace every word of a result by a result.
* `BoundedResult S m`, `BoundedComb S m`: results and combinations whose words have at most `m`
  crossings, with the operations that the algorithm uses.

## Implementation notes

The function `f` of `InsertResult.bind` gets a proof that its word has the property `p`, which all
words of the result have. A recursive function can use this in its proof of termination. The proofs
are erased in compiled code, and no list is copied to attach them.
-/

@[expose] public section

namespace KLRW.Straightening

variable {S : Type*}

/-! ## Combinations of words -/

/-- A linear combination of lists of generators, all applied at the same source state. -/
abbrev GenComb (S : Type*) := List (S × List RawGen)

namespace GenComb

variable [Add S]

/-- Add the term `c • w`, merging equal words. -/
def addTerm (c : S) (w : List RawGen) : GenComb S → GenComb S
  | [] => [(c, w)]
  | u :: x => if u.2 = w then (u.1 + c, w) :: x else u :: addTerm c w x

/-- Add `c • x` to `acc`. -/
def addSMul [Mul S] (c : S) (x acc : GenComb S) : GenComb S :=
  x.foldl (fun acc t => addTerm (c * t.1) t.2 acc) acc

/-- All words of the combination have the property `p`. -/
def Forall (p : List RawGen → Prop) (x : GenComb S) : Prop :=
  ∀ t ∈ x, p t.2

lemma Forall.addTerm {p : List RawGen → Prop} {c : S} {w : List RawGen} {x : GenComb S}
    (hx : x.Forall p) (hw : p w) : (GenComb.addTerm c w x).Forall p := by
  induction x with
  | nil => simpa [GenComb.addTerm, Forall] using hw
  | cons u x ih =>
    obtain ⟨hu, hx⟩ := List.forall_mem_cons.1 hx
    rw [GenComb.addTerm]
    split_ifs
    · exact List.forall_mem_cons.2 ⟨hw, hx⟩
    · exact List.forall_mem_cons.2 ⟨hu, ih hx⟩

lemma Forall.addSMul [Mul S] {p : List RawGen → Prop} {c : S} {x acc : GenComb S}
    (hx : x.Forall p) (hacc : acc.Forall p) : (GenComb.addSMul c x acc).Forall p := by
  induction x generalizing acc with
  | nil => exact hacc
  | cons u x ih =>
    obtain ⟨hu, hx⟩ := List.forall_mem_cons.1 hx
    exact ih hx (hacc.addTerm hu)

end GenComb

/-- The result of inserting generators: a single word with the coefficient `1`, the usual case,
which needs no arithmetic, or a linear combination of words. -/
inductive InsertResult (S : Type*) where
  /-- One word with the coefficient `1`. -/
  | word (w : List RawGen)
  /-- A linear combination of words. -/
  | comb (x : GenComb S)

namespace InsertResult

/-- All words of the result have the property `p`. -/
def Forall (p : List RawGen → Prop) : InsertResult S → Prop
  | .word w => p w
  | .comb x => x.Forall p

lemma Forall.mono {p q : List RawGen → Prop} (h : ∀ w, p w → q w) :
    ∀ {r : InsertResult S}, r.Forall p → r.Forall q
  | .word w, hr => h w hr
  | .comb _, hr => fun t ht => h t.2 (hr t ht)

lemma forall_true : ∀ r : InsertResult S, r.Forall fun _ => True
  | .word _ => trivial
  | .comb _ => fun _ _ => trivial

/-- Put `g` in front of all words. -/
def cons (g : RawGen) : InsertResult S → InsertResult S
  | .word w => .word (g :: w)
  | .comb x => .comb (x.map fun t => (t.1, g :: t.2))

lemma Forall.cons {p q : List RawGen → Prop} {g : RawGen} (h : ∀ w, p w → q (g :: w)) :
    ∀ {r : InsertResult S}, r.Forall p → (r.cons g).Forall q
  | .word w, hr => h w hr
  | .comb _, hr => List.forall_mem_map.2 fun t ht => h t.2 (hr t ht)

/-- The terms of a result. -/
def terms [One S] : InsertResult S → GenComb S
  | .word w => [(1, w)]
  | .comb x => x

lemma Forall.terms [One S] {p : List RawGen → Prop} :
    ∀ {r : InsertResult S}, r.Forall p → r.terms.Forall p
  | .word _, hr => List.forall_mem_singleton.2 hr
  | .comb _, hr => hr

variable [Add S] [Mul S]

/-- Add `c • r` to `acc`. -/
def addTo (c : S) (acc : GenComb S) : InsertResult S → GenComb S
  | .word w => GenComb.addTerm c w acc
  | .comb x => GenComb.addSMul c x acc

/-- The words of `r` get replaced by `f`: the loop of `InsertResult.bind` over the terms. -/
@[specialize] def bindTerms [Zero S] [DecidableEq S] {p : List RawGen → Prop}
    (f : ∀ w, p w → InsertResult S) : (x : GenComb S) → x.Forall p → GenComb S → GenComb S
  | [], _, acc => acc
  | t :: x, hx, acc => bindTerms f x (fun u hu => hx u (List.mem_cons_of_mem _ hu))
      (if t.1 = 0 then acc else (f t.2 (hx t List.mem_cons_self)).addTo t.1 acc)

/-- Replace every word `w` of `r` by `f w`, for a function `f` on the words with the property `p`
that all words of `r` have. -/
@[inline] def bind [Zero S] [DecidableEq S] {p : List RawGen → Prop} (r : InsertResult S)
    (hr : r.Forall p) (f : ∀ w, p w → InsertResult S) : InsertResult S :=
  match r, hr with
  | .word w, hr => f w hr
  | .comb x, hr => .comb (bindTerms f x hr [])

lemma forall_addTo {p : List RawGen → Prop} {c : S} {acc : GenComb S} (hacc : acc.Forall p) :
    ∀ {r : InsertResult S}, r.Forall p → (r.addTo c acc).Forall p
  | .word _, hr => hacc.addTerm hr
  | .comb _, hr => GenComb.Forall.addSMul hr hacc

variable [Zero S] [DecidableEq S]

lemma forall_bindTerms {p q : List RawGen → Prop} {f : ∀ w, p w → InsertResult S}
    (hf : ∀ w hw, (f w hw).Forall q) : ∀ {x acc : GenComb S} (hx : x.Forall p),
      acc.Forall q → (bindTerms f x hx acc).Forall q
  | [], _, _, hacc => hacc
  | t :: x, acc, hx, hacc => by
    refine forall_bindTerms hf (x := x) _ ?_
    split_ifs
    exacts [hacc, forall_addTo hacc (hf _ _)]

lemma Forall.bind {p q : List RawGen → Prop} {f : ∀ w, p w → InsertResult S}
    (hf : ∀ w hw, (f w hw).Forall q) :
    ∀ {r : InsertResult S} (hr : r.Forall p), (r.bind hr f).Forall q
  | .word w, hr => hf w hr
  | .comb _, hr => forall_bindTerms hf hr (List.forall_mem_nil _)

end InsertResult

/-! ## Bounds for the number of crossings -/

/-- The number of crossings of a word. -/
def numCrossings (w : List RawGen) : ℕ :=
  w.countP RawGen.isCross

@[simp, grind =] lemma numCrossings_nil : numCrossings [] = 0 := rfl

@[simp, grind =] lemma numCrossings_dot_cons (p : ℕ) (w : List RawGen) :
    numCrossings (.dot p :: w) = numCrossings w :=
  List.countP_cons_of_neg Bool.false_ne_true

@[simp, grind =] lemma numCrossings_cross_cons (k : ℕ) (w : List RawGen) :
    numCrossings (.cross k :: w) = numCrossings w + 1 :=
  List.countP_cons_of_pos rfl

/-- A linear combination of words with at most `m` crossings. -/
abbrev BoundedComb (S : Type*) (m : ℕ) : Type _ :=
  {x : GenComb S // x.Forall (numCrossings · ≤ m)}

/-- A result whose words have at most `m` crossings. -/
abbrev BoundedResult (S : Type*) (m : ℕ) : Type _ :=
  {r : InsertResult S // r.Forall (numCrossings · ≤ m)}

namespace BoundedResult

variable {m m' : ℕ}

/-- The word `w` with at most `m` crossings. -/
@[inline] def word (w : List RawGen) (hw : numCrossings w ≤ m) : BoundedResult S m :=
  ⟨.word w, hw⟩

/-- A linear combination of words with at most `m` crossings, as a result. -/
@[inline] def comb (x : BoundedComb S m) : BoundedResult S m :=
  ⟨.comb x.1, x.2⟩

/-- The same result with a weaker bound. -/
@[inline] def ofLE (r : BoundedResult S m) (h : m ≤ m') : BoundedResult S m' :=
  ⟨r.1, r.2.mono fun _ hw => hw.trans h⟩

/-- Put `g` in front of all words. -/
@[inline] def cons (g : RawGen) (r : BoundedResult S m)
    (h : ∀ w, numCrossings w ≤ m → numCrossings (g :: w) ≤ m') : BoundedResult S m' :=
  ⟨r.1.cons g, r.2.cons h⟩

/-- The terms of a result. -/
@[inline] def terms [One S] (r : BoundedResult S m) : BoundedComb S m :=
  ⟨r.1.terms, r.2.terms⟩

variable [Zero S] [Add S] [Mul S] [DecidableEq S]

/-- Replace every word `w` of `r` by `f w`. -/
@[inline] def bind (r : BoundedResult S m)
    (f : ∀ w, numCrossings w ≤ m → BoundedResult S m') : BoundedResult S m' :=
  ⟨r.1.bind r.2 fun w hw => (f w hw).1, .bind (fun w hw => (f w hw).2) r.2⟩

end BoundedResult

/-- Add `c • r` to `acc`. -/
@[inline] def BoundedComb.addSMul [Add S] [Mul S] {m : ℕ} (c : S) (r : BoundedResult S m)
    (acc : BoundedComb S m) : BoundedComb S m :=
  ⟨r.1.addTo c acc.1, InsertResult.forall_addTo acc.2 r.2⟩

end KLRW.Straightening
