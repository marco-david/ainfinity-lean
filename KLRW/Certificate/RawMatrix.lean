/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Basic

/-! # Matrices over the KLRW algebra as lists of components

The differential of a raw certificate is a list of components, each with the indices of its source
and target and a raw element. This file treats such lists as matrices over the KLRW algebra and
defines the operations on them that the checks of rigidity and of retracts use.
`KLRW/Certificate/RawMatrixSoundness.lean` interprets them.

## Main definitions

* `RawMatrix`: matrices over the KLRW algebra as lists of components, with the operations
  `RawMatrix.mul`, `RawMatrix.smul`, and the zero test `RawMatrix.isZero`.
* `RawMatrix.rowComp x y a`: the row `a` of the composite "first `x`, then `y`".
* `checkIdemEqOne`: the test that the idempotent of a summand is the identity of its state.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {S V : Type*} {numRed : ℕ}

/-! ## Raw matrices -/

/-- A raw matrix over the KLRW algebra, with rows and columns indexed by the summands of a
certificate: a list of components. The entry in the row `b` and the column `a`, which is the
component from the summand `a` to the summand `b`, is the sum of the listed components with
source `a` and target `b`. -/
abbrev RawMatrix (S V : Type*) (numRed : ℕ) := List (RawComponent S V numRed)

namespace RawMatrix

/-- The entry of a raw matrix from the summand `a` to the summand `b`. -/
def entry (x : RawMatrix S V numRed) (a b : ℕ) : RawElt S V numRed :=
  (x.filter fun u => u.src = a ∧ u.tgt = b).flatMap (·.elt)

variable [CommRing S]

/-- The multiple `c • x` of a raw matrix. -/
def smul (c : S) (x : RawMatrix S V numRed) : RawMatrix S V numRed :=
  x.map fun u => ⟨u.src, u.tgt, u.elt.smul c⟩

variable [DecidableEq V]

/-- The product `x * y` of raw matrices: the components of `y` followed by those of `x`. -/
def mul (x y : RawMatrix S V numRed) : RawMatrix S V numRed :=
  y.flatMap fun u => (x.filter fun v => v.src = u.tgt).map fun v =>
    ⟨u.src, v.tgt, u.elt.comp v.elt⟩

variable [DecidableEq S] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- Whether every entry of a raw matrix straightens to zero. -/
def isZero (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) (x : RawMatrix S V numRed) : Bool :=
  ((x.map fun u => (u.src, u.tgt)).dedup).all fun k => (normalize θ P (x.entry k.1 k.2)).isZero

end RawMatrix

/-! ## The rows of a composite -/

section RowComp

variable [DecidableEq V] [CommRing S]

/-- The row `a` of the composite "first `x`, then `y`" of two raw matrices: the composites of the
components of `x` with source `a` and the components of `y`. -/
def RawMatrix.rowComp (x y : RawMatrix S V numRed) (a : ℕ) : RawMatrix S V numRed :=
  y.mul (x.filter fun u => u.src = a)

/-- If only the lists `f k` with the property `p` have elements with the property `q`, the other
lists can be left out before a filter by `q`. -/
lemma filter_flatMap_filter {κ : Type*} {keys : List κ} {p : κ → Bool} {α : Type*}
    {f : κ → List α} {q : α → Bool} (h : ∀ k ∈ keys, ∀ x ∈ f k, q x = true → p k = true) :
    ((keys.filter p).flatMap f).filter q = (keys.flatMap f).filter q := by
  induction keys with
  | nil => rfl
  | cons k keys ih =>
    have ih := ih fun k' hk' => h k' (List.mem_cons_of_mem _ hk')
    rw [List.flatMap_cons, List.filter_append, ← ih, List.filter_cons]
    split_ifs with hk
    · rw [List.flatMap_cons, List.filter_append]
    · rw [List.filter_eq_nil_iff.2 fun x hx hq => hk (h k List.mem_cons_self x hx hq),
        List.nil_append]

/-- The row `a` of the composite "first `x`, then `y`" has the entries of the composite. -/
lemma RawMatrix.entry_rowComp (x y : RawMatrix S V numRed) (a c : ℕ) :
    (x.rowComp y a).entry a c = (y.mul x).entry a c := by
  refine congrArg _ (filter_flatMap_filter fun u _ z hz h => ?_)
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 hz
  exact decide_eq_true (of_decide_eq_true h).1

end RowComp

/-! ## Trivial idempotents -/

section Idem

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- Whether the idempotent of a summand is the identity of its state. -/
def checkIdemEqOne (s : RawSummand S V numRed) : Bool :=
  (normalize θ P (s.idem.sub [(1, ⟨s.state, []⟩)])).isZero

end Idem

end KLRW.Certificate
