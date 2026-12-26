/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Rigidity

/-! # The check that the complex of a certificate is a retract of another one

Let `certM` and `certT` be two raw certificates, with the complexes `M` and `T`, and let `f` and
`g` be raw matrices (`KLRW.Certificate.RawMatrix`): the entry of `f` from `a` to `b` is an element
from the state of the summand `a` of `certM` to the state of the summand `b` of `certT`, and the
entries of `g` go from the summands of `certT` to those of `certM`. This file defines computable
tests that `f` and `g` are chain maps, that `f` followed by `g` is the identity of `M`, and that `g`
followed by `f` is the identity of `T` in degree `0`. They are sound by
`KLRW/Certificate/RetractSoundness.lean`. So if the complex of `certT` is a projective resolution
and the tests succeed, then the complex of `certM` is a projective resolution of the same module,
and it needs no witness of exactness.

An entry of `f` or `g` is a morphism from the state of its source to the state of its target, like a
component of the differential. All composites are in diagrammatic order, as in
`RawCertificate.twoStep`.

## Main definitions

* `RawMatrix.rowComp x y a`: the row `a` of the composite "first `x`, then `y`".
* `checkRowEq`: the test that two raw matrices have the same entries in one row.
* `checkMapEntries`: the entries of a raw matrix go between summands of the same degree, from state
  to state, and absorb the idempotents of their targets.
* `checkChainMapRows`: a range of rows of the test that a raw matrix commutes with the
  differentials, and `checkChainMap`: the full test of a chain map.
* `checkCompEqIdemRows`: a range of rows of the test that the composite of two raw matrices is the
  matrix of the idempotents of a certificate, and `checkCompEqIdemDegreeZero`: the same for the
  summands of degree `0`.
* `checkRetraction`: the two tests of chain maps and the two tests of composites.

## Implementation notes

The rows are independent of each other. The tests of the rows take a range `lo, …, lo + n - 1`, and
`checkChainMapRows_append` and `checkCompEqIdemRows_append` join two ranges, so the rows of a large
case can be evaluated in separate modules.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [CommRing S]

/-- The row `a` of the composite "first `x`, then `y`" of two raw matrices: the composites of the
components of `x` with source `a` and the components of `y`. -/
def RawMatrix.rowComp (x y : RawMatrix S V numRed) (a : ℕ) : RawMatrix S V numRed :=
  y.mul (x.filter fun u => u.src = a)

variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [DecidableEq S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- The test that two raw matrices have the same entries in the row `a`: for every `c` that is the
target of a component, the difference of the entries from `a` to `c` straightens to zero. The words
of the row start at the state `st`, and share one table (`allZeroStepwise`). -/
def checkRowEq (st : List (StrandData V numRed)) (a : ℕ) (x y : RawMatrix S V numRed) : Bool :=
  allZeroStepwise θ P st
    (((x ++ y).map (·.tgt)).dedup.map fun c => (x.entry a c).sub (y.entry a c))

section ChainMap

variable (certS certT : RawCertificate S V numRed) (f : RawMatrix S V numRed)

/-- The test of a component `x : a → b` of a map from the complex of `certS` to that of `certT`: the
summands `a` of `certS` and `b` of `certT` exist and have the same homological degree, every word of
`x` goes from the state of `a` to the state of `b` and uses only positions in range, and
`x ; g_b = x` for the idempotent `g_b` of `b`. The test of the states is a check of the data that
soundness does not use. The idempotent of `a` need not be absorbed, see `KLRW.IsLeftChainMap`. -/
def checkMapEntry (x : RawComponent S V numRed) : Bool :=
  match certS.summands[x.src]?, certT.summands[x.tgt]? with
  | some a, some b => a.hdeg = b.hdeg && x.elt.isFromTo a.state b.state &&
      (normalize θ P ((x.elt.comp b.idem).sub x.elt)).isZero
  | _, _ => false

/-- The test of all components of a map from the complex of `certS` to that of `certT`
(`checkMapEntry`). Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkMapEntries : Bool :=
  f.all (checkMapEntry θ P certS certT)

/-- The test that the raw matrix `f` commutes with the differentials in the row of the summand `a`
of `certS`: `f` followed by the differential of `certT` is the differential of `certS` followed by
`f`. -/
def checkChainMapRow (a : ℕ) : Bool :=
  certS.summands[a]?.any fun s =>
    checkRowEq θ P s.state a (f.rowComp certT.components a)
      (RawMatrix.rowComp certS.components f a)

/-- The tests of the rows `lo, …, lo + n - 1` that `f` commutes with the differentials
(`checkChainMapRow`). Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkChainMapRows (lo n : ℕ) : Bool :=
  (List.range' lo n).all (checkChainMapRow θ P certS certT f)

/-- **The check of a chain map** from the complex of `certS` to that of `certT`: the test of the
components of `f`, and of all rows of the equation with the differentials. Not specialized, like
`RawCertificate.check`. -/
@[nospecialize]
def checkChainMap : Bool :=
  checkMapEntries θ P certS certT f && checkChainMapRows θ P certS certT f 0 certS.summands.length

variable {θ P certS certT f}

/-- Tests of two consecutive ranges of rows give the test of their union. -/
lemma checkChainMapRows_append {lo m n : ℕ} (h₁ : checkChainMapRows θ P certS certT f lo m = true)
    (h₂ : checkChainMapRows θ P certS certT f (lo + m) n = true) :
    checkChainMapRows θ P certS certT f lo (m + n) = true := by
  rw [checkChainMapRows] at h₁ h₂ ⊢
  rw [← List.range'_append_1, List.all_append, h₁, h₂, Bool.and_self]

/-- The two tests of `checkChainMap`, as separate conditions. -/
lemma checkChainMap_iff : checkChainMap θ P certS certT f = true ↔
    checkMapEntries θ P certS certT f = true ∧
      checkChainMapRows θ P certS certT f 0 certS.summands.length = true := by
  rw [checkChainMap, Bool.and_eq_true]

end ChainMap

section Composite

variable (cert : RawCertificate S V numRed) (x y : RawMatrix S V numRed)

/-- The test that the composite "first `x`, then `y`" has the row of the matrix of idempotents of
`cert` at the summand `a`: the entry from `a` to `a` is the idempotent of `a`, and all others are
zero. -/
def checkCompEqIdemRow (a : ℕ) : Bool :=
  cert.summands[a]?.any fun s => checkRowEq θ P s.state a (x.rowComp y a) [⟨a, a, s.idem⟩]

/-- The tests of the rows `lo, …, lo + n - 1` that the composite "first `x`, then `y`" is the matrix
of idempotents of `cert` (`checkCompEqIdemRow`). Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkCompEqIdemRows (lo n : ℕ) : Bool :=
  (List.range' lo n).all (checkCompEqIdemRow θ P cert x y)

/-- The test that the composite "first `x`, then `y`" is the matrix of idempotents of `cert` in the
rows of the summands of degree `0` (`checkCompEqIdemRow`). Not specialized, like
`RawCertificate.check`. -/
@[nospecialize]
def checkCompEqIdemDegreeZero : Bool :=
  (List.range cert.summands.length).all fun a =>
    (cert.summands[a]?.any fun s => s.hdeg ≠ 0) || checkCompEqIdemRow θ P cert x y a

variable {θ P cert x y}

/-- Tests of two consecutive ranges of rows give the test of their union. -/
lemma checkCompEqIdemRows_append {lo m n : ℕ} (h₁ : checkCompEqIdemRows θ P cert x y lo m = true)
    (h₂ : checkCompEqIdemRows θ P cert x y (lo + m) n = true) :
    checkCompEqIdemRows θ P cert x y lo (m + n) = true := by
  rw [checkCompEqIdemRows] at h₁ h₂ ⊢
  rw [← List.range'_append_1, List.all_append, h₁, h₂, Bool.and_self]

end Composite

section Retraction

variable (certM certT : RawCertificate S V numRed) (f g : RawMatrix S V numRed)

/-- **The check that the complex of `certM` is a retract of the complex of `certT`**, by the raw
matrices `f` from `certM` to `certT` and `g` from `certT` to `certM`: both are chain maps, `f`
followed by `g` is the matrix of idempotents of `certM`, and `g` followed by `f` is that of `certT`
on the summands of degree `0`. If both certificates pass `RawCertificate.check` and the complex of
`certT` is a projective resolution, then so is the complex of `certM`.

Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkRetraction : Bool :=
  checkChainMap θ P certM certT f && checkChainMap θ P certT certM g &&
    checkCompEqIdemRows θ P certM f g 0 certM.summands.length &&
      checkCompEqIdemDegreeZero θ P certT g f

variable {θ P certM certT f g}

/-- The four tests of `checkRetraction`, as separate conditions. -/
lemma checkRetraction_iff : checkRetraction θ P certM certT f g = true ↔
    checkChainMap θ P certM certT f = true ∧ checkChainMap θ P certT certM g = true ∧
      checkCompEqIdemRows θ P certM f g 0 certM.summands.length = true ∧
        checkCompEqIdemDegreeZero θ P certT g f = true := by
  simp only [checkRetraction, Bool.and_eq_true, and_assoc]

end Retraction

end KLRW.Certificate
