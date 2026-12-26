/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Koszul

/-! # A check of rigidity of a certificate complex

Let `D` be the differential of the complex of a raw certificate all of whose idempotents are
identities, as a matrix over the KLRW algebra (`KLRW.dMatrix`), and let `C^k` be the graded
endomorphisms of its summands that lower the homological degree by `k` (`KLRW.gradedEnd`). The
complex is *rigid* (`KLRW.IsRigid`) if every `x` in `C^1` with `D * x + x * D = 0` is of the form
`D * h - h * D` with `h` in `C^0`. This file defines a finite witness of rigidity and a Boolean
check of it; `KLRW/Certificate/RigiditySoundness.lean` proves that the check implies rigidity
over a domain.

## The witness

The free module `C^1` has the basis of the matrices `E` with one non-zero entry, from a summand
`a` to a summand `b` with `hdeg a = hdeg b + 1`, that is a word of the basis
`KLRW.Straightening.normalFormBasis` of the morphisms from the state of `a` to the state of `b`,
of degree `shift a - shift b`. A witness consists of a scalar `c` and of two linear maps `σ` and
`τ` from matrices to matrices, given by tables of their values on such basis elements, with

`c • E - c • (D * σ E - σ E * D) = τ (D * E + E * D)`

for every `E`. Then an `x` in `C^1` with `D * x + x * D = 0` satisfies
`c • (x - (D * σ x - σ x * D)) = 0`. If `c` is not a zero divisor, `x` is the commutator of `D`
with `σ x`. So `σ` is, up to the scalar, a contracting homotopy in degree `1`. The scalar is there
because `τ` may exist only over the field of fractions.

An entry of a table (`RawTableEntry`) is a basis element and its value:

* `src` and `tgt` are the indices of the summands `a` and `b`.
* `gens` are the generators of the word, in the order of `KLRW.Straightening.RawWord`: the word
  starts at the state of `src`, and the **last** generator is applied **first**. It must be
  written as normalization writes it: the crossings of a normal word (a word of `basisWords`),
  followed by the dots, with decreasing positions. An entry with other generators does not
  contribute to the map (the values of all entries of `σ` are still checked).
* `value` is a matrix, as the list of its non-zero entries: a component `(src, tgt, elt)` is the
  raw element `elt` from the state of `src` to the state of `tgt`. Components at the same place
  are added.

A basis element without an entry has the value `0`; the values of several entries for the same
basis element are added.

## Main definitions

* `RawMatrix`: matrices over the KLRW algebra as lists of components, with the operations
  `RawMatrix.mul`, `RawMatrix.smul`, and the zero test `RawMatrix.isZero`.
* `degreeWords P X Y d`: the words of degree `d` of the basis of the morphisms from `X` to `Y`.
* `RawRigidityWitness`: a witness.
* `RawRigidityWitness.defect`: the difference of the two sides of the equation for a basis
  element `E`.
* `checkRigidity`: the check. It tests that the scalar is not `0`, that the idempotents of the
  certificate are identities, that the values of `σ` are in `C^0` (`checkDegreeZeroComponent`), and
  that the defect of every basis element of `C^1` straightens to zero.

Nothing is required of the values of `τ`.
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

/-! ## The words of the basis of a given degree -/

/-- The lists that repeat each entry of `ps` some number of times, in the order of `ps`, and have
length `k`. For the black positions of a state, in decreasing order, these are the monomials of
degree `k` in the dots. -/
def dotLists : List ℕ → ℕ → List (List ℕ)
  | [], 0 => [[]]
  | [], _ + 1 => []
  | p :: ps, k => (List.range (k + 1)).flatMap fun j =>
      (dotLists ps (k - j)).map (List.replicate j p ++ ·)

/-- The words of degree `d` of the basis `KLRW.Straightening.normalFormBasis` of the morphisms
from the state `X` to the state `Y`: the crossings of a word of `basisWords X Y`, after dots on
the black strands of `X`. A dot has degree `2`, so the degree fixes the number of dots. -/
def degreeWords [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    (P : KLRWStructure Γ numRed) (X Y : List (StrandData V numRed)) (d : ℤ) :
    List (List RawGen) :=
  (basisWords X Y).flatMap fun u =>
    let r := d - gensDegree P X (u.map .cross)
    if 0 ≤ r ∧ r % 2 = 0 then
      (dotLists (blackPositions X).reverse (r / 2).toNat).map fun ds => u.map .cross ++ ds.map .dot
    else []

/-! ## The witness -/

variable (S V numRed) in
/-- An entry of a table: the value of a linear map of matrices on the matrix whose only non-zero
entry is the word with the generators `gens` from the summand `src` to the summand `tgt`. -/
structure RawTableEntry where
  /-- The index of the source summand. -/
  src : ℕ
  /-- The index of the target summand. -/
  tgt : ℕ
  /-- The generators of the word, started at the state of `src` (the last one is applied first):
  the crossings of a word of `basisWords`, after dots with decreasing positions. -/
  gens : List RawGen
  /-- The value. -/
  value : RawMatrix S V numRed

variable (S V numRed) in
/-- A witness of rigidity: a scalar `c` and the tables of two linear maps `σ` and `τ` such that
`c • E - c • (D * σ E - σ E * D) = τ (D * E + E * D)`. -/
structure RawRigidityWitness where
  /-- The scalar `c`. -/
  scalar : S
  /-- The table of the homotopy `σ`, from homological degree `-1` to homological degree `0`. -/
  sigma : List (RawTableEntry S V numRed)
  /-- The table of the map `τ`, from homological degree `-2` to homological degree `-1`. -/
  tau : List (RawTableEntry S V numRed)

/-- The value of a table on the word with the generators `gens` from the summand `a` to the
summand `b`: the sum of the values of all entries for this word. -/
def tableValue (tbl : List (RawTableEntry S V numRed)) (a b : ℕ) (gens : List RawGen) :
    RawMatrix S V numRed :=
  (tbl.filter fun e => e.src = a ∧ e.tgt = b ∧ e.gens = gens).flatMap (·.value)

section Check

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- The value on a raw matrix of the linear map with the table `tbl`: every component is
normalized, which expands it in the basis, and the values of its words are added up. -/
def applyTable (tbl : List (RawTableEntry S V numRed)) (x : RawMatrix S V numRed) :
    RawMatrix S V numRed :=
  x.flatMap fun u => (normalize θ P u.elt).flatMap fun t =>
    RawMatrix.smul t.1 (tableValue tbl u.src u.tgt t.2.gens)

/-- The difference of the two sides of the equation
`c • E - c • (D * σ E - σ E * D) = τ (D * E + E * D)` for the matrix `E` whose only non-zero
entry is the word with the generators `gens` from the summand `a`, with state `X`, to the summand
`b`. -/
def RawRigidityWitness.defect (w : RawRigidityWitness S V numRed)
    (cert : RawCertificate S V numRed) (a b : ℕ) (X : List (StrandData V numRed))
    (gens : List RawGen) : RawMatrix S V numRed :=
  let D : RawMatrix S V numRed := cert.components
  let E : RawMatrix S V numRed := [⟨a, b, [(1, ⟨X, gens⟩)]⟩]
  let h := tableValue w.sigma a b gens
  E.smul w.scalar ++ (D.mul h).smul (-w.scalar) ++ (h.mul D).smul w.scalar ++
    (applyTable θ P w.tau (D.mul E ++ E.mul D)).smul (-1)

/-- Whether the idempotent of a summand is the identity of its state. -/
def checkIdemEqOne (s : RawSummand S V numRed) : Bool :=
  (normalize θ P (s.idem.sub [(1, ⟨s.state, []⟩)])).isZero

omit [CommRing S] [DecidableEq S] in
/-- The check of a component of a value of `σ`: its summands exist and have the same homological
degree, and its element goes from the state of the source to the state of the target and is
homogeneous of the degree of a graded endomorphism of homological degree `0`. -/
def checkDegreeZeroComponent (cert : RawCertificate S V numRed) (x : RawComponent S V numRed) :
    Bool :=
  match cert.summands[x.src]?, cert.summands[x.tgt]? with
  | some a, some b => a.hdeg = b.hdeg && x.elt.isFromTo a.state b.state &&
      x.elt.isHomogeneous P (a.offset - b.offset)
  | _, _ => false

/-- The check of the equation of a witness for all basis elements from the summand `a` to the
summand `b`: if `hdeg a = hdeg b + 1`, the defect of every word of degree
`(hdeg a + offset a) - (hdeg b + offset b)` straightens to zero. -/
def checkDefects (cert : RawCertificate S V numRed) (w : RawRigidityWitness S V numRed)
    (a b : ℕ) : Bool :=
  match cert.summands[a]?, cert.summands[b]? with
  | some s, some t => s.hdeg ≠ t.hdeg + 1 ||
      (degreeWords P s.state t.state (s.hdeg + s.offset - (t.hdeg + t.offset))).all fun gens =>
        (w.defect θ P cert a b s.state gens).isZero θ P
  | _, _ => true

/-- **The check of a witness of rigidity.** The scalar is not `0`, the idempotents of the
certificate are identities, the values of `σ` are graded endomorphisms of homological degree `0`,
and the equation holds for all basis elements of homological degree `-1`. It implies rigidity if
`S` is a domain (`RawCertificate.isRigid_of_checkRigidity`). Not specialized, like
`RawCertificate.check`. -/
@[nospecialize]
def checkRigidity (cert : RawCertificate S V numRed) (w : RawRigidityWitness S V numRed) : Bool :=
  decide (w.scalar ≠ 0) && cert.summands.all (checkIdemEqOne θ P) &&
    (w.sigma.all fun e => e.value.all (checkDegreeZeroComponent P cert)) &&
    (List.range cert.summands.length).all fun a => (List.range cert.summands.length).all fun b =>
      checkDefects θ P cert w a b

end Check

end KLRW.Certificate
