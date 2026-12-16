/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Basic
public import KLRW.Straightening.BasisWords

/-! # Raw certificates of contracting homotopies

A checked certificate is a complex of formal direct summands of the KLRW category
(`RawCertificate.toChainComplex`). To show that it is exact, fix a state `Y` and consider the
morphisms from `Y` into the complex: families `z_a : Y → X_a` over the summands `a`, with the
differential `D` that composes with the components of the certificate and the idempotent `G`
that composes with the idempotents of the summands
(`CategoryTheory.IdempotentSumComplex.homD`, `homIdem`). The complex of the certificate is exact
where, for every state `Y`, this complex of modules over the coefficient ring is.

By the basis theorem, the morphisms from `Y` to `X_a` have the basis $ψ_{\bar v}\, y^e$
(`KLRW.conormalBasis`): dots at `Y`, followed by the reversed crossings of a normal word `v`
from `X_a` to `Y`. Composing with a fixed morphism commutes with adding dots at `Y`. So a map
`h` that commutes with adding dots at `Y` is given by its values on the basis elements without
dots, and the identity `D h + h D = G` only has to be checked on these. A
`RawStateHomotopy` is this finite data, and `checkStateHomotopy` is the finite check.

## The data

For each summand `a` and each normal word `v` from the state of `a` to `Y`, an entry
(`RawHomotopyEntry`) gives

* `image`: the family `h (ψ_{\bar v})`;
* `boundary`: the expansion of the family `D (ψ_{\bar v})` in the basis, as a list of terms
  `coeff · ψ_{\bar w} y^{dots}` at the summand `tgt`;
* `defect`: a family `r (ψ_{\bar v})`, empty for a contracting homotopy. With defects the data
  describes `D h + h D + r = G`, which is used to compare the complex with a smaller one.

## The check

`checkEntry` tests, by straightening:

1. `D (ψ_{\bar v})` is the family given by `boundary`;
2. `D (image) + h (boundary) + defect = G (ψ_{\bar v})`, where `h (boundary)` is computed from
   the images of the other entries, composed with the dots.

`checkStateHomotopy` runs `checkEntry` for all summands and all words of the basis
(`KLRW.Straightening.basisWords`).

Families are raw (`RawVec`): lists of pairs of a summand index and a raw element. All composites
are in diagrammatic order.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {S V : Type*} {numRed : ℕ}

/-- A raw family of morphisms from a state into the summands of a certificate: a list of pairs
of a summand index and a raw element from the state to the state of that summand. The component
at a summand is the sum of the elements listed with its index. -/
abbrev RawVec (S V : Type*) (numRed : ℕ) := List (ℕ × RawElt S V numRed)

namespace RawVec

variable [CommRing S]

/-- The component of a raw family at the summand `c`: the sum of the elements listed with the
index `c`. -/
def component (x : RawVec S V numRed) (c : ℕ) : RawElt S V numRed :=
  x.flatMap fun t => if t.1 = c then t.2 else []

/-- The difference `x - y` of raw families. -/
def sub (x y : RawVec S V numRed) : RawVec S V numRed :=
  x ++ y.map fun t => (t.1, RawElt.smul (-1) t.2)

variable [DecidableEq V]

/-- The raw family `x` composed with the raw element `u` from the left: first `u`, then the
elements of `x`. -/
def precomp (u : RawElt S V numRed) (x : RawVec S V numRed) : RawVec S V numRed :=
  x.map fun t => (t.1, u.comp t.2)

/-- The differential of a raw family: each element at a summand `a` is composed with every
component of the certificate with source `a`. -/
def applyD (cert : RawCertificate S V numRed) (x : RawVec S V numRed) : RawVec S V numRed :=
  x.flatMap fun t => (cert.outgoing t.1).map fun y => (y.tgt, t.2.comp y.elt)

/-- The raw family `x` composed with the idempotents of the summands. Elements at indices that
are not summands are dropped. -/
def applyIdem (cert : RawCertificate S V numRed) (x : RawVec S V numRed) : RawVec S V numRed :=
  x.filterMap fun t => cert.summands[t.1]?.map fun s => (t.1, t.2.comp s.idem)

/-- Whether every element of the raw family goes from the state `st` to the state of its
summand, using only positions in range. -/
def IsFrom (cert : RawCertificate S V numRed) (st : List (StrandData V numRed))
    (x : RawVec S V numRed) : Bool :=
  x.all fun t =>
    match cert.summands[t.1]? with
    | some s => t.2.IsFromTo st s.state
    | none => false

variable [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [DecidableEq S]

/-- Whether every component of the raw family straightens to zero. -/
def IsZero (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) (fuel : ℕ)
    (x : RawVec S V numRed) : Bool :=
  (x.map (·.1)).dedup.all fun c => (normalize θ P fuel (x.component c)).IsZero

end RawVec

/-- The raw word of the basis element $ψ_{\bar v}\, y^{ds}$ of the morphisms from the state `st`:
dots at the positions `ds`, followed by the crossings of the word `v` in reversed order. -/
def conormalWord (st : List (StrandData V numRed)) (ds v : List ℕ) : RawWord V numRed :=
  ⟨st, v.reverse.map .cross ++ ds.map .dot⟩

variable (S) in
/-- A term of the expansion of a family of morphisms in the basis: the basis element
$ψ_{\bar w}\, y^{dots}$ at the summand `tgt`, with the coefficient `coeff`. -/
structure RawBoundaryTerm where
  /-- The index of the summand. -/
  tgt : ℕ
  /-- The coefficient. -/
  coeff : S
  /-- The positions of the dots. -/
  dots : List ℕ
  /-- The crossing word, a normal word from the state of the summand `tgt`. -/
  word : List ℕ

variable (S V numRed) in
/-- The entry of a homotopy for one basis element $ψ_{\bar v}$ at the summand `src`. -/
structure RawHomotopyEntry where
  /-- The index of the summand. -/
  src : ℕ
  /-- The crossing word `v`, a normal word from the state of the summand `src`. -/
  word : List ℕ
  /-- The value of the homotopy on the basis element. -/
  image : RawVec S V numRed
  /-- The expansion of the differential of the basis element in the basis. -/
  boundary : List (RawBoundaryTerm S)
  /-- The value of the defect on the basis element; empty for a contracting homotopy. -/
  defect : RawVec S V numRed

variable (S V numRed) in
/-- The data of a homotopy on the morphisms from the state `state` into the complex of a
certificate: one entry for each summand and each word of the basis. -/
structure RawStateHomotopy where
  /-- The state `Y`. -/
  state : List (StrandData V numRed)
  /-- The entries. -/
  entries : List (RawHomotopyEntry S V numRed)

section Check

variable [CommRing S] [DecidableEq V]

/-- The entry of the basis element with the word `v` at the summand `a`, if there is one. -/
def RawStateHomotopy.entry? (hom : RawStateHomotopy S V numRed) (a : ℕ) (v : List ℕ) :
    Option (RawHomotopyEntry S V numRed) :=
  hom.entries.find? fun e => e.src = a && e.word = v

/-- The value of the homotopy on the basis element with the word `v` at the summand `a`. -/
def RawStateHomotopy.image (hom : RawStateHomotopy S V numRed) (a : ℕ) (v : List ℕ) :
    RawVec S V numRed :=
  ((hom.entry? a v).map (·.image)).getD []

/-- The value of the defect on the basis element with the word `v` at the summand `a`. -/
def RawStateHomotopy.defect (hom : RawStateHomotopy S V numRed) (a : ℕ) (v : List ℕ) :
    RawVec S V numRed :=
  ((hom.entry? a v).map (·.defect)).getD []

/-- The raw family with the expansion `bd` in the basis of the morphisms from `st`. -/
def boundaryVec (st : List (StrandData V numRed)) (bd : List (RawBoundaryTerm S)) :
    RawVec S V numRed :=
  bd.map fun t => (t.tgt, [(t.coeff, conormalWord st t.dots t.word)])

/-- The value of the homotopy on the family with the expansion `bd` in the basis: the homotopy
commutes with dots at the state. -/
def RawStateHomotopy.applyBoundary (hom : RawStateHomotopy S V numRed)
    (bd : List (RawBoundaryTerm S)) : RawVec S V numRed :=
  bd.flatMap fun t =>
    RawVec.precomp [(t.coeff, ⟨hom.state, t.dots.map .dot⟩)] (hom.image t.tgt t.word)

/-- Whether the term `t` is a multiple of a basis element of the morphisms from the state `st`:
its summand exists, its word is a word of the basis, and its dots are on black strands of
`st`. -/
def checkBoundaryTerm (cert : RawCertificate S V numRed) (st : List (StrandData V numRed))
    (t : RawBoundaryTerm S) : Bool :=
  match cert.summands[t.tgt]? with
  | some s => isBasisWord s.state st t.word && t.dots.all fun p => p < st.length && !isRedAt st p
  | none => false

/-- Build the data of a contracting homotopy at the state `st` from compact data: for each basis
element, `(src, word, image, boundary)`, where the image and the boundary are expansions in the
basis, with terms `(tgt, coeff, dots, word)`. All defects are empty. -/
def RawStateHomotopy.ofCompact (st : List (StrandData V numRed))
    (entries : List (ℕ × List ℕ × List (ℕ × S × List ℕ × List ℕ) ×
      List (ℕ × S × List ℕ × List ℕ))) : RawStateHomotopy S V numRed where
  state := st
  entries := entries.map fun e =>
    { src := e.1
      word := e.2.1
      image := boundaryVec st (e.2.2.1.map fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩)
      boundary := e.2.2.2.map fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
      defect := [] }

variable [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [DecidableEq S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) (fuel : ℕ)

/-- The check of one entry of a homotopy: the image and the defect are families of morphisms
from the state, the boundary is a combination of basis elements and is the differential of the
basis element, and `D (image) + h (boundary) + defect` is the basis element composed with the
idempotent of its summand. -/
def checkEntry (cert : RawCertificate S V numRed) (hom : RawStateHomotopy S V numRed)
    (e : RawHomotopyEntry S V numRed) : Bool :=
  let b : RawVec S V numRed := [(e.src, [(1, conormalWord hom.state [] e.word)])]
  RawVec.IsFrom cert hom.state e.image && RawVec.IsFrom cert hom.state e.defect &&
    e.boundary.all (checkBoundaryTerm cert hom.state) &&
    RawVec.IsZero θ P fuel ((RawVec.applyD cert b).sub (boundaryVec hom.state e.boundary)) &&
    RawVec.IsZero θ P fuel
      ((RawVec.applyD cert e.image ++ hom.applyBoundary e.boundary ++ e.defect).sub
        (RawVec.applyIdem cert b))

/-- The check of a homotopy at a state: the state is an object, and for every summand and every
word of the basis of the morphisms from the state to the summand there is an entry that passes
`checkEntry`. -/
def checkStateHomotopy (cert : RawCertificate S V numRed) (hom : RawStateHomotopy S V numRed) :
    Bool :=
  RawState.IsValid P hom.state &&
    (List.range cert.summands.length).all fun a =>
      match cert.summands[a]? with
      | some s =>
        (basisWords s.state hom.state).all fun v =>
          match hom.entry? a v with
          | some e => checkEntry θ P fuel cert hom e
          | none => false
      | none => false

end Check

end KLRW.Certificate
