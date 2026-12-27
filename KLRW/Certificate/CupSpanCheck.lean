/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Soundness

/-! # The check of a witness of spanning morphisms into the first summand

Let a certificate have its first summand at the object `X`, the only one of degree `0`. A
`RawSpanWitness` is a finite set of data which shows that some morphisms `φ_j : Y_j → X` span the
morphisms into `X` modulo the composites `h ≫ d_a` with the components `d_a` of the differential
into the first summand:

* the morphisms `φ_j`, the first of them the identity of `X`;
* known boundaries `b_i`, each with an expression as a sum of composites `h ≫ d_a`;
* for every `j` and every generator `s` of the algebra that ends at `Y_j` (a dot, or a crossing) a
  row: an expression of `s ≫ φ_j` as a combination of the `φ_j'`, of composites `h ≫ d_a` and of
  composites `h ≫ b_i`.

This file defines the data and its computable check. `KLRW/Certificate/CupSpan.lean` proves that
the check is sound.

## Main definitions

* `KLRW.Certificate.RawSpanRow`, `KLRW.Certificate.RawSpanWitness`: the data.
* `KLRW.Certificate.checkSpanWitness`: its check.

The check is a Boolean function. This file does not evaluate it; a file that evaluates it with
`native_decide` must say so (see `AGENTS.md`).
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {S V : Type*} {numRed : ℕ}

variable (S V numRed) in
/-- A row of a `RawSpanWitness`: the expression of a composite `s ≫ φ_j` as the combination
`∑ c • φ_j'` over the pairs `(c, j')` of `span`, plus the sum of the composites `h ≫ d_a` over
the pairs `(a, h)` of `boundary`, where `d_a` is the component of the differential from the
summand `a` to the first summand, plus the sum of the composites `h ≫ b_i` over the pairs
`(i, h)` of `known`, where `b_i` is the `i`-th known boundary of the witness. -/
structure RawSpanRow where
  /-- The combination of spanning morphisms: pairs of a coefficient and an index. -/
  span : List (S × ℕ)
  /-- The boundary: pairs of a summand `a` and a morphism `h` into the state of `a`. -/
  boundary : List (ℕ × RawElt S V numRed)
  /-- The multiples of known boundaries: pairs of an index `i` and a morphism `h` into the
  source state of the `i`-th known boundary. -/
  known : List (ℕ × RawElt S V numRed)

variable (S V numRed) in
/-- A witness that morphisms `φ_j` span the morphisms into the first summand of a certificate
modulo the boundaries: the `φ_j` with their source states, a list of known boundaries, and for
every `j` one row for every generator that ends at the source state of `φ_j`. The rows are a
function, so that a witness may store them or compute them. -/
structure RawSpanWitness where
  /-- The spanning morphisms: pairs of a state `Y_j` and a raw element from `Y_j` to the state
  of the first summand. -/
  spanning : List (List (StrandData V numRed) × RawElt S V numRed)
  /-- The known boundaries: raw elements `b`, each with pairs `(a, h)` of a summand `a` and a
  morphism `h` such that `b` is the sum of the composites `h ≫ d_a`. For a cup state these are
  the dots on the strands of the first summand. -/
  known : List (RawElt S V numRed × List (ℕ × RawElt S V numRed))
  /-- The rows: `row j p` for the dot at the position `p` of the state `Y_j`, and
  `row j (n + k)` for the crossing at the position `k`, where `n` is the number of strands. -/
  row : ℕ → ℕ → RawSpanRow S V numRed

variable [DecidableEq V] [CommRing S]

/-- The raw element `∑ h ≫ d_a` of a list of pairs `(a, h)`, for the components `d_a` of the
differential of a certificate into its first summand. -/
def boundaryElt (cert : RawCertificate S V numRed) (l : List (ℕ × RawElt S V numRed)) :
    RawElt S V numRed :=
  l.flatMap fun t => RawElt.comp t.2 (cert.dElt t.1 0)

/-- The raw element of a row: `∑ c • φ_j' + ∑ h ≫ d_a + ∑ h ≫ b_i`. An index out of range
contributes nothing. -/
def RawSpanRow.elt (cert : RawCertificate S V numRed)
    (spanning : Array (List (StrandData V numRed) × RawElt S V numRed))
    (known : Array (RawElt S V numRed × List (ℕ × RawElt S V numRed)))
    (row : RawSpanRow S V numRed) : RawElt S V numRed :=
  (row.span.flatMap fun t => RawElt.smul t.1 ((spanning[t.2]?.map (·.2)).getD [])) ++
    boundaryElt cert row.boundary ++
    row.known.flatMap fun t => RawElt.comp t.2 ((known[t.1]?.map (·.1)).getD [])

/-- Whether every pair `(a, h)` of a list names a summand `a` of the certificate of degree `1`. -/
def isBoundaryList (cert : RawCertificate S V numRed) (l : List (ℕ × RawElt S V numRed)) :
    Bool :=
  l.all fun t => cert.summands[t.1]?.any fun s => decide (s.hdeg = 1)

variable [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [DecidableEq S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- The check of a known boundary `b` with its pairs `(a, h)`: the summands `a` have degree
`1`, and `b` straightens to the same element as `∑ h ≫ d_a`. -/
def checkKnownBoundary (cert : RawCertificate S V numRed)
    (b : RawElt S V numRed × List (ℕ × RawElt S V numRed)) : Bool :=
  isBoundaryList cert b.2 && (normalize θ P (b.1.sub (boundaryElt cert b.2))).isZero

/-- The check of one row: the summands of its boundary have degree `1`, and the composite of
the generator `g`, from the state `g.apply Y` to `Y`, with the morphism `φ` from `Y` straightens
to the same element as the row. -/
def checkSpanRow (cert : RawCertificate S V numRed)
    (spanning : Array (List (StrandData V numRed) × RawElt S V numRed))
    (known : Array (RawElt S V numRed × List (ℕ × RawElt S V numRed)))
    (Y : List (StrandData V numRed)) (φ : RawElt S V numRed) (g : RawGen)
    (row : RawSpanRow S V numRed) : Bool :=
  isBoundaryList cert row.boundary &&
    (normalize θ P
      ((RawElt.comp [(1, ⟨g.apply Y, [g]⟩)] φ).sub (row.elt cert spanning known))).isZero

/-- The check of the rows of one spanning morphism `φ`, from the state `Y`: the row `row p` of
the dot at every position `p` of `Y`, and the row `row (n + k)` of the crossing at every
position `k`, where `n` is the number of strands of `Y`. -/
def checkSpanRows (cert : RawCertificate S V numRed)
    (spanning : Array (List (StrandData V numRed) × RawElt S V numRed))
    (known : Array (RawElt S V numRed × List (ℕ × RawElt S V numRed)))
    (Y : List (StrandData V numRed)) (φ : RawElt S V numRed)
    (row : ℕ → RawSpanRow S V numRed) : Bool :=
  ((List.range Y.length).all fun p =>
      checkSpanRow θ P cert spanning known Y φ (.dot p) (row p)) &&
    (List.range (Y.length - 1)).all fun k =>
      checkSpanRow θ P cert spanning known Y φ (.cross k) (row (Y.length + k))

/-- The check of a `RawSpanWitness` for a certificate with first summand at the state `X`:

* the first spanning morphism is the identity of `X`;
* every spanning morphism goes from its state to `X`;
* the known boundaries pass `checkKnownBoundary`;
* the rows of every spanning morphism pass `checkSpanRows`.

Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkSpanWitness (cert : RawCertificate S V numRed) (w : RawSpanWitness S V numRed) :
    Bool :=
  let spanning := w.spanning.toArray
  let known := w.known.toArray
  match cert.summands.head? with
  | none => false
  | some s =>
    (w.spanning.head?.any fun t => decide (t.1 = s.state) &&
        (normalize θ P (t.2.sub [(1, ⟨s.state, []⟩)])).isZero) &&
      (w.spanning.all fun t => t.2.isFromTo t.1 s.state) &&
      (w.known.all fun b => checkKnownBoundary θ P cert b) &&
      w.spanning.zipIdx.all fun tj =>
        checkSpanRows θ P cert spanning known tj.1.1 tj.1.2 (w.row tj.2)

end KLRW.Certificate
