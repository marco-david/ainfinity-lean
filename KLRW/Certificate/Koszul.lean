/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Homotopy

/-! # Comparison with the Koszul complex at a state: data and check

Let `T` be the complex of a raw certificate and `Y` a state at which the module resolved by `T`
does not vanish, such as a cup state. The complex `Q` of the morphisms from `Y` into `T` is then
not contractible, so there is no homotopy as in `KLRW/Certificate/Homotopy.lean`. It is a complex
of free modules over the polynomial ring `R` in the dots on the black strands of `Y`. If its
homology is the ground ring in degree `0`, on which the dots act by zero, then `Q` is homotopy
equivalent to the Koszul complex `K` of the dots, which is exact in positive degrees
(`MvPolynomial.exists_koszulD_eq`). For exactness of `Q` in positive degrees one half of this
is enough: chain maps `g : K → Q` and `p : Q → K` and a homotopy from the identity of `Q` to
`g ∘ p`. A `RawKoszulComparison` is the finite data of `g`, `p` and the homotopy, and
`checkKoszulComparison` is the finite check. Nothing is tested about `p ∘ g`. The soundness is in
`KLRW/Certificate/KoszulSoundness.lean`.

## The data

The Koszul complex has the basis $e_J$, for `J` a set of black positions of `Y`, in degree
`|J|`, with $d\, e_J = \sum_{i ∈ J} ± y_i\, e_{J ∖ \{i\}}$. The data consists of

* `lift`: for each `J`, the family $g(e_J)$ of an `R`-linear map `g : K → Q`;
* `proj`: for each basis element $ψ_{\bar v}$ of `Q` without dots, its image under an `R`-linear
  map `p : Q → K`, as a combination of the $e_J$ with polynomial coefficients;
* `hom`: for each basis element of `Q` without dots, its image under an `R`-linear map `h` and
  the expansion of its differential in the basis, as for a contracting homotopy.

## The check

`checkKoszulComparison` tests that

1. `g` is a chain map: $D\, g(e_J) = \sum_{i ∈ J} ± g(e_{J ∖ \{i\}})\, y_i$, for all `J`;
2. `p` is a chain map on the basis elements, and maps degree `n` to combinations of the $e_J$
   with `|J| = n`;
3. `D h + h D + g p = G` on the basis elements: this is `checkStateHomotopy` with the defects
   `g (p (ψ_{\bar v}))`.

Polynomials are raw (`RawPoly`): lists of monomials, each with the list of the positions of its
dots. They are compared by straightening the corresponding elements of the KLRW algebra; by the
basis theorem this is a faithful test for polynomials in the dots on black strands.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {S V : Type*} {numRed : ℕ}

/-- The positions of the black strands of a raw state, in increasing order. -/
def blackPositions (st : List (StrandData V numRed)) : List ℕ :=
  (List.range st.length).filter fun p => !isRedAt st p

lemma mem_blackPositions {st : List (StrandData V numRed)} {p : ℕ} :
    p ∈ blackPositions st ↔ p < st.length ∧ isRedAt st p = false := by
  simp [blackPositions]

lemma pairwise_blackPositions (st : List (StrandData V numRed)) :
    (blackPositions st).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

variable (S) in
/-- A raw polynomial in the dots on the strands of a state: a list of monomials, each a
coefficient and the list of the positions of its dots. -/
abbrev RawPoly := List (S × List ℕ)

namespace RawPoly

variable [CommRing S]

/-- The raw polynomial as a raw element of the KLRW algebra: its dots on the straight strands of
the state `st`. -/
def toElt (st : List (StrandData V numRed)) (f : RawPoly S) : RawElt S V numRed :=
  f.map fun t => (t.1, ⟨st, t.2.map .dot⟩)

/-- Whether all dots of the raw polynomial are on black strands of the state `st`. -/
def isValid (st : List (StrandData V numRed)) (f : RawPoly S) : Bool :=
  f.all fun t => t.2.all fun p => (blackPositions st).contains p

/-- The raw polynomial multiplied by the monomial with the coefficient `c` and dots at the
positions `ds`. -/
def mulMonomial (c : S) (ds : List ℕ) (f : RawPoly S) : RawPoly S :=
  f.map fun t => (c * t.1, ds ++ t.2)

end RawPoly

variable (S) in
/-- A raw element of the Koszul complex of the dots: a list of pairs of a set `J` of positions,
as a strictly increasing list, and a raw polynomial. It stands for the sum of the elements
$f\, e_J$. -/
abbrev RawKoszulVec := List (List ℕ × RawPoly S)

namespace RawKoszulVec

variable [CommRing S]

/-- The coefficient of $e_J$: the sum of the polynomials listed with the set `J`. -/
def component (x : RawKoszulVec S) (J : List ℕ) : RawPoly S :=
  x.flatMap fun t => if t.1 = J then t.2 else []

/-- The difference `x - y` of raw elements of the Koszul complex. -/
def sub (x y : RawKoszulVec S) : RawKoszulVec S :=
  x ++ y.map fun t => (t.1, t.2.mulMonomial (-1) [])

/-- Whether every set is a strictly increasing list of black positions of the state `st`, and
every polynomial has its dots on black strands. -/
def isValid (st : List (StrandData V numRed)) (x : RawKoszulVec S) : Bool :=
  x.all fun t => decide (t.1.Pairwise (· < ·)) &&
    (t.1.all fun p => (blackPositions st).contains p) && t.2.isValid st

/-- The sign of $e_J$ in the differential of $e_{J ∪ \{i\}}$: `-1` to the number of elements of
`J` below `i`. -/
def koszulSign (i : ℕ) (J : List ℕ) : S :=
  if (J.filter (· < i)).length % 2 = 0 then 1 else -1

/-- The Koszul differential: $d (f\, e_J) = \sum_{i ∈ J} ± y_i f\, e_{J ∖ \{i\}}$. -/
def applyD (x : RawKoszulVec S) : RawKoszulVec S :=
  x.flatMap fun t => t.1.map fun i =>
    (t.1.erase i, t.2.mulMonomial (koszulSign i (t.1.erase i)) [i])

variable [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [DecidableEq S]

/-- Whether every coefficient of the raw element of the Koszul complex straightens to zero, as
an element of the KLRW algebra with straight strands at the state `st`. -/
def isZero (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)
    (st : List (StrandData V numRed)) (x : RawKoszulVec S) : Bool :=
  (x.map (·.1)).dedup.all fun J => (normalize θ P ((x.component J).toElt st)).isZero

end RawKoszulVec

variable (S V numRed) in
/-- The data of a comparison of the complex of the morphisms from a state into the complex of a
certificate with the Koszul complex of the dots on the black strands of the state: chain maps `g`
(`lift`) and `p` (`proj`), and a homotopy from the identity to `g ∘ p` (`hom`). -/
structure RawKoszulComparison where
  /-- The state and, for each basis element, its image under the homotopy and the expansion of
  its differential. The defects are not used: they are computed from `lift` and `proj`. -/
  hom : RawStateHomotopy S V numRed
  /-- For each set `J` of black positions, the family $g(e_J)$. -/
  lift : List (List ℕ × RawVec S V numRed)
  /-- For each basis element, given by its summand and its word, its image under `p`. -/
  proj : List ((ℕ × List ℕ) × RawKoszulVec S)

namespace RawKoszulComparison

variable [CommRing S] [DecidableEq V]

/-- The family $g(e_J)$ (empty if it is not listed). -/
def liftAt (c : RawKoszulComparison S V numRed) (J : List ℕ) : RawVec S V numRed :=
  ((c.lift.find? fun t => t.1 = J).map (·.2)).getD []

/-- The image under `p` of the basis element with the word `v` at the summand `a` (empty if it is
not listed). -/
def projAt (c : RawKoszulComparison S V numRed) (a : ℕ) (v : List ℕ) : RawKoszulVec S :=
  ((c.proj.find? fun t => t.1 = (a, v)).map (·.2)).getD []

/-- The map `g` on a raw element of the Koszul complex: `g` commutes with the dots. -/
def applyLift (c : RawKoszulComparison S V numRed) (x : RawKoszulVec S) : RawVec S V numRed :=
  x.flatMap fun t => RawVec.precomp (t.2.toElt c.hom.state) (c.liftAt t.1)

/-- The map `p` on the family with the expansion `bd` in the basis: `p` commutes with the
dots. -/
def applyProj (c : RawKoszulComparison S V numRed) (bd : List (RawBoundaryTerm S)) :
    RawKoszulVec S :=
  bd.flatMap fun t => (c.projAt t.tgt t.word).map fun u => (u.1, u.2.mulMonomial t.coeff t.dots)

/-- The homotopy of the comparison, with the defect `g (p (ψ_{\bar v}))` at each entry. -/
def toStateHomotopy (c : RawKoszulComparison S V numRed) : RawStateHomotopy S V numRed where
  state := c.hom.state
  entries := c.hom.entries.map fun e =>
    { e with defect := c.applyLift (c.projAt e.src e.word) }

variable [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [DecidableEq S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- Whether `g` is a chain map at $e_J$: the differential of the family $g(e_J)$ is
$\sum_{i ∈ J} ± g(e_{J ∖ \{i\}})\, y_i$. -/
def checkLift (cert : RawCertificate S V numRed) (c : RawKoszulComparison S V numRed)
    (J : List ℕ) : Bool :=
  RawVec.isZero θ P ((RawVec.applyD cert (c.liftAt J)).sub
    (J.flatMap fun i => RawVec.precomp
      [(RawKoszulVec.koszulSign i (J.erase i), ⟨c.hom.state, [.dot i]⟩)] (c.liftAt (J.erase i))))

/-- Whether `p` is a chain map at the basis element of the entry `e`, at a summand of
homological degree `hdeg`: the image is a valid combination of the $e_J$ with `|J| = hdeg`, and
its Koszul differential is `p` of the expansion of the differential of the basis element. -/
def checkProj (c : RawKoszulComparison S V numRed) (hdeg : ℕ)
    (e : RawHomotopyEntry S V numRed) : Bool :=
  let x := c.projAt e.src e.word
  x.isValid c.hom.state && (x.all fun t => t.1.length = hdeg) &&
    RawKoszulVec.isZero θ P c.hom.state (x.applyD.sub (c.applyProj e.boundary))

end RawKoszulComparison

variable [CommRing S] [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  [DecidableEq S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- The check of a comparison with the Koszul complex at a state: the maps `g` and `p` are chain
maps, and `D h + h D + g p = G` on the basis elements without dots. -/
def checkKoszulComparison (cert : RawCertificate S V numRed)
    (c : RawKoszulComparison S V numRed) : Bool :=
  checkStateHomotopy θ P cert c.toStateHomotopy &&
    ((blackPositions c.hom.state).sublists.all fun J => c.checkLift θ P cert J) &&
    (List.range cert.summands.length).all fun a =>
      match cert.summands[a]? with
      | some s => (basisWords s.state c.hom.state).all fun v =>
          match c.hom.entry? a v with
          | some e => c.checkProj θ P s.hdeg e
          | none => false
      | none => false

end KLRW.Certificate
