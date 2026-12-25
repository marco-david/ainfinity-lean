/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Parallel
public import KLRW.Straightening.StepTable

/-! # Raw certificates for complexes over the KLRW algebra

A raw certificate describes a complex of graded projective modules over the KLRW algebra
(for instance a projective resolution computed by an external program): a list of summands
`P_a = (KLRW algebra) g_a`, each given by a state, an idempotent `g_a` from that state to itself,
a homological degree and a grading shift, and a list of components of the differential, each
an element `x : a → b` of the KLRW category. The differential from `a` to `b` is the sum of all
components with source `a` and target `b`.

`RawCertificate.check` verifies, by straightening (`KLRW.Straightening.normalize`), everything
that makes this a complex. Straightening is defined by well-founded recursion, which the kernel
does not evaluate, so the checks are evaluated in compiled code (`native_decide`). The check is
split into named sub-checks, which a soundness proof can consume one at a time and which can be
evaluated in separate theorems. The rows of `d ≫ d = 0`, which are most of the work, straighten
one generator at a time with a table of the words met (`KLRW.Straightening.allZeroStepwise`).

All composites are in diagrammatic order: `RawElt.comp x y` is "first `x`, then `y`".

## Implementation notes

The summands and the components of a certificate are lists, and the checks are stated with
lookups in these lists: `cert.summands[a]?` and `cert.outgoing a`, a pass over all components.
For a certificate with 10⁵ components these lookups would be most of the time of a check. So
compiled code runs `checkComponents` and `checkRows` in the forms `checkComponentsImpl` and
`checkRowsImpl`, which read the summands from an array and the components with a given source
from a table (`RawCertificate.outgoingTable`). The theorems
`checkComponents_eq_checkComponentsImpl` and `checkRows_eq_checkRowsImpl` (`csimp` lemmas) say
that these are the same functions, so no statement refers to the implementations.

## Soundness

`KLRW/Certificate/Soundness.lean` proves what the checks mean. Write `interp` for the
interpretation of raw elements in `KLRWAlg θ P` and `e_a` for `interp g_a`.

* `checkSummand θ P s = true` → the state of `s` is a `KLRWObject P` `M`, the idempotent
  `g` lies in `klrwHom θ M M`, and `interp g * interp g = interp g`.
* `checkComponent θ P cert x = true` → the indices of `x` are in range, `x` lies in
  `klrwHom θ M_a M_b`, `h_a = h_b + 1`, and `e_b * interp x * e_a = interp x`.
* `checkRow θ P cert a = true` → for every `c`, the composite `d ≫ d` from `a` to `c`
  vanishes.

Hence a certificate that passes the check is a chain complex of formal direct summands of the
KLRW category (`RawCertificate.toChainComplex`).

The checks also test that idempotents are homogeneous of degree `0` and components of degree
`1 + offset_a - offset_b`, on raw words. `KLRW/Certificate/Grading.lean` shows that these are
then homogeneous elements of these degrees for the `q`-grading `KLRW.KLRWAlg.grading`.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {S V : Type*} {numRed : ℕ}

variable (S V numRed) in
/-- A summand of a raw certificate: the projective module of the idempotent `idem`, an element
from `state` to itself, in homological degree `hdeg`, with grading shift `offset`. `label` is a
free-form type label coming from the data (not checked). -/
structure RawSummand where
  /-- The state (object) of the summand. -/
  state : List (StrandData V numRed)
  /-- The idempotent, from `state` to `state`. -/
  idem : RawElt S V numRed
  /-- The homological degree. -/
  hdeg : ℕ
  /-- The grading shift. -/
  offset : ℤ
  /-- A type label from the data. -/
  label : ℕ

variable (S V numRed) in
/-- A component of the differential of a raw certificate: an element from the state of the
summand `src` to the state of the summand `tgt` (indices into `RawCertificate.summands`). -/
structure RawComponent where
  /-- The index of the source summand. -/
  src : ℕ
  /-- The index of the target summand. -/
  tgt : ℕ
  /-- The element, from the state of `src` to the state of `tgt`. -/
  elt : RawElt S V numRed

variable (S V numRed) in
/-- A raw certificate: summands and the components of the differential. -/
structure RawCertificate where
  /-- The summands. -/
  summands : List (RawSummand S V numRed)
  /-- The components of the differential. -/
  components : List (RawComponent S V numRed)

/-- A raw element given by its terms `(coefficient, generators)`, all starting at `src`, with
the coefficients mapped along `f`. -/
def rawEltOfTerms {R : Type*} (f : R → S) (src : List (StrandData V numRed))
    (terms : List (R × List RawGen)) : RawElt S V numRed :=
  terms.map fun t => (f t.1, ⟨src, t.2⟩)

/-- Build a raw certificate from compact data: summands as `(state, hdeg, offset, label,
idempotent terms)` and components as `(src, tgt, terms)`, where the terms are pairs
`(coefficient, generators)` whose words start at the state of the (source) summand, and the
coefficients are mapped along `f`. -/
def RawCertificate.ofCompact {R : Type*} (f : R → S)
    (summands : List (List (StrandData V numRed) × ℕ × ℤ × ℕ × List (R × List RawGen)))
    (components : List (ℕ × ℕ × List (R × List RawGen))) : RawCertificate S V numRed where
  summands := summands.map fun s =>
    { state := s.1, idem := rawEltOfTerms f s.1 s.2.2.2.2, hdeg := s.2.1, offset := s.2.2.1,
      label := s.2.2.2.1 }
  components := components.map fun c =>
    { src := c.1, tgt := c.2.1,
      elt := rawEltOfTerms f ((summands[c.1]?.map (·.1)).getD []) c.2.2 }

/-- The components with source `a`. -/
def RawCertificate.outgoing (cert : RawCertificate S V numRed) (a : ℕ) :
    List (RawComponent S V numRed) :=
  cert.components.filter fun x => x.src = a

/-- The components sorted by their source, in one pass: the entry `a` of the table is
`cert.outgoing a`, for every summand `a` (`RawCertificate.outgoingFrom_outgoingTable`). -/
def RawCertificate.outgoingTable (cert : RawCertificate S V numRed) :
    Array (List (RawComponent S V numRed)) :=
  cert.components.foldr (fun x t => t.modify x.src (x :: ·))
    (Array.replicate cert.summands.length [])

/-- The components with source `a`, read from a table where it has an entry for `a`. With the
table `cert.outgoingTable` this is `cert.outgoing a`
(`RawCertificate.outgoingFrom_outgoingTable`). -/
def RawCertificate.outgoingFrom (cert : RawCertificate S V numRed)
    (table : Array (List (RawComponent S V numRed))) (a : ℕ) : List (RawComponent S V numRed) :=
  if a < table.size then table.getD a [] else cert.outgoing a

/-- Sorting a list of components into a table by their sources keeps the size of the table. -/
lemma size_foldr_modify_src (l : List (RawComponent S V numRed))
    (t : Array (List (RawComponent S V numRed))) :
    (l.foldr (fun x t => t.modify x.src (x :: ·)) t).size = t.size := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.foldr_cons, Array.size_modify, ih]

/-- Sorting a list of components into a table by their sources puts the components with source
`a` in front of the entry `a`, in their order. -/
lemma getD_foldr_modify_src (l : List (RawComponent S V numRed))
    (t : Array (List (RawComponent S V numRed))) {a : ℕ} (ha : a < t.size) :
    (l.foldr (fun x t => t.modify x.src (x :: ·)) t).getD a [] =
      l.filter (fun x => x.src = a) ++ t.getD a [] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hsize := (size_foldr_modify_src l t).symm ▸ ha
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsize, Option.getD_some] at ih
    rw [Array.getD_eq_getD_getElem?, List.foldr_cons, Array.getElem?_modify,
      Array.getElem?_eq_getElem hsize, List.filter_cons]
    by_cases hx : x.src = a <;> simp [hx, ih]

/-- The table of the components by their source gives `cert.outgoing`. -/
@[simp]
lemma RawCertificate.outgoingFrom_outgoingTable (cert : RawCertificate S V numRed) (a : ℕ) :
    cert.outgoingFrom cert.outgoingTable a = cert.outgoing a := by
  by_cases ha : a < cert.outgoingTable.size
  · simp only [outgoingFrom, ha, ↓reduceIte]
    unfold outgoingTable at ha ⊢
    rw [size_foldr_modify_src] at ha
    rw [getD_foldr_modify_src _ _ ha, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split_ifs <;> simp [outgoing]
  · simp only [outgoingFrom, ha, ↓reduceIte]

section Check

variable [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable [CommRing S] [DecidableEq S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- The check of a summand: its state is a valid object, its idempotent goes from the state to
itself, uses only positions in range, is homogeneous of degree `0`, and is idempotent. -/
def checkSummand (s : RawSummand S V numRed) : Bool :=
  RawState.isValid P s.state && s.idem.isFromTo s.state s.state &&
    s.idem.isHomogeneous P 0 &&
    (normalize θ P ((s.idem.comp s.idem).sub s.idem)).isZero

/-- The check of a component `x` between the summands `a` and `b`, which both have to exist:
`h_a = h_b + 1`, every word of `x` goes from the state of `a` to the state of `b` and uses only
positions in range, `x` is homogeneous of degree `1 + offset_a - offset_b`, and
`g_a ; x ; g_b = x`. -/
def checkComponentBetween (x : RawComponent S V numRed) :
    Option (RawSummand S V numRed) → Option (RawSummand S V numRed) → Bool
  | some a, some b =>
    a.hdeg = b.hdeg + 1 && x.elt.isFromTo a.state b.state &&
      x.elt.isHomogeneous P (1 + a.offset - b.offset) &&
      (normalize θ P (((a.idem.comp x.elt).comp b.idem).sub x.elt)).isZero
  | _, _ => false

/-- The check of a component `x : a → b`: the summands `a` and `b` exist, `h_a = h_b + 1`, every
word of `x` goes from the state of `a` to the state of `b` and uses only positions in range, `x`
is homogeneous of degree `1 + offset_a - offset_b`, and `g_a ; x ; g_b = x`. -/
def checkComponent (cert : RawCertificate S V numRed) (x : RawComponent S V numRed) : Bool :=
  checkComponentBetween θ P x cert.summands[x.src]? cert.summands[x.tgt]?

/-- The paths of two steps of the differential that start at the summand `a`: the pairs of a
component `x` with source `a` and a component `y` with source `x.tgt`. -/
def RawCertificate.twoStepPaths (cert : RawCertificate S V numRed) (a : ℕ) :
    List (RawComponent S V numRed × RawComponent S V numRed) :=
  (cert.outgoing a).flatMap fun x => (cert.outgoing x.tgt).map fun y => (x, y)

/-- The composite `d ≫ d` from the summand `a` to the summand `c`: the sum of `x ; y` over all
components `x` with source `a` and `y` with source `x.tgt` and target `c`. -/
def RawCertificate.twoStep (cert : RawCertificate S V numRed) (a c : ℕ) : RawElt S V numRed :=
  ((cert.twoStepPaths a).filter fun p => p.2.tgt = c).flatMap fun p => p.1.elt.comp p.2.elt

/-- The summands reachable from `a` in two steps of the differential, without repeats. For every
other `c`, `cert.twoStep a c` is the empty sum. -/
def RawCertificate.twoStepTargets (cert : RawCertificate S V numRed) (a : ℕ) : List ℕ :=
  ((cert.twoStepPaths a).map (·.2.tgt)).dedup

/-- The check of the row `a` of `d ≫ d = 0`: for every `c` reachable in two steps, the composite
`cert.twoStep a c` straightens to zero. The paths of two steps from `a` are computed once for
the row, not once for every `c`: finding them reads all components of the certificate. The
composites are straightened one generator at a time, with one table for the row
(`allZeroStepwise`): their words start at the state of the summand `a`. -/
def checkRow (cert : RawCertificate S V numRed) (a : ℕ) : Bool :=
  let paths := cert.twoStepPaths a
  allZeroStepwise θ P ((cert.summands[a]?.map (·.state)).getD [])
    (((paths.map (·.2.tgt)).dedup).map fun c =>
      (paths.filter fun p => p.2.tgt = c).flatMap fun p => p.1.elt.comp p.2.elt)

omit [Fintype V] in
/-- The check of the row `a` in terms of `twoStepTargets` and `twoStep`. -/
lemma checkRow_eq (cert : RawCertificate S V numRed) (a : ℕ) :
    checkRow θ P cert a =
      (cert.twoStepTargets a).all fun c => (normalizeStepwise θ P (cert.twoStep a c)).isZero := by
  rw [checkRow, allZeroStepwise_eq_all, List.all_map]
  rfl

/-- The check of all summands. -/
def checkSummands (cert : RawCertificate S V numRed) : Bool :=
  cert.summands.all (checkSummand θ P)

/-- The check of all components. -/
def checkComponents (cert : RawCertificate S V numRed) : Bool :=
  cert.components.all (checkComponent θ P cert)

/-- The check of `checkComponents`, as compiled code runs it
(`checkComponents_eq_checkComponentsImpl`): the summands are read from an array. In the list
`cert.summands`, reading the summand `a` takes `a` steps, which is most of the time of this
check when the certificate has 10⁴ summands or more. Not specialized, like
`RawCertificate.check`. -/
@[nospecialize]
def checkComponentsImpl (cert : RawCertificate S V numRed) : Bool :=
  let summands := cert.summands.toArray
  cert.components.all fun x => checkComponentBetween θ P x summands[x.src]? summands[x.tgt]?

/-- In compiled code, `checkComponents` reads the summands from an array. -/
@[csimp]
theorem checkComponents_eq_checkComponentsImpl : @checkComponents = @checkComponentsImpl := by
  funext S V numRed _ Γ _ _ _ θ P cert
  simp only [checkComponentsImpl, List.getElem?_toArray]
  rfl

/-- The check of the rows `lo, lo + 1, …, lo + n - 1` of `d ≫ d = 0`. The rows are checked one
after the other, not as parallel tasks (`allAsync`): a row reads all components of the
certificate several times, and threads that share the certificate slow each other down. -/
def checkRows (cert : RawCertificate S V numRed) (lo n : ℕ) : Bool :=
  (List.range' lo n).all (checkRow θ P cert)

/-- The check of `checkRows`, as compiled code runs it (`checkRows_eq_checkRowsImpl`): the
components are sorted by their source once (`RawCertificate.outgoingTable`), and the paths of
two steps of a row are read from this table. In `checkRows` every row passes over all
components once for each of its components, which is most of the time of a check when the
certificate has 10⁵ components or more. Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkRowsImpl (cert : RawCertificate S V numRed) (lo n : ℕ) : Bool :=
  let table := cert.outgoingTable
  (List.range' lo n).all fun a =>
    let paths := (cert.outgoingFrom table a).flatMap fun x =>
      (cert.outgoingFrom table x.tgt).map fun y => (x, y)
    allZeroStepwise θ P ((cert.summands[a]?.map (·.state)).getD [])
      (((paths.map (·.2.tgt)).dedup).map fun c =>
        (paths.filter fun p => p.2.tgt = c).flatMap fun p => p.1.elt.comp p.2.elt)

/-- In compiled code, `checkRows` reads the components of a summand from a table. -/
@[csimp]
theorem checkRows_eq_checkRowsImpl : @checkRows = @checkRowsImpl := by
  funext S V numRed _ Γ _ _ _ θ P cert lo n
  simp only [checkRowsImpl, RawCertificate.outgoingFrom_outgoingTable]
  rfl

omit [Fintype V] in
/-- The rows can be checked in consecutive blocks (for instance in separate kernel checks). -/
lemma checkRows_add (cert : RawCertificate S V numRed) (lo m n : ℕ) :
    checkRows θ P cert lo (m + n) =
      (checkRows θ P cert lo m && checkRows θ P cert (lo + m) n) := by
  simp [checkRows, ← List.range'_append_1, List.all_append]

omit [Fintype V] in
variable {θ P} in
/-- Checks of two consecutive ranges of rows give the check of their union. -/
lemma checkRows_append {cert : RawCertificate S V numRed} {lo m n : ℕ}
    (h₁ : checkRows θ P cert lo m = true) (h₂ : checkRows θ P cert (lo + m) n = true) :
    checkRows θ P cert lo (m + n) = true := by
  rw [checkRows_add, h₁, h₂, Bool.and_self]

/-- The full check of a raw certificate: all summands, all components, and `d ≫ d = 0`.

The function is not specialized (`@[nospecialize]`): a case file evaluates it with
`native_decide`, and should run it as this library is compiled, not a copy for its own ring and
graph, which the compiler would put in the module of the case, where code is interpreted. -/
@[nospecialize]
def RawCertificate.check (cert : RawCertificate S V numRed) : Bool :=
  checkSummands θ P cert && checkComponents θ P cert &&
    checkRows θ P cert 0 cert.summands.length

end Check

end KLRW.Certificate
