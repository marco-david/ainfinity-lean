/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Basic
public import KLRW.Straightening.BasisWords
public import KLRW.Straightening.StepTable
public import Std.Data.HashMap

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

* `image`: the expansion of the family `h (ψ_{\bar v})` in the basis, as a list of terms
  `coeff · ψ_{\bar w} y^{dots}` at the summand `tgt`;
* `boundary`: the expansion of the family `D (ψ_{\bar v})` in the basis, as a list of terms
  `coeff · ψ_{\bar w} y^{dots}` at the summand `tgt`;
* `defect`: a family `r (ψ_{\bar v})`, empty for a contracting homotopy. With defects the data
  describes `D h + h D + r = G`, which is used to compare the complex with a smaller one.

## The check

`checkEntry` tests, by straightening:

1. `D (ψ_{\bar v})` is the family given by `boundary`;
2. `D (image) + h (boundary) + defect = G (ψ_{\bar v})`, where `h (boundary)` is computed from
   the images of the other entries, composed with the dots, and `D (image)` from the
   boundaries of the other entries, composed with the dots (`dotsExtendTerms`). The latter is
   correct because every entry passes the first test.

`checkStateHomotopy` runs `checkEntry` for all summands and all words of the basis
(`KLRW.Straightening.basisWords`).

## Cost

The words `conormalWord` are far from their normal forms, and the same basis elements occur in
many expansions. So each basis element is straightened once, in a table that the check computes
itself (`straightTable`), and the expansion of `D (image) + h (boundary)` is collected
(`collectTerms`) before anything is straightened.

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

/-- The component of a raw family at the summand `c`: the sum of the elements listed with the
index `c`. -/
def component (x : RawVec S V numRed) (c : ℕ) : RawElt S V numRed :=
  x.flatMap fun t => if t.1 = c then t.2 else []

@[simp]
lemma component_nil (c : ℕ) : component ([] : RawVec S V numRed) c = [] := rfl

lemma component_cons (t : ℕ × RawElt S V numRed) (x : RawVec S V numRed) (c : ℕ) :
    component (t :: x) c = (if t.1 = c then t.2 else []) ++ component x c :=
  List.flatMap_cons

lemma component_append (x y : RawVec S V numRed) (c : ℕ) :
    component (x ++ y) c = component x c ++ component y c :=
  List.flatMap_append

/-- The component of a raw family at an index that does not occur in it is empty. -/
lemma component_eq_nil {x : RawVec S V numRed} {c : ℕ} (h : c ∉ x.map (·.1)) :
    component x c = [] := by
  refine List.flatMap_eq_nil_iff.2 fun t ht => ite_eq_right fun e => h ?_
  exact List.mem_map.2 ⟨t, ht, e⟩

variable [CommRing S]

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

lemma applyD_append (cert : RawCertificate S V numRed) (x y : RawVec S V numRed) :
    applyD cert (x ++ y) = applyD cert x ++ applyD cert y :=
  List.flatMap_append

/-- The raw family `x` composed with the idempotents of the summands. Elements at indices that
are not summands are dropped. -/
def applyIdem (cert : RawCertificate S V numRed) (x : RawVec S V numRed) : RawVec S V numRed :=
  x.filterMap fun t => cert.summands[t.1]?.map fun s => (t.1, t.2.comp s.idem)

lemma applyIdem_append (cert : RawCertificate S V numRed) (x y : RawVec S V numRed) :
    applyIdem cert (x ++ y) = applyIdem cert x ++ applyIdem cert y :=
  List.filterMap_append

/-- Whether every element of the raw family goes from the state `st` to the state of its
summand, using only positions in range. -/
def isFrom (cert : RawCertificate S V numRed) (st : List (StrandData V numRed))
    (x : RawVec S V numRed) : Bool :=
  x.all fun t =>
    match cert.summands[t.1]? with
    | some s => t.2.isFromTo st s.state
    | none => false

/-- The components of a raw family, one for each summand that it lists. The family is zero when
all of them are. -/
def components (x : RawVec S V numRed) : List (RawElt S V numRed) :=
  (x.map (·.1)).dedup.map x.component

variable [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [DecidableEq S]

/-- Whether every component of the raw family straightens to zero. The components are
straightened one generator at a time (`normalizeStepwise`), with one table of straightened words
for the whole family (`allZeroStepwise`): the words of a family start at the same state, that of
its first word, and share most of their sub-words. The table does not change the result
(`KLRW.Certificate.RawVec.isZero_eq_all_components`). -/
def isZero (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)
    (x : RawVec S V numRed) : Bool :=
  allZeroStepwise θ P ((x.findSome? fun t => t.2.head?.map (·.2.src)).getD []) x.components

omit [Fintype V] in
/-- The zero test of a raw family tests whether every component straightens to zero one
generator at a time. -/
lemma isZero_eq_all_components (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)
    (x : RawVec S V numRed) :
    isZero θ P x = x.components.all fun y => (normalizeStepwise θ P y).isZero :=
  allZeroStepwise_eq_all _ _

end RawVec

/-- The raw word of the basis element $ψ_{\bar v}\, y^{ds}$ of the morphisms from the state `st`:
dots at the positions `ds`, followed by the crossings of the word `v` in reversed order. -/
def conormalWord (st : List (StrandData V numRed)) (ds v : List ℕ) : RawWord V numRed :=
  ⟨st, v.reverse.map .cross ++ ds.map .dot⟩

variable (S) in
/-- A term of the expansion of a family of morphisms in the basis: the basis element
$ψ_{\bar w}\, y^{dots}$ at the summand `tgt`, with the coefficient `coeff`. -/
structure RawBasisTerm where
  /-- The index of the summand. -/
  tgt : ℕ
  /-- The coefficient. -/
  coeff : S
  /-- The positions of the dots. -/
  dots : List ℕ
  /-- The crossing word, a normal word from the state of the summand `tgt`. -/
  word : List ℕ

@[deprecated (since := "2026-12-28"), reducible]
alias RawBoundaryTerm := RawBasisTerm

/-- **Alias** of `RawBasisTerm.mk`. -/
@[deprecated RawBasisTerm.mk (since := "2026-12-28"), match_pattern]
abbrev RawBoundaryTerm.mk (tgt : ℕ) (coeff : S) (dots word : List ℕ) : RawBoundaryTerm S :=
  RawBasisTerm.mk tgt coeff dots word

/-- **Alias** of `RawBasisTerm.tgt`. -/
@[deprecated RawBasisTerm.tgt (since := "2026-12-28")]
abbrev RawBoundaryTerm.tgt (self : RawBoundaryTerm S) : ℕ :=
  RawBasisTerm.tgt self

/-- **Alias** of `RawBasisTerm.coeff`. -/
@[deprecated RawBasisTerm.coeff (since := "2026-12-28")]
abbrev RawBoundaryTerm.coeff (self : RawBoundaryTerm S) : S :=
  RawBasisTerm.coeff self

/-- **Alias** of `RawBasisTerm.dots`. -/
@[deprecated RawBasisTerm.dots (since := "2026-12-28")]
abbrev RawBoundaryTerm.dots (self : RawBoundaryTerm S) : List ℕ :=
  RawBasisTerm.dots self

/-- **Alias** of `RawBasisTerm.word`. -/
@[deprecated RawBasisTerm.word (since := "2026-12-28")]
abbrev RawBoundaryTerm.word (self : RawBoundaryTerm S) : List ℕ :=
  RawBasisTerm.word self

variable (S V numRed) in
/-- The entry of a homotopy for one basis element $ψ_{\bar v}$ at the summand `src`. -/
structure RawHomotopyEntry where
  /-- The index of the summand. -/
  src : ℕ
  /-- The crossing word `v`, a normal word from the state of the summand `src`. -/
  word : List ℕ
  /-- The expansion of the value of the homotopy on the basis element in the basis. -/
  image : List (RawBasisTerm S)
  /-- The expansion of the differential of the basis element in the basis. -/
  boundary : List (RawBasisTerm S)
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

/-- The expansion in the basis of the value of the homotopy on the basis element with the word
`v` at the summand `a` (empty if there is no entry). -/
def RawStateHomotopy.imageTerms (hom : RawStateHomotopy S V numRed) (a : ℕ) (v : List ℕ) :
    List (RawBasisTerm S) :=
  ((hom.entry? a v).map (·.image)).getD []

/-- The value of the defect on the basis element with the word `v` at the summand `a` (empty if
there is no entry). -/
def RawStateHomotopy.defect (hom : RawStateHomotopy S V numRed) (a : ℕ) (v : List ℕ) :
    RawVec S V numRed :=
  ((hom.entry? a v).map (·.defect)).getD []

/-- The raw family with the expansion `bd` in the basis of the morphisms from `st`. -/
def basisTermsVec (st : List (StrandData V numRed)) (bd : List (RawBasisTerm S)) :
    RawVec S V numRed :=
  bd.map fun t => (t.tgt, [(t.coeff, conormalWord st t.dots t.word)])

@[deprecated (since := "2026-12-28")]
alias boundaryVec := basisTermsVec

/-- The value of the homotopy on the basis element with the word `v` at the summand `a`. -/
def RawStateHomotopy.image (hom : RawStateHomotopy S V numRed) (a : ℕ) (v : List ℕ) :
    RawVec S V numRed :=
  basisTermsVec hom.state (hom.imageTerms a v)

/-- The expansion in the basis of the differential of the basis element with the word `v` at
the summand `a` (empty if there is no entry). -/
def RawStateHomotopy.boundaryTerms (hom : RawStateHomotopy S V numRed) (a : ℕ) (v : List ℕ) :
    List (RawBasisTerm S) :=
  ((hom.entry? a v).map (·.boundary)).getD []

/-- The expansion in the basis of the value, on the family with the expansion `bd`, of the map
that commutes with dots at the state and has the expansion `f a v` on the basis element
$ψ_{\bar v}$ at the summand `a`: the term `c · ψ_{\bar w} y^{ds}` at the summand `b` goes to
`f b w`, multiplied by `c` and with the dots `ds` added. -/
def dotsExtendTerms (f : ℕ → List ℕ → List (RawBasisTerm S))
    (bd : List (RawBasisTerm S)) : List (RawBasisTerm S) :=
  bd.flatMap fun t => (f t.tgt t.word).map fun u =>
    ⟨u.tgt, t.coeff * u.coeff, u.dots ++ t.dots, u.word⟩

/-- Merge neighbouring terms of the same basis element (the same summand, dots and word) of an
expansion, adding up their coefficients. -/
def mergeTerms : List (RawBasisTerm S) → List (RawBasisTerm S)
  | [] => []
  | t :: l =>
    match mergeTerms l with
    | [] => [t]
    | u :: m =>
      if t.tgt = u.tgt ∧ t.dots = u.dots ∧ t.word = u.word then
        ⟨t.tgt, t.coeff + u.coeff, t.dots, t.word⟩ :: m
      else t :: u :: m

/-- Collect the terms of an expansion: sort the dots of each term, bring the terms of the same
basis element next to each other (sorting by a hash), add up their coefficients, and drop the
terms with coefficient `0`. The result has the same family (`RawVec.toHomFrom_collectTerms`). -/
def collectTerms [DecidableEq S] (bd : List (RawBasisTerm S)) : List (RawBasisTerm S) :=
  let ts := bd.map fun t => (⟨t.tgt, t.coeff, t.dots.mergeSort, t.word⟩ : RawBasisTerm S)
  let hs := (ts.map fun t => (hash (t.tgt, t.dots, t.word), t)).mergeSort fun t u => t.1 ≤ u.1
  (mergeTerms (hs.map (·.2))).filter fun t => t.coeff ≠ 0

/-- Whether the term `t` is a multiple of a basis element of the morphisms from the state `st`:
its summand exists, its word is a word of the basis, and its dots are on black strands of
`st`. -/
def checkBasisTerm (cert : RawCertificate S V numRed) (st : List (StrandData V numRed))
    (t : RawBasisTerm S) : Bool :=
  match cert.summands[t.tgt]? with
  | some s => isBasisWord s.state st t.word && t.dots.all fun p => p < st.length && !isRedAt st p
  | none => false

@[deprecated (since := "2026-12-28")]
alias checkBoundaryTerm := checkBasisTerm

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
      image := e.2.2.1.map fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
      boundary := e.2.2.2.map fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
      defect := [] }

/-- Whether `hom` has, for every summand of `cert` and every word of the basis of the morphisms from
the state of `hom` to this summand, an entry that passes `test`. Compiled code tests the summands
as parallel tasks (`allAsync`). -/
def RawStateHomotopy.allEntries (cert : RawCertificate S V numRed)
    (hom : RawStateHomotopy S V numRed) (test : RawHomotopyEntry S V numRed → Bool) : Bool :=
  allAsync (List.range cert.summands.length) fun a =>
    match cert.summands[a]? with
    | some s =>
      (basisWords s.state hom.state).all fun v =>
        match hom.entry? a v with
        | some e => test e
        | none => false
    | none => false

variable [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [DecidableEq S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- The table of the straightened basis elements without dots of the morphisms from the state
`st`: for each word `v` of `ws`, the straightening of the raw element $ψ_{\bar v}$
(`conormalWord st [] v`). Each word is straightened once. -/
def straightTable (st : List (StrandData V numRed)) (ws : List (List ℕ)) :
    Std.HashMap (List ℕ) (RawElt S V numRed) :=
  ws.foldl (fun m v => if m.contains v then m
    else m.insert v (normalize θ P [(1, conormalWord st [] v)])) ∅

/-- The straightened basis element $ψ_{\bar v}$ of the morphisms from `st`: the value of the
table `tbl` at `v`, or, if `v` is not in the table, the straightening of `conormalWord st [] v`.
For a table made by `straightTable`, it is always the latter
(`KLRW.Certificate.straightAt_straightTable`). -/
def straightAt (tbl : Std.HashMap (List ℕ) (RawElt S V numRed)) (st : List (StrandData V numRed))
    (v : List ℕ) : RawElt S V numRed :=
  match tbl[v]? with
  | some x => x
  | none => normalize θ P [(1, conormalWord st [] v)]

/-- The raw family with the expansion `bd` in the basis of the morphisms from `st`, built from
straightened basis elements: the term `c · ψ_{\bar w} y^{ds}` gives the dots `ds` at `st`, with
the coefficient `c`, followed by the straightened `ψ_{\bar w}`. It has the same family of
morphisms as `basisTermsVec st bd`, and is much closer to the normal form. -/
def termsVec (tbl : Std.HashMap (List ℕ) (RawElt S V numRed)) (st : List (StrandData V numRed))
    (bd : List (RawBasisTerm S)) : RawVec S V numRed :=
  bd.map fun t =>
    (t.tgt, RawElt.comp [(t.coeff, ⟨st, t.dots.map .dot⟩)] (straightAt θ P tbl st t.word))

/-- The check of one entry of a homotopy, with the table `tbl` of straightened basis elements:
the image and the boundary are combinations of basis elements, the defect is a family of
morphisms from the state, the boundary is the differential of the basis element, and
`D (image) + h (boundary) + defect` is the basis element composed with the idempotent of its
summand. Here `D (image)` is computed from the boundaries of the entries, which is correct when
all entries pass the first test, and the expansion of `D (image) + h (boundary)` is collected
before it is straightened. -/
def checkEntry (cert : RawCertificate S V numRed) (hom : RawStateHomotopy S V numRed)
    (tbl : Std.HashMap (List ℕ) (RawElt S V numRed)) (e : RawHomotopyEntry S V numRed) : Bool :=
  let b : RawVec S V numRed := [(e.src, straightAt θ P tbl hom.state e.word)]
  e.image.all (checkBasisTerm cert hom.state) && RawVec.isFrom cert hom.state e.defect &&
    e.boundary.all (checkBasisTerm cert hom.state) &&
    RawVec.isZero θ P
      ((RawVec.applyD cert b).sub (termsVec θ P tbl hom.state e.boundary)) &&
    RawVec.isZero θ P
      ((termsVec θ P tbl hom.state (collectTerms (dotsExtendTerms hom.boundaryTerms e.image ++
        dotsExtendTerms hom.imageTerms e.boundary)) ++ e.defect).sub (RawVec.applyIdem cert b))

/-- The check of a homotopy at a state with the table `tbl` of straightened basis elements: for
every summand and every word of the basis of the morphisms from the state to the summand there
is an entry that passes `checkEntry` (`RawStateHomotopy.allEntries`). -/
def checkEntries (cert : RawCertificate S V numRed) (hom : RawStateHomotopy S V numRed)
    (tbl : Std.HashMap (List ℕ) (RawElt S V numRed)) : Bool :=
  hom.allEntries cert (checkEntry θ P cert hom tbl)

/-- The check of a homotopy at a state: the state is an object, and every word of the basis at
every summand has an entry that passes `checkEntry`. It shows `D h + h D + r = G` with `r` given
by the defects, so `h` is a contracting homotopy only if the defects are also empty, which is not
tested here (`checkStateWitness` tests it). -/
def checkStateHomotopy (cert : RawCertificate S V numRed) (hom : RawStateHomotopy S V numRed) :
    Bool :=
  RawState.isValid P hom.state &&
    checkEntries θ P cert hom (straightTable θ P hom.state (hom.entries.map (·.word)))

end Check

end KLRW.Certificate
