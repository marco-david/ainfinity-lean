/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Homotopy

/-! # Raw certificates of contracting homotopies modulo the dots

`KLRW/Certificate/Homotopy.lean` checks a contracting homotopy `h` of the complex `M` of
morphisms from a state `Y` into the complex of a certificate, given by its values on the basis
elements $ψ_{\bar v}$ without dots. This file checks a smaller kind of data: a contracting
homotopy *modulo the dots*.

Let `𝔪M ⊆ M` be the span of the families with a dot at `Y` in front, `y_p · z`. The differential
`D` and the idempotent `G` commute with the dots, so they preserve `𝔪M`, and `M / 𝔪M` is free
on the basis elements $ψ_{\bar v}$ without dots. A contracting homotopy modulo the dots gives,
for each of them, the dot-free parts of `h (ψ_{\bar v})` and of `D (ψ_{\bar v})`; these are
typically much shorter than the full expansions. It is a contracting homotopy of `M / 𝔪M`, and
lifts to one of `M` for graded reasons: the error is a map that raises the number of dots and
preserves the `q`-degree, hence is nilpotent (`KLRW/Certificate/HomotopyModDotsSoundness.lean`).
The grading is essential: the complex `R → R`, `1 ↦ 1 + y`, is contractible modulo `y` and not
exact.

## The data

The data is a `KLRW.Certificate.RawStateHomotopy`, with empty defects, whose terms are meant to
have no dots (`RawStateHomotopy.ofCompactModDots`): for each summand `a` and each normal word `v`
from the state of `a` to `Y`, the expansions `image` (of `h (ψ_{\bar v})`) and `boundary` (of
`D (ψ_{\bar v})`), modulo `𝔪M`. Terms with dots are allowed and handled correctly; they are
just not needed.

## The check

`checkEntryModDots` tests, for the entry of the basis element `b = ψ_{\bar v}` at the summand `a`:

1. the terms of the image and of the boundary are multiples of basis elements, and the defect
   is empty;
2. every term of the image has the weight of `b` (`termWeight`): the `q`-degree of its basis
   element plus the grading shift and the homological degree of its summand
   (`RawCertificate.weightShift`). The differential preserves this weight;
3. `D b - boundary` is zero modulo the dots (`RawVec.isZeroModDots`);
4. `D (image) + h (boundary) - G b` is zero modulo the dots, where `D (image)` and
   `h (boundary)` are computed from the entries as in `checkEntry` (`dotsExtendTerms`).

`checkStateHomotopyModDotsAuto` does not read the boundaries: it computes candidates for them
(`boundaryModDots`: straighten `D b`, drop the terms that are zero modulo the dots, and reduce the
rest by the straightened basis elements, by their longest terms) and runs the same check. The
candidates are not trusted, so the data only has to give the images.

A raw family is *zero modulo the dots* if, after straightening each component, every term either
has coefficient `0` or is a raw word that starts at `Y` with a dot at a black position of `Y`:
its first-applied generator, the last one of its list, is such a dot (`startsWithDot`). Such a
word is `y_p` followed by the rest, and lies in `𝔪M` whatever the rest is. This is sound
whatever the straightening returns; terms that merely contain a dot elsewhere are not dropped.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {S V : Type*} {numRed : ℕ}

/-- The weight shift of the summand with index `c` of a certificate: its grading shift plus its
homological degree, or `0` if there is no such summand. The differential preserves the
`q`-degree of a morphism into the summand `c` plus `weightShift c`. -/
def RawCertificate.weightShift (cert : RawCertificate S V numRed) (c : ℕ) : ℤ :=
  match cert.summands[c]? with
  | some s => s.offset + s.hdeg
  | none => 0

/-- The weight shift of a summand of a certificate is its grading shift plus its homological
degree. -/
lemma RawCertificate.weightShift_of_lt {cert : RawCertificate S V numRed} {c : ℕ}
    (hc : c < cert.summands.length) :
    cert.weightShift c = cert.summands[c].offset + cert.summands[c].hdeg := by
  rw [RawCertificate.weightShift, List.getElem?_eq_getElem hc]

section Check

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- The weight of the basis element $ψ_{\bar w}\, y^{dots}$ of the term `t` of an expansion of a
family of morphisms from the state `st`: its `q`-degree plus the weight shift of its summand. -/
def termWeight (P : KLRWStructure Γ numRed) (cert : RawCertificate S V numRed)
    (st : List (StrandData V numRed)) (t : RawBoundaryTerm S) : ℤ :=
  (conormalWord st t.dots t.word).degree P + cert.weightShift t.tgt

/-- Whether the raw word `w` starts at the state `st` with a dot at a black position of `st`:
its first-applied generator (the last one of its list) is such a dot. -/
def startsWithDot (st : List (StrandData V numRed)) (w : RawWord V numRed) : Bool :=
  w.src == st &&
    match w.gens.getLast? with
    | some (.dot p) => p < st.length && !isRedAt st p
    | _ => false

variable [Fintype V] [CommRing S] [DecidableEq S]

/-- Whether the raw family `x` of morphisms from the state `st` is zero modulo the dots at `st`:
after straightening each component, every term has coefficient `0` or starts at `st` with a dot
at a black position (`startsWithDot`). -/
def RawVec.isZeroModDots (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)
    (st : List (StrandData V numRed)) (x : RawVec S V numRed) : Bool :=
  (x.map (·.1)).dedup.all fun c =>
    (normalize θ P (x.component c)).all fun t => t.1 = 0 || startsWithDot st t.2

variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- The check of one entry of a homotopy modulo the dots, with the table `tbl` of straightened
basis elements: the image and the boundary are combinations of basis elements, the defect is
empty, every term of the image has the weight of the basis element of the entry, the boundary
is the differential of the basis element modulo the dots, and `D (image) + h (boundary)` is the
basis element composed with the idempotent of its summand modulo the dots. Here `D (image)` is
computed from the boundaries of the entries, as in `checkEntry`. -/
def checkEntryModDots (cert : RawCertificate S V numRed) (hom : RawStateHomotopy S V numRed)
    (tbl : Std.HashMap (List ℕ) (RawElt S V numRed)) (e : RawHomotopyEntry S V numRed) : Bool :=
  let b : RawVec S V numRed := [(e.src, straightAt θ P tbl hom.state e.word)]
  let wt := termWeight P cert hom.state ⟨e.src, 1, [], e.word⟩
  e.image.all (checkBoundaryTerm cert hom.state) && e.defect.isEmpty &&
    e.boundary.all (checkBoundaryTerm cert hom.state) &&
    e.image.all (fun t => termWeight P cert hom.state t = wt) &&
    RawVec.isZeroModDots θ P hom.state
      ((RawVec.applyD cert b).sub (termsVec θ P tbl hom.state e.boundary)) &&
    RawVec.isZeroModDots θ P hom.state
      ((termsVec θ P tbl hom.state (collectTerms (dotsExtendTerms hom.boundaryTerms e.image ++
        dotsExtendTerms hom.imageTerms e.boundary))).sub (RawVec.applyIdem cert b))

/-- The check of a homotopy modulo the dots at a state with the table `tbl` of straightened
basis elements: for every summand and every word of the basis of the morphisms from the state to
the summand there is an entry that passes `checkEntryModDots`. Compiled code checks the summands
as parallel tasks (`allAsync`). -/
def checkEntriesModDots (cert : RawCertificate S V numRed) (hom : RawStateHomotopy S V numRed)
    (tbl : Std.HashMap (List ℕ) (RawElt S V numRed)) : Bool :=
  allAsync (List.range cert.summands.length) fun a =>
    match cert.summands[a]? with
    | some s =>
      (basisWords s.state hom.state).all fun v =>
        match hom.entry? a v with
        | some e => checkEntryModDots θ P cert hom tbl e
        | none => false
    | none => false

/-- The check of a homotopy modulo the dots at a state: the state is an object, and for every
summand and every word of the basis of the morphisms from the state to the summand there is an
entry that passes `checkEntryModDots`. The basis elements of the entries are straightened once,
in `straightTable`. -/
def checkStateHomotopyModDots (cert : RawCertificate S V numRed)
    (hom : RawStateHomotopy S V numRed) : Bool :=
  RawState.isValid P hom.state && checkEntriesModDots θ P cert hom
    (straightTable θ P hom.state (hom.entries.map (·.word)))

end Check

/-- Build the data of a contracting homotopy modulo the dots at the state `st` from compact
data: for each basis element without dots, `(src, word, image, boundary)`, where the image and
the boundary are expansions modulo the dots, with terms `(tgt, coeff, word)` without dots. All
defects are empty. -/
def RawStateHomotopy.ofCompactModDots (st : List (StrandData V numRed))
    (entries : List (ℕ × List ℕ × List (ℕ × S × List ℕ) × List (ℕ × S × List ℕ))) :
    RawStateHomotopy S V numRed where
  state := st
  entries := entries.map fun e =>
    { src := e.1
      word := e.2.1
      image := e.2.2.1.map fun t => ⟨t.1, t.2.1, [], t.2.2⟩
      boundary := e.2.2.2.map fun t => ⟨t.1, t.2.1, [], t.2.2⟩
      defect := [] }

/-! ## Computing the boundaries -/

section Boundaries

variable [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [CommRing S]
  [DecidableEq S]

/-- The terms of the raw element `x` that are not zero modulo the dots at the state `st`: those
with a nonzero coefficient that do not start at `st` with a dot at a black position. -/
def RawElt.dropDots (st : List (StrandData V numRed)) (x : RawElt S V numRed) :
    RawElt S V numRed :=
  x.filter fun t => !(t.1 = 0 || startsWithDot st t.2)

/-- A term of the raw element `x` with the most generators, if `x` is not empty: the leading
term for the reduction of `expandModDots`. -/
def RawElt.longestTerm? (x : RawElt S V numRed) : Option (S × RawWord V numRed) :=
  x.foldl (fun m t => match m with
    | some u => if u.2.gens.length < t.2.gens.length then some t else some u
    | none => some t) none

variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- A candidate expansion modulo the dots at the state `st` of the raw element `x`, in the basis
`basis` of triples `(w, y, l)`: a basis element $ψ_{\bar w}$, its straightening `y` without the
terms that are zero modulo the dots, and the leading term `l` of `y`. Straighten `x`, drop the
terms that are zero modulo the dots, find the basis element whose leading word is the word of the
longest remaining term, subtract the right multiple of it (the leading coefficients are meant to
be `1` or `-1`), and repeat, at most `n` times. Nothing is proved about the result: the check
that uses it does not trust it. -/
def expandModDots (st : List (StrandData V numRed))
    (basis : List (List ℕ × RawElt S V numRed × Option (S × RawWord V numRed))) :
    ℕ → RawElt S V numRed → List (S × List ℕ)
  | 0, _ => []
  | n + 1, x =>
    let r := RawElt.dropDots st (normalize θ P x)
    match RawElt.longestTerm? r with
    | none => []
    | some t =>
      match basis.find? fun b => b.2.2.map (·.2) == some t.2 with
      | some (w, y, some l) =>
        let k := t.1 * l.1
        (k, w) :: expandModDots st basis n (r ++ RawElt.smul (-k) y)
      | _ => []

/-- The basis of the morphisms from the state `st` to the summand `c` of a certificate for
`expandModDots`: for each basis word `w`, the straightened basis element $ψ_{\bar w}$ from the
table `tbl`, without the terms that are zero modulo the dots, and its leading term. -/
def basisModDots (cert : RawCertificate S V numRed)
    (tbl : Std.HashMap (List ℕ) (RawElt S V numRed)) (st : List (StrandData V numRed)) (c : ℕ) :
    List (List ℕ × RawElt S V numRed × Option (S × RawWord V numRed)) :=
  match cert.summands[c]? with
  | some s => (basisWords s.state st).map fun w =>
      let y := RawElt.dropDots st (straightAt θ P tbl st w)
      (w, y, RawElt.longestTerm? y)
  | none => []

/-- A candidate expansion modulo the dots of the differential of the basis element $ψ_{\bar v}$
at the summand `src`, computed by `expandModDots` in each summand, with the bases `bases`
(`basisModDots`). -/
def boundaryModDots (cert : RawCertificate S V numRed)
    (tbl : Std.HashMap (List ℕ) (RawElt S V numRed)) (st : List (StrandData V numRed))
    (bases : Array (List (List ℕ × RawElt S V numRed × Option (S × RawWord V numRed))))
    (src : ℕ) (v : List ℕ) : List (RawBoundaryTerm S) :=
  let d := RawVec.applyD cert [(src, straightAt θ P tbl st v)]
  (d.map (·.1)).dedup.flatMap fun c =>
    let basis := bases.getD c []
    (expandModDots θ P st basis (2 * basis.length + 2) (d.component c)).map fun t =>
      ⟨c, t.1, [], t.2⟩

/-- The homotopy with the boundaries of all entries replaced by the candidates of
`boundaryModDots`, computed with the table `tbl` of straightened basis elements. -/
def RawStateHomotopy.withBoundariesModDots (cert : RawCertificate S V numRed)
    (tbl : Std.HashMap (List ℕ) (RawElt S V numRed)) (hom : RawStateHomotopy S V numRed) :
    RawStateHomotopy S V numRed :=
  let bases := (List.range cert.summands.length).toArray.map
    (basisModDots θ P cert tbl hom.state)
  { hom with entries := hom.entries.map fun e =>
      { e with boundary := boundaryModDots θ P cert tbl hom.state bases e.src e.word } }

/-- The check of a homotopy modulo the dots whose boundaries are computed by Lean: the check
`checkStateHomotopyModDots` of `RawStateHomotopy.withBoundariesModDots`, with one table of
straightened basis elements for both (`checkStateHomotopyModDotsAuto_eq`). -/
def checkStateHomotopyModDotsAuto (cert : RawCertificate S V numRed)
    (hom : RawStateHomotopy S V numRed) : Bool :=
  let tbl := straightTable θ P hom.state (hom.entries.map (·.word))
  RawState.isValid P hom.state &&
    checkEntriesModDots θ P cert (hom.withBoundariesModDots θ P cert tbl) tbl

/-- The check with computed boundaries is the check of the homotopy with these boundaries. -/
lemma checkStateHomotopyModDotsAuto_eq (cert : RawCertificate S V numRed)
    (hom : RawStateHomotopy S V numRed) :
    checkStateHomotopyModDotsAuto θ P cert hom = checkStateHomotopyModDots θ P cert
      (hom.withBoundariesModDots θ P cert
        (straightTable θ P hom.state (hom.entries.map (·.word)))) := by
  simp only [checkStateHomotopyModDotsAuto, checkStateHomotopyModDots,
    RawStateHomotopy.withBoundariesModDots, List.map_map]
  rfl

end Boundaries

end KLRW.Certificate
