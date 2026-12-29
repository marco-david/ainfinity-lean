/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Cone
public import KLRW.Certificate.Retract

/-! # The check that a certificate is a cone over retracts of cubes

The cone of cubes of a cup state (`KLRW/Certificate/Cone.lean`) can be too large to check, while the
single cubes and a smaller resolution are not. This file defines the tests for the following
certificate of a cone over retracts of the cubes, which never names the cone of cubes:

* for every named state, its cube, checked over a ring `S₀`, for instance `ℤ`;
* a complex `cert` over a ring `S`, for instance `ℚ`, whose summands are divided into blocks, one
  for every named state;
* for every named state, two raw matrices over `S` that make its block a retract of its cube;
* two raw matrices that are witnesses of congruences modulo the ideals of the standard modules.

**Minimality.** The retracts are meant to be the minimal versions of the cubes. If moreover no
component between two blocks is an isomorphism of summands, the complex is the minimal resolution.
Neither is tested here. A pair of isomorphic summands in two different blocks cannot be cancelled in
a certificate of this form, since every block is a retract of its own cube.

**Denominators.** The idempotents of a minimal complex can have denominators: a class `b` with
`b ; b = 2 b` gives the idempotent `b / 2`. The straightening works over every ring of coefficients
with decidable equality, so the tests are over a ring `S` that contains the denominators. The cubes
have integral coefficients. They are checked over `S₀`, and enter the tests of the retracts through
a ring homomorphism `φ : S₀ →+* S`. By base change along `S →+* R`, the result holds over every
commutative ring `R` with a homomorphism from `S`: for `S = ℚ`, over every `ℚ`-algebra.

## Main definitions

* `RetractBlock`: a named state, its cube, the interval of its block and the four raw matrices.
* `checkBlockEntries`, `checkInclusionRows`, `checkRetractionRows`, `checkBlockRows`: the block is a
  retract of the cube.
* `checkAugmentation`: the retraction followed by the inclusion is the identity in degree zero, up
  to a boundary of the cube.
* `checkLeading`: the leading components between two blocks induce the maps `KLRW.moveElt` between
  the standard modules, up to boundaries of the cube.
* `checkBlockOrder`: the intervals of the blocks and the components between them.
* `checkRetractCone`: all tests, except those of the cubes and `RawCertificate.check`.

A large certificate is tested in parts, in separate modules: `checkBlockRows_of_rows` puts the
ranges of rows of a block together (`checkInclusionRows_append`, `checkRetractionRows_append`), and
`checkRetractCone_iff` (`KLRW/Certificate/RetractConeSoundness.lean`) the tests of single blocks and
of pairs of blocks.

## Implementation notes

The tests of rows use `RawMatrix.rowComp`, which passes over all components of its second argument
for every component of the row. Compiled code runs `checkInclusionRows`, `checkRetractionRows` and
`checkLeading` in the forms `checkInclusionRowsImpl`, `checkRetractionRowsImpl` and
`checkLeadingImpl` (`csimp` lemmas), which read the components from tables sorted by their sources
(`RawMatrix.rowTable`, `RawMatrix.rowsFrom`) and the summands from arrays. In the same way
`checkBlockEntries` runs as `checkBlockEntriesImpl`, which reads the summands from arrays.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening KLRWObject

variable {S₀ S V : Type*} [DecidableEq V]

section Table

variable {numRed : ℕ}

/-- The components of the raw matrix `x`, sorted by their sources, for the sources below `n`. -/
def RawMatrix.rowTable (x : RawMatrix S V numRed) (n : ℕ) :
    Array (List (RawComponent S V numRed)) :=
  (⟨List.replicate n ⟨[], [], 0, 0, 0⟩, x⟩ : RawCertificate S V numRed).outgoingTable

/-- The components of the raw matrix `x` with source `a`, read from the table `t` where it has an
entry for `a`. The table `x.rowTable n` is an argument, and not computed here: compiled code should
bind it with a `let` once, and not compute it for every row. -/
def RawMatrix.rowsFrom (x : RawMatrix S V numRed) (t : Array (List (RawComponent S V numRed)))
    (a : ℕ) : List (RawComponent S V numRed) :=
  RawCertificate.outgoingFrom ⟨[], x⟩ t a

omit [DecidableEq V] in
/-- The table gives the components with a given source. -/
lemma RawMatrix.rowsFrom_rowTable (x : RawMatrix S V numRed) (n : ℕ) :
    x.rowsFrom (x.rowTable n) = fun a => x.filter fun u => u.src = a :=
  funext fun a =>
    RawCertificate.outgoingFrom_outgoingTable ⟨List.replicate n ⟨[], [], 0, 0, 0⟩, x⟩ a

variable [CommRing S]

/-- The row `a` of the composite "first `x`, then `y`" of two raw matrices, given by their
components with a given source. -/
def rowCompOfRows (x y : ℕ → List (RawComponent S V numRed)) (a : ℕ) : RawMatrix S V numRed :=
  (x a).flatMap fun u => (y u.tgt).map fun v => ⟨u.src, v.tgt, u.elt.comp v.elt⟩

/-- The row of a composite from tables is `RawMatrix.rowComp`. -/
lemma rowCompOfRows_rowsFrom (x y : RawMatrix S V numRed) (m n a : ℕ) :
    rowCompOfRows (x.rowsFrom (x.rowTable m)) (y.rowsFrom (y.rowTable n)) a = x.rowComp y a := by
  rw [RawMatrix.rowsFrom_rowTable, RawMatrix.rowsFrom_rowTable]
  rfl

end Table

variable [Fintype V] {Γ : SimpleGraph V}

variable (S₀ S) in
/-- The data of one block of a cone over retracts of cubes. -/
structure RetractBlock (P : KLRWStructure Γ 2) where
  /-- The named state. -/
  state : KLRWObject P
  /-- The cube of the state, a resolution of its standard module. -/
  cube : RawCertificate S₀ V 2
  /-- The index of the first summand of the block. -/
  lo : ℕ
  /-- The index after the last summand of the block. -/
  hi : ℕ
  /-- The map from the block to the cube. The sources are indices of summands of the complex, the
  targets are indices of summands of the cube. -/
  inclusion : RawMatrix S V 2
  /-- The map from the cube to the block. The sources are indices of summands of the cube, the
  targets are indices of summands of the complex. -/
  retraction : RawMatrix S V 2
  /-- The row of the first summand of the cube of a homotopy from the retraction followed by the
  inclusion to the identity of the cube. All sources are `0`, and the targets are indices of
  summands of degree `1` of the cube. -/
  homotopy : RawMatrix S V 2
  /-- The witness that the leading components *to this block* induce the maps between the standard
  modules, see `checkLeading`, where this is the matrix of the target block `B'`. The sources are
  indices of summands of the complex, namely of the summands of lowest degree of *all* blocks of the
  next higher degree. The targets are indices of summands of degree `1` of the cube of this
  block. -/
  leading : RawMatrix S V 2

variable [DecidableRel Γ.Adj] [CommRing S₀] [CommRing S] [DecidableEq S] (φ : S₀ →+* S)
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ 2) (cert : RawCertificate S V 2)
variable (B : RetractBlock S₀ S P)

/-! ## The retract of one cube -/

/-- The test of a component `x : a → b` of the inclusion, for the summand `s` of `a` and the summand
`t` of `b`: both exist, `a` is in the block, the degree of `a` is that of `b` raised by the degree
of the state, and `x` absorbs the idempotent of `b`. -/
def checkInclusionBetween (x : RawComponent S V 2) (s : Option (RawSummand S V 2))
    (t : Option (RawSummand S₀ V 2)) : Bool :=
  match s, t with
  | some a, some b => B.lo ≤ x.src && x.src < B.hi && a.hdeg = B.state.lastBlockLength + b.hdeg &&
      (normalize θ P ((x.elt.comp (b.idem.mapCoeff φ)).sub x.elt)).isZero
  | _, _ => false

/-- The test of a component of the inclusion (`checkInclusionBetween`). -/
def checkInclusionEntry (x : RawComponent S V 2) : Bool :=
  checkInclusionBetween φ θ P B x cert.summands[x.src]? B.cube.summands[x.tgt]?

/-- The test of a component `x : b → a` of the retraction, for the summand `s` of `a` and the
summand `t` of `b`: both exist, `a` is in the block, the degree of `a` is that of `b` raised by the
degree of the state, and `x` absorbs the idempotent of `a`. -/
def checkRetractionBetween (x : RawComponent S V 2) (s : Option (RawSummand S V 2))
    (t : Option (RawSummand S₀ V 2)) : Bool :=
  match s, t with
  | some a, some b => B.lo ≤ x.tgt && x.tgt < B.hi && a.hdeg = B.state.lastBlockLength + b.hdeg &&
      (normalize θ P ((x.elt.comp a.idem).sub x.elt)).isZero
  | _, _ => false

/-- The test of a component of the retraction (`checkRetractionBetween`). -/
def checkRetractionEntry (x : RawComponent S V 2) : Bool :=
  checkRetractionBetween θ P B x cert.summands[x.tgt]? B.cube.summands[x.src]?

/-- **The test of the components of the four matrices of a block**, and of the degrees of its
summands. For the matrix `homotopy` the test is that the sources are `0` and the targets are
summands of degree `1` of the cube, and for the matrix `leading` that the sources are summands of
the complex whose degree is one more than that of the state, and the targets summands of degree `1`
of the cube. Soundness only uses that the targets exist: other components would not be read by any
test, so they are errors of the data. The states of the components are not tested. Not specialized,
like `RawCertificate.check`. -/
@[nospecialize]
def checkBlockEntries : Bool :=
  B.inclusion.all (checkInclusionEntry φ θ P cert B) &&
    B.retraction.all (checkRetractionEntry θ P cert B) &&
      (B.homotopy.all fun x => x.src = 0 && B.cube.summands[x.tgt]?.any (·.hdeg = 1)) &&
        (B.leading.all fun x =>
          cert.summands[x.src]?.any (·.hdeg = B.state.lastBlockLength + 1) &&
            B.cube.summands[x.tgt]?.any (·.hdeg = 1)) &&
          (List.range' B.lo (B.hi - B.lo)).all fun a =>
            cert.summands[a]?.any fun s => B.state.lastBlockLength ≤ s.hdeg

/-- The check of `checkBlockEntries`, as compiled code runs it
(`checkBlockEntries_eq_checkBlockEntriesImpl`): the summands are read from arrays. -/
@[nospecialize]
def checkBlockEntriesImpl {S₀ S V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
    [DecidableRel Γ.Adj] [CommRing S₀] [CommRing S] [DecidableEq S] (φ : S₀ →+* S)
    (θ : KLRWParams S Γ) (P : KLRWStructure Γ 2) (cert : RawCertificate S V 2)
    (B : RetractBlock S₀ S P) : Bool :=
  let summands := cert.summands.toArray
  let cube := B.cube.summands.toArray
  (B.inclusion.all fun x => checkInclusionBetween φ θ P B x summands[x.src]? cube[x.tgt]?) &&
    (B.retraction.all fun x => checkRetractionBetween θ P B x summands[x.tgt]? cube[x.src]?) &&
      (B.homotopy.all fun x => x.src = 0 && cube[x.tgt]?.any (·.hdeg = 1)) &&
        (B.leading.all fun x => summands[x.src]?.any (·.hdeg = B.state.lastBlockLength + 1) &&
          cube[x.tgt]?.any (·.hdeg = 1)) &&
          (List.range' B.lo (B.hi - B.lo)).all fun a =>
            summands[a]?.any fun s => B.state.lastBlockLength ≤ s.hdeg

/-- In compiled code, `checkBlockEntries` reads the summands from arrays. -/
@[csimp]
theorem checkBlockEntries_eq_checkBlockEntriesImpl :
    @checkBlockEntries = @checkBlockEntriesImpl := by
  funext S₀ S V _ _ Γ _ _ _ _ φ θ P cert B
  simp only [checkBlockEntriesImpl, List.getElem?_toArray]
  rfl

/-- The components of the cube, with the coefficients mapped to `S`. -/
def RetractBlock.components (B : RetractBlock S₀ S P) : RawMatrix S V 2 :=
  RawMatrix.mapCoeff φ B.cube.components

/-- The test of the row of the summand `a` of the block: the inclusion commutes with the
differentials, and followed by the retraction it is the idempotent of `a`. -/
def checkInclusionRow (a : ℕ) : Bool :=
  (cert.summands[a]?.any fun s =>
    checkRowEq θ P s.state a (B.inclusion.rowComp (B.components φ) a)
      (RawMatrix.rowComp cert.components B.inclusion a)) &&
    checkCompEqIdemRow θ P cert B.inclusion B.retraction a

/-- The test of the row of the summand `b` of the cube: the retraction commutes with the
differential of the cube and that of the block. -/
def checkRetractionRow (b : ℕ) : Bool :=
  B.cube.summands[b]?.any fun s =>
    checkRowEq θ P s.state b
      (B.retraction.rowComp (cert.components.filter fun x => B.lo ≤ x.tgt ∧ x.tgt < B.hi) b)
      ((B.components φ).rowComp B.retraction b)

/-- The tests `checkInclusionRow` of the summands `lo, …, lo + n - 1` of the complex. Not
specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkInclusionRows (lo n : ℕ) : Bool :=
  (List.range' lo n).all (checkInclusionRow φ θ P cert B)

/-- The tests `checkRetractionRow` of the summands `lo, …, lo + n - 1` of the cube. Not specialized,
like `RawCertificate.check`. -/
@[nospecialize]
def checkRetractionRows (lo n : ℕ) : Bool :=
  (List.range' lo n).all (checkRetractionRow φ θ P cert B)

/-- **The test that the block is a retract of the cube**: all rows. Not specialized, like
`RawCertificate.check`. -/
@[nospecialize]
def checkBlockRows : Bool :=
  checkInclusionRows φ θ P cert B B.lo (B.hi - B.lo) &&
    checkRetractionRows φ θ P cert B 0 B.cube.summands.length

/-- The check of `checkInclusionRows`, as compiled code runs it
(`checkInclusionRows_eq_checkInclusionRowsImpl`): the components of the four matrices are read from
tables, and the summands from an array. -/
@[nospecialize]
def checkInclusionRowsImpl {S₀ S V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
    [DecidableRel Γ.Adj] [CommRing S₀] [CommRing S] [DecidableEq S] (φ : S₀ →+* S)
    (θ : KLRWParams S Γ) (P : KLRWStructure Γ 2) (cert : RawCertificate S V 2)
    (B : RetractBlock S₀ S P) (lo n : ℕ) : Bool :=
  let summands := cert.summands.toArray
  let c := B.components φ
  let dTable := RawMatrix.rowTable cert.components summands.size
  let eTable := c.rowTable B.cube.summands.length
  let fTable := B.inclusion.rowTable summands.size
  let gTable := B.retraction.rowTable B.cube.summands.length
  let f := B.inclusion.rowsFrom fTable
  (List.range' lo n).all fun a =>
    (summands[a]?.any fun s =>
      checkRowEq θ P s.state a (rowCompOfRows f (c.rowsFrom eTable) a)
        (rowCompOfRows (RawMatrix.rowsFrom cert.components dTable) f a)) &&
    summands[a]?.any fun s =>
      checkRowEq θ P s.state a (rowCompOfRows f (B.retraction.rowsFrom gTable) a) [⟨a, a, s.idem⟩]

/-- In compiled code, `checkInclusionRows` reads the components from tables. -/
@[csimp]
theorem checkInclusionRows_eq_checkInclusionRowsImpl :
    @checkInclusionRows = @checkInclusionRowsImpl := by
  funext S₀ S V _ _ Γ _ _ _ _ φ θ P cert B lo n
  simp only [checkInclusionRowsImpl, rowCompOfRows_rowsFrom, List.getElem?_toArray]
  rfl

/-- The check of `checkRetractionRows`, as compiled code runs it
(`checkRetractionRows_eq_checkRetractionRowsImpl`): the components of the three matrices are read
from tables, and the summands from an array. -/
@[nospecialize]
def checkRetractionRowsImpl {S₀ S V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
    [DecidableRel Γ.Adj] [CommRing S₀] [CommRing S] [DecidableEq S] (φ : S₀ →+* S)
    (θ : KLRWParams S Γ) (P : KLRWStructure Γ 2) (cert : RawCertificate S V 2)
    (B : RetractBlock S₀ S P) (lo n : ℕ) : Bool :=
  let cube := B.cube.summands.toArray
  let c := B.components φ
  let d := cert.components.filter fun x => B.lo ≤ x.tgt ∧ x.tgt < B.hi
  let dTable := RawMatrix.rowTable d cert.summands.length
  let eTable := c.rowTable cube.size
  let gTable := B.retraction.rowTable cube.size
  let g := B.retraction.rowsFrom gTable
  (List.range' lo n).all fun b => cube[b]?.any fun s =>
    checkRowEq θ P s.state b (rowCompOfRows g (RawMatrix.rowsFrom d dTable) b)
      (rowCompOfRows (c.rowsFrom eTable) g b)

/-- In compiled code, `checkRetractionRows` reads the components from tables. -/
@[csimp]
theorem checkRetractionRows_eq_checkRetractionRowsImpl :
    @checkRetractionRows = @checkRetractionRowsImpl := by
  funext S₀ S V _ _ Γ _ _ _ _ φ θ P cert B lo n
  simp only [checkRetractionRowsImpl, rowCompOfRows_rowsFrom, List.getElem?_toArray]
  rfl

section Append

variable {φ θ P cert B} {lo m n : ℕ}

/-- Tests of two consecutive ranges of rows give the test of their union. -/
lemma checkInclusionRows_append (h₁ : checkInclusionRows φ θ P cert B lo m = true)
    (h₂ : checkInclusionRows φ θ P cert B (lo + m) n = true) :
    checkInclusionRows φ θ P cert B lo (m + n) = true := by
  rw [checkInclusionRows] at h₁ h₂ ⊢
  rw [← List.range'_append_1, List.all_append, h₁, h₂, Bool.and_self]

/-- Tests of two consecutive ranges of rows give the test of their union. -/
lemma checkRetractionRows_append (h₁ : checkRetractionRows φ θ P cert B lo m = true)
    (h₂ : checkRetractionRows φ θ P cert B (lo + m) n = true) :
    checkRetractionRows φ θ P cert B lo (m + n) = true := by
  rw [checkRetractionRows] at h₁ h₂ ⊢
  rw [← List.range'_append_1, List.all_append, h₁, h₂, Bool.and_self]

/-- The tests of the rows of the block and of the rows of the cube give `checkBlockRows`. -/
lemma checkBlockRows_of_rows (hm : B.hi - B.lo = m) (hn : B.cube.summands.length = n)
    (h₁ : checkInclusionRows φ θ P cert B B.lo m = true)
    (h₂ : checkRetractionRows φ θ P cert B 0 n = true) : checkBlockRows φ θ P cert B = true := by
  subst hm hn
  rw [checkBlockRows, h₁, h₂, Bool.and_self]

end Append

/-! ## The standard modules -/

/-- The test that the retraction followed by the inclusion is the identity at the first summand of
the cube, up to a boundary of the cube. Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkAugmentation : Bool :=
  checkRowEq θ P B.state.toList 0
    (B.retraction.rowComp B.inclusion 0 ++ B.homotopy.rowComp (B.components φ) 0)
    [⟨0, 0, [(1, ⟨B.state.toList, []⟩)]⟩]

/-- The test of the leading components from the block `B` to the block `B'` of the next smaller
degree: for the summands of lowest degree of `B`, the differential followed by the inclusion of `B'`
is the inclusion of `B` followed by the map between the standard modules, up to a boundary of the
cube of `B'`. Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkLeading [LinearOrder V] (B B' : RetractBlock S₀ S P) : Bool :=
  (moveRawElt S B.state B'.state).any fun x => (List.range' B.lo (B.hi - B.lo)).all fun a =>
    cert.summands[a]?.any fun s => s.hdeg ≠ B.state.lastBlockLength ||
      checkRowEq θ P s.state a (RawMatrix.rowComp cert.components B'.inclusion a)
        (B.inclusion.rowComp [⟨0, 0, reflectElt x⟩] a ++ B'.leading.rowComp (B'.components φ) a)

/-- The check of `checkLeading`, as compiled code runs it (`checkLeading_eq_checkLeadingImpl`): the
components of the matrices are read from tables. -/
@[nospecialize]
def checkLeadingImpl {S₀ S V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
    [DecidableRel Γ.Adj] [CommRing S₀] [CommRing S] [DecidableEq S] (φ : S₀ →+* S)
    (θ : KLRWParams S Γ) (P : KLRWStructure Γ 2) (cert : RawCertificate S V 2) [LinearOrder V]
    (B B' : RetractBlock S₀ S P) : Bool :=
  let summands := cert.summands.toArray
  let c := B'.components φ
  let dTable := RawMatrix.rowTable cert.components summands.size
  let eTable := c.rowTable B'.cube.summands.length
  let fTable := B.inclusion.rowTable summands.size
  let fTable' := B'.inclusion.rowTable summands.size
  let lTable := B'.leading.rowTable summands.size
  (moveRawElt S B.state B'.state).any fun x =>
    let y : RawMatrix S V 2 := [⟨0, 0, reflectElt x⟩]
    let yTable := y.rowTable 1
    (List.range' B.lo (B.hi - B.lo)).all fun a =>
      summands[a]?.any fun s => s.hdeg ≠ B.state.lastBlockLength ||
        checkRowEq θ P s.state a
          (rowCompOfRows (RawMatrix.rowsFrom cert.components dTable)
            (B'.inclusion.rowsFrom fTable') a)
          (rowCompOfRows (B.inclusion.rowsFrom fTable) (y.rowsFrom yTable) a ++
            rowCompOfRows (B'.leading.rowsFrom lTable) (c.rowsFrom eTable) a)

/-- In compiled code, `checkLeading` reads the components from tables. -/
@[csimp]
theorem checkLeading_eq_checkLeadingImpl : @checkLeading = @checkLeadingImpl := by
  funext S₀ S V _ _ Γ _ _ _ _ φ θ P cert _ B B'
  simp only [checkLeadingImpl, rowCompOfRows_rowsFrom, List.getElem?_toArray]
  rfl

/-! ## The blocks -/

variable (blocks : List (RetractBlock S₀ S P))

/-- **The order of the blocks**: every summand lies in a block, the blocks are disjoint and ordered
by the degrees of the named states, and every component between two different blocks joins blocks of
different degrees. Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkBlockOrder {P : KLRWStructure Γ 2} (cert : RawCertificate S V 2)
    (blocks : List (RetractBlock S₀ S P)) : Bool :=
  ((List.range cert.summands.length).all fun a =>
      (List.finRange blocks.length).any fun k => blocks[k].lo ≤ a && a < blocks[k].hi) &&
    (List.finRange blocks.length).all fun k => (List.finRange blocks.length).all fun l =>
      (k = l || blocks[k].hi ≤ blocks[l].lo || blocks[l].hi ≤ blocks[k].lo) &&
      (blocks[l].state.lastBlockLength ≤ blocks[k].state.lastBlockLength ||
        blocks[k].hi ≤ blocks[l].lo) &&
      (k = l || blocks[k].state.lastBlockLength ≠ blocks[l].state.lastBlockLength ||
        cert.components.all fun x => ¬((blocks[k].lo ≤ x.src ∧ x.src < blocks[k].hi) ∧
          blocks[l].lo ≤ x.tgt ∧ x.tgt < blocks[l].hi))

/-- The tests of one block: `checkBlockEntries`, `checkBlockRows` and `checkAugmentation`. Not
specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkRetractBlock : Bool :=
  checkBlockEntries φ θ P cert B && checkBlockRows φ θ P cert B && checkAugmentation φ θ P B

/-- The tests `checkLeading` for all pairs of blocks of consecutive degrees. Not specialized, like
`RawCertificate.check`. -/
@[nospecialize]
def checkAllLeading [LinearOrder V] : Bool :=
  (List.finRange blocks.length).all fun k => (List.finRange blocks.length).all fun l =>
    blocks[k].state.lastBlockLength ≠ blocks[l].state.lastBlockLength + 1 ||
      checkLeading φ θ P cert blocks[k] blocks[l]

/-- **The check that a certificate is a cone over retracts of cubes.** The certificate `cert` and
the cubes have to pass `RawCertificate.check`, and the cubes `checkCube`; these tests are not part
of this one. For unit parameters and weight zero, the certificate is then a projective resolution of
a cup module (`retractConeResolution`, `KLRW/Certificate/RetractConeSoundness.lean`). Not
specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkRetractCone [LinearOrder V] : Bool :=
  checkNamedStates (blocks.map (·.state)) && checkTriangular cert && checkBlockOrder cert blocks &&
    blocks.all (checkRetractBlock φ θ P cert) && checkAllLeading φ θ P cert blocks

end KLRW.Certificate
