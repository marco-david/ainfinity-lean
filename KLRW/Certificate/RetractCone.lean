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
single cubes and the minimal resolution are not. This file defines the tests for the following
certificate of the minimal resolution, which never names the cone of cubes:

* for every named state, its cube, checked over a ring `S₀`, for instance `ℤ`;
* a complex `cert` over a ring `S`, for instance `ℚ`, whose summands are divided into blocks, one
  for every named state;
* for every named state, two raw matrices over `S` that make its block a retract of its cube;
* two raw matrices that are witnesses of congruences modulo the ideals of the standard modules.

**Denominators.** The idempotents of a minimal complex can have denominators: a class `b` with
`b ; b = 2 b` gives the idempotent `b / 2`. The straightening works over every ring of coefficients
with decidable equality, so the tests are over a ring `S` that contains the denominators. The cubes
have integral coefficients. They are checked over `S₀`, and enter the tests of the retracts through
a ring homomorphism `φ : S₀ →+* S`. By base change along `S →+* R`, the result holds over every
commutative ring `R` with a homomorphism from `S`: for `S = ℚ`, over every `ℚ`-algebra.

## Main definitions

* `RetractBlock`: a named state, its cube, the interval of its block and the four raw matrices.
* `checkBlockEntries`, `checkInclusionRow`, `checkRetractionRow`, `checkBlockRows`: the block is a
  retract of the cube.
* `checkAugmentation`: the retraction followed by the inclusion is the identity in degree zero, up
  to a boundary of the cube.
* `checkLeading`: the leading components between two blocks induce the maps `KLRW.moveElt` between
  the standard modules, up to boundaries of the cube.
* `checkBlockOrder`: the intervals of the blocks and the components between them.
* `checkRetractCone`: all tests, except those of the cubes and `RawCertificate.check`.

## Implementation notes

The tests of rows use `RawMatrix.rowComp`, which passes over all components of its second argument
for every component of the row. Compiled code runs `checkBlockRows` and `checkLeading` in the forms
`checkBlockRowsImpl` and `checkLeadingImpl` (`csimp` lemmas), which read the components from tables
sorted by their sources (`RawMatrix.rows`).
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening KLRWObject

variable {S₀ S V : Type*} [DecidableEq V]

/-- The raw matrix `x` with its coefficients mapped by `φ`. -/
def RawMatrix.mapCoeff {numRed : ℕ} (φ : S₀ → S) (x : RawMatrix S₀ V numRed) :
    RawMatrix S V numRed :=
  x.map fun u => ⟨u.src, u.tgt, u.elt.mapCoeff φ⟩

section Table

variable {numRed : ℕ}

/-- The components of the raw matrix `x` by their sources, read from a table for the sources below
`n`: `x.rows n a` is the list of the components with source `a` (`RawMatrix.rows_eq`). Apply this to
`x` and `n` once, so that the table is computed once. -/
def RawMatrix.rows (x : RawMatrix S V numRed) (n : ℕ) : ℕ → List (RawComponent S V numRed) :=
  let cert : RawCertificate S V numRed := ⟨List.replicate n ⟨[], [], 0, 0, 0⟩, x⟩
  let table := cert.outgoingTable
  fun a => cert.outgoingFrom table a

omit [DecidableEq V] in
/-- The table gives the components with a given source. -/
lemma RawMatrix.rows_eq (x : RawMatrix S V numRed) (n : ℕ) :
    x.rows n = fun a => x.filter fun u => u.src = a :=
  funext fun a => RawCertificate.outgoingFrom_outgoingTable _ a

variable [CommRing S]

/-- The row `a` of the composite "first `x`, then `y`" of two raw matrices, given by their
components with a given source. -/
def rowCompOfRows (x y : ℕ → List (RawComponent S V numRed)) (a : ℕ) : RawMatrix S V numRed :=
  (x a).flatMap fun u => (y u.tgt).map fun v => ⟨u.src, v.tgt, u.elt.comp v.elt⟩

/-- The row of a composite from tables is `RawMatrix.rowComp`. -/
lemma rowCompOfRows_rows (x y : RawMatrix S V numRed) (m n a : ℕ) :
    rowCompOfRows (x.rows m) (y.rows n) a = x.rowComp y a := by
  rw [RawMatrix.rows_eq, RawMatrix.rows_eq]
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
  /-- The map from the block to the cube. -/
  inclusion : RawMatrix S V 2
  /-- The map from the cube to the block. -/
  retraction : RawMatrix S V 2
  /-- The row of the first summand of the cube of a homotopy from the retraction followed by the
  inclusion to the identity of the cube. -/
  homotopy : RawMatrix S V 2
  /-- The components, from the blocks of the next degree to the summands of degree `1` of the cube,
  of the witness that the leading components induce the maps between the standard modules. -/
  leading : RawMatrix S V 2

variable [DecidableRel Γ.Adj] [CommRing S₀] [CommRing S] [DecidableEq S] (φ : S₀ →+* S)
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ 2) (cert : RawCertificate S V 2)
variable (B : RetractBlock S₀ S P)

/-! ## The retract of one cube -/

/-- The test of a component `x : a → b` of the inclusion: the summand `a` is in the block, the
summand `b` of the cube exists, the degree of `a` is that of `b` raised by the degree of the state,
and `x` absorbs the idempotent of `b`. -/
def checkInclusionEntry (x : RawComponent S V 2) : Bool :=
  match cert.summands[x.src]?, B.cube.summands[x.tgt]? with
  | some a, some b => B.lo ≤ x.src && x.src < B.hi && a.hdeg = B.state.lastBlockLength + b.hdeg &&
      (normalize θ P ((x.elt.comp (b.idem.mapCoeff φ)).sub x.elt)).isZero
  | _, _ => false

/-- The test of a component `x : b → a` of the retraction: the summand `a` is in the block, the
summand `b` of the cube exists, the degree of `a` is that of `b` raised by the degree of the state,
and `x` absorbs the idempotent of `a`. -/
def checkRetractionEntry (x : RawComponent S V 2) : Bool :=
  match cert.summands[x.tgt]?, B.cube.summands[x.src]? with
  | some a, some b => B.lo ≤ x.tgt && x.tgt < B.hi && a.hdeg = B.state.lastBlockLength + b.hdeg &&
      (normalize θ P ((x.elt.comp a.idem).sub x.elt)).isZero
  | _, _ => false

/-- The test of the components of the four matrices of a block, and of the degrees of its summands.
Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkBlockEntries : Bool :=
  B.inclusion.all (checkInclusionEntry φ θ P cert B) &&
    B.retraction.all (checkRetractionEntry θ P cert B) &&
      B.homotopy.all (fun x => x.tgt < B.cube.summands.length) &&
        B.leading.all (fun x => x.tgt < B.cube.summands.length) &&
          (List.range' B.lo (B.hi - B.lo)).all fun a =>
            cert.summands[a]?.any fun s => B.state.lastBlockLength ≤ s.hdeg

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

/-- **The test that the block is a retract of the cube**: all rows. Not specialized, like
`RawCertificate.check`. -/
@[nospecialize]
def checkBlockRows : Bool :=
  (List.range' B.lo (B.hi - B.lo)).all (checkInclusionRow φ θ P cert B) &&
    (List.range B.cube.summands.length).all (checkRetractionRow φ θ P cert B)

/-- The check of `checkBlockRows`, as compiled code runs it
(`checkBlockRows_eq_checkBlockRowsImpl`): the components of the five matrices are read from
tables. -/
@[nospecialize]
def checkBlockRowsImpl {S₀ S V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
    [DecidableRel Γ.Adj] [CommRing S₀] [CommRing S] [DecidableEq S] (φ : S₀ →+* S)
    (θ : KLRWParams S Γ) (P : KLRWStructure Γ 2) (cert : RawCertificate S V 2)
    (B : RetractBlock S₀ S P) : Bool :=
  let summands := cert.summands.toArray
  let m := B.cube.summands.length
  let n := summands.size
  let d := RawMatrix.rows cert.components n
  let d' := RawMatrix.rows (cert.components.filter fun x => B.lo ≤ x.tgt ∧ x.tgt < B.hi) n
  let e := (B.components φ).rows m
  let f := B.inclusion.rows n
  let g := B.retraction.rows m
  ((List.range' B.lo (B.hi - B.lo)).all fun a =>
      (summands[a]?.any fun s =>
        checkRowEq θ P s.state a (rowCompOfRows f e a) (rowCompOfRows d f a)) &&
      summands[a]?.any fun s =>
        checkRowEq θ P s.state a (rowCompOfRows f g a) [⟨a, a, s.idem⟩]) &&
    (List.range m).all fun b => B.cube.summands[b]?.any fun s =>
      checkRowEq θ P s.state b (rowCompOfRows g d' b) (rowCompOfRows e g b)

/-- In compiled code, `checkBlockRows` reads the components from tables. -/
@[csimp]
theorem checkBlockRows_eq_checkBlockRowsImpl : @checkBlockRows = @checkBlockRowsImpl := by
  funext S₀ S V _ _ Γ _ _ _ _ φ θ P cert B
  simp only [checkBlockRowsImpl, rowCompOfRows_rows, List.getElem?_toArray]
  rfl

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
  let n := summands.size
  let d := RawMatrix.rows cert.components n
  let e := (B'.components φ).rows B'.cube.summands.length
  let f := B.inclusion.rows n
  let f' := B'.inclusion.rows n
  let l := B'.leading.rows n
  (moveRawElt S B.state B'.state).any fun x => (List.range' B.lo (B.hi - B.lo)).all fun a =>
    summands[a]?.any fun s => s.hdeg ≠ B.state.lastBlockLength ||
      checkRowEq θ P s.state a (rowCompOfRows d f' a)
        (rowCompOfRows f (RawMatrix.rows [⟨0, 0, reflectElt x⟩] 1) a ++ rowCompOfRows l e a)

/-- In compiled code, `checkLeading` reads the components from tables. -/
@[csimp]
theorem checkLeading_eq_checkLeadingImpl : @checkLeading = @checkLeadingImpl := by
  funext S₀ S V _ _ Γ _ _ _ _ φ θ P cert _ B B'
  simp only [checkLeadingImpl, rowCompOfRows_rows, List.getElem?_toArray]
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

/-- The tests of one block: `checkBlockEntries`, `checkBlockRows` and `checkAugmentation`. -/
def checkRetractBlock : Bool :=
  checkBlockEntries φ θ P cert B && checkBlockRows φ θ P cert B && checkAugmentation φ θ P B

/-- The tests `checkLeading` for all pairs of blocks of consecutive degrees. -/
def checkAllLeading [LinearOrder V] : Bool :=
  (List.finRange blocks.length).all fun k => (List.finRange blocks.length).all fun l =>
    blocks[k].state.lastBlockLength ≠ blocks[l].state.lastBlockLength + 1 ||
      checkLeading φ θ P cert blocks[k] blocks[l]

/-- **The check that a certificate is a cone over retracts of cubes.** The certificate `cert` and
the cubes have to pass `RawCertificate.check`, and the cubes `checkCube`; these tests are not part
of this one. For unit parameters and weight zero, the certificate is then a projective resolution of
a cup module (`retractConeResolution`, `KLRW/Certificate/RetractConeSoundness.lean`). -/
def checkRetractCone [LinearOrder V] : Bool :=
  checkNamedStates (blocks.map (·.state)) && checkTriangular cert && checkBlockOrder cert blocks &&
    blocks.all (checkRetractBlock φ θ P cert) && checkAllLeading φ θ P cert blocks

end KLRW.Certificate
