/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Cube
public import KLRW.Certificate.MoveElt
public import KLRW.Standard.NamedStates

/-! # The check that a certificate is an iterated cone of cubes

Let `P` have two red strands, and let `Ys` be a list of named states of `P`. A complex whose
summands are the cubes of the named states, one after the other, and whose leading components are
those of the cubes and of the complex of standard modules, is an iterated cone
(`KLRW.IsNamedCone`) if the parameters are units. If moreover `P` has weight zero and a named
state ends with a red strand, it is a projective resolution of the cup module of this state
(`coneCertificateResolution` in `KLRW/Certificate/ConeSoundness.lean`), with no witness of
exactness. This file defines computable tests of these properties for a raw certificate.

## The layout of the certificate

The summands are divided into blocks, one for every named state, in the order of the list. The block
of the state `Y = Ys[k]` starts at the index `coneOffset Ys k` and has the `2 ^ card` summands of
the cube of `Y` and all crossings with a black right strand. The degrees of the cube are raised by
the length of the last block of `Y`.

## Main definitions

* `coneStates Ys`: the list of the states and the degrees of the summands.
* `coneOffset Ys k`: the index of the first summand of the block `k`.
* `coneBlock Ys i`: the block that contains the summand `i`.
* `coneSizes`, `blockOfSizes`: the sizes of the blocks, and the block of a summand from them.
* `checkConeShape`: the summands are those of `coneStates Ys`, and all idempotents are identities.
* `checkConeMaps`: every block has the leading maps of its cube.
* `checkConeOrder`: the blocks are ordered by the degrees of the named states, and there are no
  components between different blocks of the same degree.
* `checkConeMoves`: the components between the first summands of the blocks are the elements
  `KLRW.moveElt` of the differential between standard modules.
* `checkCone`: these tests together with `KLRW.checkNamedStates` and `checkTriangular`.

## Main statements

* `coneStates_eq`: the block of `k` is the part of `coneStates Ys` that starts at `coneOffset Ys k`.
* `coneBlock_spec`, `coneBlock_eq`: `coneBlock Ys i` is the only block that contains `i`.

## Implementation notes

Compiled code runs `checkCone` in the form `checkConeImpl` (`checkCone_eq_checkConeImpl`, a
`csimp` lemma), which reads the entries of the differential that `checkConeMaps` and
`checkConeMoves` test from the table `RawCertificate.outgoingTable`, not by a pass over all
components for every entry.

The test `checkConeOrder` needs the number of the block (`coneBlock`) of both ends of every
component, and `coneBlock` computes the sizes of the blocks from the states each time. So compiled
code runs `checkConeOrder` in the form `checkConeOrderImpl` (`checkConeOrder_eq_checkConeOrderImpl`,
a `csimp` lemma), which computes the sizes once (`coneSizes`) and finds blocks with `blockOfSizes`.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}

/-! ## The layout -/

section Layout

variable {P : KLRWStructure Γ 2}

/-- The states and the degrees of the summands of the cone over the named states `Ys`: the cubes of
the named states, one after the other. The degrees of the cube of `Y` are raised by the length of
the last block of `Y`. -/
def coneStates (Ys : List (KLRWObject P)) : List (KLRWObject P × ℕ) :=
  Ys.flatMap fun Y => (Y.cubeStates Y.blackCrossings).map fun e => (e.1, Y.lastBlockLength + e.2)

/-- The index of the first summand of the block of the `k`-th named state: the number of summands in
the cubes of the first `k` named states. -/
def coneOffset (Ys : List (KLRWObject P)) (k : ℕ) : ℕ :=
  ((Ys.take k).map fun Y => 2 ^ Y.blackCrossings.card).sum

/-- The number of the block that contains the summand with the index `i`. For an index after the
last block, it is the number of all blocks. -/
def coneBlock : List (KLRWObject P) → ℕ → ℕ
  | [], _ => 0
  | Y :: Ys, i =>
    if i < 2 ^ Y.blackCrossings.card then 0 else coneBlock Ys (i - 2 ^ Y.blackCrossings.card) + 1

variable {Y : KLRWObject P} {Ys : List (KLRWObject P)} {i k l : ℕ}

/-- The first block starts at `0`. -/
@[simp] lemma coneOffset_zero : coneOffset Ys 0 = 0 := rfl

/-- The offsets of a list with one more state in front. -/
@[simp] lemma coneOffset_cons_add_one :
    coneOffset (Y :: Ys) (k + 1) = 2 ^ Y.blackCrossings.card + coneOffset Ys k := rfl

/-- The offset of `k` is the length of the list for the first `k` states. -/
lemma length_coneStates_take : (coneStates (Ys.take k)).length = coneOffset Ys k := by
  simp [coneStates, coneOffset, List.length_flatMap]

/-- The number of all summands is the offset after the last block. -/
lemma length_coneStates : (coneStates Ys).length = coneOffset Ys Ys.length := by
  rw [← length_coneStates_take, List.take_length]

/-- The block of `k` ends where the next block starts. -/
lemma coneOffset_add_one (hk : k < Ys.length) :
    coneOffset Ys (k + 1) = coneOffset Ys k + 2 ^ Ys[k].blackCrossings.card := by
  rw [coneOffset, ← List.take_concat_get' _ _ hk, List.map_append, List.sum_append]
  simp [coneOffset]

/-- The offsets are weakly increasing. -/
lemma coneOffset_mono : Monotone (coneOffset Ys) := fun _ _ h =>
  ((List.take_sublist_take_left h).map _).sum_le_sum fun _ _ => Nat.zero_le _

/-- An earlier block ends before a later block starts. -/
lemma coneOffset_add_le (hk : k < Ys.length) (h : k < l) :
    coneOffset Ys k + 2 ^ Ys[k].blackCrossings.card ≤ coneOffset Ys l :=
  (coneOffset_add_one hk).ge.trans (coneOffset_mono h)

/-- The block of `k` is a part of the list of the summands. -/
lemma coneStates_eq (hk : k < Ys.length) : coneStates Ys = coneStates (Ys.take k) ++
    ((Ys[k].cubeStates Ys[k].blackCrossings).map fun e => (e.1, Ys[k].lastBlockLength + e.2)) ++
      coneStates (Ys.drop (k + 1)) := by
  conv_lhs => rw [← List.take_append_drop (k + 1) Ys, ← List.take_concat_get' _ _ hk]
  simp only [coneStates, List.flatMap_append, List.flatMap_singleton]

/-- The entries of the block of `k` are the entries of the cube of the `k`-th named state. -/
lemma getElem?_coneStates (hk : k < Ys.length)
    (hi : i < (Ys[k].cubeStates Ys[k].blackCrossings).length) :
    (coneStates Ys)[coneOffset Ys k + i]? =
      some ((Ys[k].cubeStates Ys[k].blackCrossings)[i].1,
        Ys[k].lastBlockLength + (Ys[k].cubeStates Ys[k].blackCrossings)[i].2) := by
  rw [coneStates_eq hk, List.append_assoc, ← length_coneStates_take,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rwa [List.length_map]), List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some]

/-- Every index of a summand lies in the block `coneBlock Ys i`. -/
theorem coneBlock_spec (h : i < (coneStates Ys).length) : coneBlock Ys i < Ys.length ∧
    coneOffset Ys (coneBlock Ys i) ≤ i ∧ i < coneOffset Ys (coneBlock Ys i + 1) := by
  rw [length_coneStates] at h
  induction Ys generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero i)
  | cons Y Ys ih =>
    rw [List.length_cons, coneOffset_cons_add_one] at h
    rw [coneBlock]
    split_ifs with hi
    · exact ⟨Nat.succ_pos _, Nat.zero_le _, by simpa using hi⟩
    · have := ih (i := i - 2 ^ Y.blackCrossings.card) (by omega)
      simp only [List.length_cons, coneOffset_cons_add_one]
      omega

/-- An index in the block of `k` has the block number `k`. -/
theorem coneBlock_eq (hk : k < Ys.length) (h₁ : coneOffset Ys k ≤ i)
    (h₂ : i < coneOffset Ys k + 2 ^ Ys[k].blackCrossings.card) : coneBlock Ys i = k := by
  induction Ys generalizing i k with
  | nil => exact absurd hk (Nat.not_lt_zero k)
  | cons Y Ys ih =>
    cases k with
    | zero => exact ite_eq_left (by simpa using h₂)
    | succ k =>
      rw [coneOffset_cons_add_one] at h₁ h₂
      rw [List.getElem_cons_succ] at h₂
      rw [coneBlock, ite_eq_right (by omega), ih (Nat.lt_of_succ_lt_succ hk) (by omega) (by omega)]

/-- The numbers of summands of the blocks of the named states. -/
def coneSizes (Ys : List (KLRWObject P)) : List ℕ :=
  Ys.map fun Y => 2 ^ Y.blackCrossings.card

/-- The number of the block that contains the index `i`, for consecutive blocks of the given sizes.
For the sizes `coneSizes Ys` this is `coneBlock Ys i` (`blockOfSizes_coneSizes`). -/
def blockOfSizes : List ℕ → ℕ → ℕ
  | [], _ => 0
  | m :: ms, i => if i < m then 0 else blockOfSizes ms (i - m) + 1

/-- The block of a summand, from the sizes of the blocks. -/
lemma blockOfSizes_coneSizes (Ys : List (KLRWObject P)) :
    blockOfSizes (coneSizes Ys) = coneBlock Ys := by
  funext i
  induction Ys generalizing i with
  | nil => rfl
  | cons Y Ys ih => exact ite_congr rfl (fun _ => rfl) fun _ => congrArg (· + 1) (ih _)

/-- The first summand of a block lies in this block. -/
lemma coneBlock_coneOffset (hk : k < Ys.length) : coneBlock Ys (coneOffset Ys k) = k :=
  coneBlock_eq hk le_rfl (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))

end Layout

/-! ## The tests -/

variable {S : Type*}

/-- **The order of the blocks.** The degrees of the named states are weakly increasing, and every
component of the certificate between two different blocks joins blocks of different degrees. -/
def checkConeOrder {P : KLRWStructure Γ 2} (cert : RawCertificate S V 2)
    (Ys : List (KLRWObject P)) : Bool :=
  decide ((Ys.map (·.lastBlockLength)).Pairwise (· ≤ ·)) &&
    cert.components.all fun x => coneBlock Ys x.src = coneBlock Ys x.tgt ||
      Ys[coneBlock Ys x.src]?.map (·.lastBlockLength) ≠
        Ys[coneBlock Ys x.tgt]?.map (·.lastBlockLength)

/-- The check of `checkConeOrder`, as compiled code runs it
(`checkConeOrder_eq_checkConeOrderImpl`): the sizes of the blocks and the degrees of the named
states are computed once, not for every component. -/
@[nospecialize]
def checkConeOrderImpl {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {S : Type*}
    {P : KLRWStructure Γ 2} (cert : RawCertificate S V 2) (Ys : List (KLRWObject P)) : Bool :=
  let degrees := Ys.map (·.lastBlockLength)
  let sizes := coneSizes Ys
  decide (degrees.Pairwise (· ≤ ·)) &&
    cert.components.all fun x => blockOfSizes sizes x.src = blockOfSizes sizes x.tgt ||
      degrees[blockOfSizes sizes x.src]? ≠ degrees[blockOfSizes sizes x.tgt]?

/-- In compiled code, `checkConeOrder` computes the sizes and the degrees of the blocks once. -/
@[csimp]
theorem checkConeOrder_eq_checkConeOrderImpl : @checkConeOrder = @checkConeOrderImpl := by
  funext V _ _ Γ S P cert Ys
  simp only [checkConeOrderImpl, blockOfSizes_coneSizes, List.getElem?_map]
  rfl

variable [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ 2) (cert : RawCertificate S V 2)
variable (Ys : List (KLRWObject P))

/-- The summands of the certificate are those of the cone over the named states: their states and
degrees are the entries of `coneStates Ys`, in this order, and their idempotents straighten to the
identities of their states (`checkIdemEqOne`). -/
def checkConeShape : Bool :=
  cert.summands.map (fun s => (s.state, s.hdeg)) =
      (coneStates Ys).map (fun e => (e.1.toList, e.2)) &&
    cert.summands.all (checkIdemEqOne θ P)

/-- The block of every named state has the leading maps of its cube (`checkCubeMaps`). -/
def checkConeMaps : Bool :=
  (List.finRange Ys.length).all fun k =>
    checkCubeMaps θ P cert (coneOffset Ys k) Ys[k] Ys[k].blackCrossings

/-- For two named states of consecutive degrees, the component between the first summands of their
blocks is the element of the differential between their standard modules (`checkMoveElt`). -/
def checkConeMoves [LinearOrder V] : Bool :=
  (List.finRange Ys.length).all fun k => (List.finRange Ys.length).all fun l =>
    Ys[k].lastBlockLength ≠ Ys[l].lastBlockLength + 1 ||
      checkMoveElt θ P cert (coneOffset Ys k) (coneOffset Ys l) Ys[k] Ys[l]

/-- The test `checkConeMoves`, with the entries of the differential given by a function `d` in
place of `cert.dElt` (`checkConeMovesWith_dElt`). Compiled code runs it with entries read from a
table (`checkConeImpl`). -/
def checkConeMovesWith [LinearOrder V] (d : ℕ → ℕ → Straightening.RawElt S V 2) : Bool :=
  (List.finRange Ys.length).all fun k => (List.finRange Ys.length).all fun l =>
    Ys[k].lastBlockLength ≠ Ys[l].lastBlockLength + 1 ||
      (moveRawElt S Ys[k] Ys[l]).any fun x => (Straightening.normalize θ P
        ((d (coneOffset Ys k) (coneOffset Ys l)).sub (reflectElt x))).isZero

/-- With the entries of the differential of the certificate, `checkConeMovesWith` is
`checkConeMoves`. -/
lemma checkConeMovesWith_dElt [LinearOrder V] :
    checkConeMovesWith θ P Ys cert.dElt = checkConeMoves θ P cert Ys := rfl

/-- **The check that a certificate is an iterated cone over the named states `Ys`**: the named
states represent every far class of states whose blocks are minuscule words exactly once, the
summands are the cubes of the named states, the differential is triangular, and its leading
components are those of the cubes and of the complex of standard modules. For unit parameters
and weight zero, a certificate that also passes `RawCertificate.check` is a projective resolution
of a cup module (`coneCertificateResolution`).

Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkCone [LinearOrder V] : Bool :=
  checkNamedStates Ys && checkConeShape θ P cert Ys && checkTriangular cert &&
    checkConeMaps θ P cert Ys && checkConeOrder cert Ys && checkConeMoves θ P cert Ys

variable {θ P cert Ys}

/-- The six tests of `checkCone`, as separate conditions. -/
lemma checkCone_iff [LinearOrder V] : checkCone θ P cert Ys = true ↔
    checkNamedStates Ys = true ∧ checkConeShape θ P cert Ys = true ∧ checkTriangular cert = true ∧
      checkConeMaps θ P cert Ys = true ∧ checkConeOrder cert Ys = true ∧
        checkConeMoves θ P cert Ys = true := by
  simp only [checkCone, Bool.and_eq_true, and_assoc]

variable (θ P cert Ys)

/-- The check of `checkCone`, as compiled code runs it (`checkCone_eq_checkConeImpl`): the
entries of the differential that `checkConeMaps` and `checkConeMoves` test are read from a table
of the components by source (`RawCertificate.outgoingTable`), not found by a pass over all
components for each entry. Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkConeImpl [LinearOrder V] : Bool :=
  let table := cert.outgoingTable
  let d := cert.dEltFrom table
  checkNamedStates Ys && checkConeShape θ P cert Ys && checkTriangular cert &&
    ((List.finRange Ys.length).all fun k =>
      checkCubeMapsWith θ P d (coneOffset Ys k) Ys[k] Ys[k].blackCrossings) &&
    checkConeOrder cert Ys && checkConeMovesWith θ P Ys d

/-- In compiled code, `checkCone` reads the entries of the differential from a table. -/
@[csimp]
theorem checkCone_eq_checkConeImpl : @checkCone = @checkConeImpl := by
  funext V _ _ Γ S _ _ _ θ P cert Ys _
  simp only [checkConeImpl, RawCertificate.dEltFrom_outgoingTable, checkCubeMapsWith_dElt,
    checkConeMovesWith_dElt]
  rfl

end KLRW.Certificate
