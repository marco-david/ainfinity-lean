/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.RawMatrix
public import KLRW.Certificate.Soundness
public import KLRW.FreeStrand.Cube

/-! # The check that a certificate is a cube

Let `Y` be a state, and let `B` be a set of glued crossings of `Y` whose blocks are minuscule
words. If the parameters are units, a complex with a triangular differential, the shape of the
cube of `(Y, B)` and the leading maps of the cube is a projective resolution
(`KLRW/FreeStrand/CubeResolution.lean`). This file defines computable tests of these three
properties of a raw certificate; `KLRW/Certificate/CubeSoundness.lean` proves them sound. So no
witness of exactness is needed.

## Main definitions

* `checkCubeShape`: the states and the degrees of the summands are the list
  `KLRW.KLRWObject.cubeStates Y B`, and all idempotents are identities.
* `checkTriangular`: every component goes to a summand with a smaller index.
* `checkCubeMaps`: the lowest component of each cone of the cube is the map of the short exact
  sequence of the last block, `KLRW.pullLeftMorph`.
* `checkCube`: the three tests together.

## Main statements

* `interp_pushRightWord`: the raw word `pushRightWord` is the diagram `KLRW.pushRightMorph`.

## Implementation notes

The components of a certificate are morphisms of the KLRW category, and the maps of the complex of
left modules are their reflections. The reflection of `KLRW.pullLeftMorph`, in which a strand moves
to the left, is `KLRW.pushRightMorph`, in which it moves back to the right. So `checkCubeMaps`
compares the components with the raw word `pushRightWord`.

Compiled code runs `checkCube` in the form `checkCubeImpl` (`checkCube_eq_checkCubeImpl`, a
`csimp` lemma), which reads the entries of the differential from the table
`RawCertificate.outgoingTable`, not by a pass over all components for every entry. In the same way
it runs `checkCubeMaps` in the form `checkCubeMapsImpl` (`checkCubeMaps_eq_checkCubeMapsImpl`).
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening KLRWObject

variable {S V : Type*} [DecidableEq V] {numRed : ℕ}

/-- Every component of the differential goes to a summand with a smaller index. -/
def checkTriangular (cert : RawCertificate S V numRed) : Bool :=
  cert.components.all fun x => x.tgt < x.src

variable [Fintype V] {Γ : SimpleGraph V}

/-- The raw word of `KLRW.pushRightMorph`: from the state `Y.pullLeft a q` to the state `Y`, the
strand at the position `a` moves right to the position `q`. -/
def pushRightWord {P : KLRWStructure Γ numRed} (Y : KLRWObject P) (a q : ℕ) : RawWord V numRed :=
  ⟨(Y.pullLeft a q).toList,
    ((cycleWord a q : List (Fin (P.numStrands - 1))).reverse.map (·.val)).map .cross⟩

variable [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) (cert : RawCertificate S V numRed)

/-- The summands of the certificate are those of the cube of `(Y, B)`: their states and degrees are
the entries of `Y.cubeStates B`, in this order, and their idempotents straighten to the identities
of their states (`checkIdemEqOne`). -/
def checkCubeShape (Y : KLRWObject P) (B : Finset (Fin (P.numStrands - 1))) : Bool :=
  cert.summands.map (fun s => (s.state, s.hdeg)) =
      (Y.cubeStates B).map (fun e => (e.1.toList, e.2)) &&
    cert.summands.all (checkIdemEqOne θ P)

/-- The leading maps of the cube of `(Y, B)` on the summands with the indices from `lo` on. If `B`
is not empty, this tests the two halves of the cube, and that the entry of the differential from the
first summand of the second half to the first summand of the first half straightens to the diagram
`pushRightWord` of the last block. -/
def checkCubeMaps (lo : ℕ) (Y : KLRWObject P) (B : Finset (Fin (P.numStrands - 1))) : Bool :=
  if hB : B.Nonempty then
    checkCubeMaps lo Y (B.erase (B.max' hB)) &&
      checkCubeMaps (lo + 2 ^ (B.card - 1))
        (Y.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB)))
        (B.erase (lastBlockFirst B hB)) &&
      (normalize θ P ((cert.dElt (lo + 2 ^ (B.card - 1)) lo).sub
        [(1, pushRightWord Y (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB)))])).isZero
  else true
termination_by B.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem (B.max'_mem hB)
  · exact Finset.card_erase_lt_of_mem (lastBlockFirst_mem hB)

/-- The test `checkCubeMaps`, with the entries of the differential given by a function `d` in
place of `cert.dElt` (`checkCubeMapsWith_dElt`). Compiled code runs it with entries read from a
table (`checkCubeMapsImpl`, `checkCubeImpl`). -/
def checkCubeMapsWith (d : ℕ → ℕ → RawElt S V numRed) (lo : ℕ) (Y : KLRWObject P)
    (B : Finset (Fin (P.numStrands - 1))) : Bool :=
  if hB : B.Nonempty then
    checkCubeMapsWith d lo Y (B.erase (B.max' hB)) &&
      checkCubeMapsWith d (lo + 2 ^ (B.card - 1))
        (Y.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB)))
        (B.erase (lastBlockFirst B hB)) &&
      (normalize θ P ((d (lo + 2 ^ (B.card - 1)) lo).sub
        [(1, pushRightWord Y (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB)))])).isZero
  else true
termination_by B.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem (B.max'_mem hB)
  · exact Finset.card_erase_lt_of_mem (lastBlockFirst_mem hB)

/-- With the entries of the differential of the certificate, `checkCubeMapsWith` is
`checkCubeMaps`. -/
lemma checkCubeMapsWith_dElt (lo : ℕ) (Y : KLRWObject P) (B : Finset (Fin (P.numStrands - 1))) :
    checkCubeMapsWith θ P cert.dElt lo Y B = checkCubeMaps θ P cert lo Y B := by
  fun_induction checkCubeMaps θ P cert lo Y B with
  | case1 lo Y B hB ih₁ ih₂ => rw [checkCubeMapsWith, dite_eq_left hB, ih₁, ih₂]
  | case2 lo Y B hB => rw [checkCubeMapsWith, dite_eq_right hB]

/-- The check of `checkCubeMaps`, as compiled code runs it (`checkCubeMaps_eq_checkCubeMapsImpl`):
the entries of the differential are read from the table `RawCertificate.outgoingTable`. -/
@[nospecialize]
def checkCubeMapsImpl {S V : Type*} [DecidableEq V] {numRed : ℕ} [Fintype V] {Γ : SimpleGraph V}
    [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] (θ : KLRWParams S Γ)
    (P : KLRWStructure Γ numRed) (cert : RawCertificate S V numRed) (lo : ℕ) (Y : KLRWObject P)
    (B : Finset (Fin (P.numStrands - 1))) : Bool :=
  let table := cert.outgoingTable
  checkCubeMapsWith θ P
    (fun a b => ((cert.outgoingFrom table a).filter fun x => x.tgt = b).flatMap (·.elt)) lo Y B

/-- In compiled code, `checkCubeMaps` reads the entries of the differential from a table. -/
@[csimp]
theorem checkCubeMaps_eq_checkCubeMapsImpl : @checkCubeMaps = @checkCubeMapsImpl := by
  funext S V _ numRed _ Γ _ _ _ θ P cert lo Y B
  simp only [checkCubeMapsImpl, RawCertificate.outgoingFrom_outgoingTable]
  exact (checkCubeMapsWith_dElt θ P cert lo Y B).symm

/-- `checkCubeMaps` depends only on the entries of the differential inside the cube that go to a
summand with a smaller index. -/
lemma checkCubeMaps_congr {S V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
    [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] {numRed : ℕ} (θ : KLRWParams S Γ)
    {P : KLRWStructure Γ numRed} {cert cert' : RawCertificate S V numRed} {lo : ℕ}
    {Y : KLRWObject P} {B : Finset (Fin (P.numStrands - 1))}
    (h : ∀ a b, lo ≤ b → b < a → a < lo + 2 ^ B.card → cert.dElt a b = cert'.dElt a b) :
    checkCubeMaps θ P cert lo Y B = checkCubeMaps θ P cert' lo Y B := by
  fun_induction checkCubeMaps θ P cert lo Y B with
  | case1 lo Y B hB ih₁ ih₂ =>
    have hc := two_pow_card_eq hB
    have hpos := Nat.two_pow_pos (B.card - 1)
    rw [card_erase_max'] at ih₁
    rw [card_erase_lastBlockFirst] at ih₂
    rw [checkCubeMaps.eq_1 θ P cert', dite_eq_left hB,
      ih₁ fun a b _ _ _ => h a b (by omega) (by omega) (by omega),
      ih₂ fun a b _ _ _ => h a b (by omega) (by omega) (by omega),
      h _ _ le_rfl (by omega) (by omega)]
  | case2 lo Y B hB => rw [checkCubeMaps, dite_eq_right hB]

/-- **The check that a certificate is the cube of `(Y, B)`**: its summands are those of the cube,
its differential is triangular, and it has the leading maps of the cube. With
`RawCertificate.check`, minuscule blocks and parameters that are units, it gives a projective
resolution of the standard module of `Y` if `B = Y.blackCrossings` (`cubeCertificateResolution`).

Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkCube (Y : KLRWObject P) (B : Finset (Fin (P.numStrands - 1))) : Bool :=
  checkCubeShape θ P cert Y B && checkTriangular cert && checkCubeMaps θ P cert 0 Y B

/-- The check of `checkCube`, as compiled code runs it (`checkCube_eq_checkCubeImpl`): the
components are sorted by their source once (`RawCertificate.outgoingTable`), and the entries of
the differential that `checkCubeMaps` tests are read from this table. With `cert.dElt`, every
one of the `2 ^ B.card - 1` entries is found by a pass over all components. Not specialized,
like `RawCertificate.check`. -/
@[nospecialize]
def checkCubeImpl (Y : KLRWObject P) (B : Finset (Fin (P.numStrands - 1))) : Bool :=
  let table := cert.outgoingTable
  checkCubeShape θ P cert Y B && checkTriangular cert &&
    checkCubeMapsWith θ P
      (fun a b => ((cert.outgoingFrom table a).filter fun x => x.tgt = b).flatMap (·.elt)) 0 Y B

/-- In compiled code, `checkCube` reads the entries of the differential from a table. -/
@[csimp]
theorem checkCube_eq_checkCubeImpl : @checkCube = @checkCubeImpl := by
  funext S V _ numRed _ Γ _ _ _ θ P cert Y B
  simp only [checkCubeImpl, RawCertificate.outgoingFrom_outgoingTable]
  exact congrArg (_ && ·) (checkCubeMapsWith_dElt θ P cert 0 Y B).symm

/-! ## The value of the raw word -/

section Interp

variable {S V : Type*} [DecidableEq V] [Fintype V] {numRed : ℕ} {Γ : SimpleGraph V}
variable [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

/-- The raw word `pushRightWord` is the diagram in which one strand moves to the right. -/
lemma interp_pushRightWord (Y : KLRWObject P) (a q : ℕ) :
    (pushRightWord Y a q).interp θ P = pushRightMorph θ Y a q := by
  rw [pushRightWord, RawWord.interp_mk_toList, interpGens_of_toOps?_eq_some θ (toOps?_map_cross _),
    pushRightMorph_eq_wordMorph]

end Interp

end KLRW.Certificate
