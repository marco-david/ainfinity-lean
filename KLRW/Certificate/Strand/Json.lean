/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Json
public import KLRW.Certificate.Strand.RawBlockCone

/-! # Reading resolutions whose blocks are built one strand at a time

`blockConeOfString` reads a `RawBlockCone` from a JSON file, such as the files that
`scripts/klrw_strand_blocks.py` writes. The reader is not trusted: the theorems are about the data
that was read.

## Format of the file

Vertices, strands, generators and coefficients are written as in `KLRW/Certificate/Json.lean`. An
element is a list of terms `[coeff, gens]`, and a matrix is a list of components
`[src, tgt, element]`. The words of an element start at the state of its source, which is not
repeated in the file.

A *retract* is an object with the fields

* `"summands"`: a list of `[degree, state, idempotent]`, and `"components"`, a matrix;
* `"augmentation"` and `"lift"`: matrices with the target `0` and with the source `0`;
* `"inclusion"`, `"retraction"` and `"homotopy"`: the other matrices of a `RawRetract`. The
  homotopy has the source `0`.

The file is an object with the fields

* `"towers"`: a list of towers. A tower is a list of steps, the first step first, and a step is a
  retract with two more fields `"letter"`, the label of the new strand, and `"map"`, the matrix of
  the chain map;
* `"blocks"`: a list of retracts with two more fields `"fst"` and `"snd"`, the two parts of the
  block. A part `[t, n]` consists of the first `n` steps of the tower `t`;
* `"maps"`: a list of `[k, l, matrix]`, the components from the block `k` to the block `l`.
-/

@[expose] public section

namespace KLRW.Certificate

open Lean KLRW.Straightening

variable {S V : Type} [FromJson S] {n : ℕ}

/-- Read a raw element whose words start at the state `st`: a list of terms `[coeff, gens]`. -/
def rawEltFromOfJson? (st : List (StrandData V n)) (j : Json) : Except String (RawElt S V n) :=
  j |> listOfJson? fun t => do
    match (← t.getArr?).toList with
    | [coeff, gens] => pure (← fromJson? coeff, ⟨st, ← listOfJson? rawGenOfJson? gens⟩)
    | _ => throw "a term is [coeff, gens]"

/-- Read a raw matrix whose sources have the states `states`: a list of `[src, tgt, element]`. -/
def rawMatrixFromOfJson? (states : List (List (StrandData V n))) (j : Json) :
    Except String (RawMatrix S V n) :=
  let states := states.toArray
  j |> listOfJson? fun c => do
    match (← c.getArr?).toList with
    | [src, tgt, elt] =>
      let src ← src.getNat?
      let some st := states[src]? | throw s!"there is no source {src}"
      pure ⟨src, ← tgt.getNat?, ← rawEltFromOfJson? st elt⟩
    | _ => throw "a component is [src, tgt, element]"

/-- Read a summand `[degree, state, idempotent]`. -/
def rawSummandOfJson? (decV : ℕ → Option V) (j : Json) : Except String (RawSummand S V n) := do
  match (← j.getArr?).toList with
  | [hdeg, state, idem] =>
    let state ← stateOfJson? decV state
    pure ⟨state, ← rawEltFromOfJson? state idem, ← hdeg.getNat?, 0, 0⟩
  | _ => throw "a summand is [degree, state, idempotent]"

/-- Read a retract of the raw block `K`. -/
def RawRetract.ofJson? (decV : ℕ → Option V) (K : RawBlock S V n) (j : Json) :
    Except String (RawRetract S V n) := do
  let summands ← listFieldOfJson? "summands" (rawSummandOfJson? decV) j
  let matrix (key : String) (states : List (List (StrandData V n))) :
      Except String (RawMatrix S V n) := do
    (rawMatrixFromOfJson? states (← j.getObjVal? key)).mapError (s!"{key}: " ++ ·)
  let small := summands.map (·.state)
  pure { block := { cert := ⟨summands, ← matrix "components" small⟩
                    state := K.state
                    augmentation := ← matrix "augmentation" small
                    lift := ← matrix "lift" [K.state] }
         inclusion := ← matrix "inclusion" small
         retraction := ← matrix "retraction" (K.cert.summands.map (·.state))
         homotopy := ← matrix "homotopy" [K.state] }

variable [CommRing S]

/-- Read the step after the steps `T` of a tower. -/
def RawStrandStep.ofJson? (decV : ℕ → Option V) (T : List (RawStrandStep S V)) (j : Json) :
    Except String (RawStrandStep S V) := do
  let some letter := decV (← (← j.getObjVal? "letter").getNat?) | throw "unknown letter"
  let B := towerBlock T
  let left := B.place (leftStrandWindow letter)
  let map ← (rawMatrixFromOfJson? (left.cert.summands.map (·.state))
    (← j.getObjVal? "map")).mapError ("map: " ++ ·)
  let cone := (B.place (rightStrandWindow letter)).cone left map
  pure ⟨letter, map, ← RawRetract.ofJson? decV cone j⟩

/-- Read a tower: a list of steps, the first step first. -/
def rawTowerOfJson? (decV : ℕ → Option V) (j : Json) :
    Except String (List (RawStrandStep S V)) := do
  (← j.getArr?).foldlM (fun T s => return (← RawStrandStep.ofJson? decV T s) :: T) []

variable [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {P : KLRWStructure Γ 2}

/-- Read a part `[t, n]` of a block: the first `n` steps of the tower `t`. -/
def towerPartOfJson? (towers : Array (List (RawStrandStep S V))) (j : Json) :
    Except String (List (RawStrandStep S V)) := do
  match (← j.getArr?).toList with
  | [t, n] =>
    let some T := towers[← t.getNat?]? | throw "there is no such tower"
    pure (T.drop (T.length - (← n.getNat?)))
  | _ => throw "a part of a block is [tower, number of steps]"

/-- Read a block with two red strands. -/
def RawPairBlock.ofJson? (decV : ℕ → Option V) (towers : Array (List (RawStrandStep S V)))
    (j : Json) : Except String (RawPairBlock P S) := do
  let fst ← towerPartOfJson? towers (← j.getObjVal? "fst")
  let snd ← towerPartOfJson? towers (← j.getObjVal? "snd")
  let K : RawBlock S V 2 := .concat (fun _ => 0) (fun _ => 1) (towerBlock fst) (towerBlock snd)
  if count : ∀ i, (towerWord fst).count i + (towerWord snd).count i = P.blackStrands i then
    pure { fst, snd, count, retract := ← RawRetract.ofJson? decV K j }
  else throw "the black strands of a block are not those of the structure"

/-- Read a resolution whose blocks are built one strand at a time, or give an error message. -/
def blockConeOfString? (decV : ℕ → Option V) (s : String) :
    Except String (RawBlockCone S P) := do
  let j ← Json.parse s
  let towers ← listFieldOfJson? "towers" (rawTowerOfJson? decV) j
  let blocks ← listFieldOfJson? "blocks" (RawPairBlock.ofJson? decV towers.toArray) j
  let states := (blocks.map fun b => b.retract.block.cert.summands.map (·.state)).toArray
  let maps ← j |> listFieldOfJson? "maps" fun m => do
    match (← m.getArr?).toList with
    | [k, l, x] =>
      let k ← k.getNat?
      pure (k, ← l.getNat?, ← rawMatrixFromOfJson? (states[k]?.getD []) x)
    | _ => throw "an entry is [k, l, matrix]"
  pure ⟨blocks, maps⟩

/-- Read a resolution whose blocks are built one strand at a time. A file that cannot be read gives
the data without blocks, for which `RawBlockCone.exists_projectiveResolution` says nothing. -/
def blockConeOfString (decV : ℕ → Option V) (s : String) : RawBlockCone S P :=
  (blockConeOfString? decV s).toOption.getD ⟨[], []⟩

end KLRW.Certificate
