/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.CubeSoundness
public import KLRW.Certificate.FarWord
public import KLRW.Certificate.ReflectElt
public import KLRW.Standard.MoveTerm

/-! # The elements of the differential between standard modules, as raw elements

The component of the differential from the standard module of `Y` to the standard module of `Y₂`
is the right multiplication with the element `KLRW.moveElt θ Y Y₂`, a signed sum over the labels.
This file computes this element as a raw element, and compares an entry of a raw certificate with
it.

## Main definitions

* `moveRawTerm S Y i Y₂`: the raw element of `KLRW.moveTerm θ Y i Y₂`, or `none`.
* `moveRawElt S Y Y₂`: the raw element of `KLRW.moveElt θ Y Y₂`, or `none`.
* `checkMoveElt θ P cert i j Y Y₂`: the test for the entry `(i, j)` of a certificate.

## Main statements

* `interp_moveRawTerm`, `interp_moveRawElt`: the raw elements are correct if there is an answer.
* `leftComponent_eq_moveElt_of_checkMoveElt`: the soundness of `checkMoveElt`.

## Conventions

The words are listed as in `KLRW/Straightening/RawWord.lean`: the head is applied last. The element
`KLRW.moveElt θ Y Y₂` is a morphism from `Y₂` to `Y`. So the raw words of `moveRawElt` start at
`Y₂`: first a word of far crossings from `Y₂` to `Y.pullLeft a q`, then the word `pushRightWord`
from `Y.pullLeft a q` to `Y`.

The entry `(i, j)` of a certificate is a morphism from the state of the summand `i` to the state of
the summand `j`, and the map of left modules is the right multiplication with its reflection. If
this map is `KLRW.moveElt θ Y Y₂`, then `i` has the state `Y` and `j` has the state `Y₂`, and the
entry is the reflection of `KLRW.moveElt θ Y Y₂`. So `checkMoveElt` compares the entry with
`reflectElt (moveRawElt S Y Y₂)`.

The words of far crossings and the test of the blocks are in `KLRW/Certificate/FarWord.lean`, the
reflection of raw elements in `KLRW/Certificate/ReflectElt.lean`.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening KLRWObject

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} {numRed : ℕ}

/-! ## The term of a label -/

/-- The search for a position with a property that at most one position has. -/
lemma find?_finRange_eq_some_iff {n : ℕ} {p : Fin n → Prop} [DecidablePred p]
    (hp : ∀ {a b}, p a → p b → a = b) {a : Fin n} :
    ((List.finRange n).find? fun a => p a) = some a ↔ p a := by
  have hs {b : Fin n} (h : ((List.finRange n).find? fun a => p a) = some b) : p b := by
    simpa using List.find?_some h
  refine ⟨hs, fun ha => ?_⟩
  cases h : (List.finRange n).find? fun a => p a with
  | none => simpa [ha] using List.find?_eq_none.1 h a (List.mem_finRange a)
  | some b => rw [hp (hs h) ha]

section Term

variable [Fintype V] {P : KLRWStructure Γ numRed}

/-- It is decidable whether the last red strand is at the position `a`. -/
instance decidableIsLastRed (Y : KLRWObject P) (a : Fin P.numStrands) :
    Decidable (Y.IsLastRed a) :=
  decidable_of_iff ((Y.strandSeq a).color = .red ∧ ∀ p, a < p → (Y.strandSeq p).color = .black)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The position of the last red strand. -/
def lastRedPos? (Y : KLRWObject P) : Option (Fin P.numStrands) :=
  (List.finRange P.numStrands).find? fun a => Y.IsLastRed a

/-- The generators of `pushRightWord Y a q`, which do not depend on `Y`: the strand at the
position `a` moves right to the position `q`. -/
def pushRightGens (P : KLRWStructure Γ numRed) (a q : ℕ) : List RawGen :=
  ((cycleWord a q : List (Fin (P.numStrands - 1))).reverse.map (·.val)).map .cross

/-- The strands of `Y.pullLeft a q`, computed on the list of strands of `Y`. -/
def pullLeftList (Y : KLRWObject P) (a q : ℕ) : List (StrandData V numRed) :=
  endState Y.toList (((cycleWord a q : List (Fin (P.numStrands - 1))).map (·.val)).map .cross)

/-- The list `pullLeftList Y a q` is the list of strands of `Y.pullLeft a q`. -/
lemma pullLeftList_eq_toList (Y : KLRWObject P) (a q : ℕ) :
    pullLeftList Y a q = (Y.pullLeft a q).toList :=
  endState_toList Y (toOps?_map_cross _)

variable {X Y : KLRWObject P} {i : V} {a q : Fin P.numStrands}

/-- The search for the last red strand is correct. -/
lemma lastRedPos?_eq_some_iff : lastRedPos? Y = some a ↔ Y.IsLastRed a :=
  find?_finRange_eq_some_iff IsLastRed.eq

variable [DecidableRel Γ.Adj]

/-- It is decidable whether the label `i` is free to the right at the position `q`. -/
instance decidableIsRightFree (Y : KLRWObject P) (i : V) (q : Fin P.numStrands) :
    Decidable (Y.IsRightFree i q) :=
  decidable_of_iff (Y.strandSeq q = .black i ∧
      ∀ r, q < r → RawState.isFar Γ (.black i) (Y.strandSeq r) = true)
    (by simp only [RawState.isFar_iff, IsRightFree])

/-- The position at which the label `i` is free to the right. -/
def rightFreePos? (Y : KLRWObject P) (i : V) : Option (Fin P.numStrands) :=
  (List.finRange P.numStrands).find? fun q => Y.IsRightFree i q

/-- The search for the free position of a label is correct. -/
lemma rightFreePos?_eq_some_iff : rightFreePos? Y i = some q ↔ Y.IsRightFree i q :=
  find?_finRange_eq_some_iff IsRightFree.eq

variable (S : Type*) [CommRing S]

/-- The raw element of `pushRightMorph θ Y a q * farMorph θ (Y.pullLeft a q) Y₂`. It is `[]` if the
blocks of `Y.pullLeft a q` and `Y₂` have different strands, and `none` if they have the same
strands but `farWordTo` does not find a word of far crossings. -/
def moveRawTermAt (Y : KLRWObject P) (a q : Fin P.numStrands) (Y₂ : KLRWObject P) :
    Option (RawElt S V numRed) :=
  let src := Y₂.toList
  let mid := pullLeftList Y a q
  if checkSameBlocks mid src then
    let w := farWordTo mid src
    if checkFarWord Γ src w mid then some [(1, ⟨src, pushRightGens P a q ++ w.map .cross⟩)]
    else none
  else some []

/-- The raw element of `KLRW.moveTerm θ Y i Y₂`, a morphism from `Y₂` to `Y`, or `none` if no answer
is found. -/
def moveRawTerm (Y : KLRWObject P) (i : V) (Y₂ : KLRWObject P) : Option (RawElt S V numRed) :=
  match lastRedPos? Y, rightFreePos? Y i with
  | some a, some q => if a < q then moveRawTermAt S Y a q Y₂ else some []
  | _, _ => some []

variable {S} (θ : KLRWParams S Γ) {Y₂ : KLRWObject P} {x : RawElt S V numRed}

/-- **Soundness of `moveRawTermAt`.** -/
lemma interp_moveRawTermAt (h : moveRawTermAt S Y a q Y₂ = some x) :
    RawElt.interp θ P x = pushRightMorph θ Y a q * farMorph θ (Y.pullLeft a q) Y₂ := by
  simp only [moveRawTermAt, pullLeftList_eq_toList] at h
  split_ifs at h with hb hw
  · obtain rfl := Option.some.inj h
    rw [RawElt.interp_singleton, one_smul, interp_append_of_checkFarWord θ hw,
      ← interp_pushRightWord]
    rfl
  · obtain rfl := Option.some.inj h
    rw [farMorph_of_not_isFarReachable θ (mt checkSameBlocks_of_isFarReachable hb), mul_zero,
      RawElt.interp_nil]

/-- **Soundness of `moveRawTerm`**: if there is an answer, it is the term of the label. -/
theorem interp_moveRawTerm (h : moveRawTerm S Y i Y₂ = some x) :
    RawElt.interp θ P x = moveTerm θ Y i Y₂ := by
  rw [moveRawTerm] at h
  split at h
  · rename_i a q ha hq
    rw [lastRedPos?_eq_some_iff] at ha
    rw [rightFreePos?_eq_some_iff] at hq
    split_ifs at h with haq
    · rw [moveTerm_eq θ ha haq hq, interp_moveRawTermAt θ h]
    · obtain rfl := Option.some.inj h
      exact (moveTerm_eq_zero θ (fun a' q' ha' h' hq' => haq (ha'.eq ha ▸ hq'.eq hq ▸ h')) Y₂).symm
  · rename_i hno
    obtain rfl := Option.some.inj h
    exact (moveTerm_eq_zero θ (fun a q ha _ hq =>
      hno a q (lastRedPos?_eq_some_iff.2 ha) (rightFreePos?_eq_some_iff.2 hq)) Y₂).symm

end Term

/-! ## The signed sum over the labels -/

section Sum

variable {S : Type*} [CommRing S]

/-- The sum of the raw elements `f i` over a list of labels, or `none` if one of them is `none`. -/
def rawSum? (f : V → Option (RawElt S V numRed)) : List V → Option (RawElt S V numRed)
  | [] => some []
  | i :: l => (f i).bind fun x => (rawSum? f l).map (x ++ ·)

variable [Fintype V] {P : KLRWStructure Γ numRed} (θ : KLRWParams S Γ)

/-- The interpretation of `rawSum?` is the sum of the interpretations. -/
lemma interp_rawSum? {f : V → Option (RawElt S V numRed)} {g : V → KLRWAlg θ P}
    (hf : ∀ i x, f i = some x → RawElt.interp θ P x = g i) {l : List V} {x : RawElt S V numRed}
    (h : rawSum? f l = some x) : RawElt.interp θ P x = (l.map g).sum := by
  induction l generalizing x with
  | nil =>
    obtain rfl := Option.some.inj h
    rfl
  | cons i l ih =>
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [RawElt.interp_append, hf i y hy, ih hz, List.map_cons, List.sum_cons]

variable [LinearOrder V]

/-- The multiple of a raw element by the sign of the label `i`. The sign is not computed for the
element `[]`, which is the term of most labels. -/
def signSmul (Y : KLRWObject P) (i : V) : RawElt S V numRed → RawElt S V numRed
  | [] => []
  | t :: x => RawElt.smul (Y.moveSign i : S) (t :: x)

/-- The interpretation of `signSmul`. -/
lemma interp_signSmul (Y : KLRWObject P) (i : V) (x : RawElt S V numRed) :
    RawElt.interp θ P (signSmul Y i x) = Y.moveSign i • RawElt.interp θ P x := by
  refine Eq.trans ?_ (Int.cast_smul_eq_zsmul S _ (RawElt.interp θ P x))
  cases x with
  | nil => rw [signSmul, RawElt.interp_nil, smul_zero]
  | cons t x => rw [signSmul, RawElt.interp_smul]

variable [DecidableRel Γ.Adj]

variable (S) in
/-- The raw element of `KLRW.moveElt θ Y Y₂`, a morphism from `Y₂` to `Y`: the sum over the labels,
in increasing order, of the raw terms with their signs. It is `none` if one of the terms is
`none`. -/
def moveRawElt (Y Y₂ : KLRWObject P) : Option (RawElt S V numRed) :=
  rawSum? (fun i => (moveRawTerm S Y i Y₂).map (signSmul Y i))
    (Finset.univ.sort (· ≤ ·))

/-- **Soundness of `moveRawElt`**: if there is an answer, it is the element of the differential from
the standard module of `Y` to the standard module of `Y₂`. -/
theorem interp_moveRawElt {Y Y₂ : KLRWObject P} {x : RawElt S V numRed}
    (h : moveRawElt S Y Y₂ = some x) : RawElt.interp θ P x = moveElt θ Y Y₂ := by
  rw [interp_rawSum? θ (g := fun i => Y.moveSign i • moveTerm θ Y i Y₂) (fun i y hy => ?_) h]
  · rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset, moveElt]
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
    rw [interp_signSmul, interp_moveRawTerm θ hz]

end Sum

/-! ## The test for an entry of a certificate -/

section Check

variable [Fintype V] [LinearOrder V] [DecidableRel Γ.Adj] {S : Type*} [CommRing S] [DecidableEq S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) (cert : RawCertificate S V numRed)

/-- **The test that an entry of a certificate is an element of the differential between standard
modules**: `moveRawElt S Y Y₂` has an answer, and the entry from the summand `i` (with the state
`Y`) to the summand `j` (with the state `Y₂`) straightens to its reflection. The reflection is
needed because the maps of left modules are the reflections of the entries.

Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkMoveElt (i j : ℕ) (Y Y₂ : KLRWObject P) : Bool :=
  (moveRawElt S Y Y₂).any fun x =>
    (normalize θ P ((cert.dElt i j).sub (reflectElt x))).isZero

variable {θ P cert} {i j : ℕ} {Y Y₂ : KLRWObject P}

/-- An entry that passes the test is the reflection of the element of the differential. -/
lemma interp_dElt_of_checkMoveElt (h : checkMoveElt θ P cert i j Y Y₂ = true) :
    RawElt.interp θ P (cert.dElt i j) = (KLRWAlg.flip θ (moveElt θ Y Y₂)).unop := by
  obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).1 h
  have h0 := interp_eq_zero_of_isZero_normalize θ h
  rwa [RawElt.interp_sub, sub_eq_zero, interp_reflectElt, interp_moveRawElt θ hx] at h0

/-- **Soundness of `checkMoveElt`.** The component of the complex of left modules from the summand
`i` to the summand `j` is the right multiplication with `KLRW.moveElt θ Y Y₂`. -/
theorem leftComponent_eq_moveElt_of_checkMoveElt (hcert : cert.check θ P = true)
    (a b : (cert.toIdempotentSumComplexOfCheck θ P hcert).ι)
    (ha : Fin.val (n := cert.summands.length) a = i)
    (hb : Fin.val (n := cert.summands.length) b = j)
    (h : checkMoveElt θ P cert i j Y Y₂ = true) :
    leftComponent (cert.toIdempotentSumComplexOfCheck θ P hcert) a b = moveElt θ Y Y₂ := by
  rw [leftComponent_eq_unop_flip_interp_dElt hcert a b ha hb, interp_dElt_of_checkMoveElt h,
    KLRWAlg.unop_flip_unop_flip]

end Check

end KLRW.Certificate
