/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Cube
public import KLRW.Certificate.Strand.RawRetractCheck
public import KLRW.Placement.WordState
public import KLRW.Standard.NamedStates

/-! # The test of one step in the construction of a block

A block with one red strand is built one black strand at a time. The state of a word `l` is
`KLRW.KLRWObject.ofWord ω l`. Given raw data of an augmented block for `l`, the raw data of a step
are the label `i` of the new strand, a chain map from the block with the new strand on the left to
the block with the new strand on the right, and a retract of the cone of this chain map.

The test of a step gives the structure `KLRW.AugmentedBlock.StrandStep`. So by the theorem on towers
the new block is a resolution if the given one is.

## Main definitions

* `RawStrandStep`: the raw data of a step.
* `RawStrandStep.check`: the test.

## Main statements

* `RawStrandStep.exists_strandStep`: soundness.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory IdempotentSumComplex KLRW.Straightening

variable {S V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}

/-! ## The two windows -/

/-- The window to the left of a new strand `i`. -/
def rightStrandWindow (i : V) : RawWindow V 1 1 := ⟨[], [.black i], id⟩

/-- The window to the right of a new strand `i`. -/
def leftStrandWindow (i : V) : RawWindow V 1 1 := ⟨[.black i], [], id⟩

/-- The word in which a strand `i` at the left end moves to the right end of the strands `st`. -/
def movingWord (i : V) (st : List (StrandData V 1)) : RawWord V 1 :=
  ⟨(leftStrandWindow i).state st, ((List.range st.length).reverse).map .cross⟩

variable (ω : DominantWeight Γ) (i : V) (l : List V)

lemma describes_addRight : (rightStrandWindow i).Describes (.addRight ω i l) :=
  (rightStrandWindow i).describes_ofList _ _ _

lemma describes_addLeft : (leftStrandWindow i).Describes (.addLeft ω i l) :=
  (leftStrandWindow i).describes_ofList _ _ _

/-- The crossings of a strand that moves from one end to the other. -/
lemma cycleWord_zero_val {N m : ℕ} (h : N = m + 1) :
    (cycleWord 0 m : List (Fin (N - 1))).map (·.val) = List.range m := by
  subst h
  rw [cycleWord, List.filter_eq_self.2 fun k _ => by simp, List.map_coe_finRange_eq_range]
  rfl

/-- The moving word is the diagram of the moving strand. -/
lemma leftInterp_movingWord [CommRing S] (θ : KLRWParams S Γ) :
    RawElt.leftInterp θ (.ofWord ω (i :: l)) [(1, movingWord i (KLRWObject.ofWord ω l).toList)] =
      pullLeftMorph θ (.ofWord ω (i :: l)) 0 (l.length + 1) := by
  have h : movingWord i (KLRWObject.ofWord ω l).toList =
      pushRightWord (.ofWord ω (i :: l)) 0 (l.length + 1) := by
    have hn := KLRWStructure.numStrands_ofWord ω (i :: l)
    rw [List.length_cons] at hn
    rw [movingWord, pushRightWord, ← Placement.addRight_obj_ofWord, ← Placement.addLeft_obj,
      (describes_addLeft ω i l).toList_obj, KLRWObject.length_toList,
      KLRWStructure.numStrands_ofWord, List.map_reverse, List.map_reverse,
      cycleWord_zero_val (by omega), List.map_reverse]
  rw [RawElt.leftInterp, RawElt.interp_singleton, one_smul, h, interp_pushRightWord,
    unop_flip_pushRightMorph]

/-! ## The raw data of a step and the test -/

variable (S V) in
/-- The raw data of a step: the label of the new strand, the chain map, and a retract of its
cone. -/
structure RawStrandStep where
  /-- The label of the new strand. -/
  letter : V
  /-- The chain map from the block with the new strand on the left to the block with the new strand
  on the right. -/
  map : RawMatrix S V 1
  /-- The retract of the cone. -/
  retract : RawRetract S V 1

namespace RawStrandStep

/-- The block `B` with the new strand on the right. -/
def right (s : RawStrandStep S V) (B : RawBlock S V 1) : RawBlock S V 1 :=
  B.place (rightStrandWindow s.letter)

/-- The block `B` with the new strand on the left. -/
def left (s : RawStrandStep S V) (B : RawBlock S V 1) : RawBlock S V 1 :=
  B.place (leftStrandWindow s.letter)

variable [CommRing S] [DecidableRel Γ.Adj] [DecidableEq S]

/-- The cone of the chain map of a step. -/
def cone (s : RawStrandStep S V) (B : RawBlock S V 1) : RawBlock S V 1 :=
  .cone (s.right B) (s.left B) s.map

/-- The comparison of the rows of degree zero of the chain map: they are the product of the
augmentation, the moving word and the lift. -/
def checkLeading (θ : KLRWParams S Γ) (P : KLRWStructure Γ 1) (B : RawBlock S V 1)
    (s : RawStrandStep S V) : Bool :=
  checkZeroRowsEq θ P (s.left B).cert.summands [.single s.map]
    [.comp ((s.left B).augmentation.compElt [(1, movingWord s.letter B.state)]) (s.right B).lift]

/-- **The test of a step** that adds a strand to the block with the raw data `B` for the word
`l`. -/
def check (θ : KLRWParams S Γ) (ω : DominantWeight Γ) (l : List V) (B : RawBlock S V 1)
    (s : RawStrandStep S V) : Bool :=
  let P : KLRWStructure Γ 1 := .ofWord ω (s.letter :: l)
  (B.checkShape && ((s.left B).checkShape && ((s.right B).checkShape && (s.cone B).checkShape))) &&
    (decide (KLRWObject.ofWord ω (s.letter :: l)).IsBlockMinuscule &&
    (checkIsChainMap θ P (s.left B).cert (s.right B).cert s.map &&
    (s.checkLeading θ P B && s.retract.check θ P (s.cone B))))

/-! ## Soundness -/

variable {θ : KLRWParams S Γ} {ω : DominantWeight Γ} {l : List V} {B : RawBlock S V 1}
variable {s : RawStrandStep S V}
variable {D : AugmentedBlock θ (.ofWord ω l)} {e : D.complex.ι → ℕ} (hB : B.Describes D e)
include hB

/-- The entries of degree zero of the chain map. -/
lemma leftEntry_map_of_checkLeading (hD : D.state = .ofWord ω l)
    (hL : (s.left B).checkShape = true) (hB' : B.checkShape = true)
    (h : s.checkLeading θ (.ofWord ω (s.letter :: l)) B = true) {c b : D.complex.ι}
    (hc : D.complex.deg c = 0) :
    s.map.leftEntry θ (.ofWord ω (s.letter :: l)) (e c) (e b) =
      (Placement.addLeft ω s.letter l).hom θ (D.augmentation c) *
        pullLeftMorph θ (.ofWord ω (s.letter :: l)) 0 (l.length + 1) *
          (Placement.addRight ω s.letter l).hom θ (D.lift b) := by
  have hl := hB.place hB' (describes_addLeft ω s.letter l)
  have hr := hB.place hB' (describes_addRight ω s.letter l)
  obtain ⟨t, ht, hd, -⟩ := hl.isGivenBy.exists_summand c
  have h := leftEntry_eq_of_checkZeroRowsEq h ht (hd.symm.trans hc) (e b)
  rw [RawTerm.rows_single, RawTerm.rows_comp] at h
  rw [h, leftEntry_rowComp_compElt fun u hu => by
    rw [(hl.isPlaceable_augmentation hL hu).2.2]; exact Nat.zero_lt_one,
    ← hB.toList_state, hD, leftInterp_movingWord]
  exact congrArg₂ (· * _ * ·) (hl.augmentation_eq c).symm (hr.lift_eq b).symm

omit hB [CommRing S] [DecidableEq S] in
/-- The state of a word, with all crossings glued, is a minuscule word if the test of the state is
passed. -/
lemma isGluedMinuscule_ofWord (h : (KLRWObject.ofWord ω l).IsBlockMinuscule) :
    (KLRWObject.ofWord ω l).IsGluedMinuscule Finset.univ :=
  KLRWObject.blackCrossings_ofWord ω l ▸ h.isGluedMinuscule

omit hB [DecidableRel Γ.Adj] [DecidableEq S] in
/-- The element of the moving strand, if all crossings are glued. -/
lemma lastStrandMorph_of_glued_eq_univ {i : V} {E : AugmentedBlock θ (.ofWord ω (i :: l))}
    (hs : E.state = .ofWord ω (i :: l)) (hG : E.glued = Finset.univ) (h : E.glued.Nonempty) :
    E.lastStrandMorph h = pullLeftMorph θ (.ofWord ω (i :: l)) 0 (l.length + 1) := by
  rw [AugmentedBlock.lastStrandMorph, hs, val_adjLeft, val_adjRight,
    Placement.val_lastBlockFirst_of_eq_univ hG, Placement.val_max'_of_eq_univ hG]

/-- **Soundness of the test of a step.** If `B` describes a block for the word `l` and the step `s`
passes the test, then the new raw block describes a block for the word with the new strand, and this
block arises from the given one by a step. -/
theorem exists_strandStep (hD : D.state = .ofWord ω l) (hG : D.glued = Finset.univ)
    (h : s.check θ ω l B = true) :
    ∃ (E : AugmentedBlock θ (.ofWord ω (s.letter :: l))) (t : E.complex.ι → ℕ),
      s.retract.block.Describes E t ∧ E.state = .ofWord ω (s.letter :: l) ∧
        E.glued = Finset.univ ∧ Nonempty (D.StrandStep E) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hB', hL, hR, hC⟩, hY, hφ, hlead, hret⟩ := h
  have hl := hB.place hB' (describes_addLeft ω s.letter l)
  have hr := hB.place hB' (describes_addRight ω s.letter l)
  have hx := (Bool.and_eq_true_iff.1 hφ).1
  rw [List.all_eq_true] at hx
  let φ := s.map.toChainMap hl.isGivenBy hr.isGivenBy hx (RawMatrix.isChainMap_of_check hl.isGivenBy
    hr.isGivenBy (RawBlock.checkShape_iff.1 hL).1 hφ)
  obtain ⟨E, t, f, g, h, hE, hst, hGE, hre⟩ := RawRetract.exists_isRetract_of_check
    (hl.cone hr hR (φ := φ) hx (fun _ _ => rfl) Finset.univ) hC hret Finset.univ
  have hst' : E.state = .ofWord ω (s.letter :: l) :=
    hst.trans ((congrArg _ hD).trans (Placement.addRight_obj_ofWord ω _ l))
  have hne : E.glued.Nonempty := Placement.nonempty_of_eq_univ hGE
  refine ⟨E, t, hE, hst', hGE, ⟨{
    right := .addRight ω s.letter l
    left := .addLeft ω s.letter l
    map := φ
    inclusion := f
    retraction := g
    homotopy := h
    isGluedMinuscule := by rw [hst', hGE]; exact isGluedMinuscule_ofWord hY
    glued_nonempty := hne
    right_obj := hst.symm
    left_obj := by
      rw [hst', val_adjLeft, val_adjRight, Placement.val_lastBlockFirst_of_eq_univ hGE,
        Placement.val_max'_of_eq_univ hGE, hD, Placement.addLeft_obj,
        Placement.addRight_obj_ofWord]
    image_right_crossing := hG ▸ Placement.image_addRight_crossing hGE hne
    image_left_crossing := hG ▸ Placement.image_addLeft_crossing hGE hne
    leftApp_map := fun c b hc _ => by
      rw [lastStrandMorph_of_glued_eq_univ hst' hGE]
      exact leftEntry_map_of_checkLeading hB hD hL hB' hlead hc
    sum_inclusion_mul_retraction := hre.sum_inclusion_mul_retraction
    sum_inclusion_mul_retraction_of_ne := hre.sum_inclusion_mul_retraction_of_ne
    augmentation_eq := hre.augmentation_eq
    homotopy_mul_leftIdem := hre.homotopy_mul_leftIdem
    sum_lift_add := fun b _ => hre.sum_lift_add b }⟩⟩

end RawStrandStep

end KLRW.Certificate
