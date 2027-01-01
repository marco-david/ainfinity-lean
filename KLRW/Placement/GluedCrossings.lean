/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.LastBlock
public import KLRW.Placement.TensorProduct

/-! # Glued crossings in a window

Let `κ` be a placement of `P` in `P'` (`KLRW/Placement/Basic.lean`), and let `B` be a set of glued
crossings of a state `Y` of `P` (`KLRW/FreeStrand/GluedBlock.lean`). In the placed state `κ.obj Y`
the crossings `B.image κ.crossing` are glued. If the blocks of `B` are minuscule words, so are those
of the placed state: the first strand of a block is red, so the strands outside of the window do not
contribute to the pairings.

The last block of the placed crossings is the placed last block, also if there are more glued
crossings to the left of the window. This is the case of two windows. A strand that moves to the
left in `Y` gives a strand that moves to the left in the placed state.

## Main statements

* `KLRW.Placement.isGluedMinuscule_obj`, `KLRW.BiPlacement.isGluedMinuscule_obj`: minuscule words
  stay minuscule words in one window and in two windows.
* `KLRW.Placement.max'_union_image_crossing`, `KLRW.Placement.lastBlockFirst_union_image_crossing`:
  the last and the first crossing of the last block.
* `KLRW.Placement.obj_pullLeft`, `KLRW.Placement.hom_pullLeftMorph`: a strand that moves to the left
  in a window.
-/

public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {n n₁ n₂ n' n'' : ℕ}
variable {P : KLRWStructure Γ n} {P₁ : KLRWStructure Γ n₁} {P₂ : KLRWStructure Γ n₂}
variable {P' : KLRWStructure Γ n'}

/-- The crossing before the last block is not glued. -/
lemma adjRight_ne_adjLeft_lastBlockFirst {n : ℕ} {B : Finset (Fin (n - 1))} (hB : B.Nonempty)
    {k : Fin (n - 1)} (hk : k ∈ B) : adjRight k ≠ adjLeft (lastBlockFirst B hB) := fun he => by
  have hv : k.val + 1 = (lastBlockFirst B hB).val := congrArg Fin.val he
  refine absurd (lastBlockFirst_le (k := k) hB fun l h h' => ?_) (by rw [Fin.le_def]; omega)
  rcases h.eq_or_lt with rfl | hlt
  · exact hk
  · exact mem_of_lastBlockFirst_le hB (Fin.le_def.2 (by have := Fin.lt_def.1 hlt; omega)) h'

/-! ## Minuscule words in windows -/

/-- The union of two sets of glued crossings whose blocks are minuscule words. -/
lemma KLRWObject.IsGluedMinuscule.union [DecidableRel Γ.Adj] {Y : KLRWObject P}
    {B B' : Finset (Fin (P.numStrands - 1))} (h : Y.IsGluedMinuscule B)
    (h' : Y.IsGluedMinuscule B') : Y.IsGluedMinuscule (B ∪ B') where
  exists_black k hk := (Finset.mem_union.1 hk).elim (h.exists_black k) (h'.exists_black k)
  color_eq_red_or_exists k hk := by
    refine (Finset.mem_union.1 hk).elim (fun hk => ?_) fun hk => ?_
    · exact (h.color_eq_red_or_exists k hk).imp_right fun ⟨l, hl, he⟩ =>
        ⟨l, Finset.mem_union_left _ hl, he⟩
    · exact (h'.color_eq_red_or_exists k hk).imp_right fun ⟨l, hl, he⟩ =>
        ⟨l, Finset.mem_union_right _ hl, he⟩

namespace Placement

variable (κ : Placement P P') {Y : KLRWObject P}

/-- A placed strand adds the same weight. -/
lemma pairing_mapRed [DecidableRel Γ.Adj] (d : StrandData V n) (j : V) :
    (d.mapRed κ.redMap).pairing P' j = d.pairing P j := by
  cases d with
  | black i => rfl
  | red m => simp only [StrandData.mapRed_red, StrandData.pairing_red, κ.redStrands_redMap]

section IsGluedMinuscule

variable [DecidableRel Γ.Adj] {B : Finset (Fin (P.numStrands - 1))}

/-- The pairing at the right strand of a glued crossing only depends on the strands of the
window. -/
lemma blockPairingBefore_adjRight_crossing (h : Y.IsGluedMinuscule B)
    {k : Fin (P.numStrands - 1)} (hk : k ∈ B) (j : V) :
    (κ.obj Y).blockPairingBefore (adjRight (κ.crossing k)) j =
      Y.blockPairingBefore (adjRight k) j := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    have hb := h.color_adjRight hk
    have hb' : ((κ.obj Y).strandSeq (adjRight (κ.crossing k))).color = .black := by
      rw [← pos_adjRight, strandSeq_obj_pos, StrandData.color_mapRed, hb]
    rw [KLRWObject.blockPairingBefore_adjRight hb, KLRWObject.blockPairingBefore_adjRight hb',
      ← pos_adjLeft, strandSeq_obj_pos, pairing_mapRed]
    congr 1
    rcases h.color_eq_red_or_exists k hk with hr | ⟨l, hl, he⟩
    · rw [KLRWObject.blockPairingBefore_of_color_eq_red hr,
        KLRWObject.blockPairingBefore_of_color_eq_red]
      rw [strandSeq_obj_pos, StrandData.color_mapRed, hr]
    · rw [← he, pos_adjRight]
      exact ih l ((adjLeft_lt_adjRight l).trans_eq he) hl

/-- **Minuscule words stay minuscule words in a window.** -/
theorem isGluedMinuscule_obj (h : Y.IsGluedMinuscule B) :
    (κ.obj Y).IsGluedMinuscule (B.image κ.crossing) where
  exists_black := by
    refine Finset.forall_mem_image.2 fun k hk => ?_
    obtain ⟨i, hi, hi'⟩ := h.exists_black k hk
    refine ⟨i, ?_, (κ.blockPairingBefore_adjRight_crossing h hk i).trans hi'⟩
    rw [← pos_adjRight, strandSeq_obj_pos, hi, StrandData.mapRed_black]
  color_eq_red_or_exists := by
    refine Finset.forall_mem_image.2 fun k hk => ?_
    rw [← pos_adjLeft, strandSeq_obj_pos, StrandData.color_mapRed]
    refine (h.color_eq_red_or_exists k hk).imp_right fun ⟨l, hl, he⟩ => ?_
    exact ⟨_, Finset.mem_image_of_mem _ hl, by rw [← pos_adjRight, he]⟩

end IsGluedMinuscule

/-! ## The last block of a window -/

lemma crossing_strictMono : StrictMono κ.crossing := fun k l h => by
  simpa only [Fin.lt_def, val_crossing, Nat.add_lt_add_iff_left] using h

lemma crossing_injective : Function.Injective κ.crossing := κ.crossing_strictMono.injective

/-- The glued crossings in a window inside a window. -/
lemma image_comp_crossing {P'' : KLRWStructure Γ n''} (κ' : Placement P' P'')
    (B : Finset (Fin (P.numStrands - 1))) :
    B.image (κ'.comp κ).crossing = (B.image κ.crossing).image κ'.crossing := by
  rw [Finset.image_image]
  exact Finset.image_congr fun k _ => κ'.comp_crossing κ k

/-- A crossing between two crossings of the window is in the window. -/
lemma exists_crossing_eq_of_le_of_le {k k' : Fin (P.numStrands - 1)} {l : Fin (P'.numStrands - 1)}
    (h : κ.crossing k ≤ l) (h' : l ≤ κ.crossing k') : ∃ m, κ.crossing m = l := by
  rw [Fin.le_def, val_crossing] at h h'
  exact ⟨⟨l.val - κ.shift, by omega⟩, Fin.ext (by rw [val_crossing]; dsimp only; omega)⟩

section LastBlock

variable {κ} {A : Finset (Fin (P'.numStrands - 1))} {B : Finset (Fin (P.numStrands - 1))}
variable (hA : ∀ k ∈ A, k.val + 1 < κ.shift) (hB : B.Nonempty)

include hA

/-- A crossing of the window is glued if and only if it comes from a glued crossing. The set `A`
contains glued crossings to the left of the window. -/
lemma crossing_mem_union_image_iff {k : Fin (P.numStrands - 1)} :
    κ.crossing k ∈ A ∪ B.image κ.crossing ↔ k ∈ B := by
  rw [Finset.mem_union, κ.crossing_injective.mem_finset_image, or_iff_right]
  exact fun h => absurd (hA _ h) (by rw [val_crossing]; omega)

/-- Cutting a glued crossing of the window. -/
lemma erase_union_image_crossing (k : Fin (P.numStrands - 1)) :
    (A ∪ B.image κ.crossing).erase (κ.crossing k) = A ∪ (B.erase k).image κ.crossing := by
  rw [Finset.erase_union_distrib, Finset.image_erase κ.crossing_injective,
    Finset.erase_eq_of_notMem]
  exact fun h => absurd (hA _ h) (by rw [val_crossing]; omega)

/-- **The last glued crossing** is the one of the window. -/
lemma max'_union_image_crossing (h : (A ∪ B.image κ.crossing).Nonempty) :
    (A ∪ B.image κ.crossing).max' h = κ.crossing (B.max' hB) := by
  refine (Finset.max'_le _ _ _ fun l hl => ?_).antisymm
    (Finset.le_max' _ _ ((crossing_mem_union_image_iff hA).2 (B.max'_mem hB)))
  rcases Finset.mem_union.1 hl with hl | hl
  · have := hA l hl
    exact Fin.le_def.2 (by rw [val_crossing]; omega)
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
    exact κ.crossing_strictMono.monotone (B.le_max' k hk)

/-- **The first crossing of the last block** is the one of the window. -/
lemma lastBlockFirst_union_image_crossing (h : (A ∪ B.image κ.crossing).Nonempty) :
    lastBlockFirst (A ∪ B.image κ.crossing) h = κ.crossing (lastBlockFirst B hB) := by
  refine lastBlockFirst_eq h (fun l h₁ h₂ => ?_) ?_ fun l hl he => ?_
  · rw [max'_union_image_crossing hA hB] at h₂
    obtain ⟨k, rfl⟩ := κ.exists_crossing_eq_of_le_of_le h₁ h₂
    exact (crossing_mem_union_image_iff hA).2 (mem_of_lastBlockFirst_le hB
      (κ.crossing_strictMono.le_iff_le.1 h₁) (κ.crossing_strictMono.le_iff_le.1 h₂))
  · rw [max'_union_image_crossing hA hB]
    exact κ.crossing_strictMono.monotone (lastBlockFirst_le_max' hB)
  · rcases Finset.mem_union.1 hl with hl | hl
    · have := hA l hl
      have := congrArg Fin.val he
      simp only [val_adjRight, val_adjLeft, val_crossing] at this
      omega
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
      exact adjRight_ne_adjLeft_lastBlockFirst hB hk (κ.pos_injective he)

end LastBlock

/-! ## A strand that moves to the left -/

/-- The crossings of a strand that moves from the position `q` to the position `a`, in the
window. -/
lemma map_crossing_cycleWord {a q : ℕ} (hq : q < P.numStrands) :
    (cycleWord a q : List (Fin (P.numStrands - 1))).map κ.crossing =
      cycleWord (κ.shift + a) (κ.shift + q) := by
  refine List.Pairwise.eq_of_mem_iff (List.pairwise_map.2 ((pairwise_lt_cycleWord a q).imp
    fun h => κ.crossing_strictMono h)) (pairwise_lt_cycleWord _ _) fun l => ?_
  simp only [List.mem_map, mem_cycleWord]
  refine ⟨?_, fun h => ⟨⟨l.val - κ.shift, by omega⟩, by dsimp only; omega, Fin.ext ?_⟩⟩
  · rintro ⟨k, hk, rfl⟩
    rw [val_crossing]
    omega
  · rw [val_crossing]
    dsimp only
    omega

/-- A strand that moves to the left in the window. -/
theorem obj_pullLeft (Y : KLRWObject P) (a : ℕ) {q : ℕ} (hq : q < P.numStrands) :
    κ.obj (Y.pullLeft a q) = (κ.obj Y).pullLeft (κ.shift + a) (κ.shift + q) := by
  rw [KLRWObject.pullLeft, obj_strandGenSeqEnd, KLRWObject.pullLeft,
    ← κ.map_crossing_cycleWord hq, List.map_map, List.map_map]
  rfl

/-- The diagram of a strand that moves to the left in the window. -/
theorem hom_pullLeftMorph {S : Type*} [CommRing S] (θ : KLRWParams S Γ) (Y : KLRWObject P) (a : ℕ)
    {q : ℕ} (hq : q < P.numStrands) : κ.hom θ (pullLeftMorph θ Y a q) =
      pullLeftMorph θ (κ.obj Y) (κ.shift + a) (κ.shift + q) := by
  rw [pullLeftMorph, hom_wordMorph, pullLeftMorph, ← κ.map_crossing_cycleWord hq, List.map_map,
    List.map_map]
  rfl

end Placement

/-! ## Two windows -/

namespace BiPlacement

variable (β : BiPlacement P₁ P₂ P') {Y₁ : KLRWObject P₁} {Y₂ : KLRWObject P₂}
variable {B₁ : Finset (Fin (P₁.numStrands - 1))} {B₂ : Finset (Fin (P₂.numStrands - 1))}

/-- The crossings of the first window are to the left of the second window, with at least one
crossing between them. This is the hypothesis of `KLRW.Placement.max'_union_image_crossing` and the
lemmas next to it. -/
lemma val_add_one_lt_of_mem_image_crossing (X₁ : KLRWObject P₁) (X₂ : KLRWObject P₂) :
    ∀ k ∈ B₁.image (β.fst X₂).crossing, k.val + 1 < (β.snd X₁).shift := by
  refine Finset.forall_mem_image.2 fun k _ => ?_
  have := β.shift₁_add_le
  rw [Placement.val_crossing, fst_shift, snd_shift]
  omega

/-- **Minuscule words stay minuscule words in two windows.** -/
theorem isGluedMinuscule_obj [DecidableRel Γ.Adj] (h₁ : Y₁.IsGluedMinuscule B₁)
    (h₂ : Y₂.IsGluedMinuscule B₂) : (β.obj Y₁ Y₂).IsGluedMinuscule
      (B₁.image (β.fst Y₂).crossing ∪ B₂.image (β.snd Y₁).crossing) :=
  ((β.fst Y₂).isGluedMinuscule_obj h₁).union ((β.snd Y₁).isGluedMinuscule_obj h₂)

end BiPlacement

end KLRW
