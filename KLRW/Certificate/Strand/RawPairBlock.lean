/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Strand.RawTower

/-! # The test of a block with two red strands

The standard module of a state with two red strands is resolved by the product of two blocks with
one red strand each, built one strand at a time. The certificate gives the two raw towers and a
retract of the product, which is the complex that is used. The product itself is computed in Lean
from the raw data of the two towers, so it is not part of the certificate.

## Main definitions

* `RawPairBlock P`: two raw towers whose black strands together are those of `P`, and a raw retract
  of the product.
* `RawPairBlock.state`: the state of the module.
* `RawPairBlock.check`: the test of the retract.

## Main statements

* `RawPairBlock.exists_isResolution`: soundness. The raw block describes a resolution of the
  standard module of the state.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {P : KLRWStructure Γ 2}

/-! ## The product of two words -/

/-- **The product of two states that are built from words**, in two adjacent windows. -/
def BiPlacement.ofWords {l₁ l₂ : List V} (h : ∀ i, l₁.count i + l₂.count i = P.blackStrands i) :
    BiPlacement (.ofWord (P.redStrands 0) l₁) (.ofWord (P.redStrands 1) l₂) P :=
  .ofList [] [] [] (fun _ => 0) (fun _ => 1) (fun _ => rfl) (fun _ => rfl)
    (fun i => by simpa [KLRWStructure.ofWord] using h i) rfl

namespace BiPlacement

variable {l₁ l₂ : List V} (h : ∀ i, l₁.count i + l₂.count i = P.blackStrands i)
include h

/-- The number of strands from the lengths of the two words. -/
lemma numStrands_of_count_add : P.numStrands = l₁.length + l₂.length + 2 := by
  have h₁ := KLRWStructure.numStrands_ofWord (P.redStrands 0) l₁
  have h₂ := KLRWStructure.numStrands_ofWord (P.redStrands 1) l₂
  rw [KLRWStructure.numStrands_eq_sum_add] at h₁ h₂
  rw [P.numStrands_eq_sum_add, ← Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib]
  exact (congrArg₂ (· + · + 2) (Nat.succ.inj h₁) (Nat.succ.inj h₂))

/-- The strands of the product of two words. -/
lemma toList_ofWords_obj : ((ofWords h).obj (.ofWord _ l₁) (.ofWord _ l₂)).toList =
    .red 0 :: l₁.reverse.map .black ++ .red 1 :: l₂.reverse.map .black := by
  have hm (m : Fin 2) : StrandData.mapRed (V := V) (fun _ : Fin 1 => m) ∘ .black = .black := rfl
  exact (toList_ofList_obj _ _ _ _ _ _).trans (by simp [hm])

omit h [DecidableEq V] [Fintype V] in
/-- In the strands of two words, only the second red strand is a red strand with a strand to its
left. -/
lemma color_getElem_succ_eq_black_iff {k : ℕ}
    (hk : k + 1 < (.red 0 :: l₁.reverse.map .black ++ .red 1 :: l₂.reverse.map .black :
      List (StrandData V 2)).length) :
    (.red 0 :: l₁.reverse.map .black ++ .red 1 :: l₂.reverse.map .black :
      List (StrandData V 2))[k + 1].color = .black ↔ k ≠ l₁.length := by
  simp only [List.cons_append, List.getElem_cons_succ, List.getElem_append, List.length_map,
    List.length_reverse, List.getElem_cons]
  split_ifs <;> simp [StrandData.color] <;> omega

/-- The crossings of the product of two words whose right strand is black are the crossings of the
two words. -/
lemma blackCrossings_ofWords_obj :
    ((ofWords h).obj (.ofWord _ l₁) (.ofWord _ l₂)).blackCrossings =
      Finset.univ.image ((ofWords h).fst (.ofWord _ l₂)).crossing ∪
        Finset.univ.image ((ofWords h).snd (.ofWord _ l₁)).crossing := by
  have hn := numStrands_of_count_add h
  have h₁ := KLRWStructure.numStrands_ofWord (P.redStrands 0) l₁
  have h₂ := KLRWStructure.numStrands_ofWord (P.redStrands 1) l₂
  ext ⟨k, hk⟩
  rw [KLRWObject.mem_blackCrossings, ← KLRWObject.getElem_toList _ _ (by
    rw [KLRWObject.length_toList]; exact Fin.isLt _)]
  simp only [toList_ofWords_obj, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Fin.ext_iff, Placement.val_crossing, val_adjRight, color_getElem_succ_eq_black_iff]
  have hs₁ : ((ofWords h).fst (.ofWord (P.redStrands 1) l₂)).shift = 0 := rfl
  have hs₂ : ((ofWords h).snd (.ofWord (P.redStrands 0) l₁)).shift = l₁.length + 1 :=
    (congrArg (· + 0) (Nat.zero_add _)).trans h₁
  rw [hs₁, hs₂]
  refine ⟨fun hkl => ?_, ?_⟩
  · rcases hkl.lt_or_gt with hlt | hgt
    · exact .inl ⟨⟨k, by omega⟩, Nat.zero_add _⟩
    · exact .inr ⟨⟨k - (l₁.length + 1), by omega⟩, Nat.add_sub_cancel' hgt⟩
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> omega

end BiPlacement

namespace Certificate

open KLRW.Straightening

variable {S : Type*} [CommRing S]

variable (P S) in
/-- The raw data of a block with two red strands: the raw towers of the two parts, and a raw retract
of their product. -/
structure RawPairBlock where
  /-- The raw tower of the part with the first red strand. -/
  fst : List (RawStrandStep S V)
  /-- The raw tower of the part with the second red strand. -/
  snd : List (RawStrandStep S V)
  /-- The black strands of both parts are those of `P`. -/
  count : ∀ i, (towerWord fst).count i + (towerWord snd).count i = P.blackStrands i
  /-- The retract of the product. -/
  retract : RawRetract S V 2

namespace RawPairBlock

variable (b : RawPairBlock P S)

/-- The state of the module: the first red strand with its black strands, and then the second red
strand with its black strands. -/
def state : KLRWObject P :=
  (BiPlacement.ofWords b.count).obj (.ofWord _ (towerWord b.fst)) (.ofWord _ (towerWord b.snd))

/-- The raw data of the product of the two parts. -/
def product : RawBlock S V 2 :=
  .concat (fun _ => 0) (fun _ => 1) (towerBlock b.fst) (towerBlock b.snd)

variable [DecidableRel Γ.Adj] [DecidableEq S]

/-- **The test of a block with two red strands**, without the tests of the two towers. -/
def check (θ : KLRWParams S Γ) : Bool :=
  (towerBlock b.fst).checkShape && ((towerBlock b.snd).checkShape && (b.product.checkShape &&
    b.retract.check θ P b.product))

variable {b} {θ : KLRWParams S Γ}

/-- The raw block of a block that passes the test has the right shape. -/
lemma checkShape_block (h : b.check θ = true) : b.retract.block.checkShape = true := by
  simp only [check, RawRetract.check, Bool.and_eq_true] at h
  exact (RawRetract.checkShape_iff.1 h.2.2.2.1).2.1

/-- **Soundness of the test of a block with two red strands.** If the two towers and the block pass
the tests and the parameters are units, then the raw block describes a resolution of the standard
module of its state. -/
theorem exists_isResolution (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) (h₁ : checkTower θ (P.redStrands 0) b.fst = true)
    (h₂ : checkTower θ (P.redStrands 1) b.snd = true) (h : b.check θ = true) :
    ∃ (D : AugmentedBlock θ P) (e : D.complex.ι → ℕ), b.retract.block.Describes D e ∧
      D.state = b.state ∧ D.glued = D.state.blackCrossings ∧ D.IsResolution := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨D₁, e₁, hB₁, hs₁, hG₁, hD₁⟩ := exists_isStrandTower h₁
  obtain ⟨D₂, e₂, hB₂, hs₂, hG₂, hD₂⟩ := exists_isStrandTower h₂
  let β := BiPlacement.ofWords b.count
  have hK := hB₁.concat hB₂ h.1 h.2.1 (β := β) (isConcat_ofList _ _ _ _ _ _)
  have hR := (hD₁.isMinusculeResolution hr ht hu).resolvesBeside hr ht hu hD₂ β
  obtain ⟨D, e, f, g, t, hE, hst, hGE, hre⟩ := RawRetract.exists_isRetract_of_check hK h.2.2.1
    h.2.2.2 (D₁.prod D₂ β).glued
  have hst' : D.state = b.state := hst.trans (congrArg₂ β.obj hs₁ hs₂)
  refine ⟨D, e, hE, hst', ?_, hre.isResolution hR hst hGE⟩
  rw [hst', hGE, state, BiPlacement.blackCrossings_ofWords_obj, ← hs₁, ← hs₂, ← hG₁, ← hG₂]

end RawPairBlock

end Certificate

end KLRW
