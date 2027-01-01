/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Placement.BiPlacement
public import KLRW.Straightening.RawObject

/-! # Placements from lists of strands

The constructors of placements (`KLRW/Placement/Basic.lean`) and of placements in two windows
(`KLRW/Placement/BiPlacement.lean`) from the lists of the fixed strands.

* For lists `L` and `R` of strands, a state of `P` with the strands `x` is mapped to the state with
  the strands `L ++ x ++ R`.
* For lists `L`, `M` and `R`, two states with the strands `x₁` and `x₂` are mapped to the state with
  the strands `L ++ x₁ ++ M ++ x₂ ++ R`.

The red strands of `x`, `x₁` and `x₂` get new names. The conditions do not mention any state: for
every vertex `i` the numbers of black strands labeled `i` must add up, the new names of the red
strands must be increasing from left to right, and the labels must agree. For explicit structures
they are decidable.

Without fixed strands this gives the concatenation of the states of two structures `P₁` and `P₂`,
which are states of `P₁.append P₂`.

## Main definitions

* `KLRW.Placement.ofList`, `KLRW.BiPlacement.ofList`: the placements made from lists of strands.
* `KLRW.KLRWStructure.append`, `KLRW.BiPlacement.append`: the concatenation.

## Main statements

* `KLRW.Placement.toList_ofList_obj`, `KLRW.BiPlacement.toList_ofList_obj`,
  `KLRW.BiPlacement.toList_append_obj`: the strands of the placed states.
-/

@[expose] public section

namespace KLRW

open Straightening

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {n n₁ n₂ n' : ℕ}
variable {P : KLRWStructure Γ n} {P₁ : KLRWStructure Γ n₁} {P₂ : KLRWStructure Γ n₂}
variable {P' : KLRWStructure Γ n'}

omit [DecidableEq V] in
/-- The number of strands is the number of black strands plus the number of red strands. -/
lemma KLRWStructure.numStrands_eq_sum_add (P : KLRWStructure Γ n) :
    P.numStrands = ∑ i, P.blackStrands i + n := rfl

/-! ## The strands of a state with new names -/

namespace KLRWObject

variable (X : KLRWObject P) (e : Fin n → Fin n')

lemma count_black_toList (i : V) : X.toList.count (.black i) = P.blackStrands i :=
  ((RawState.isValid_iff _).1 X.isValid_toList).1 i

lemma filterMap_redIndex?_toList : X.toList.filterMap redIndex? = List.range n :=
  ((RawState.isValid_iff _).1 X.isValid_toList).2

/-- New names for the red strands do not change the numbers of black strands. -/
lemma count_black_map_mapRed (i : V) :
    (X.toList.map (StrandData.mapRed e)).count (.black i) = P.blackStrands i := by
  rw [← X.count_black_toList i, List.count, List.count, List.countP_map]
  refine List.countP_congr fun d _ => ?_
  cases d <;> simp

/-- The new names of the red strands, from left to right. -/
lemma filterMap_redIndex?_map_mapRed :
    (X.toList.map (StrandData.mapRed e)).filterMap redIndex? =
      (List.finRange n).map fun m => (e m).val := by
  let g (a : ℕ) : ℕ := if h : a < n then (e ⟨a, h⟩).val else 0
  have h : redIndex? ∘ StrandData.mapRed e = fun d : StrandData V n => (redIndex? d).map g := by
    funext d
    cases d <;> simp [redIndex?, g]
  rw [List.filterMap_map, h, ← List.map_filterMap, X.filterMap_redIndex?_toList]
  exact List.ext_getElem (by simp) fun a h₁ h₂ => by
    have : a < n := by simpa using h₂
    simp [g, this]

end KLRWObject

/-! ## One window -/

namespace Placement

variable (L R : List (StrandData V n')) (e : Fin n → Fin n')

/-- **The placement next to lists of strands.** A state with the strands `x` is mapped to the state
with the strands `L ++ x ++ R`, and the red strand `m` gets the name `e m`. -/
def ofList (label : ∀ m, P'.redStrands (e m) = P.redStrands m)
    (count : ∀ i, L.count (.black i) + P.blackStrands i + R.count (.black i) = P'.blackStrands i)
    (red : L.filterMap redIndex? ++ ((List.finRange n).map fun m => (e m).val) ++
      R.filterMap redIndex? = List.range n') : Placement P P' where
  shift := L.length
  shift_add_le := by
    have h := congrArg List.length red
    simp only [List.length_append, List.length_map, List.length_finRange, List.length_range] at h
    simp only [length_eq_sum_count_add L, KLRWStructure.numStrands_eq_sum_add, ← count,
      Finset.sum_add_distrib]
    omega
  redMap := e
  redStrands_redMap := label
  obj X := KLRWObject.ofList (L ++ X.toList.map (StrandData.mapRed e) ++ R) <|
    (RawState.isValid_iff _).2 ⟨fun i => by
      rw [List.count_append, List.count_append, X.count_black_map_mapRed, count],
    by rw [List.filterMap_append, List.filterMap_append, X.filterMap_redIndex?_map_mapRed, red]⟩
  strandSeq_obj X p := by
    simp [KLRWObject.ofList, List.getElem_append]
  strandSeq_obj_eq X X' q hq := by
    simp only [KLRWObject.ofList, List.getElem_append, List.length_append, List.length_map,
      KLRWObject.length_toList]
    split_ifs <;> first | rfl | omega

variable {L R e} (label : ∀ m, P'.redStrands (e m) = P.redStrands m)
    (count : ∀ i, L.count (.black i) + P.blackStrands i + R.count (.black i) = P'.blackStrands i)
    (red : L.filterMap redIndex? ++ ((List.finRange n).map fun m => (e m).val) ++
      R.filterMap redIndex? = List.range n')

@[simp] lemma ofList_shift : (ofList L R e label count red).shift = L.length := rfl

@[simp] lemma ofList_redMap : (ofList L R e label count red).redMap = e := rfl

/-- The strands of the placed state. -/
@[simp] lemma toList_ofList_obj (X : KLRWObject P) :
    ((ofList L R e label count red).obj X).toList =
      L ++ X.toList.map (StrandData.mapRed e) ++ R := by
  rw [ofList, KLRWObject.toList_ofList]

end Placement

/-! ## Two windows -/

namespace BiPlacement

variable (L M R : List (StrandData V n')) (e₁ : Fin n₁ → Fin n') (e₂ : Fin n₂ → Fin n')

/-- **The placement in two windows between lists of strands.** Two states with the strands `x₁` and
`x₂` are mapped to the state with the strands `L ++ x₁ ++ M ++ x₂ ++ R`. The red strand `m` of the
first state gets the name `e₁ m`, and the red strand `m` of the second one the name `e₂ m`. -/
def ofList (label₁ : ∀ m, P'.redStrands (e₁ m) = P₁.redStrands m)
    (label₂ : ∀ m, P'.redStrands (e₂ m) = P₂.redStrands m)
    (count : ∀ i, L.count (.black i) + P₁.blackStrands i + M.count (.black i) + P₂.blackStrands i +
      R.count (.black i) = P'.blackStrands i)
    (red : L.filterMap redIndex? ++ ((List.finRange n₁).map fun m => (e₁ m).val) ++
      M.filterMap redIndex? ++ ((List.finRange n₂).map fun m => (e₂ m).val) ++
      R.filterMap redIndex? = List.range n') : BiPlacement P₁ P₂ P' where
  shift₁ := L.length
  shift₂ := L.length + P₁.numStrands + M.length
  shift₁_add_le := Nat.le_add_right _ _
  shift₂_add_le := by
    have h := congrArg List.length red
    simp only [List.length_append, List.length_map, List.length_finRange, List.length_range] at h
    simp only [length_eq_sum_count_add L, length_eq_sum_count_add M, ← count,
      KLRWStructure.numStrands_eq_sum_add, Finset.sum_add_distrib]
    omega
  redMap₁ := e₁
  redMap₂ := e₂
  redStrands_redMap₁ := label₁
  redStrands_redMap₂ := label₂
  obj X₁ X₂ := KLRWObject.ofList (L ++ X₁.toList.map (StrandData.mapRed e₁) ++ M ++
      X₂.toList.map (StrandData.mapRed e₂) ++ R) <|
    (RawState.isValid_iff _).2 ⟨fun i => by
      simp only [List.count_append, KLRWObject.count_black_map_mapRed, count],
    by simp only [List.filterMap_append, KLRWObject.filterMap_redIndex?_map_mapRed, red]⟩
  strandSeq_obj₁ X₁ X₂ p := by
    simp [KLRWObject.ofList, List.getElem_append]
  strandSeq_obj₂ X₁ X₂ p := by
    simp only [KLRWObject.ofList, List.getElem_append, List.length_append, List.length_map,
      KLRWObject.length_toList, Fin.val_castLE, Fin.val_natAdd]
    rw [dite_eq_left (by omega), dite_eq_right (by omega)]
    simp
  strandSeq_obj_eq X₁ X₂ X₁' X₂' q h₁ h₂ := by
    simp only [KLRWObject.ofList, List.getElem_append, List.length_append, List.length_map,
      KLRWObject.length_toList]
    split_ifs <;> first | rfl | omega

variable {L M R e₁ e₂} (label₁ : ∀ m, P'.redStrands (e₁ m) = P₁.redStrands m)
    (label₂ : ∀ m, P'.redStrands (e₂ m) = P₂.redStrands m)
    (count : ∀ i, L.count (.black i) + P₁.blackStrands i + M.count (.black i) + P₂.blackStrands i +
      R.count (.black i) = P'.blackStrands i)
    (red : L.filterMap redIndex? ++ ((List.finRange n₁).map fun m => (e₁ m).val) ++
      M.filterMap redIndex? ++ ((List.finRange n₂).map fun m => (e₂ m).val) ++
      R.filterMap redIndex? = List.range n')

@[simp] lemma ofList_shift₁ : (ofList L M R e₁ e₂ label₁ label₂ count red).shift₁ = L.length := rfl

@[simp] lemma ofList_shift₂ : (ofList L M R e₁ e₂ label₁ label₂ count red).shift₂ =
    L.length + P₁.numStrands + M.length := rfl

@[simp] lemma ofList_redMap₁ : (ofList L M R e₁ e₂ label₁ label₂ count red).redMap₁ = e₁ := rfl

@[simp] lemma ofList_redMap₂ : (ofList L M R e₁ e₂ label₁ label₂ count red).redMap₂ = e₂ := rfl

/-- The strands of the placed state. -/
@[simp] lemma toList_ofList_obj (X₁ : KLRWObject P₁) (X₂ : KLRWObject P₂) :
    ((ofList L M R e₁ e₂ label₁ label₂ count red).obj X₁ X₂).toList =
      L ++ X₁.toList.map (StrandData.mapRed e₁) ++ M ++ X₂.toList.map (StrandData.mapRed e₂) ++
        R := by
  rw [ofList, KLRWObject.toList_ofList]

end BiPlacement

/-! ## The concatenation -/

/-- The structure with the black strands of `P₁` and `P₂` and with the red strands of `P₁`, followed
by those of `P₂`. -/
@[simps]
def KLRWStructure.append (P₁ : KLRWStructure Γ n₁) (P₂ : KLRWStructure Γ n₂) :
    KLRWStructure Γ (n₁ + n₂) where
  blackStrands := P₁.blackStrands + P₂.blackStrands
  redStrands := Fin.append P₁.redStrands P₂.redStrands

namespace BiPlacement

variable (P₁ P₂)

/-- **The concatenation of states**: a state of `P₁` is written to the left of a state of `P₂`,
without further strands. -/
def append : BiPlacement P₁ P₂ (P₁.append P₂) :=
  ofList [] [] [] (Fin.castAdd n₂) (Fin.natAdd n₁) (by simp) (by simp) (by simp) <| by
    rw [List.range_add, ← List.map_coe_finRange_eq_range, ← List.map_coe_finRange_eq_range,
      List.map_map]
    simp only [List.filterMap_nil, List.nil_append, List.append_nil]
    rfl

@[simp] lemma append_shift₁ : (append P₁ P₂).shift₁ = 0 := rfl

@[simp] lemma append_shift₂ : (append P₁ P₂).shift₂ = P₁.numStrands := Nat.zero_add _

variable {P₁ P₂}

/-- The strands of the concatenation of two states. -/
@[simp] lemma toList_append_obj (X₁ : KLRWObject P₁) (X₂ : KLRWObject P₂) :
    ((append P₁ P₂).obj X₁ X₂).toList = X₁.toList.map (StrandData.mapRed (Fin.castAdd n₂)) ++
      X₂.toList.map (StrandData.mapRed (Fin.natAdd n₁)) := by
  rw [append, toList_ofList_obj]
  simp

end BiPlacement

end KLRW
