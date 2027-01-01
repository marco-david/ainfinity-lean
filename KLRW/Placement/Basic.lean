/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Flip

/-! # Placing the strands of a small KLRW algebra next to fixed strands

Let `P` and `P'` be two KLRW structures of the same graph, where `P'` has more strands. A
`Placement` of `P` in `P'` puts the strands of every state of `P` into a window of consecutive
positions of a state of `P'`. Outside of the window there are fixed strands, black or red. This file
is about states and moves only; the map of algebras is in `KLRW/Placement/Hom.lean`.

The red strands of `P` get new names in `P'` (`redMap`), and their labels have to be the same, since
the relations of the KLRW algebra depend on them. Nothing else is asked. In particular the new names
are automatically in the right order, since the states of `P'` have their red strands in order.

## Main definitions

* `KLRW.StrandData.mapRed`: a strand with the name of its red strand changed.
* `KLRW.Placement`: a placement of `P` in `P'`.
* `KLRW.Placement.pos`, `KLRW.Placement.crossing`, `KLRW.Placement.op`: the positions, the crossings
  and the moves of the window.
* `KLRW.Placement.comp`: a window inside a window.

## Main statements

* `KLRW.Placement.obj_injective`: different states of `P` are placed at different states.
* `KLRW.Placement.obj_strandGenSeqEnd`: the end of a word is placed at the end of the placed word.
* `KLRW.Placement.bothRed_crossing_iff`, `KLRW.Placement.atCross_crossing`, ...: the strands that
  meet at a crossing or a braid of the window.

## Implementation notes

The positions of the window are `(p.natAdd s).castLE _`, where `s` is the number of strands to the
left of the window. So the equations for neighbouring positions, such as
`κ.pos (adjLeft k) = adjLeft (κ.crossing k)`, hold by definition.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} {n n' n'' : ℕ}

/-! ## Changing the names of the red strands -/

/-- The strand `d` with the names of the red strands changed by `e`. Black strands stay the same. -/
def StrandData.mapRed (e : Fin n → Fin n') : StrandData V n → StrandData V n'
  | .black i => .black i
  | .red m => .red (e m)

namespace StrandData

variable (e : Fin n → Fin n')

@[simp] lemma mapRed_black (i : V) : (black i : StrandData V n).mapRed e = .black i := rfl

@[simp] lemma mapRed_red (m : Fin n) : (red m : StrandData V n).mapRed e = .red (e m) := rfl

@[simp] lemma color_mapRed (d : StrandData V n) : (d.mapRed e).color = d.color := by
  cases d <;> rfl

@[simp] lemma content_mapRed [DecidableEq V] (Γ : SimpleGraph V) (d : StrandData V n) :
    (d.mapRed e).content Γ = d.content Γ := by
  cases d <;> rfl

lemma mapRed_mapRed (e' : Fin n' → Fin n'') (d : StrandData V n) :
    (d.mapRed e).mapRed e' = d.mapRed (e' ∘ e) := by
  cases d <;> rfl

variable {e}

@[simp] lemma mapRed_eq_black_iff {d : StrandData V n} {i : V} :
    d.mapRed e = .black i ↔ d = .black i := by
  cases d <;> simp

lemma mapRed_eq_red_iff {d : StrandData V n} {m' : Fin n'} :
    d.mapRed e = .red m' ↔ ∃ m, d = .red m ∧ e m = m' := by
  cases d <;> simp

lemma mapRed_injective (he : Function.Injective e) :
    Function.Injective (mapRed e : StrandData V n → StrandData V n') := fun d d' h => by
  cases d <;> cases d' <;> simp_all [he.eq_iff]

end StrandData

/-! ## Placements -/

variable [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}

/-- A **placement** of the strands of `P` in a window of the strands of `P'`: every state of `P`
becomes a state of `P'` with fixed strands, black or red, to the left and to the right. -/
structure Placement (P : KLRWStructure Γ n) (P' : KLRWStructure Γ n') where
  /-- The number of strands to the left of the window. -/
  shift : ℕ
  /-- The window fits. -/
  shift_add_le : shift + P.numStrands ≤ P'.numStrands
  /-- The new names of the red strands. -/
  redMap : Fin n → Fin n'
  /-- The labels of the red strands are the same. -/
  redStrands_redMap : ∀ m, P'.redStrands (redMap m) = P.redStrands m
  /-- The state of `P'` made from a state of `P`. -/
  obj : KLRWObject P → KLRWObject P'
  /-- Inside the window there are the strands of the state of `P`. -/
  strandSeq_obj : ∀ (X : KLRWObject P) (p : Fin P.numStrands),
    (obj X).strandSeq ((p.natAdd shift).castLE shift_add_le) = (X.strandSeq p).mapRed redMap
  /-- Outside of the window the strands are fixed. -/
  strandSeq_obj_eq : ∀ (X X' : KLRWObject P) (q : Fin P'.numStrands),
    q.1 < shift ∨ shift + P.numStrands ≤ q.1 → (obj X).strandSeq q = (obj X').strandSeq q

namespace Placement

variable {P : KLRWStructure Γ n} {P' : KLRWStructure Γ n'} {P'' : KLRWStructure Γ n''}
variable (κ : Placement P P')

/-! ### Positions, crossings and moves of the window -/

/-- The position in `P'` of a strand of the window. -/
def pos (p : Fin P.numStrands) : Fin P'.numStrands :=
  (p.natAdd κ.shift).castLE κ.shift_add_le

/-- The crossing of `P'` of two adjacent strands of the window. -/
def crossing (k : Fin (P.numStrands - 1)) : Fin (P'.numStrands - 1) :=
  ⟨κ.shift + k.1, by have := κ.shift_add_le; omega⟩

/-- The braid of `P'` of three adjacent strands of the window. -/
def braid (k : Fin (P.numStrands - 2)) : Fin (P'.numStrands - 2) :=
  ⟨κ.shift + k.1, by have := κ.shift_add_le; omega⟩

/-- A move in the window. -/
def op : StrandGenOp P → StrandGenOp P'
  | .dot p => .dot (κ.pos p)
  | .cross k => .cross (κ.crossing k)
  | .idem => .idem

@[simp] lemma val_pos (p : Fin P.numStrands) : (κ.pos p).1 = κ.shift + p.1 := rfl

@[simp] lemma val_crossing (k : Fin (P.numStrands - 1)) : (κ.crossing k).1 = κ.shift + k.1 := rfl

@[simp] lemma val_braid (k : Fin (P.numStrands - 2)) : (κ.braid k).1 = κ.shift + k.1 := rfl

@[simp] lemma op_dot (p : Fin P.numStrands) : κ.op (.dot p) = .dot (κ.pos p) := rfl

@[simp] lemma op_cross (k : Fin (P.numStrands - 1)) : κ.op (.cross k) = .cross (κ.crossing k) := rfl

@[simp] lemma op_idem : κ.op .idem = .idem := rfl

lemma pos_injective : Function.Injective κ.pos := fun p q h =>
  Fin.ext (by simpa using congrArg Fin.val h)

@[simp] lemma pos_adjLeft (k : Fin (P.numStrands - 1)) :
    κ.pos (adjLeft k) = adjLeft (κ.crossing k) := rfl

@[simp] lemma pos_adjRight (k : Fin (P.numStrands - 1)) :
    κ.pos (adjRight k) = adjRight (κ.crossing k) := rfl

@[simp] lemma crossing_braidCrossLeft (k : Fin (P.numStrands - 2)) :
    κ.crossing (braidCrossLeft k) = braidCrossLeft (κ.braid k) := rfl

@[simp] lemma crossing_braidCrossRight (k : Fin (P.numStrands - 2)) :
    κ.crossing (braidCrossRight k) = braidCrossRight (κ.braid k) := rfl

/-- A position is in the window, or to the left or to the right of it. -/
lemma exists_pos_eq_or (q : Fin P'.numStrands) :
    (∃ p, κ.pos p = q) ∨ q.1 < κ.shift ∨ κ.shift + P.numStrands ≤ q.1 := by
  by_cases h : q.1 < κ.shift ∨ κ.shift + P.numStrands ≤ q.1
  · exact .inr h
  · exact .inl ⟨⟨q.1 - κ.shift, by omega⟩, Fin.ext (by rw [val_pos]; dsimp only; omega)⟩

/-- The adjacent transpositions of the window. -/
lemma adjSwap_crossing_pos (k : Fin (P.numStrands - 1)) (p : Fin P.numStrands) :
    adjSwap (κ.crossing k) (κ.pos p) = κ.pos (adjSwap k p) := by
  rw [Fin.ext_iff, adjSwap_val, val_pos, val_pos, val_crossing, adjSwap_val]
  split_ifs <;> omega

/-! ### The placed states -/

@[simp] lemma strandSeq_obj_pos (X : KLRWObject P) (p : Fin P.numStrands) :
    (κ.obj X).strandSeq (κ.pos p) = (X.strandSeq p).mapRed κ.redMap := κ.strandSeq_obj X p

/-- A state of `P'` is the placed state of `X` if it has the strands of `X` in the window, and the
strands of some placed state outside of the window. -/
lemma obj_eq_of_strandSeq {X : KLRWObject P} {Y : KLRWObject P'} (X' : KLRWObject P)
    (h : ∀ p, (X.strandSeq p).mapRed κ.redMap = Y.strandSeq (κ.pos p))
    (h' : ∀ q, q.1 < κ.shift ∨ κ.shift + P.numStrands ≤ q.1 →
      (κ.obj X').strandSeq q = Y.strandSeq q) : κ.obj X = Y := by
  refine KLRWObject.ext (funext fun q => ?_)
  obtain ⟨p, rfl⟩ | hq := κ.exists_pos_eq_or q
  · rw [strandSeq_obj_pos, h]
  · rw [κ.strandSeq_obj_eq X X' q hq, h' q hq]

/-- The red strands of a state get different names. -/
lemma redMap_injective (X : KLRWObject P) : Function.Injective κ.redMap := fun m m' h => by
  obtain ⟨p, hp⟩ := X.red_mem m
  obtain ⟨p', hp'⟩ := X.red_mem m'
  have hpp' := (κ.obj X).eq_of_strandSeq_eq_red (p := κ.pos p) (q := κ.pos p')
    (m := κ.redMap m') (by simp [hp, h]) (by simp [hp'])
  rw [κ.pos_injective hpp', hp'] at hp
  exact (StrandData.red.inj hp).symm

/-- **Different states are placed at different states.** -/
theorem obj_injective : Function.Injective κ.obj := fun X Y h => by
  refine KLRWObject.ext (funext fun p => StrandData.mapRed_injective (κ.redMap_injective X) ?_)
  rw [← strandSeq_obj_pos, h, strandSeq_obj_pos]

@[simp] lemma obj_inj {X Y : KLRWObject P} : κ.obj X = κ.obj Y ↔ X = Y := κ.obj_injective.eq_iff

/-! ### The strands at a crossing or a braid of the window -/

variable {κ} {X : KLRWObject P} {i j : V}

lemma bothRed_crossing_iff {k : Fin (P.numStrands - 1)} :
    (κ.obj X).BothRed (κ.crossing k) ↔ X.BothRed k := by
  simp only [KLRWObject.BothRed, ← pos_adjLeft, ← pos_adjRight, strandSeq_obj_pos,
    StrandData.color_mapRed]

lemma atCross_crossing {k : Fin (P.numStrands - 1)} {d d' : StrandData V n}
    (h : X.AtCross k d d') :
    (κ.obj X).AtCross (κ.crossing k) (d.mapRed κ.redMap) (d'.mapRed κ.redMap) := by
  rw [KLRWObject.AtCross, ← pos_adjLeft, ← pos_adjRight, strandSeq_obj_pos, strandSeq_obj_pos,
    h.1, h.2]
  exact ⟨rfl, rfl⟩

lemma atBraid_braid {k : Fin (P.numStrands - 2)} {d₁ d₂ d₃ : StrandData V n}
    (h : X.AtBraid k d₁ d₂ d₃) : (κ.obj X).AtBraid (κ.braid k) (d₁.mapRed κ.redMap)
      (d₂.mapRed κ.redMap) (d₃.mapRed κ.redMap) :=
  ⟨(κ.strandSeq_obj_pos X _).trans (congrArg _ h.1),
    (κ.strandSeq_obj_pos X _).trans (congrArg _ h.2.1),
    (κ.strandSeq_obj_pos X _).trans (congrArg _ h.2.2)⟩

lemma sameBlack_crossing_iff {k : Fin (P.numStrands - 1)} :
    (κ.obj X).SameBlack (κ.crossing k) i ↔ X.SameBlack k i := by
  simp only [KLRWObject.SameBlack, KLRWObject.AtCross, ← pos_adjLeft, ← pos_adjRight,
    strandSeq_obj_pos, StrandData.mapRed_eq_black_iff]

/-- A braid in the window has a correction term if and only if the braid of `P` has one. -/
lemma braidHasCorrection_braid_iff {k : Fin (P.numStrands - 2)} :
    (κ.obj X).BraidHasCorrection (κ.braid k) ↔ X.BraidHasCorrection k := by
  have h₁ : braidLeft (κ.braid k) = κ.pos (braidLeft k) := rfl
  have h₂ : braidMid (κ.braid k) = κ.pos (braidMid k) := rfl
  have h₃ : braidRight (κ.braid k) = κ.pos (braidRight k) := rfl
  cases hm : X.strandSeq (braidMid k) <;>
    simp [KLRWObject.BraidHasCorrection, KLRWObject.BraidAdjacent, KLRWObject.BraidRed,
      KLRWObject.AtBraid, h₁, h₂, h₃, hm]

/-! ### Moves and words -/

variable (κ)

/-- A crossing of the window crosses the strands of the window. -/
theorem obj_afterCross (X : KLRWObject P) (k : Fin (P.numStrands - 1)) :
    κ.obj (X.afterCross k) = (κ.obj X).afterCross (κ.crossing k) := by
  by_cases h : X.BothRed k
  · rw [X.afterCross_of_bothRed h, KLRWObject.afterCross_of_bothRed _ (bothRed_crossing_iff.2 h)]
  have h' : ¬ (κ.obj X).BothRed (κ.crossing k) := mt bothRed_crossing_iff.1 h
  refine κ.obj_eq_of_strandSeq X (fun p => ?_) fun q hq => ?_
  · rw [X.afterCross_strandSeq h, KLRWObject.afterCross_strandSeq _ h', Function.comp_apply,
      Function.comp_apply, adjSwap_crossing_pos, strandSeq_obj_pos]
  · rw [KLRWObject.afterCross_strandSeq _ h', Function.comp_apply, adjSwap_apply_of_ne] <;>
      simp only [ne_eq, Fin.ext_iff, val_adjLeft, val_adjRight, val_crossing] <;> omega

/-- A move in the window moves the strands of the window. -/
lemma obj_apply (X : KLRWObject P) (a : StrandGenOp P) :
    κ.obj (a.apply X) = (κ.op a).apply (κ.obj X) := by
  cases a with
  | cross k => exact κ.obj_afterCross X k
  | _ => rfl

/-- **The end of a word is placed at the end of the placed word.** -/
theorem obj_strandGenSeqEnd (X : KLRWObject P) (ops : List (StrandGenOp P)) :
    κ.obj (strandGenSeqEnd X ops) = strandGenSeqEnd (κ.obj X) (ops.map κ.op) := by
  induction ops with
  | nil => rfl
  | cons a ops ih => rw [strandGenSeqEnd_cons, obj_apply, ih, List.map_cons, strandGenSeqEnd_cons]

/-! ### A window inside a window -/

/-- A window inside a window: the strands of `P` are placed in `P'`, and those of `P'` in `P''`. -/
@[simps shift redMap obj]
def comp (κ' : Placement P' P'') (κ : Placement P P') : Placement P P'' where
  shift := κ'.shift + κ.shift
  shift_add_le := by have := κ'.shift_add_le; have := κ.shift_add_le; omega
  redMap := κ'.redMap ∘ κ.redMap
  redStrands_redMap m := (κ'.redStrands_redMap _).trans (κ.redStrands_redMap m)
  obj X := κ'.obj (κ.obj X)
  strandSeq_obj X p := by
    rw [← StrandData.mapRed_mapRed, ← strandSeq_obj_pos, ← strandSeq_obj_pos]
    exact congrArg _ (Fin.ext (Nat.add_assoc _ _ _))
  strandSeq_obj_eq X X' q hq := by
    obtain ⟨p, rfl⟩ | hq' := κ'.exists_pos_eq_or q
    · rw [val_pos] at hq
      rw [strandSeq_obj_pos, strandSeq_obj_pos, κ.strandSeq_obj_eq X X' p (by omega)]
    · exact κ'.strandSeq_obj_eq _ _ q hq'

lemma comp_pos (κ' : Placement P' P'') (κ : Placement P P') (p : Fin P.numStrands) :
    (κ'.comp κ).pos p = κ'.pos (κ.pos p) := Fin.ext (Nat.add_assoc _ _ _)

lemma comp_crossing (κ' : Placement P' P'') (κ : Placement P P') (k : Fin (P.numStrands - 1)) :
    (κ'.comp κ).crossing k = κ'.crossing (κ.crossing k) := Fin.ext (Nat.add_assoc _ _ _)

lemma comp_op (κ' : Placement P' P'') (κ : Placement P P') (a : StrandGenOp P) :
    (κ'.comp κ).op a = κ'.op (κ.op a) := by
  cases a with
  | dot p => exact congrArg _ (κ'.comp_pos κ p)
  | cross k => exact congrArg _ (κ'.comp_crossing κ k)
  | idem => rfl

lemma map_comp_op (κ' : Placement P' P'') (κ : Placement P P') (ops : List (StrandGenOp P)) :
    ops.map (κ'.comp κ).op = (ops.map κ.op).map κ'.op := by
  rw [List.map_map]
  exact List.map_congr_left fun a _ => κ'.comp_op κ a

end Placement

end KLRW
