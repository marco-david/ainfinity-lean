/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Placement.OfList
public import KLRW.Placement.ProductComplex
public import KLRW.Certificate.RawMatrixSoundness

/-! # Raw diagrams next to other strands

A placement `κ` of `P` in `P'` (`KLRW/Placement/Basic.lean`) that is made from lists of strands maps
a raw word of `P` to a raw word of `P'`: the state gets the fixed strands and the new names of the
red strands, and the positions of the generators are shifted. So the placing map
`KLRW.Placement.hom` can be computed on raw elements. The same holds for the product
`KLRW.BiPlacement.tmul` of two raw elements in two adjacent windows.

Raw words whose state is not valid, or with a position out of range, are zero, but their images need
not be. So the statements are about *placeable* raw elements (`RawElt.IsPlaceable`), for example
those that pass `RawElt.isFromTo` for the strands of a state.

The entries of a raw matrix act on left modules by their reflections. `RawElt.leftInterp` and
`RawMatrix.leftEntry` are these reflections.

## Main definitions

* `RawWindow`: the lists of fixed strands and the new names of the red strands.
* `RawWindow.elt`, `RawWindow.matrix`: the placed raw elements and matrices.
* `RawElt.concat`, `RawMatrix.concat`: the product in two adjacent windows.
* `RawElt.leftInterp`, `RawMatrix.leftEntry`: the reflected interpretation.

## Main statements

* `RawWindow.leftInterp_elt`, `RawWindow.leftEntry_matrix`: placing raw diagrams.
* `RawElt.leftInterp_concat`, `RawMatrix.leftEntry_concat`: products of raw diagrams.
-/

@[expose] public section

namespace KLRW

open Straightening

variable {S V : Type*} {n n₁ n₂ n' : ℕ}

/-! ## Shifted generators -/

/-- The generator `g` applied `k` positions further to the right. -/
def Straightening.RawGen.shift (k : ℕ) : RawGen → RawGen
  | .dot p => .dot (k + p)
  | .cross j => .cross (k + j)

/-- A shift by no position. -/
lemma Straightening.map_shift_zero (gens : List RawGen) : gens.map (RawGen.shift 0) = gens := by
  refine (List.map_congr_left fun g _ => ?_).trans (List.map_id _)
  cases g <;> simp [RawGen.shift]

variable [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {P : KLRWStructure Γ n} {P₁ : KLRWStructure Γ n₁} {P₂ : KLRWStructure Γ n₂}
variable {P' : KLRWStructure Γ n'}

/-- A placement shifts the raw generators of the moves. -/
lemma Placement.toOps?_map_shift (κ : Placement P P') {gens : List RawGen}
    {ops : List (StrandGenOp P)} (h : toOps? P gens = some ops) :
    toOps? P' (gens.map (RawGen.shift κ.shift)) = some (ops.map κ.op) := by
  induction gens generalizing ops with
  | nil => cases h; rfl
  | cons g gens ih =>
    obtain ⟨op, ops, hg, hgs, rfl⟩ := toOps?_cons_eq_some_iff.1 h
    refine toOps?_cons_eq_some_iff.2 ⟨κ.op op, _, ?_, ih hgs, rfl⟩
    cases g with
    | dot p =>
      obtain ⟨q, rfl, rfl⟩ := RawGen.toOp?_dot_eq_some_iff.1 hg
      exact RawGen.toOp?_dot_eq_some_iff.2 ⟨κ.pos q, rfl, rfl⟩
    | cross k =>
      obtain ⟨l, rfl, rfl⟩ := RawGen.toOp?_cross_eq_some_iff.1 hg
      exact RawGen.toOp?_cross_eq_some_iff.2 ⟨κ.crossing l, rfl, rfl⟩

namespace Certificate

/-! ## Placeable raw elements -/

section Placeable

/-- Every word of the raw element starts at a state of `P` and uses only positions in range. -/
def _root_.KLRW.Straightening.RawElt.IsPlaceable (P : KLRWStructure Γ n) (x : RawElt S V n) :
    Prop :=
  ∀ t ∈ x, ∃ (X : KLRWObject P) (ops : List (StrandGenOp P)), t.2.src = X.toList ∧
    toOps? P t.2.gens = some ops

/-- A raw element from a state of `P` to some state is placeable. -/
lemma _root_.KLRW.Straightening.RawElt.isPlaceable_of_isFromTo {X : KLRWObject P}
    {a b : List (StrandData V n)} {x : RawElt S V n} (h : x.isFromTo a b = true)
    (ha : X.toList = a) : x.IsPlaceable P := fun t ht => by
  obtain ⟨h₁, h₂⟩ := RawElt.src_target?_of_mem h ht
  rw [RawWord.target?, h₁, ← ha, runGens_toList_eq_some_iff] at h₂
  exact ⟨X, h₂.choose, h₁.trans ha.symm, h₂.choose_spec.1⟩

/-- A multiple of a placeable raw element is placeable. -/
lemma _root_.KLRW.Straightening.RawElt.IsPlaceable.smul [CommRing S] {x : RawElt S V n}
    (hx : x.IsPlaceable P) (c : S) : (x.smul c).IsPlaceable P := fun t ht => by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  exact hx u hu

end Placeable

/-! ## The reflected interpretation -/

section LeftInterp

variable [CommRing S] (θ : KLRWParams S Γ)

/-- The reflection of the interpretation of a raw element. Right multiplication by it is the map of
left modules that the element gives. -/
noncomputable def _root_.KLRW.Straightening.RawElt.leftInterp (P : KLRWStructure Γ n)
    (x : RawElt S V n) : KLRWAlg θ P := (KLRWAlg.flip θ (x.interp θ P)).unop

@[simp] lemma leftInterp_nil : RawElt.leftInterp θ P ([] : RawElt S V n) = 0 := by
  rw [RawElt.leftInterp, RawElt.interp_nil, map_zero, MulOpposite.unop_zero]

@[simp] lemma leftInterp_append (x y : RawElt S V n) : RawElt.leftInterp θ P (x ++ y) =
    x.leftInterp θ P + y.leftInterp θ P := by
  simp only [RawElt.leftInterp, RawElt.interp_append, map_add, MulOpposite.unop_add]

@[simp] lemma leftInterp_smul (c : S) (x : RawElt S V n) :
    RawElt.leftInterp θ P (x.smul c) = c • x.leftInterp θ P := by
  simp only [RawElt.leftInterp, RawElt.interp_smul, map_smul, MulOpposite.unop_smul]

/-- The composite "first `x`, then `y`" is the product in the same order. -/
@[simp] lemma leftInterp_comp (x y : RawElt S V n) :
    RawElt.leftInterp θ P (x.comp y) = x.leftInterp θ P * y.leftInterp θ P := by
  simp only [RawElt.leftInterp, RawElt.interp_comp, unop_flip_mul]

/-- The entry of a raw matrix from `a` to `b`, as an element that acts on left modules. For indices
in `Fin` this is `RawMatrix.leftInterp`. -/
noncomputable def RawMatrix.leftEntry (θ : KLRWParams S Γ) (P : KLRWStructure Γ n)
    (x : RawMatrix S V n) (a b : ℕ) : KLRWAlg θ P := (x.entry a b).leftInterp θ P

/-- The entry as a sum over the components. -/
lemma RawMatrix.leftEntry_eq_sum (x : RawMatrix S V n) (a b : ℕ) : x.leftEntry θ P a b =
    (x.map fun u => if u.src = a ∧ u.tgt = b then u.elt.leftInterp θ P else 0).sum := by
  induction x with
  | nil => exact leftInterp_nil θ
  | cons u x ih =>
    rw [List.map_cons, List.sum_cons, ← ih, leftEntry, entry, List.filter_cons]
    by_cases h : u.src = a ∧ u.tgt = b
    · rw [ite_eq_left (decide_eq_true h), List.flatMap_cons, leftInterp_append, ite_eq_left h]
      rfl
    · rw [ite_eq_right (by simpa using h), ite_eq_right h, zero_add]
      rfl

@[simp] lemma RawMatrix.leftEntry_nil (a b : ℕ) :
    RawMatrix.leftEntry θ P ([] : RawMatrix S V n) a b = 0 := leftInterp_nil θ

@[simp] lemma RawMatrix.leftEntry_append (x y : RawMatrix S V n) (a b : ℕ) :
    RawMatrix.leftEntry θ P (x ++ y) a b = x.leftEntry θ P a b + y.leftEntry θ P a b := by
  simp only [leftEntry_eq_sum, List.map_append, List.sum_append]

lemma RawMatrix.leftEntry_cons (u : RawComponent S V n) (x : RawMatrix S V n) (a b : ℕ) :
    RawMatrix.leftEntry θ P (u :: x) a b =
      (if u.src = a ∧ u.tgt = b then u.elt.leftInterp θ P else 0) + x.leftEntry θ P a b := by
  simp only [leftEntry_eq_sum, List.map_cons, List.sum_cons]

/-- An entry without components is zero. -/
lemma RawMatrix.leftEntry_eq_zero {x : RawMatrix S V n} {a b : ℕ}
    (h : ∀ u ∈ x, u.src = a → u.tgt ≠ b) : x.leftEntry θ P a b = 0 := by
  rw [leftEntry_eq_sum]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
  exact ite_eq_right fun h' => h u hu h'.1 h'.2

/-- The matrix `x` with every entry followed by the element `w`. -/
def RawMatrix.compElt (x : RawMatrix S V n) (w : RawElt S V n) : RawMatrix S V n :=
  x.map fun u => ⟨u.src, u.tgt, u.elt.comp w⟩

lemma RawMatrix.leftEntry_compElt (x : RawMatrix S V n) (w : RawElt S V n) (a b : ℕ) :
    (x.compElt w).leftEntry θ P a b = x.leftEntry θ P a b * w.leftInterp θ P := by
  rw [leftEntry_eq_sum, leftEntry_eq_sum, ← List.sum_map_mul_right, compElt, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  rw [Function.comp_apply, leftInterp_comp, ite_mul, zero_mul]

end LeftInterp

/-! ## One window -/

variable (V n n') in
/-- The data of a placement made from lists: the fixed strands to the left and to the right of the
window, and the new names of the red strands. -/
structure RawWindow where
  /-- The strands to the left of the window. -/
  left : List (StrandData V n')
  /-- The strands to the right of the window. -/
  right : List (StrandData V n')
  /-- The new names of the red strands. -/
  red : Fin n → Fin n'

namespace RawWindow

variable (w : RawWindow V n n')

/-- The strands of a placed state. -/
def state (st : List (StrandData V n)) : List (StrandData V n') :=
  w.left ++ st.map (StrandData.mapRed w.red) ++ w.right

/-- A placed raw element. -/
def elt (x : RawElt S V n) : RawElt S V n' :=
  x.map fun t => (t.1, ⟨w.state t.2.src, t.2.gens.map (RawGen.shift w.left.length)⟩)

/-- A placed raw matrix. -/
def matrix (x : RawMatrix S V n) : RawMatrix S V n' :=
  x.map fun u => ⟨u.src, u.tgt, w.elt u.elt⟩

/-- The lists of `w` are the fixed strands of the placement `κ`. -/
structure Describes (κ : Placement P P') : Prop where
  /-- The position of the window. -/
  shift_eq : κ.shift = w.left.length
  /-- The strands of the placed states. -/
  toList_obj : ∀ X, (κ.obj X).toList = w.state X.toList

/-- A placement made from lists is described by these lists. -/
lemma describes_ofList (label : ∀ m, P'.redStrands (w.red m) = P.redStrands m) (count) (red) :
    w.Describes (Placement.ofList (P := P) (P' := P') w.left w.right w.red label count red) :=
  ⟨rfl, Placement.toList_ofList_obj label count red⟩

variable {w} {κ : Placement P P'} (hw : w.Describes κ)
variable [CommRing S] (θ : KLRWParams S Γ)
include hw

/-- **Placing a raw element** is the placing map. -/
theorem interp_elt {x : RawElt S V n} (hx : x.IsPlaceable P) :
    RawElt.interp θ P' (w.elt x) = κ.hom θ (x.interp θ P) := by
  induction x with
  | nil => exact (map_zero _).symm
  | cons t x ih =>
    obtain ⟨X, ops, hX, hops⟩ := hx t List.mem_cons_self
    rw [elt, List.map_cons, RawElt.interp_cons, RawElt.interp_cons, map_add, map_smul,
      ← ih fun s hs => hx s (List.mem_cons_of_mem t hs), RawWord.interp_of_src_eq θ hX,
      interpGens_of_toOps?_eq_some θ hops, Placement.hom_wordMorph,
      RawWord.interp_of_src_eq θ (M := κ.obj X) (by rw [hw.toList_obj, hX]),
      interpGens_of_toOps?_eq_some θ (hw.shift_eq ▸ κ.toOps?_map_shift hops)]
    rfl

/-- Placing a raw element, for left modules. -/
lemma leftInterp_elt {x : RawElt S V n} (hx : x.IsPlaceable P) :
    (w.elt x).leftInterp θ P' = κ.hom θ (x.leftInterp θ P) := by
  rw [RawElt.leftInterp, interp_elt hw θ hx, ← κ.hom_unop_flip, RawElt.leftInterp]

/-- **Placing a raw matrix** places its entries. -/
theorem leftEntry_matrix {x : RawMatrix S V n} (hx : ∀ u ∈ x, u.elt.IsPlaceable P) (a b : ℕ) :
    (w.matrix x).leftEntry θ P' a b = κ.hom θ (x.leftEntry θ P a b) := by
  rw [RawMatrix.leftEntry_eq_sum, RawMatrix.leftEntry_eq_sum, map_list_sum, matrix, List.map_map,
    List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  rw [Function.comp_apply, Function.comp_apply, apply_ite (κ.hom θ), map_zero,
    leftInterp_elt hw θ (hx u hu)]

end RawWindow

/-! ## Two adjacent windows -/

section Concat

variable (e₁ : Fin n₁ → Fin n') (e₂ : Fin n₂ → Fin n')

/-- The concatenation of two states, with new names of the red strands. -/
def concatState (x : List (StrandData V n₁)) (y : List (StrandData V n₂)) :
    List (StrandData V n') := x.map (StrandData.mapRed e₁) ++ y.map (StrandData.mapRed e₂)

/-- The product of two raw elements in two adjacent windows. -/
def _root_.KLRW.Straightening.RawElt.concat [Mul S] (x : RawElt S V n₁) (y : RawElt S V n₂) :
    RawElt S V n' :=
  x.flatMap fun t => y.map fun u => (t.1 * u.1, ⟨concatState e₁ e₂ t.2.src u.2.src,
    t.2.gens ++ u.2.gens.map (RawGen.shift t.2.src.length)⟩)

/-- The product of two raw matrices in two adjacent windows. The pair of an index `a` of `x` and an
index `b` of `y` has the number `a * m + b`. -/
def RawMatrix.concat [Mul S] (m : ℕ) (x : RawMatrix S V n₁) (y : RawMatrix S V n₂) :
    RawMatrix S V n' :=
  x.flatMap fun u => y.map fun v => ⟨u.src * m + v.src, u.tgt * m + v.tgt, u.elt.concat e₁ e₂ v.elt⟩

/-- The two windows of `β` are adjacent, without fixed strands, and the red strands have the new
names `e₁` and `e₂`. -/
structure IsConcat (β : BiPlacement P₁ P₂ P') : Prop where
  /-- The first window is at the left end. -/
  shift₁_eq : β.shift₁ = 0
  /-- The second window is next to the first one. -/
  shift₂_eq : β.shift₂ = P₁.numStrands
  /-- The strands of the concatenation. -/
  toList_obj : ∀ X₁ X₂, (β.obj X₁ X₂).toList = concatState e₁ e₂ X₁.toList X₂.toList

/-- The two windows that are made from empty lists are adjacent. -/
lemma isConcat_ofList (label₁ : ∀ m, P'.redStrands (e₁ m) = P₁.redStrands m)
    (label₂ : ∀ m, P'.redStrands (e₂ m) = P₂.redStrands m) (count) (red) :
    IsConcat e₁ e₂ (BiPlacement.ofList (P₁ := P₁) (P₂ := P₂) (P' := P') [] [] [] e₁ e₂ label₁ label₂
      count red) :=
  ⟨rfl, by simp, fun X₁ X₂ => by simp [concatState]⟩

variable {e₁ e₂} {β : BiPlacement P₁ P₂ P'} (hβ : IsConcat e₁ e₂ β)
variable [CommRing S] (θ : KLRWParams S Γ)
include hβ

/-- The product of two raw words. -/
lemma interp_concatWord {v₁ : RawWord V n₁} {v₂ : RawWord V n₂} {X₁ : KLRWObject P₁}
    {X₂ : KLRWObject P₂} {ops₁ : List (StrandGenOp P₁)} {ops₂ : List (StrandGenOp P₂)}
    (h₁ : v₁.src = X₁.toList) (ho₁ : toOps? P₁ v₁.gens = some ops₁) (h₂ : v₂.src = X₂.toList)
    (ho₂ : toOps? P₂ v₂.gens = some ops₂) :
    RawWord.interp θ P' ⟨concatState e₁ e₂ v₁.src v₂.src,
      v₁.gens ++ v₂.gens.map (RawGen.shift v₁.src.length)⟩ =
        β.tmul θ (v₁.interp θ P₁) (v₂.interp θ P₂) := by
  have hg₁ := (β.fst X₂).toOps?_map_shift ho₁
  have hg₂ := (β.snd X₁).toOps?_map_shift ho₂
  rw [show (β.fst X₂).shift = 0 from hβ.shift₁_eq, map_shift_zero] at hg₁
  rw [show (β.snd X₁).shift = v₁.src.length by rw [h₁, X₁.length_toList]; exact hβ.shift₂_eq] at hg₂
  rw [RawWord.interp_of_src_eq θ h₁, RawWord.interp_of_src_eq θ h₂,
    interpGens_of_toOps?_eq_some θ ho₁, interpGens_of_toOps?_eq_some θ ho₂, β.tmul_wordMorph,
    RawWord.interp_of_src_eq θ (M := β.obj X₁ X₂) (by rw [hβ.toList_obj, h₁, h₂]),
    interpGens_of_toOps?_eq_some θ (toOps?_append_of_eq hg₁ hg₂)]

/-- **The product of two raw elements.** -/
theorem interp_concat {x : RawElt S V n₁} {y : RawElt S V n₂} (hx : x.IsPlaceable P₁)
    (hy : y.IsPlaceable P₂) : RawElt.interp θ P' (x.concat e₁ e₂ y) =
      β.tmul θ (x.interp θ P₁) (y.interp θ P₂) := by
  rw [RawElt.concat, RawElt.interp_flatMap, RawElt.interp, map_list_sum,
    ← LinearMap.applyₗ_apply_apply (R := S), map_list_sum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  rw [RawElt.interp, RawElt.interp, Function.comp_apply, Function.comp_apply,
    LinearMap.applyₗ_apply_apply, map_list_sum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  obtain ⟨X₁, ops₁, h₁, ho₁⟩ := hx t ht
  obtain ⟨X₂, ops₂, h₂, ho₂⟩ := hy u hu
  simp only [Function.comp_apply, interp_concatWord hβ θ h₁ ho₁ h₂ ho₂, map_smul,
    LinearMap.smul_apply, smul_smul, mul_comm]

/-- The product of two raw elements, for left modules. -/
lemma leftInterp_concat {x : RawElt S V n₁} {y : RawElt S V n₂} (hx : x.IsPlaceable P₁)
    (hy : y.IsPlaceable P₂) : (x.concat e₁ e₂ y).leftInterp θ P' =
      β.tmul θ (x.leftInterp θ P₁) (y.leftInterp θ P₂) := by
  rw [RawElt.leftInterp, interp_concat hβ θ hx hy, BiPlacement.unop_flip_tmul]
  rfl

omit hβ [Fintype V] [DecidableEq V] in
/-- Pairs of indices have different numbers. -/
lemma mul_add_eq_iff_of_lt {m a a' b b' : ℕ} (h : b < m) (h' : b' < m) :
    a * m + b = a' * m + b' ↔ a = a' ∧ b = b' := by
  refine ⟨fun e => ?_, fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩
  have hb := congrArg (· % m) e
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at hb
  have ha := congrArg (· / m) e
  simp only [Nat.add_div_of_dvd_right (Dvd.intro_left _ rfl), Nat.div_eq_of_lt h,
    Nat.div_eq_of_lt h', Nat.mul_div_cancel _ (Nat.zero_lt_of_lt h), add_zero] at ha
  exact ⟨ha, hb⟩

/-- The products of one component with the components of a matrix. -/
lemma leftEntry_map_concat {m : ℕ} {u : RawComponent S V n₁} (hu : u.elt.IsPlaceable P₁)
    {y : RawMatrix S V n₂} (hy : ∀ v ∈ y, v.elt.IsPlaceable P₂ ∧ v.src < m ∧ v.tgt < m)
    {a b a' b' : ℕ} (ha' : a' < m) (hb' : b' < m) :
    RawMatrix.leftEntry θ P' (y.map fun v => ⟨u.src * m + v.src, u.tgt * m + v.tgt,
      u.elt.concat e₁ e₂ v.elt⟩) (a * m + a') (b * m + b') =
        if u.src = a ∧ u.tgt = b then
          β.tmul θ (u.elt.leftInterp θ P₁) (y.leftEntry θ P₂ a' b') else 0 := by
  rw [RawMatrix.leftEntry_eq_sum, RawMatrix.leftEntry_eq_sum, map_list_sum, List.map_map,
    List.map_map]
  by_cases h : u.src = a ∧ u.tgt = b
  · rw [ite_eq_left h]
    refine congrArg List.sum (List.map_congr_left fun v hv => ?_)
    obtain ⟨hv, hs, ht⟩ := hy v hv
    simp only [Function.comp_apply, mul_add_eq_iff_of_lt hs ha', mul_add_eq_iff_of_lt ht hb', h,
      true_and, leftInterp_concat hβ θ hu hv, apply_ite (β.tmul θ _), map_zero]
  · rw [ite_eq_right h]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
    obtain ⟨-, hs, ht⟩ := hy v hv
    exact ite_eq_right fun h' =>
      h ⟨((mul_add_eq_iff_of_lt hs ha').1 h'.1).1, ((mul_add_eq_iff_of_lt ht hb').1 h'.2).1⟩

/-- **The entries of a product of raw matrices** are the products of the entries. -/
theorem RawMatrix.leftEntry_concat {m : ℕ} {x : RawMatrix S V n₁}
    (hx : ∀ u ∈ x, u.elt.IsPlaceable P₁) {y : RawMatrix S V n₂}
    (hy : ∀ v ∈ y, v.elt.IsPlaceable P₂ ∧ v.src < m ∧ v.tgt < m) {a b a' b' : ℕ} (ha' : a' < m)
    (hb' : b' < m) : (x.concat e₁ e₂ m y).leftEntry θ P' (a * m + a') (b * m + b') =
      β.tmul θ (x.leftEntry θ P₁ a b) (y.leftEntry θ P₂ a' b') := by
  induction x with
  | nil => rw [leftEntry_nil, map_zero, LinearMap.zero_apply]; exact leftEntry_nil θ _ _
  | cons u x ih =>
    refine (leftEntry_append θ _ _ _ _).trans ?_
    rw [leftEntry_cons, map_add, LinearMap.add_apply,
      leftEntry_map_concat hβ θ (hx u List.mem_cons_self) hy ha' hb']
    refine congrArg₂ _ ?_ (ih fun v hv => hx v (List.mem_cons_of_mem u hv))
    split_ifs
    · rfl
    · rw [map_zero, LinearMap.zero_apply]

end Concat

end Certificate

end KLRW
