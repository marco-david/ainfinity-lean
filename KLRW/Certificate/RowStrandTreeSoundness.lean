/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.RowInsertionSoundness
public import KLRW.Certificate.RowStrandTree
public import KLRW.Straightening.StrandTreeRelations

/-! # Soundness of the test of a row on trees of strands

## Main definitions

* `endSpan θ P src mid`: the span of the values of the words from the state `src` to `mid`.
* `treeValue θ P src x`: the value in the KLRW algebra of a tree of diagrams from the state `src`.

## Main statements

* `sum_interp_eq_zero_of_checkRowByStrands`: if a row passes `checkRowByStrands`, the composites of
  two components add up to zero for every target.
* `checkRow_of_checkRowByStrands`: a row of a certificate that passes `checkRowByStrands` passes
  `checkRow`, if the summands and the components of the certificate pass their tests.

## Proof

By `StrandTree.represents_insertWord` and `relations_ofState`, inserting a word into a tree
multiplies its value by the generators of the word. So the tree of a first component has its value
(`treeRepresents_addWords_one`), and the entries of the table `rowTrees` have the values of the
composites (`treeValue_rowTrees`). The test says that these trees are zero. The rest is as in
`KLRW/Certificate/RowInsertionSoundness.lean`.
-/

public section

namespace KLRW.Certificate

open KLRW.Straightening KLRWObject

/-- The value `φ` of the entry `c` of a table, after `f y` was applied to the entry `k y` for all
`y` in a list. If `f y` adds `g y` to the value, then the entry gets the sum of the `g y` with
`k y = c`. -/
lemma map_getD_foldl_alter {β B ι : Type*} [AddCommMonoid B] (φ : β → B) (z : β) {f : ι → β → β}
    {g : ι → B} (hf : ∀ y b, φ (f y b) = g y + φ b) (k : ι → ℕ) (ys : List ι)
    (T : Std.HashMap ℕ β) (c : ℕ) :
    φ ((ys.foldl (fun T y => T.alter (k y) fun o => some (f y (o.getD z))) T).getD c z) =
      ((ys.filter fun y => k y = c).map g).sum + φ (T.getD c z) := by
  induction ys generalizing T with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih, Std.HashMap.getD_alter, List.filter_cons]
    by_cases hy : k y = c
    · simp only [hy, beq_self_eq_true, ↓reduceIte, decide_true, Option.getD_some, List.map_cons,
        List.sum_cons, hf, ← Std.HashMap.getD_eq_getD_getElem?]
      abel
    · simp [hy]

variable {S V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {numRed : ℕ} [CommRing S] [DecidableEq S] (θ : KLRWParams S Γ)
variable {P : KLRWStructure Γ numRed} {src mid : List (StrandData V numRed)}

/-! ## Products with words that end at a state -/

variable (P src mid) in
/-- The span of the values of the words from `src` to `mid`. -/
def endSpan : Submodule S (KLRWAlg θ P) :=
  Submodule.span S (gensValue θ P src '' {w | endState src w = mid})

variable {θ} {v : KLRWAlg θ P}

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- The product of a word with an element of `endSpan`. -/
lemma interp_mul_of_mem_endSpan (hv : v ∈ endSpan θ P src mid) (u : RawWord V numRed) :
    u.interp θ P * v = if mid = u.src then gensProd θ P u.gens * v else 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, rfl, rfl⟩ := hv
    rw [← gensValue_append]
    exact RawWord.interp_mul_interp θ (P := P) u ⟨src, w⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, hx, hy]; split_ifs <;> simp [mul_add]
  | smul c x _ hx => rw [mul_smul_comm, hx]; split_ifs <;> simp

omit [DecidableEq S] in
/-- A word with a red pattern multiplies `endSpan` to zero. -/
lemma gensProd_mul_eq_zero_of_hasRedPattern (hv : v ∈ endSpan θ P src mid) {gens : List RawGen}
    (h : hasRedPattern (redPositions 0 mid) src.length gens = true) :
    gensProd θ P gens * v = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, rfl, rfl⟩ := hv
    rw [← gensValue_append, gensValue_append_eq_zero_of_hasRedPattern θ h]
  | zero => rw [mul_zero]
  | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
  | smul c x _ hx => rw [mul_smul_comm, hx, smul_zero]

/-! ## The values of trees -/

local notation "R₀" => StrandRules.ofState (InsertRules.ofParams θ P) src

variable (θ P src) in
/-- The value in the KLRW algebra of a tree of diagrams from the state `src`. -/
noncomputable def treeValue (x : StrandTree S src.length) : KLRWAlg θ P :=
  x.value (fun p => interpGen θ P (.dot p)) (fun k => interpGen θ P (.cross k))
    (gensValue θ P src []) src.length

variable (θ P src) in
/-- The tree `x` has the colors `L` and the value `v` in the KLRW algebra. -/
abbrev TreeRepresents (x : StrandTree S src.length) (L : Array ℕ) (v : KLRWAlg θ P) : Prop :=
  StrandTree.Represents R₀ (fun p => interpGen θ P (.dot p)) (fun k => interpGen θ P (.cross k))
    (gensValue θ P src []) x (L.getD · 0) v

omit [Fintype V] [DecidableEq S] in
variable (θ P src) in
lemma size_color : (R₀).color.size = src.length := by simp [StrandRules.ofState]

lemma treeRepresents_one :
    TreeRepresents θ P src (.one S src.length) (R₀).color (gensValue θ P src []) :=
  ⟨StrandTree.colored_one fun _ _ => rfl, StrandTree.value_one ..⟩

lemma treeRepresents_zero (L : Array ℕ) : TreeRepresents θ P src (.zero S src.length) L 0 :=
  StrandTree.Represents.zero

/-- Inserting a word into a tree. -/
lemma TreeRepresents.insertWord (hsrc : src.length = P.numStrands) {x : StrandTree S src.length}
    {L : Array ℕ} (hL : L.size = src.length) (hx : TreeRepresents θ P src x L v)
    (gens : List RawGen) : (StrandTree.placeColors gens L).size = src.length ∧
      TreeRepresents θ P src (StrandTree.insertWord R₀ src.length gens L x).2
        (StrandTree.placeColors gens L) (gensProd θ P gens * v) :=
  (StrandTree.represents_insertWord (relations_ofState θ P src hsrc)
    gensValue_nil_mem_coloredSpan hL hx gens).2

section AddWords

variable (hsrc : src.length = P.numStrands) {x : StrandTree S src.length} {L : Array ℕ}
variable (hL : L.size = src.length) (hx : TreeRepresents θ P src x L v)
include hsrc hL hx

/-- The value of `addWords`. -/
lemma treeValue_addWords (hv : v ∈ endSpan θ P src mid) (y : RawElt S V numRed)
    (acc : StrandTree S src.length) :
    treeValue θ P src (addWords R₀ src.length mid L x y acc) =
      RawElt.interp θ P y * v + treeValue θ P src acc := by
  rw [RawElt.interp, ← List.sum_map_mul_right]
  refine List.map_foldl_eq_sum_add (treeValue θ P src) (fun u _ acc => ?_) acc
  rw [smul_mul_assoc, interp_mul_of_mem_endSpan hv]
  split_ifs with h₁ h₂
  · rw [gensProd_mul_eq_zero_of_hasRedPattern hv h₂, smul_zero, zero_add]
  · rw [treeValue, StrandTree.value_add, StrandTree.value_smul,
      (TreeRepresents.insertWord hsrc hL hx _).2.value_eq]
    rfl
  · rw [smul_zero, zero_add]

/-- The colors of `addWords`, if all words have the same colors at the end. -/
lemma colored_addWords {L' : Array ℕ} {y : RawElt S V numRed}
    (hy : ∀ u ∈ y, StrandTree.placeColors u.2.gens L = L') {acc : StrandTree S src.length}
    (hacc : StrandTree.Colored R₀ src.length acc (L'.getD · 0)) :
    StrandTree.Colored R₀ src.length (addWords R₀ src.length mid L x y acc) (L'.getD · 0) := by
  refine List.foldlRecOn (motive := fun acc => StrandTree.Colored R₀ src.length acc
    (L'.getD · 0)) y _ hacc fun acc hacc u hu => ?_
  split_ifs
  · exact hacc
  · refine .add (.smul _ ?_) hacc
    rw [← hy u hu]
    exact (TreeRepresents.insertWord hsrc hL hx _).2.colored
  · exact hacc

end AddWords

/-! ## The values of the entries -/

omit [DecidableRel Γ.Adj] [DecidableEq S] in
lemma interp_mul_gensValue_nil {y : RawElt S V numRed} (hy : ∀ u ∈ y, u.2.src = src) :
    RawElt.interp θ P y * gensValue θ P src [] = RawElt.interp θ P y := by
  rw [RawElt.interp, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  rw [smul_mul_assoc, interp_mul_of_mem_endSpan (mid := src) (Submodule.subset_span ⟨[], rfl, rfl⟩),
    ite_eq_left (hy u hu).symm, ← gensValue_append, List.append_nil, interp_eq_gensValue, hy u hu]

omit [DecidableEq S] in
/-- A component whose words all end like the first one lies in the span of the words to this end. -/
lemma interp_mem_endSpan {y : RawElt S V numRed}
    (hy : ∀ u ∈ y, u.2.src = src ∧ wordEnd R₀ u.2 = eltEnd R₀ src y) :
    RawElt.interp θ P y ∈ endSpan θ P src (eltEnd R₀ src y).1 := by
  refine list_sum_mem (List.forall_mem_map.2 fun u hu => Submodule.smul_mem _ _ ?_)
  obtain ⟨h₁, h₂⟩ := hy u hu
  rw [← h₂]
  exact Submodule.subset_span ⟨u.2.gens, by rw [← h₁]; rfl, by rw [interp_eq_gensValue, h₁]⟩

/-- The tree of a component whose words all end like the first one. -/
lemma treeRepresents_addWords_one (hsrc : src.length = P.numStrands) {y : RawElt S V numRed}
    (hy : ∀ u ∈ y, u.2.src = src ∧ wordEnd R₀ u.2 = eltEnd R₀ src y) :
    (eltEnd R₀ src y).2.size = src.length ∧
      TreeRepresents θ P src (addWords R₀ src.length src (R₀).color (.one S src.length) y
        (.zero S src.length)) (eltEnd R₀ src y).2 (RawElt.interp θ P y) := by
  have h1 := treeRepresents_one (θ := θ) (P := P) (src := src)
  refine ⟨?_, colored_addWords hsrc (size_color θ P src) h1
    (fun u hu => congrArg Prod.snd (hy u hu).2)
    (treeRepresents_zero (θ := θ) (P := P) _).colored, ?_⟩
  · rcases y with _ | ⟨u, y⟩
    · exact size_color θ P src
    · exact (h1.insertWord hsrc (size_color θ P src) u.2.gens).1
  · refine (treeValue_addWords hsrc (size_color θ P src) h1
      (Submodule.subset_span ⟨[], rfl, rfl⟩) y _).trans ?_
    rw [interp_mul_gensValue_nil fun u hu => (hy u hu).1, treeValue, StrandTree.value_zero,
      add_zero]

/-- **The values of the entries of a row** are those of the composites of two components. -/
lemma treeValue_rowTrees (hsrc : src.length = P.numStrands) {out : List (RawComponent S V numRed)}
    (hs : ∀ x ∈ out, ∀ u ∈ x.elt, u.2.src = src ∧ wordEnd R₀ u.2 = eltEnd R₀ src x.elt)
    (next : ℕ → List (RawComponent S V numRed)) (c : ℕ) :
    treeValue θ P src ((rowTrees R₀ src.length src out next).getD c (.zero S src.length)) =
      (out.map fun x => (((next x.tgt).filter fun y => y.tgt = c).map fun y =>
        RawElt.interp θ P y.elt).sum * RawElt.interp θ P x.elt).sum := by
  refine (List.map_foldl_eq_sum_add
    (fun T : Std.HashMap ℕ (StrandTree S src.length) =>
      treeValue θ P src (T.getD c (.zero S src.length)))
    (g := fun x => (((next x.tgt).filter fun y => y.tgt = c).map fun y =>
      RawElt.interp θ P y.elt).sum * RawElt.interp θ P x.elt) (fun x hx T => ?_) ∅).trans ?_
  · obtain ⟨h₁, h₂⟩ := treeRepresents_addWords_one hsrc (hs x hx)
    rw [← List.sum_map_mul_right]
    exact map_getD_foldl_alter (treeValue θ P src) (.zero S src.length)
      (fun y : RawComponent S V numRed =>
        treeValue_addWords hsrc h₁ h₂ (interp_mem_endSpan (hs x hx)) y.elt) _ _ T c
  · simp [treeValue, StrandTree.value_zero]

omit [DecidableRel Γ.Adj] [DecidableEq S] in
variable (θ) in
/-- Words from a state that is not an object are zero. -/
lemma _root_.KLRW.Straightening.RawElt.interp_eq_zero_of_isValid_eq_false
    (hv : RawState.isValid P src = false) {x : RawElt S V numRed} (hx : ∀ u ∈ x, u.2.src = src) :
    RawElt.interp θ P x = 0 :=
  List.sum_eq_zero (List.forall_mem_map.2 fun u hu => by
    rw [RawWord.interp_of_isValid_eq_false θ (by rw [hx u hu]; exact hv), smul_zero])

/-! ## Soundness -/

variable (θ)

/-- **Soundness of the test of a row.** If a row passes `checkRowByStrands`, its composites of two
components add up to zero, for every target `c`. -/
theorem sum_interp_eq_zero_of_checkRowByStrands {out : List (RawComponent S V numRed)}
    {next : ℕ → List (RawComponent S V numRed)}
    (h : checkRowByStrands θ P src out next = true) (c : ℕ) :
    (out.map fun x => ((((next x.tgt).filter fun y => y.tgt = c).map fun y =>
      RawElt.interp θ P y.elt).sum * RawElt.interp θ P x.elt)).sum = 0 := by
  simp only [checkRowByStrands, checkRowByStrandsWith, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨M, hM⟩ | hv := exists_toList_eq_or_isValid_eq_false (P := P) src
  · refine (treeValue_rowTrees (by rw [← hM, length_toList]) h.1 next c).symm.trans ?_
    rw [Std.HashMap.getD_eq_getD_getElem?]
    cases hc : (rowTrees (.ofState (.ofParams θ P) src) src.length src out next)[c]? with
    | none => exact StrandTree.value_zero ..
    | some x =>
      obtain ⟨hm, rfl⟩ := Std.HashMap.getElem?_eq_some_iff.1 hc
      exact StrandTree.value_eq_zero_of_isZero _ _ _
        (Std.HashMap.all_eq_true_iff_forall_mem_getElem.1 h.2 c hm)
  · refine List.sum_eq_zero (List.forall_mem_map.2 fun x hx => ?_)
    rw [RawElt.interp_eq_zero_of_isValid_eq_false θ hv fun u hu => (h.1 x hx u hu).1, mul_zero]

section Certificate

variable {θ} {cert : RawCertificate S V numRed}

/-- **A row that passes `checkRowByStrands` passes `checkRow`**, if the summands and the
components of the certificate pass their tests. The state `src` need not be known to be that of the
summand `a`: with a wrong state the test fails, unless the row has no terms. -/
theorem checkRow_of_checkRowByStrands (hs : checkSummands θ P cert = true)
    (hc : checkComponents θ P cert = true) {a : ℕ}
    (h : checkRowByStrands θ P src (cert.outgoing a) cert.outgoing = true) :
    checkRow θ P cert a = true := by
  rw [checkRow_eq, List.all_eq_true]
  intro c hct
  obtain ⟨sa, sc, ha, hsc⟩ := exists_getElem?_of_mem_twoStepTargets hc hct
  obtain ⟨X, hX⟩ := exists_toList_eq_of_checkSummands hs ha
  obtain ⟨Y, hY⟩ := exists_toList_eq_of_checkSummands hs hsc
  have hxy := isFromTo_twoStep hc ha hsc
  rw [← hX, ← hY] at hxy
  rw [isZero_normalizeStepwise_iff θ X Y hxy, cert.interp_twoStep]
  simpa only [cert.interp_dElt] using sum_interp_eq_zero_of_checkRowByStrands θ h c

end Certificate

end KLRW.Certificate
