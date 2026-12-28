/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.RawObject
public import KLRW.Straightening.WordRelations

/-! # Interpreting raw words in the KLRW algebra

This file interprets the raw words and raw elements of `KLRW/Straightening/RawWord.lean` as elements
of the KLRW algebra `KLRWAlg θ P`, through the objects and moves that they name
(`KLRW/Straightening/RawObject.lean`). It is the bridge used to prove the rewriting engine sound.

## Main definitions

* `interpGens θ M gens`: the word `gens` started at `M`, as an element of the algebra
  (`wordMorph θ M ops`, or `0` if a position does not exist).
* `RawWord.interp θ P w`, `RawElt.interp θ P x`: the element of the algebra of a raw word (`0` if
  its source is not an object of `P` or a generator is out of range) and of a raw element.

## Main statements

* `RawElt.interp_comp`: composition of raw elements is multiplication in the algebra, with no side
  condition.
* `RawElt.interp_mem_klrwHom`: a raw element from `M.toList` to `N.toList` is a morphism.
* `RawElt.interp_eq_wordSum`, `RawElt.interp_map_append_append`, `WordRule.interp_context`: raw
  elements whose words start at an object and are in range are `wordSum`s, and a `WordRule`
  rewrites raw words in context.

## Implementation notes

Raw words with an invalid source, or with out-of-range generators, are interpreted as `0`; with
this convention composition needs no side condition.
-/

@[expose] public section

namespace KLRW

open Straightening

variable {V : Type*} {Γ : SimpleGraph V} {numRed : ℕ}
variable [DecidableEq V] [Fintype V] {P : KLRWStructure Γ numRed}

namespace Straightening

open KLRWObject

/-! ## Interpretation in the KLRW algebra -/

section Interp

variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) (M : KLRWObject P)

/-- The element of the KLRW algebra of the raw generators `gens` started at the object `M`: the
word `wordMorph θ M ops` of the moves they name, or `0` if some position does not exist. -/
noncomputable def interpGens (gens : List RawGen) : KLRWAlg θ P :=
  ((toOps? P gens).map (wordMorph θ M)).getD 0

variable {M}

lemma interpGens_of_toOps?_eq_some {gens : List RawGen} {ops : List (StrandGenOp P)}
    (h : toOps? P gens = some ops) : interpGens θ M gens = wordMorph θ M ops := by
  simp [interpGens, h]

lemma interpGens_of_toOps?_eq_none {gens : List RawGen} (h : toOps? P gens = none) :
    interpGens θ M gens = 0 := by
  simp [interpGens, h]

/-- Splitting raw generators: `gs₂` runs first, from `M`, then `gs₁`. -/
lemma interpGens_append {gs₁ gs₂ : List RawGen} {ops₂ : List (StrandGenOp P)}
    (h : toOps? P gs₂ = some ops₂) :
    interpGens θ M (gs₁ ++ gs₂) =
      interpGens θ (strandGenSeqEnd M ops₂) gs₁ * interpGens θ M gs₂ := by
  rw [interpGens_of_toOps?_eq_some θ h]
  cases h₁ : toOps? P gs₁ with
  | none =>
    rw [interpGens_of_toOps?_eq_none θ h₁, zero_mul,
      interpGens_of_toOps?_eq_none θ (toOps?_append_eq_none_iff.2 (.inl h₁))]
  | some ops₁ =>
    rw [interpGens_of_toOps?_eq_some θ h₁,
      interpGens_of_toOps?_eq_some θ (toOps?_append_of_eq h₁ h),
      wordMorph_append]

/-- Raw generators started at `N` after raw generators that do not end at `N` multiply to zero. -/
lemma interpGens_mul_interpGens_of_ne {N : KLRWObject P} {gs₁ gs₂ : List RawGen}
    {ops₂ : List (StrandGenOp P)} (h : toOps? P gs₂ = some ops₂)
    (hne : strandGenSeqEnd M ops₂ ≠ N) :
    interpGens θ N gs₁ * interpGens θ M gs₂ = 0 := by
  rw [interpGens_of_toOps?_eq_some θ h]
  cases h₁ : toOps? P gs₁ with
  | none => rw [interpGens_of_toOps?_eq_none θ h₁, zero_mul]
  | some ops₁ =>
    rw [interpGens_of_toOps?_eq_some θ h₁, wordMorph_mul_wordMorph_of_ne θ M N hne]

lemma interpGens_mem_klrwHom {gens : List RawGen} {ops : List (StrandGenOp P)}
    (h : toOps? P gens = some ops) : interpGens θ M gens ∈ klrwHom θ M (strandGenSeqEnd M ops) := by
  rw [interpGens_of_toOps?_eq_some θ h]
  exact wordMorph_mem_klrwHom θ M ops

/-- The element of the KLRW algebra of a raw word: the word of moves it names, started at the
object `w.src`. It is `0` if `w.src` is not an object of `P` or a generator is out of range. -/
noncomputable def RawWord.interp (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)
    (w : RawWord V numRed) : KLRWAlg θ P :=
  if h : RawState.isValid P w.src then interpGens θ (ofList w.src h) w.gens else 0

lemma RawWord.interp_of_src_eq {w : RawWord V numRed} (h : w.src = M.toList) :
    w.interp θ P = interpGens θ M w.gens := by
  rw [RawWord.interp, dite_eq_left (h ▸ M.isValid_toList)]
  exact congrArg (interpGens θ · w.gens) (toList_injective ((toList_ofList _ _).trans h))

@[simp] lemma RawWord.interp_mk_toList (gens : List RawGen) :
    (⟨M.toList, gens⟩ : RawWord V numRed).interp θ P = interpGens θ M gens :=
  RawWord.interp_of_src_eq θ rfl

lemma RawWord.interp_of_forall_ne {w : RawWord V numRed}
    (h : ∀ M : KLRWObject P, M.toList ≠ w.src) : w.interp θ P = 0 :=
  dite_eq_right fun hv => h _ (toList_ofList _ hv)

/-- A raw word whose source is not valid is zero. -/
lemma RawWord.interp_of_isValid_eq_false {w : RawWord V numRed}
    (h : RawState.isValid P w.src = false) : w.interp θ P = 0 :=
  dite_eq_right fun hv => Bool.false_ne_true (h.symm.trans hv)

/-- A raw word with an out-of-range generator is zero. -/
lemma RawWord.interp_of_toOps?_eq_none {w : RawWord V numRed} (h : toOps? P w.gens = none) :
    w.interp θ P = 0 := by
  rcases exists_toList_eq_or_isValid_eq_false (P := P) w.src with ⟨M, hM⟩ | hv
  · rw [RawWord.interp_of_src_eq θ hM.symm, interpGens_of_toOps?_eq_none θ h]
  · exact RawWord.interp_of_isValid_eq_false θ hv

/-- A raw word from `M.toList` to `N.toList` is a morphism from `M` to `N`. -/
lemma RawWord.interp_mem_klrwHom {N : KLRWObject P} {w : RawWord V numRed} (hs : w.src = M.toList)
    (ht : w.target? = some N.toList) : w.interp θ P ∈ klrwHom θ M N := by
  rw [RawWord.target?, hs, runGens_toList_eq_some_iff] at ht
  obtain ⟨ops, hops, hN⟩ := ht
  rw [RawWord.interp_of_src_eq θ hs, ← toList_injective hN]
  exact interpGens_mem_klrwHom θ hops

/-- The product of a raw word `v` and raw generators started at `M`: their concatenation if the
generators end where `v` starts, and `0` otherwise. -/
lemma RawWord.interp_mul_interpGens (v : RawWord V numRed) (gens : List RawGen) :
    v.interp θ P * interpGens θ M gens =
      if endState M.toList gens = v.src then interpGens θ M (v.gens ++ gens) else 0 := by
  cases hops : toOps? P gens with
  | none =>
    rw [interpGens_of_toOps?_eq_none θ hops, mul_zero,
      interpGens_of_toOps?_eq_none θ (toOps?_append_eq_none_iff.2 (.inr hops)), ite_self]
  | some ops =>
    rw [endState_toList M hops]
    by_cases hv : (strandGenSeqEnd M ops).toList = v.src
    · rw [ite_eq_left hv, RawWord.interp_of_src_eq θ hv.symm, interpGens_append θ hops]
    rw [ite_eq_right hv]
    rcases exists_toList_eq_or_isValid_eq_false (P := P) v.src with ⟨N, hN⟩ | hN
    · rw [RawWord.interp_of_src_eq θ hN.symm]
      exact interpGens_mul_interpGens_of_ne θ hops fun e => hv (e ▸ hN)
    · rw [RawWord.interp_of_isValid_eq_false θ hN, zero_mul]

/-- **Products of raw words.** The product of two raw words is the interpretation of their
composite if the first (`w`) ends where the second (`v`) starts, and `0` otherwise. -/
theorem RawWord.interp_mul_interp (v w : RawWord V numRed) :
    v.interp θ P * w.interp θ P =
      if endState w.src w.gens = v.src then
        (⟨w.src, v.gens ++ w.gens⟩ : RawWord V numRed).interp θ P
      else 0 := by
  obtain ⟨src, gens⟩ := w
  rcases exists_toList_eq_or_isValid_eq_false (P := P) src with ⟨M, rfl⟩ | hv
  · rw [RawWord.interp_mk_toList, RawWord.interp_mk_toList, RawWord.interp_mul_interpGens]
  · rw [RawWord.interp_of_isValid_eq_false θ (w := ⟨src, gens⟩) hv, mul_zero,
      RawWord.interp_of_isValid_eq_false θ (w := ⟨src, _⟩) hv, ite_self]

/-- The element of the KLRW algebra of a raw element: the sum of `c • w.interp θ P` over its terms
`(c, w)`. -/
noncomputable def RawElt.interp (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)
    (x : RawElt S V numRed) : KLRWAlg θ P :=
  (x.map fun t => t.1 • t.2.interp θ P).sum

@[simp] lemma RawElt.interp_nil : RawElt.interp θ P ([] : RawElt S V numRed) = 0 :=
  rfl

@[simp] lemma RawElt.interp_cons (t : S × RawWord V numRed) (x : RawElt S V numRed) :
    RawElt.interp θ P (t :: x) = t.1 • t.2.interp θ P + RawElt.interp θ P x := by
  simp [RawElt.interp]

lemma RawElt.interp_singleton (c : S) (w : RawWord V numRed) :
    RawElt.interp θ P [(c, w)] = c • w.interp θ P := by
  simp

variable {θ} in
/-- The raw element of the empty word at the state of `M`, with coefficient `1`, is the
idempotent `e_M`. -/
lemma RawElt.interp_one_nil (M : KLRWObject P) :
    RawElt.interp θ P [(1, ⟨M.toList, []⟩)] = idemMorph θ M := by
  rw [RawElt.interp_singleton, one_smul, RawWord.interp_of_src_eq θ rfl,
    interpGens_of_toOps?_eq_some θ toOps?_nil, wordMorph_nil]

@[simp] lemma RawElt.interp_append (x y : RawElt S V numRed) :
    RawElt.interp θ P (x ++ y) = RawElt.interp θ P x + RawElt.interp θ P y := by
  simp [RawElt.interp]

/-- The interpretation of a concatenation of raw elements is the sum of their
interpretations. -/
lemma RawElt.interp_flatMap {α : Type*} (g : α → RawElt S V numRed) (l : List α) :
    RawElt.interp θ P (l.flatMap g) = (l.map fun a => RawElt.interp θ P (g a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

@[simp] lemma RawElt.interp_smul (c : S) (x : RawElt S V numRed) :
    RawElt.interp θ P (RawElt.smul c x) = c • RawElt.interp θ P x := by
  induction x with
  | nil => simp [RawElt.smul]
  | cons t x ih => simp_all [RawElt.smul, mul_smul, smul_add]

/-- Negating the coefficients of a raw element negates its interpretation. -/
@[simp] lemma RawElt.interp_map_neg (x : RawElt S V numRed) :
    RawElt.interp θ P (x.map fun t => (-t.1, t.2)) = -RawElt.interp θ P x := by
  simpa [RawElt.smul] using RawElt.interp_smul θ (-1) x

@[simp] lemma RawElt.interp_sub (x y : RawElt S V numRed) :
    RawElt.interp θ P (RawElt.sub x y) = RawElt.interp θ P x - RawElt.interp θ P y := by
  rw [RawElt.sub, RawElt.interp_append, RawElt.interp_map_neg, sub_eq_add_neg]

/-- A raw element all of whose words lie in a submodule lies in it. -/
lemma RawElt.interp_mem {N : Submodule S (KLRWAlg θ P)} {x : RawElt S V numRed}
    (h : ∀ t ∈ x, t.2.interp θ P ∈ N) : RawElt.interp θ P x ∈ N :=
  list_sum_mem (List.forall_mem_map.2 fun t ht => N.smul_mem t.1 (h t ht))

/-- A raw element all of whose words are zero is zero. -/
lemma RawElt.interp_eq_zero {x : RawElt S V numRed} (h : ∀ t ∈ x, t.2.interp θ P = 0) :
    RawElt.interp θ P x = 0 :=
  (Submodule.mem_bot S).1 (RawElt.interp_mem θ fun t ht => (Submodule.mem_bot S).2 (h t ht))

/-- A raw element from `M.toList` to `N.toList` is a morphism from `M` to `N`. -/
theorem RawElt.interp_mem_klrwHom {N : KLRWObject P} {x : RawElt S V numRed}
    (h : RawElt.isFromTo M.toList N.toList x = true) : RawElt.interp θ P x ∈ klrwHom θ M N :=
  RawElt.interp_mem θ fun _ ht => (RawElt.src_target?_of_mem h ht).elim
    (RawWord.interp_mem_klrwHom θ)

/-- The terms of `RawElt.comp` that come from one term `t` of the first element sum to the
product of the second element with `t`. -/
lemma RawElt.interp_filterMap_comp (t : S × RawWord V numRed) (y : RawElt S V numRed) :
    RawElt.interp θ P (y.filterMap fun u => if endState t.2.src t.2.gens = u.2.src then
        some (t.1 * u.1, ⟨t.2.src, u.2.gens ++ t.2.gens⟩) else none) =
      RawElt.interp θ P y * (t.1 • t.2.interp θ P) := by
  induction y with
  | nil => simp
  | cons u y ih =>
    rw [RawElt.interp_cons, add_mul, ← ih, smul_mul_smul_comm, RawWord.interp_mul_interp,
      List.filterMap_cons]
    split_ifs with hc
    · rw [RawElt.interp_cons, mul_comm]
    · rw [smul_zero, zero_add]

/-- **Composition of raw elements is multiplication**: `RawElt.comp x y` (first `x`, then `y`)
is `y * x`. There is no side condition. -/
theorem RawElt.interp_comp (x y : RawElt S V numRed) :
    RawElt.interp θ P (RawElt.comp x y) = RawElt.interp θ P y * RawElt.interp θ P x := by
  rw [RawElt.comp, RawElt.interp_flatMap]
  simp only [RawElt.interp_filterMap_comp, List.sum_map_mul_left]
  rfl

/-! ## Raw elements as sums of words -/

/-- **Raw elements as `wordSum`s.** If the terms of `x` and `y` correspond, with the same
coefficients, and the words of `x` start at `M` and name the moves of the words of `y`, then `x`
is `wordSum θ M y`. -/
theorem RawElt.interp_eq_wordSum (M : KLRWObject P) {x : RawElt S V numRed}
    {y : List (S × List (StrandGenOp P))}
    (h : List.Forall₂ (fun t u => t.1 = u.1 ∧ t.2.src = M.toList ∧ toOps? P t.2.gens = some u.2)
      x y) :
    RawElt.interp θ P x = wordSum θ M y := by
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    rw [RawElt.interp_cons, wordSum_cons, ih, hr.1, RawWord.interp_of_src_eq θ hr.2.1,
      interpGens_of_toOps?_eq_some θ hr.2.2]

/-- Raw replacement words, put in the context `pre ++ _ ++ post` and started at `M`, form the
`wordSum` of the corresponding words of moves in the same context. This is the form in which
`WordRule.context` applies. -/
theorem RawElt.interp_map_append_append (M : KLRWObject P) {pre post : List RawGen}
    {opre opost : List (StrandGenOp P)} (hpre : toOps? P pre = some opre)
    (hpost : toOps? P post = some opost) {x : List (S × List RawGen)}
    {y : List (S × List (StrandGenOp P))}
    (h : RawNames P x y) :
    RawElt.interp θ P (x.map fun t => (t.1, ⟨M.toList, pre ++ t.2 ++ post⟩)) =
      wordSum θ M (y.map fun u => (u.1, opre ++ u.2 ++ opost)) := by
  refine RawElt.interp_eq_wordSum θ M (List.forall₂_map_left_iff.2
    (List.forall₂_map_right_iff.2 (List.Forall₂.imp (fun t u hu => ⟨hu.1, rfl, ?_⟩) h)))
  exact toOps?_append_of_eq (toOps?_append_of_eq hpre hu.2) hpost

/-- Raw replacement words in the context `pre ++ _ ++ post` are zero if `pre` or `post` is out of
range. -/
lemma RawElt.interp_map_append_append_of_toOps?_eq_none (src : List (StrandData V numRed))
    {pre post : List RawGen} (h : toOps? P pre = none ∨ toOps? P post = none)
    (x : List (S × List RawGen)) :
    RawElt.interp θ P (x.map fun t => (t.1, ⟨src, pre ++ t.2 ++ post⟩)) = 0 := by
  refine RawElt.interp_eq_zero θ fun t ht => RawWord.interp_of_toOps?_eq_none θ ?_
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 ht
  simp only [toOps?_append_eq_none_iff]
  tauto

/-- **Soundness of one rewriting step.** A `WordRule` for the moves `osub` at the object where
`post` ends rewrites the raw word `pre ++ sub ++ post` started at `M` into the raw replacement
words `x` (whose terms correspond to those of the rule) in the same context. -/
theorem _root_.KLRW.WordRule.interp_context {M : KLRWObject P} {pre sub post : List RawGen}
    {opre osub opost : List (StrandGenOp P)} (hpre : toOps? P pre = some opre)
    (hsub : toOps? P sub = some osub) (hpost : toOps? P post = some opost)
    {x : List (S × List RawGen)} {y : List (S × List (StrandGenOp P))}
    (hrule : WordRule θ (strandGenSeqEnd M opost) osub y)
    (h : RawNames P x y) :
    RawElt.interp θ P (x.map fun t => (t.1, ⟨M.toList, pre ++ t.2 ++ post⟩)) =
      (⟨M.toList, pre ++ sub ++ post⟩ : RawWord V numRed).interp θ P := by
  rw [RawElt.interp_map_append_append θ M hpre hpost h, RawWord.interp_mk_toList,
    interpGens_of_toOps?_eq_some θ (toOps?_append_of_eq (toOps?_append_of_eq hpre hsub) hpost),
    hrule.context]

@[deprecated (since := "2026-12-28")]
alias WordRule.interp_context := KLRW.WordRule.interp_context

end Interp

end Straightening

end KLRW

/-! ## Raw elements in the certificate checks -/

namespace KLRW.Certificate

open KLRW.Straightening

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [CommRing S] [Fintype V] {Γ : SimpleGraph V}
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

/-- A raw element whose source state is not the state of an object is zero. -/
lemma interp_eq_zero_of_isFromTo {Y Y' : List (StrandData V numRed)} {φ : RawElt S V numRed}
    (hφ : φ.isFromTo Y Y' = true) (hY : RawState.isValid P Y = false) :
    RawElt.interp θ P φ = 0 := by
  refine RawElt.interp_eq_zero θ fun t ht => ?_
  have h := List.all_eq_true.1 hφ t ht
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact RawWord.interp_of_isValid_eq_false θ (h.1 ▸ hY)

end KLRW.Certificate
