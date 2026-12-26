/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.NormalForm

/-! # Progress of straightening

The steps that the planner `plan` chooses always apply: on a raw word with a target, no step of
its plan fails. So normalization never keeps a term because a step failed, and the words of its
output have no plan: they are in normal form (`exists_eq_normalForm_of_plan_eq_none`).

## Main statements

* `LocalRule.runGens_of_rhs`: the words of the right side of a local rule run from the state
  where the replaced sub-word starts to the state where it ends (for a braid, if it crosses no
  two red strands). This is the run-time check of `applyAt`.
* `applyAt_time_eq_some`, `applyAt_time_ne_none`: a step given by a split `A ++ B ++ C` of the
  word in time order applies when the rule has a right side at the state after `A`.
* `src_target?_of_mem_applySteps`: steps keep the source and the target of a word.
* `applySteps_comms`: the commutations of a braid plan move the crossing `b + 1` down to the
  braid.
* `applySteps_plan_ne_none`: **the steps of a plan apply** to a word with a target.
* `isFromTo_normalize`: normalization keeps the source and the target of the words.
* `plan_eq_none_of_mem_normalize`: **normalization reaches normal forms**: the words of the
  output of normalization of a raw element from `X` to `Y` have no plan.

## Proof

A step applies if its rule has a right side at the state where the sub-word starts and the words
of the right side run to where the sub-word ends. Only crossings of two red strands are an
obstacle (for a bigon and for a braid), and the planner removes them first
(`isRedAt_and_eq_false_of_findRed_eq_none`). The states need not be states of objects: the target
of the word gives the existence of the positions.
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} {numRed : ℕ}

/-! ## Rules applied to words that run -/

section Rules

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

omit [DecidableEq V] in
/-- A braid that crosses no two red strands and whose outer strands are equal ends where it
starts; its strands exist. -/
lemma eq_of_runGens_braid_of_atBraid {st tgt : List (StrandData V numRed)} {k : ℕ}
    {a b c : StrandData V numRed}
    (h : runGens st [.cross (k + 1), .cross k, .cross (k + 1)] = some tgt)
    (hc : isCrossableRaw st [k + 1, k, k + 1] = true) (hb : atBraid st k = some (a, b, c))
    (hca : c = a) : tgt = st ∧ k + 2 < st.length := by
  obtain ⟨he, hl⟩ := getElem?_eq_of_atBraid hb hca
  exact ⟨(runGens_braid h hc).2 he, hl⟩

omit [CommRing S] in
/-- The replacement of a dot after a crossing of two equal black strands, with its correction. -/
lemma runGens_dot_cross_correction {st tgt : List (StrandData V numRed)} {k p q : ℕ} {i : V}
    {c d : S} (hi : sameBlackAt st k = some i) (hq : q = k ∨ q = k + 1)
    (hr : runGens st [.dot p, .cross k] = some tgt) :
    ∀ e ∈ [(c, [RawGen.cross k, .dot q]), (d, [])], runGens st e.2 = some tgt :=
  List.forall_mem_cons.2 ⟨runGens_cross_dot (.inr hq) hr, List.forall_mem_singleton.2
    (congrArg some (eq_of_runGens_dot_cross_of_sameBlackAt hi hr).symm)⟩

omit [DecidableEq V] [CommRing S] in
/-- The replacement of a bigon by a dot on each of its strands. -/
lemma runGens_bigon_dots {st tgt : List (StrandData V numRed)} {k : ℕ} {c d : S}
    (hr : runGens st [.cross k, .cross k] = some tgt) :
    ∀ e ∈ [(c, [RawGen.dot k]), (d, [.dot (k + 1)])], runGens st e.2 = some tgt := by
  obtain ⟨rfl, hk⟩ := eq_of_runGens_bigon hr
  exact List.forall_mem_cons.2 ⟨runGens_replicate_dot (Nat.lt_of_succ_lt hk) 1,
    List.forall_mem_singleton.2 (runGens_replicate_dot hk 1)⟩

omit [DecidableEq V] [CommRing S] in
/-- The replacement of a braid whose outer strands are equal, with corrections `ws` that do not
change the state. -/
lemma runGens_braid_correction {st tgt : List (StrandData V numRed)} {k : ℕ}
    {a b : StrandData V numRed} {c : S} {ws : List (S × List RawGen)}
    (h : runGens st [.cross (k + 1), .cross k, .cross (k + 1)] = some tgt)
    (hc : isCrossableRaw st [k + 1, k, k + 1] = true) (hb : atBraid st k = some (a, b, a))
    (hw : k + 2 < st.length → ∀ e ∈ ws, runGens st e.2 = some st) :
    ∀ e ∈ (c, [RawGen.cross k, .cross (k + 1), .cross k]) :: ws, runGens st e.2 = some tgt := by
  refine List.forall_mem_cons.2 ⟨(runGens_braid h hc).1, ?_⟩
  obtain ⟨rfl, hl⟩ := eq_of_runGens_braid_of_atBraid h hc hb rfl
  exact hw hl

/-- **The run-time check of a rule.** The replacement words of a rule end where its sub-word
ends, provided the sub-word runs and, for a braid, crosses no two red strands. -/
theorem LocalRule.runGens_of_rhs {rule : LocalRule} {st tgt : List (StrandData V numRed)}
    {sub : List RawGen} {rhs : List (S × List RawGen)} (h : rule.rhs θ P st sub = some rhs)
    (hsub : runGens st sub = some tgt)
    (hc : ∀ a k b, sub = [.cross a, .cross k, .cross b] → isCrossableRaw st [a, k, b] = true) :
    ∀ e ∈ rhs, runGens st e.2 = some tgt := by
  revert h hsub hc
  fun_cases LocalRule.rhs θ P rule st sub <;> intro h hsub hc <;>
    simp only [reduceCtorEq, Option.some.injEq] at h <;> subst h
  -- the rules without corrections for dots and distant crossings, in the order of `LocalRule`
  · exact List.forall_mem_nil _
  · exact List.forall_mem_nil _
  · exact List.forall_mem_singleton.2 (runGens_dot_comm hsub)
  · exact List.forall_mem_singleton.2 (runGens_cross_comm ‹_› hsub)
  · exact List.forall_mem_singleton.2 (runGens_cross_dot (.inl rfl) hsub)
  · exact List.forall_mem_singleton.2 (runGens_cross_dot (.inr (.inr rfl)) hsub)
  · exact List.forall_mem_singleton.2 (runGens_cross_dot (.inr (.inl rfl)) hsub)
  -- `dotCrossLeft` and `dotCrossRight`
  · exact runGens_dot_cross_correction ‹_› (.inr rfl) hsub
  · exact runGens_dot_cross_correction ‹_› (.inl rfl) hsub
  -- the bigons
  · obtain ⟨rfl, -⟩ : _ = _ ∧ _ := by assumption
    exact List.forall_mem_singleton.2 (congrArg some (eq_of_runGens_bigon hsub).1.symm)
  · exact List.forall_mem_nil _
  · obtain ⟨rfl, -⟩ : _ = _ ∧ _ := by assumption
    exact runGens_bigon_dots hsub
  · obtain ⟨rfl, hk⟩ := eq_of_runGens_bigon hsub
    exact List.forall_mem_singleton.2 (runGens_replicate_dot hk _)
  · obtain ⟨rfl, hk⟩ := eq_of_runGens_bigon hsub
    exact List.forall_mem_singleton.2 (runGens_replicate_dot (Nat.lt_of_succ_lt hk) _)
  -- the braids
  · obtain ⟨rfl, rfl, -⟩ : _ = _ + 1 ∧ _ = _ + 1 ∧ _ := by assumption
    exact List.forall_mem_singleton.2 (runGens_braid hsub (hc _ _ _ rfl)).1
  · obtain ⟨rfl, rfl, rfl, -⟩ : _ = _ + 1 ∧ _ = _ + 1 ∧ _ = _ ∧ _ := by assumption
    exact runGens_braid_correction hsub (hc _ _ _ rfl) ‹_› fun _ => List.forall_mem_singleton.2 rfl
  · obtain ⟨rfl, rfl, rfl⟩ : _ = _ + 1 ∧ _ = _ + 1 ∧ _ = _ := by assumption
    exact runGens_braid_correction hsub (hc _ _ _ rfl) ‹_› fun hl =>
      List.forall_mem_map.2 fun _ _ => runGens_replicate_dot_append hl _ _

/-- **A rule applied at a time index.** In a word given in time order as `A ++ B ++ C` (`A`
applied first), the rule applied to `B` at the state reached by `A` succeeds if its replacement
words end where `B` does. -/
lemma applyAt_time_eq_some {rule : LocalRule} {src Y : List (StrandData V numRed)}
    {A B C : List RawGen} {rhs : List (S × List RawGen)}
    (hY : runGens src (A ++ B ++ C).reverse = some Y)
    (hrhs : rule.rhs θ P (A.foldl (fun s g => g.apply s) src) B.reverse = some rhs)
    (hrun : ∀ tgt, runGens (A.foldl (fun s g => g.apply s) src) B.reverse = some tgt →
      ∀ e ∈ rhs, runGens (A.foldl (fun s g => g.apply s) src) e.2 = some tgt) :
    applyAt θ P rule ((A ++ B ++ C).length - A.length - B.length) B.length
        ⟨src, (A ++ B ++ C).reverse⟩ =
      some (rhs.map fun e => (e.1, ⟨src, C.reverse ++ e.2 ++ A.reverse⟩)) := by
  obtain ⟨tgt, hA, hB, -⟩ := runGens_reverse_append_append hY
  have hl : (A ++ B ++ C).length - A.length - B.length = C.reverse.length := by simp
  rw [hl, ← List.length_reverse (as := B), List.reverse_append, List.reverse_append,
    ← List.append_assoc]
  exact applyAt_append_append_eq_some θ P hA hB hrhs (hrun tgt hB)

/-- A step at a time index succeeds if its rule applies (and, for a braid, the braid crosses no
two red strands). -/
lemma applyAt_time_ne_none {rule : LocalRule} {src Y : List (StrandData V numRed)}
    {A B C : List RawGen} {pos : ℕ} (hY : runGens src (A ++ B ++ C).reverse = some Y)
    (hpos : pos = (A ++ B ++ C).length - A.length - B.length)
    (hrhs : ∃ rhs : List (S × List RawGen),
      rule.rhs θ P (A.foldl (fun s g => g.apply s) src) B.reverse = some rhs)
    (hc : ∀ a k b, B.reverse = [.cross a, .cross k, .cross b] →
      isCrossableRaw (A.foldl (fun s g => g.apply s) src) [a, k, b] = true) :
    applyAt θ P rule pos B.length ⟨src, (A ++ B ++ C).reverse⟩ ≠ none := by
  obtain ⟨rhs, h⟩ := hrhs
  subst hpos
  rw [applyAt_time_eq_some θ P hY h fun tgt ht => LocalRule.runGens_of_rhs θ P h ht hc]
  simp

/-- A plan with one step succeeds if its step does. -/
lemma applySteps_singleton_ne_none {s : ℕ × ℕ × LocalRule} {t : S × RawWord V numRed}
    (h : applyAt θ P s.2.2 s.1 s.2.1 t.2 ≠ none) : applySteps θ P [s] t ≠ none := by
  simp only [applySteps]
  split <;> simp_all

/-- A plan with one step, given by a split of the word in time order, applies if its rule does (and,
for a braid, if the braid crosses no two red strands). -/
lemma applySteps_singleton_time_ne_none {rule : LocalRule} {src Y : List (StrandData V numRed)}
    {ops A B C : List RawGen} {pos : ℕ} (c : S) (hops : ops = A ++ B ++ C)
    (hY : runGens src ops.reverse = some Y) (hpos : pos = ops.length - A.length - B.length)
    (hrhs : ∃ rhs : List (S × List RawGen),
      rule.rhs θ P (A.foldl (fun s g => g.apply s) src) B.reverse = some rhs)
    (hc : ∀ a k b, B.reverse = [.cross a, .cross k, .cross b] →
      isCrossableRaw (A.foldl (fun s g => g.apply s) src) [a, k, b] = true) :
    applySteps θ P [(pos, B.length, rule)] (c, ⟨src, ops.reverse⟩) ≠ none := by
  subst hops
  exact applySteps_singleton_ne_none θ P (applyAt_time_ne_none θ P hY hpos hrhs hc)

end Rules

/-! ## What the planner finds -/

section Planner

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- The rule chosen for a dot after a crossing applies. -/
lemma exists_rhs_dotBack (st : List (StrandData V numRed)) (k p : ℕ) :
    ∃ rhs, (if p ≠ k ∧ p ≠ k + 1 then LocalRule.crossDotFarComm
      else dotBackRule st k p).rhs θ P st [.dot p, .cross k] = some rhs := by
  by_cases h : p ≠ k ∧ p ≠ k + 1
  · simp [LocalRule.rhs, h]
  simp only [h, ↓reduceIte, dotBackRule]
  by_cases hp : p = k
  · subst hp
    cases hs : sameBlackAt st p <;> simp [LocalRule.rhs, hs]
  · obtain rfl : p = k + 1 := by omega
    cases hs : sameBlackAt st k <;> simp [LocalRule.rhs, hs]

/-- The rule chosen for a bigon applies, unless it crosses two red strands. -/
lemma exists_rhs_bigonRule {st : List (StrandData V numRed)} {k : ℕ} (hk : k + 1 < st.length)
    (hr : (isRedAt st k && isRedAt st (k + 1)) = false) :
    ∃ rhs, (bigonRule (Γ := Γ) st k).rhs θ P st [.cross k, .cross k] = some rhs := by
  obtain ⟨x, hx⟩ : ∃ x, st[k]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨y, hy⟩ : ∃ y, st[k + 1]? = some y := ⟨_, List.getElem?_eq_getElem hk⟩
  have hc : atCross st k = some (x, y) := by simp [atCross, hx, hy]
  cases x <;> cases y <;> simp only [isRedAt, hx, hy] at hr <;>
    simp only [bigonRule, LocalRule.rhs, hc, sameBlackAt] <;> (try split_ifs) <;> simp_all

/-- The rule chosen for a braid applies. -/
lemma exists_rhs_braidRule (st : List (StrandData V numRed)) (k : ℕ) :
    ∃ rhs, (braidRule (Γ := Γ) st k).rhs θ P st [.cross (k + 1), .cross k, .cross (k + 1)] =
      some rhs := by
  rcases hb : atBraid st k with _ | ⟨x, y, z⟩
  · simp [braidRule, LocalRule.rhs, braidHasCorrection, hb]
  cases x <;> cases y <;> cases z <;>
    simp only [braidRule, LocalRule.rhs, braidHasCorrection, hb] <;> (try split_ifs) <;>
    simp_all <;> grind

end Planner

/-! ## Steps -/

section Steps

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- **`applySteps` preserves the source and the target.** -/
lemma src_target?_of_mem_applySteps : ∀ {steps : List (ℕ × ℕ × LocalRule)}
    {t : S × RawWord V numRed} {x : RawElt S V numRed}, applySteps θ P steps t = some x →
    ∀ u ∈ x, u.2.src = t.2.src ∧ u.2.target? = t.2.target?
  | [], t, x, h => by
    cases h
    simp
  | s :: steps, t, x, h => by
    simp only [applySteps] at h
    split at h
    · simp at h
    · cases h
      simp
    · rename_i u corr hs
      have hu := src_target?_of_mem_applyAt θ P hs
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · rw [← (hu u List.mem_cons_self).1, ← (hu u List.mem_cons_self).2]
        exact src_target?_of_mem_applySteps hy v hv
      · obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hv
        exact hu v' (List.mem_cons_of_mem _ hv')

/-- A commutation of distant crossings at a time index. -/
lemma applyAt_crossCrossComm_time {src Y : List (StrandData V numRed)} {F C : List RawGen}
    {d a : ℕ} (hda : d + 1 < a)
    (hY : runGens src (F ++ [RawGen.cross d, .cross a] ++ C).reverse = some Y) :
    applyAt θ P .crossCrossComm ((F ++ [RawGen.cross d, .cross a] ++ C).length - F.length - 2) 2
      ⟨src, (F ++ [RawGen.cross d, .cross a] ++ C).reverse⟩ =
      some [((1 : S), ⟨src, (F ++ [RawGen.cross a, .cross d] ++ C).reverse⟩)] := by
  have h : LocalRule.crossCrossComm.rhs θ P (F.foldl (fun s g => g.apply s) src)
      [RawGen.cross d, .cross a].reverse = some [(1, [.cross d, .cross a])] := by
    simp [LocalRule.rhs, hda]
  refine (applyAt_time_eq_some θ P (B := [RawGen.cross d, .cross a]) hY h
    fun tgt ht => LocalRule.runGens_of_rhs θ P h ht (by simp)).trans ?_
  simp

/-- A step that replaces the main term by a single word with coefficient `1`. -/
lemma applySteps_cons_of_applyAt_eq {s : ℕ × ℕ × LocalRule} {steps : List (ℕ × ℕ × LocalRule)}
    {t : S × RawWord V numRed} {w : RawWord V numRed}
    (h : applyAt θ P s.2.2 s.1 s.2.1 t.2 = some [(1, w)]) :
    applySteps θ P (s :: steps) t = applySteps θ P steps (t.1, w) := by
  simp [applySteps, h, RawElt.smul]

omit [DecidableEq V] in
/-- The positions of the commutations of `applySteps_comms`, split off the first one. -/
lemma map_range_comms_append_singleton (E C : List RawGen) (D : List ℕ) (d a : ℕ) :
    (List.range (D ++ [d]).length).map (fun q =>
      ((E ++ (D ++ [d]).map RawGen.cross ++ .cross a :: C).length -
        (E.length + (D ++ [d]).length - 1 - q) - 2, 2, LocalRule.crossCrossComm)) =
      ((E ++ D.map RawGen.cross ++ [RawGen.cross d, .cross a] ++ C).length -
        (E ++ D.map RawGen.cross).length - 2, 2, LocalRule.crossCrossComm) ::
      (List.range D.length).map (fun q =>
        ((E ++ D.map RawGen.cross ++ .cross a :: .cross d :: C).length -
          (E.length + D.length - 1 - q) - 2, 2, LocalRule.crossCrossComm)) := by
  simp only [List.length_append, List.length_singleton, List.range_succ_eq_map,
    List.map_cons, List.map_map]
  congr 1
  · simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
      Prod.mk.injEq, and_true]
    omega
  · refine List.map_congr_left fun q hq => ?_
    simp only [List.mem_range] at hq
    simp only [Function.comp_apply, List.length_append, List.length_map, List.length_cons,
      List.length_nil, Prod.mk.injEq, and_true]
    omega

/-- **The commutations of a braid plan.** Commuting the crossing `a` to the left past crossings
`D` below `a - 1`, one at a time from the right (in time order), moves it in front of `D`; the
word keeps its target. -/
lemma applySteps_comms {src Y : List (StrandData V numRed)} {a : ℕ} (c : S)
    (steps : List (ℕ × ℕ × LocalRule)) (E : List RawGen) :
    ∀ (D : List ℕ) (C : List RawGen), (∀ d ∈ D, d + 1 < a) →
    runGens src (E ++ D.map RawGen.cross ++ .cross a :: C).reverse = some Y →
    applySteps θ P ((List.range D.length).map (fun q =>
        ((E ++ D.map RawGen.cross ++ .cross a :: C).length - (E.length + D.length - 1 - q) - 2, 2,
          LocalRule.crossCrossComm)) ++ steps)
        (c, ⟨src, (E ++ D.map RawGen.cross ++ .cross a :: C).reverse⟩) =
      applySteps θ P steps (c, ⟨src, (E ++ .cross a :: D.map RawGen.cross ++ C).reverse⟩) ∧
    runGens src (E ++ .cross a :: D.map RawGen.cross ++ C).reverse = some Y := by
  intro D
  induction D using List.reverseRecOn with
  | nil => simp
  | append_singleton D d ih =>
    intro C hD hY
    have hw : E ++ (D ++ [d]).map RawGen.cross ++ .cross a :: C =
        (E ++ D.map RawGen.cross) ++ [.cross d, .cross a] ++ C := by simp
    have hd : d + 1 < a := hD d (by simp)
    have hcomm := applyAt_crossCrossComm_time θ P (src := src) (C := C) hd (hw ▸ hY)
    have hw' : E ++ D.map RawGen.cross ++ [RawGen.cross a, .cross d] ++ C =
        E ++ D.map RawGen.cross ++ RawGen.cross a :: .cross d :: C := by simp
    have hY' := (src_target?_of_mem_applyAt θ P hcomm _ List.mem_cons_self).2
    rw [RawWord.target?, RawWord.target?, ← hw, hY, hw'] at hY'
    obtain ⟨ih₁, ih₂⟩ := ih (.cross d :: C) (fun d' hd' => hD d' (by simp [hd'])) hY'
    refine ⟨?_, by simpa using ih₂⟩
    rw [map_range_comms_append_singleton, List.cons_append, hw,
      applySteps_cons_of_applyAt_eq θ P hcomm, hw', ih₁]
    simp

end Steps

/-! ## The steps of a plan apply -/

section Plan

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

omit [DecidableEq V] in
/-- The braid of a braid pattern crosses no two red strands, if `findRed` finds no pattern. -/
lemma isCrossableRaw_braid_of_findRed_eq_none {src : List (StrandData V numRed)}
    {pre rest : List RawGen} {b : ℕ} {D : List ℕ} (hD : ∀ d ∈ D, d < b)
    (hfr : findRed src.length (redPositions 0 src) 0 (pre ++ [RawGen.cross (b + 1), .cross b] ++
      D.map RawGen.cross ++ .cross (b + 1) :: rest) = none) :
    isCrossableRaw (pre.foldl (fun s g => g.apply s) src) [b + 1, b, b + 1] = true := by
  have hr := mem_redPositions_iff src
  have h₁ := isRedAt_and_eq_false_of_findRed_eq_none pre hr (by simpa using hfr)
  have h₂ := isRedAt_and_eq_false_of_findRed_eq_none (pre ++ [.cross (b + 1)]) hr
    (by simpa using hfr)
  have h₃ := isRedAt_and_eq_false_of_findRed_eq_none
    (pre ++ [.cross (b + 1), .cross b] ++ D.map RawGen.cross) hr hfr
  rw [List.foldl_append, isRedAt_foldl_map_cross D _ (fun d hd => by have := hD d hd; omega),
    isRedAt_foldl_map_cross D _ (fun d hd => by have := hD d hd; omega)] at h₃
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at h₂ h₃
  simp [isCrossableRaw, endState, h₁, h₂, h₃]

/-- **A braid plan applies.** The commutations that move the last crossing `b + 1` of a braid
pattern `(b+1) b D (b+1)` down to `b`, and then the braid move. -/
lemma applySteps_braid_ne_none {src Y : List (StrandData V numRed)} {pre rest : List RawGen}
    {b : ℕ} {D : List ℕ} (c : S) (hD : ∀ d ∈ D, d < b)
    (hY : runGens src (pre ++ [RawGen.cross (b + 1), .cross b] ++ D.map RawGen.cross ++
      .cross (b + 1) :: rest).reverse = some Y)
    (hfr : findRed src.length (redPositions 0 src) 0 (pre ++ [RawGen.cross (b + 1), .cross b] ++
      D.map RawGen.cross ++ .cross (b + 1) :: rest) = none) :
    applySteps θ P ((List.range D.length).map (fun q =>
        ((pre ++ [RawGen.cross (b + 1), .cross b] ++ D.map RawGen.cross ++
          .cross (b + 1) :: rest).length -
          ((pre ++ [RawGen.cross (b + 1), .cross b]).length + D.length - 1 - q) - 2, 2,
          LocalRule.crossCrossComm)) ++
        [((pre ++ [RawGen.cross (b + 1), .cross b] ++ D.map RawGen.cross ++
          .cross (b + 1) :: rest).length - pre.length - 3, 3,
          braidRule (Γ := Γ) (pre.foldl (fun s g => g.apply s) src) b)])
      (c, ⟨src, (pre ++ [RawGen.cross (b + 1), .cross b] ++ D.map RawGen.cross ++
        .cross (b + 1) :: rest).reverse⟩) ≠ none := by
  obtain ⟨h₁, h₂⟩ := applySteps_comms θ P c _ (pre ++ [RawGen.cross (b + 1), .cross b]) D rest
    (fun d hd => by have := hD d hd; omega) hY
  rw [h₁]
  refine applySteps_singleton_time_ne_none θ P (A := pre) (C := D.map RawGen.cross ++ rest)
    (B := [.cross (b + 1), .cross b, .cross (b + 1)]) c (by simp) h₂ (by simp)
    (exists_rhs_braidRule θ P _ b) fun a k b' h => ?_
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.cons.injEq, RawGen.cross.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact isCrossableRaw_braid_of_findRed_eq_none hD hfr

/-- **The plans of `findCross` apply**, to a word with a target in which `findRed` finds no
pattern. -/
lemma applySteps_findCross_ne_none {src Y : List (StrandData V numRed)} {ops : List RawGen}
    (c : S) (hY : runGens src ops.reverse = some Y)
    (hfr : findRed src.length (redPositions 0 src) 0 ops = none) {cs : List (ℕ × ℕ × LocalRule)}
    (hcs : findCross (Γ := Γ) (fun j => (ops.take j).foldl (fun s g => g.apply s) src) 0 ops =
      some cs) :
    applySteps θ P (cs.map fun s => (ops.length - s.1 - s.2.1, s.2.1, s.2.2))
      (c, ⟨src, ops.reverse⟩) ≠ none := by
  obtain ⟨pre, ⟨a, rest, rfl, rfl⟩ | ⟨a, b, rest, hab, rfl, rfl⟩ | ⟨b, D, rest, hD, rfl, rfl⟩⟩ :=
    findCross_eq_some_spec hcs
  · have hr := isRedAt_and_eq_false_of_findRed_eq_none pre (mem_redPositions_iff src) hfr
    have hops : pre ++ RawGen.cross a :: .cross a :: rest =
        pre ++ [.cross a, .cross a] ++ rest := by simp
    obtain ⟨tgt, -, ht, -⟩ := runGens_reverse_append_append (hops ▸ hY)
    exact applySteps_singleton_time_ne_none θ P (B := [.cross a, .cross a]) c hops hY (by simp)
      (by simpa using exists_rhs_bigonRule θ P (eq_of_runGens_bigon ht).2 hr) (by simp)
  · exact applySteps_singleton_time_ne_none θ P (A := pre) (B := [.cross a, .cross b]) (C := rest) c
      (by simp) hY (by simp) (by simp [LocalRule.rhs, hab]) (by simp)
  rw [show pre ++ RawGen.cross (b + 1) :: .cross b :: (D.map RawGen.cross ++ .cross (b + 1) ::
    rest) = pre ++ [RawGen.cross (b + 1), .cross b] ++ D.map RawGen.cross ++
      .cross (b + 1) :: rest by simp] at hY hfr ⊢
  convert applySteps_braid_ne_none θ P c hD hY hfr using 3
  all_goals simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
    List.length_cons, List.length_map, Prod.mk.eta, zero_add, List.take_left', List.map_append,
    List.map_map, List.map_cons, add_tsub_cancel_left, Nat.reduceSubDiff, Nat.add_succ_sub_one,
    List.map_nil, List.length_nil, Nat.reduceAdd, Nat.succ_add_sub_one,
    List.append_cancel_right_eq, List.map_inj_left, List.mem_range, Function.comp_apply,
    Prod.mk.injEq, and_true]
  intro q _
  omega

/-- The step for a red pattern found by `findRed` applies. -/
lemma applySteps_findRed_ne_none {src Y : List (StrandData V numRed)} {ops : List RawGen}
    (c : S) (hY : runGens src ops.reverse = some Y) {j : ℕ} {r : LocalRule}
    (hf : findRed src.length (redPositions 0 src) 0 ops = some (j, r)) :
    applySteps θ P [(ops.length - j - 1, 1, r)] (c, ⟨src, ops.reverse⟩) ≠ none := by
  obtain ⟨pre, g, rest, rfl, rfl, hg⟩ := findRed_eq_some_spec θ P ops (mem_redPositions_iff src) hf
  exact applySteps_singleton_time_ne_none θ P (A := pre) (B := [g]) (C := rest) c (by simp) hY
    (by simp) ⟨_, hg⟩ (by simp)

/-- The step for a dot after a crossing found by `findDotBack` applies. -/
lemma applySteps_findDotBack_ne_none {src Y : List (StrandData V numRed)} {ops : List RawGen}
    (c : S) (hY : runGens src ops.reverse = some Y) {j : ℕ} {r : LocalRule}
    (hf : findDotBack (fun j => (ops.take j).foldl (fun s g => g.apply s) src) 0 ops =
      some (j, r)) :
    applySteps θ P [(ops.length - j - 2, 2, r)] (c, ⟨src, ops.reverse⟩) ≠ none := by
  obtain ⟨pre, k, p, rest, rfl, rfl, rfl⟩ := findDotBack_eq_some_spec hf
  exact applySteps_singleton_time_ne_none θ P (A := pre) (B := [.cross k, .dot p]) (C := rest) c
    (by simp) hY (by simp) (by simpa using exists_rhs_dotBack θ P _ k p) (by simp)

/-- The commutation of two dots found by `findDotDot` applies. -/
lemma applySteps_findDotDot_ne_none {src Y : List (StrandData V numRed)} {ops : List RawGen}
    (c : S) (hY : runGens src ops.reverse = some Y) {i : ℕ} (hf : findDotDot 0 ops = some i) :
    applySteps θ P [(ops.length - i - 2, 2, .dotDotComm)] (c, ⟨src, ops.reverse⟩) ≠ none := by
  obtain ⟨pre, a, b, rest, rfl, rfl⟩ := exists_eq_append_of_findDotDot_eq_some hf
  exact applySteps_singleton_time_ne_none θ P (B := [.dot a, .dot b]) c rfl hY rfl
    (by simp [LocalRule.rhs]) (by simp)

/-- **The steps of a plan apply.** The steps that `plan` finds for a word with a target all
succeed. -/
theorem applySteps_plan_ne_none {t : S × RawWord V numRed} {Y : List (StrandData V numRed)}
    (hY : t.2.target? = some Y) {steps : List (ℕ × ℕ × LocalRule)}
    (hp : plan (Γ := Γ) t.2 = some steps) : applySteps θ P steps t ≠ none := by
  obtain ⟨c, src, gens⟩ := t
  obtain ⟨ops, rfl⟩ : ∃ ops, gens = ops.reverse := ⟨gens.reverse, by simp⟩
  simp only [RawWord.target?] at hY
  simp only [plan, List.reverse_reverse] at hp
  split at hp
  next hf =>
    cases Option.some.inj hp
    exact applySteps_findRed_ne_none θ P c hY hf
  rename_i hfr
  split at hp
  next hf =>
    cases Option.some.inj hp
    exact applySteps_findDotBack_ne_none θ P c hY hf
  split at hp
  next hf =>
    cases Option.some.inj hp
    exact applySteps_findDotDot_ne_none θ P c hY hf
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.1 hp
  exact applySteps_findCross_ne_none θ P c hY hfr hcs

end Plan

/-! ## The output of normalization is in normal form -/

section Output

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S] [DecidableEq S] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- **Normalization preserves the source and the target.** If all words of the work list and of
the collected terms go from `X` to `Y`, so do the words of the output of the loop. -/
theorem isFromTo_normalizeLoop {X Y : List (StrandData V numRed)} (work done : RawElt S V numRed)
    (hw : RawElt.isFromTo X Y work = true) (hd : RawElt.isFromTo X Y done = true) :
    RawElt.isFromTo X Y (normalizeLoop θ P work done) = true := by
  simp only [RawElt.isFromTo, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw hd ⊢
  fun_induction normalizeLoop θ P work done with
  | case1 => exact hd
  | case2 _ _ _ _ ih => exact ih (fun u hu => hw u (List.mem_cons_of_mem _ hu)) hd
  | case3 _ t _ _ _ ih | case5 _ t _ _ _ _ _ ih =>
    refine ih (fun u hu => hw u (List.mem_cons_of_mem _ hu)) fun u hu => ?_
    rcases mem_addTerm hu with hu | hu
    · exact hd u hu
    · rw [hu]
      exact hw t List.mem_cons_self
  | case4 _ t _ _ _ _ _ hs ih =>
    refine ih (fun u hu => ?_) hd
    rcases List.mem_append.1 hu with hu | hu
    · rw [(src_target?_of_mem_applySteps θ P hs u hu).1,
        (src_target?_of_mem_applySteps θ P hs u hu).2]
      exact hw t List.mem_cons_self
    · exact hw u (List.mem_cons_of_mem _ hu)

/-- **Normalization preserves the source and the target.** -/
theorem isFromTo_normalize {X Y : List (StrandData V numRed)} {x : RawElt S V numRed}
    (hx : RawElt.isFromTo X Y x = true) : RawElt.isFromTo X Y (normalize θ P x) = true :=
  isFromTo_normalizeLoop θ P x [] hx rfl

/-- **Normalization reaches normal forms.** If all words of `x` go from `X` to `Y`, then the
planner has nothing left to do on the words of `normalize θ P x`. -/
theorem plan_eq_none_of_mem_normalize {X Y : List (StrandData V numRed)} {x : RawElt S V numRed}
    (hx : RawElt.isFromTo X Y x = true) {t : S × RawWord V numRed}
    (ht : t ∈ normalize θ P x) : plan (Γ := Γ) t.2 = none := by
  rcases (normalize_spec θ P x).2 t ht with h | ⟨c, steps, hp, hf⟩
  · exact h
  · have hY := (RawElt.src_target?_of_mem (isFromTo_normalize θ P hx) ht).2
    exact absurd hf (applySteps_plan_ne_none θ P (t := (c, t.2)) hY hp)

end Output

end KLRW.Straightening
