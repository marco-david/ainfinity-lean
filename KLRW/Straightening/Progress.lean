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
* `findRed_eq_some_spec`, `findDotBack_eq_some_spec`, `findCross_eq_some_spec`: the patterns
  that the planner finds, as splits of the word in time order.
* `src_target?_of_mem_applySteps`: steps keep the source and the target of a word.
* `applySteps_comms`: the commutations of a braid plan move the crossing `b + 1` down to the
  braid.
* `applySteps_plan_ne_none`: **the steps of a plan apply** to a word with a target.
* `isFromTo_normalize`: normalization keeps the source and the target of the words.
* `plan_eq_none_of_mem_normalize`: **normalization reaches normal forms**: the words of the
  output of normalization of a raw element from `X` to `Y` have no plan.

## Proof

A step applies if its rule has a right side at the state where the sub-word starts, and every
word of the right side runs to where the sub-word ends. The rules for red strands, for dots
and the commutations always have a right side. A bigon has one unless it crosses two red
strands, and a braid always has one. The words of the right side run by the relations of the
states (`runGens_braid` for the braids), provided a braid crosses no two red strands. Since the
planner looks for crossings of two red strands first (`findRed`), a bigon or a braid that the
planner finds crosses no two red strands (`isRedAt_and_eq_false_of_findRed_eq_none`). For the
last crossing `b + 1` of a braid pattern, which is moved past crossings below `b` first, the
colors at `b + 1` and `b + 2` do not change on the way (`isRedAt_foldl_map_cross`). Only the
existence of the positions is needed, which the target of the word gives; the states need not
be states of objects.
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} {numRed : ℕ}

/-! ## Running generators -/

section Run

lemma runGens_cons (src : List (StrandData V numRed)) (g : RawGen) (gs : List RawGen) :
    runGens src (g :: gs) =
      (runGens src gs).bind fun st => if g.inRange st then some (g.apply st) else none := by
  simp only [runGens]
  cases runGens src gs <;> rfl

@[simp] lemma runGens_nil (src : List (StrandData V numRed)) : runGens src [] = some src :=
  rfl

lemma runGens_cons_eq_some_iff {src tgt : List (StrandData V numRed)} {g : RawGen}
    {gs : List RawGen} :
    runGens src (g :: gs) = some tgt ↔
      ∃ st, runGens src gs = some st ∧ g.inRange st = true ∧ g.apply st = tgt := by
  rw [runGens_cons, Option.bind_eq_some_iff]
  simp

lemma runGens_append (src : List (StrandData V numRed)) (l₁ l₂ : List RawGen) :
    runGens src (l₁ ++ l₂) = (runGens src l₂).bind fun st => runGens st l₁ := by
  induction l₁ with
  | nil => simp [runGens]
  | cons g l₁ ih => simp [runGens_cons, ih, Option.bind_assoc]

/-- The state reached by generators in time order (the head applied first), as computed by the
planner. -/
lemma foldl_eq_endState_reverse (src : List (StrandData V numRed)) (ops : List RawGen) :
    ops.foldl (fun s g => g.apply s) src = endState src ops.reverse := by
  simp [endState, List.foldr_reverse]

lemma runGens_eq_some_endState {src st : List (StrandData V numRed)} {gens : List RawGen}
    (h : runGens src gens = some st) : runGens src gens = some (endState src gens) := by
  rw [h, (endState_eq_of_runGens_eq_some h).1]

/-- A word that runs, split in time order into three parts: each part runs from where the
previous one ends. -/
lemma runGens_reverse_append_append {src Y : List (StrandData V numRed)} {A B C : List RawGen}
    (h : runGens src (A ++ B ++ C).reverse = some Y) :
    ∃ tgt, runGens src A.reverse = some (A.foldl (fun s g => g.apply s) src) ∧
      runGens (A.foldl (fun s g => g.apply s) src) B.reverse = some tgt ∧
      runGens tgt C.reverse = some Y := by
  simp only [List.reverse_append, runGens_append, Option.bind_eq_some_iff] at h
  obtain ⟨t, ⟨s, hs, ht⟩, hY⟩ := h
  rw [foldl_eq_endState_reverse, (endState_eq_of_runGens_eq_some hs).1]
  exact ⟨t, hs, ht, hY⟩

end Run

/-! ## Crossings -/

section Cross

lemma swapAdj_comm {α : Type*} : ∀ {k l : ℕ} (st : List α), k + 1 < l →
    swapAdj k (swapAdj l st) = swapAdj l (swapAdj k st)
  | 0, l + 2, a :: b :: st, _ => by simp [swapAdj]
  | 0, _, [], _ => by simp [swapAdj_nil]
  | 0, _ + 2, [_], _ => rfl
  | k + 1, l + 1, a :: st, h => by
    simp only [swapAdj, swapAdj_comm st (by omega : k + 1 < l)]
  | _ + 1, _ + 1, [], _ => rfl

/-- A crossing `k` does not move the strands before the position `k`. -/
lemma RawGen.getElem?_apply_cross_of_lt_left {k p : ℕ} (st : List (StrandData V numRed))
    (h : p < k) : ((RawGen.cross k).apply st)[p]? = st[p]? := by
  simp only [RawGen.apply]
  split_ifs
  · rfl
  by_cases hk : k + 1 < st.length
  · rw [getElem?_swapAdj k st p hk]
    split_ifs <;> first | omega | rfl
  · rw [swapAdj_of_length_le (by omega)]

/-- Crossings at distant positions commute. -/
lemma RawGen.apply_cross_comm {k l : ℕ} (h : k + 1 < l) (st : List (StrandData V numRed)) :
    (RawGen.cross l).apply ((RawGen.cross k).apply st) =
      (RawGen.cross k).apply ((RawGen.cross l).apply st) := by
  have h₁ : ∀ p, k + 1 < p → isRedAt ((RawGen.cross k).apply st) p = isRedAt st p := fun p hp => by
    simp only [isRedAt, RawGen.getElem?_apply_cross_of_lt st hp]
  have h₂ : ∀ p, p < l → isRedAt ((RawGen.cross l).apply st) p = isRedAt st p := fun p hp => by
    simp only [isRedAt, RawGen.getElem?_apply_cross_of_lt_left st hp]
  rw [RawGen.apply.eq_2 _ l, RawGen.apply.eq_2 ((RawGen.cross l).apply st) k, h₁ l h,
    h₁ (l + 1) (by omega), h₂ k (by omega), h₂ (k + 1) h]
  simp only [RawGen.apply]
  split_ifs <;> first | rfl | exact (swapAdj_comm st h).symm

lemma swapAdj_append_length_add {α : Type*} (L R : List α) (i : ℕ) :
    swapAdj (L.length + i) (L ++ R) = L ++ swapAdj i R := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, Nat.add_right_comm, List.cons_append, swapAdj, ih, List.cons_append]

lemma swapAdj_append_length {α : Type*} (L R : List α) :
    swapAdj L.length (L ++ R) = L ++ swapAdj 0 R :=
  swapAdj_append_length_add L R 0

lemma isRedAt_append_length_add (L R : List (StrandData V numRed)) (i : ℕ) :
    isRedAt (L ++ R) (L.length + i) = isRedAt R i := by
  simp [isRedAt, List.getElem?_append_right]

lemma isRedAt_append_length (L R : List (StrandData V numRed)) :
    isRedAt (L ++ R) L.length = isRedAt R 0 :=
  isRedAt_append_length_add L R 0

/-- A state with the position `k + 2` is `L ++ x :: y :: z :: R` with `L` of length `k`. -/
lemma exists_eq_append_cons_cons_cons {st : List (StrandData V numRed)} {k : ℕ}
    (h : k + 2 < st.length) : ∃ L x y z R, st = L ++ x :: y :: z :: R ∧ L.length = k := by
  obtain ⟨x, y, z, R, hR⟩ : ∃ x y z R, st.drop k = x :: y :: z :: R := by
    match hd : st.drop k with
    | x :: y :: z :: R => exact ⟨x, y, z, R, rfl⟩
    | [] | [_] | [_, _] => have := congrArg List.length hd; simp at this; omega
  exact ⟨st.take k, x, y, z, R, by rw [← hR, List.take_append_drop], by simp; omega⟩

lemma isRedAt_cons_succ (x : StrandData V numRed) (R : List (StrandData V numRed)) (i : ℕ) :
    isRedAt (x :: R) (i + 1) = isRedAt R i :=
  rfl

lemma isRedAt_cons_one (x : StrandData V numRed) (R : List (StrandData V numRed)) :
    isRedAt (x :: R) 1 = isRedAt R 0 :=
  rfl

lemma isRedAt_cons_two (x y : StrandData V numRed) (R : List (StrandData V numRed)) :
    isRedAt (x :: y :: R) 2 = isRedAt R 0 :=
  rfl

lemma swapAdj_zero {α : Type*} (a b : α) (l : List α) : swapAdj 0 (a :: b :: l) = b :: a :: l :=
  rfl

lemma swapAdj_one {α : Type*} (a : α) (l : List α) : swapAdj 1 (a :: l) = a :: swapAdj 0 l :=
  rfl

@[simp] lemma isRedAt_red_cons_zero (m : Fin numRed) (R : List (StrandData V numRed)) :
    isRedAt (.red m :: R) 0 = true :=
  rfl

@[simp] lemma isRedAt_black_cons_zero (i : V) (R : List (StrandData V numRed)) :
    isRedAt (.black i :: R) 0 = false :=
  rfl

/-- The positions of a braid that runs exist. -/
lemma add_two_lt_length_of_runGens_braid {st tgt : List (StrandData V numRed)} {k : ℕ}
    (h : runGens st [.cross (k + 1), .cross k, .cross (k + 1)] = some tgt) :
    k + 2 < st.length := by
  simp only [runGens] at h
  split_ifs at h with h₁
  simp_all [RawGen.inRange]

/-- **The braid move on states.** A braid that crosses no two red strands ends where the other
side of the braid relation ends; if its outer strands are equal, it ends where it starts. -/
lemma runGens_braid {st tgt : List (StrandData V numRed)} {k : ℕ}
    (h : runGens st [.cross (k + 1), .cross k, .cross (k + 1)] = some tgt)
    (hc : isCrossableRaw st [k + 1, k, k + 1] = true) :
    runGens st [.cross k, .cross (k + 1), .cross k] = some tgt ∧
      (st[k]? = st[k + 2]? → tgt = st) := by
  have hlen := add_two_lt_length_of_runGens_braid h
  obtain ⟨L, x, y, z, R, rfl, rfl⟩ := exists_eq_append_cons_cons_cons hlen
  simp only [List.length_append, List.length_cons] at hlen
  have h₁ : L.length + 1 < L.length + (R.length + 1 + 1 + 1) := by omega
  have h₂ : L.length + 1 + 1 < L.length + (R.length + 1 + 1 + 1) := by omega
  cases x <;> cases y <;> cases z <;>
    simp [runGens, RawGen.inRange, RawGen.apply, isCrossableRaw, endState, Nat.add_assoc,
      swapAdj_append_length_add, swapAdj_append_length, isRedAt_append_length_add,
      isRedAt_append_length, isRedAt_cons_one, isRedAt_cons_two, swapAdj_one, swapAdj_zero, h₁,
      h₂] at h hc ⊢
  all_goals subst h; first | rfl | exact ⟨rfl, by rintro rfl; rfl⟩

lemma RawGen.apply_cross_comm_of_or {k l : ℕ} (h : k + 1 < l ∨ l + 1 < k)
    (st : List (StrandData V numRed)) :
    (RawGen.cross l).apply ((RawGen.cross k).apply st) =
      (RawGen.cross k).apply ((RawGen.cross l).apply st) :=
  h.elim (fun h => RawGen.apply_cross_comm h st) fun h => (RawGen.apply_cross_comm h st).symm

/-- Crossings at positions below `p - 1` do not change the colour at `p`. -/
lemma isRedAt_foldl_map_cross {p : ℕ} : ∀ (D : List ℕ) (st : List (StrandData V numRed)),
    (∀ d ∈ D, d + 1 < p) →
    isRedAt ((D.map RawGen.cross).foldl (fun s g => g.apply s) st) p = isRedAt st p
  | [], _, _ => rfl
  | d :: D, st, h => by
    rw [List.map_cons, List.foldl_cons,
      isRedAt_foldl_map_cross D _ fun d' hd' => h d' (List.mem_cons_of_mem d hd')]
    simp only [isRedAt, RawGen.getElem?_apply_cross_of_lt st (h d List.mem_cons_self)]

end Cross

/-! ## Rules applied to words that run -/

section Rules

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

lemma getElem?_of_sameBlackAt {st : List (StrandData V numRed)} {k : ℕ} {i : V}
    (h : sameBlackAt st k = some i) : st[k]? = some (.black i) ∧ st[k + 1]? = some (.black i) := by
  rcases h₁ : st[k]? with _ | ⟨a | m⟩ <;> rcases h₂ : st[k + 1]? with _ | ⟨b | m'⟩ <;>
    simp_all [sameBlackAt, atCross]

/-- A crossing of two equal black strands does not change the state. -/
lemma apply_cross_of_sameBlackAt {st : List (StrandData V numRed)} {k : ℕ} {i : V}
    (h : sameBlackAt st k = some i) : (RawGen.cross k).apply st = st := by
  obtain ⟨h₁, h₂⟩ := getElem?_of_sameBlackAt h
  have hk : k + 1 < st.length := (List.getElem?_eq_some_iff.1 h₂).1
  simp only [RawGen.apply, isRedAt, h₁, h₂, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine List.ext_getElem? fun p => ?_
  rw [getElem?_swapAdj k st p hk]
  split_ifs with hp hp' <;> simp_all

omit [DecidableEq V] in
@[simp] lemma RawGen.apply_dot (p : ℕ) (st : List (StrandData V numRed)) :
    (RawGen.dot p).apply st = st :=
  rfl

omit [DecidableEq V] in
/-- A braid whose outer strands are equal. -/
lemma getElem?_eq_of_atBraid {st : List (StrandData V numRed)} {k : ℕ}
    {a b c : StrandData V numRed} (h : atBraid st k = some (a, b, c)) (hc : c = a) :
    st[k]? = st[k + 2]? ∧ k + 2 < st.length := by
  subst hc
  unfold atBraid at h
  split at h
  · rename_i a' b' c' h₁ h₂ h₃
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨h₁.trans h₃.symm, (List.getElem?_eq_some_iff.1 h₃).1⟩
  · simp at h

omit [DecidableEq V] in
lemma runGens_map_dot {st : List (StrandData V numRed)} {ds : List ℕ}
    (h : ∀ p ∈ ds, p < st.length) : runGens st (ds.map .dot) = some st := by
  induction ds with
  | nil => rfl
  | cons p ds ih =>
    simp only [List.map_cons, runGens, ih fun q hq => h q (by simp [hq])]
    simp [RawGen.inRange, RawGen.apply, h p (by simp)]

omit [DecidableEq V] in
lemma runGens_replicate_dot {st : List (StrandData V numRed)} {p : ℕ} (h : p < st.length)
    (n : ℕ) : runGens st (List.replicate n (.dot p)) = some st := by
  rw [← List.map_replicate]
  exact runGens_map_dot fun q hq => (List.eq_of_mem_replicate hq) ▸ h

omit [DecidableEq V] in
/-- A braid that crosses no two red strands and whose outer strands are equal ends where it
starts. -/
lemma eq_of_runGens_braid_of_atBraid {st tgt : List (StrandData V numRed)} {k : ℕ}
    {a b c : StrandData V numRed}
    (h : runGens st [.cross (k + 1), .cross k, .cross (k + 1)] = some tgt)
    (hc : isCrossableRaw st [k + 1, k, k + 1] = true) (hb : atBraid st k = some (a, b, c))
    (hca : c = a) : tgt = st ∧ k + 2 < st.length := by
  obtain ⟨he, hl⟩ := getElem?_eq_of_atBraid hb hca
  exact ⟨(runGens_braid h hc).2 he, hl⟩

/-- **The run-time check of a rule.** The replacement words of a rule end where its sub-word
ends, provided the sub-word runs and, for a braid, crosses no two red strands. -/
theorem LocalRule.runGens_of_rhs {rule : LocalRule} {st tgt : List (StrandData V numRed)}
    {sub : List RawGen} {rhs : List (S × List RawGen)} (h : rule.rhs θ P st sub = some rhs)
    (hsub : runGens st sub = some tgt)
    (hc : ∀ a k b, sub = [.cross a, .cross k, .cross b] → isCrossableRaw st [a, k, b] = true) :
    ∀ e ∈ rhs, runGens st e.2 = some tgt := by
  cases rule <;> unfold LocalRule.rhs at h <;> split at h
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals try simp only [Option.some.injEq] at h
  all_goals
    subst h
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at he
  all_goals rcases he with rfl | ⟨a, -, rfl⟩
  all_goals first
    | obtain ⟨rfl, rfl, hi⟩ : _ = _ + 1 ∧ _ = _ + 1 ∧ _ := by assumption
      obtain ⟨hb₁, hb₂⟩ := runGens_braid hsub (hc _ _ _ rfl)
      first
      | exact hb₁
      | obtain ⟨rfl, hl⟩ := eq_of_runGens_braid_of_atBraid hsub (hc _ _ _ rfl) ‹_›
          (by first | rw [hi.1] | rw [hi])
        simp [runGens_append, runGens_replicate_dot hl,
          runGens_replicate_dot (Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) hl)]
    | simp_all [runGens_cons_eq_some_iff, RawGen.inRange, RawGen.apply_cross_apply_cross,
        length_apply, apply_cross_of_sameBlackAt]
  all_goals first
    | exact (RawGen.apply_cross_comm_of_or ‹_› _).symm.trans hsub.2.2
    | (casesm* _ ∧ _
       subst_vars
       try simp_all [length_apply, runGens_replicate_dot]
       try omega
       try exact runGens_replicate_dot (by omega) _)

/-- `applyAt` on a word `pre ++ sub ++ post` at the sub-word `sub`: it succeeds when `post` runs,
`sub` runs after it, the rule applies, and its replacement words end where `sub` does. -/
lemma applyAt_append_append_eq_some {rule : LocalRule} {src st tgt : List (StrandData V numRed)}
    {pre sub post : List RawGen} {rhs : List (S × List RawGen)}
    (hpost : runGens src post = some st) (hsub : runGens st sub = some tgt)
    (hrhs : rule.rhs θ P st sub = some rhs) (hrun : ∀ e ∈ rhs, runGens st e.2 = some tgt) :
    applyAt θ P rule pre.length sub.length ⟨src, pre ++ sub ++ post⟩ =
      some (rhs.map fun e => (e.1, ⟨src, pre ++ e.2 ++ post⟩)) := by
  have h₁ : (pre ++ sub ++ post).drop (pre.length + sub.length) = post := by
    rw [List.append_assoc, ← List.drop_drop, List.drop_left, List.drop_left]
  simp only [applyAt, List.append_assoc, List.take_left, List.drop_left, List.take_left] at h₁ ⊢
  simp only [h₁, hpost, hsub, hrhs, List.all_eq_true, decide_eq_true_eq]
  exact ite_eq_left hrun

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

/-- A plan with one step succeeds if its step does. -/
lemma applySteps_singleton_ne_none {s : ℕ × ℕ × LocalRule} {t : S × RawWord V numRed}
    (h : applyAt θ P s.2.2 s.1 s.2.1 t.2 ≠ none) : applySteps θ P [s] t ≠ none := by
  simp only [applySteps]
  split <;> simp_all

end Rules

/-! ## What the planner finds -/

section Planner

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- **The patterns of `findRed`.** The pattern found by `findRed` is a dot on a red strand or a
crossing of two red strands at the state where it is applied, so its rule removes it. -/
lemma findRed_eq_some_spec : ∀ (ops : List RawGen) {s : List (StrandData V numRed)}
    {reds : List ℕ} {j i : ℕ} {r : LocalRule}, (∀ p, p ∈ reds ↔ isRedAt s p = true) →
    findRed s.length reds j ops = some (i, r) →
    ∃ pre g rest, ops = pre ++ g :: rest ∧ i = j + pre.length ∧
      r.rhs θ P (pre.foldl (fun s g => g.apply s) s) [g] = some []
  | [], _, _, _, _, _, _, h => by simp [findRed] at h
  | .dot p :: ops, s, reds, j, i, r, hr, h => by
    simp only [findRed] at h
    split_ifs at h with hp
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨[], .dot p, ops, rfl, rfl, ?_⟩
      simp [LocalRule.rhs, (hr p).1 (by simpa using hp)]
    · obtain ⟨pre, g, rest, rfl, rfl, hg⟩ := findRed_eq_some_spec ops hr h
      exact ⟨.dot p :: pre, g, rest, rfl, by simp; omega, hg⟩
  | .cross k :: ops, s, reds, j, i, r, hr, h => by
    by_cases hk : k ∈ reds ∧ k + 1 ∈ reds
    · simp only [findRed, List.contains, List.elem_eq_mem, hk.1, hk.2, decide_true,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨[], .cross k, ops, rfl, rfl, ?_⟩
      simp [LocalRule.rhs, (hr k).1 hk.1, (hr (k + 1)).1 hk.2]
    · obtain ⟨reds', hr', he⟩ := findRed_cross_eq (j := j) (ops := ops) hr hk
      rw [he, ← length_apply (.cross k) s] at h
      obtain ⟨pre, g, rest, rfl, rfl, hg⟩ := findRed_eq_some_spec ops hr' h
      exact ⟨.cross k :: pre, g, rest, rfl, by simp; omega, hg⟩

omit [DecidableEq V] in
/-- **No red patterns.** In a list without the patterns of `findRed`, no crossing meets two red
strands at the state where it is applied. -/
lemma isRedAt_and_eq_false_of_findRed_eq_none : ∀ (pre : List RawGen)
    {s : List (StrandData V numRed)} {reds : List ℕ} {j k : ℕ} {rest : List RawGen},
    (∀ p, p ∈ reds ↔ isRedAt s p = true) →
    findRed s.length reds j (pre ++ .cross k :: rest) = none →
    (isRedAt (pre.foldl (fun s g => g.apply s) s) k &&
      isRedAt (pre.foldl (fun s g => g.apply s) s) (k + 1)) = false
  | [], _, _, _, _, _, hr, h => (findRed_cross_eq_none hr h).1
  | .dot p :: pre, s, reds, j, k, rest, hr, h =>
    isRedAt_and_eq_false_of_findRed_eq_none pre hr (findRed_dot_eq_none h).2
  | .cross l :: pre, s, reds, j, k, rest, hr, h => by
    obtain ⟨-, reds', hr', h'⟩ := findRed_cross_eq_none hr h
    rw [← length_apply (.cross l) s] at h'
    exact isRedAt_and_eq_false_of_findRed_eq_none pre hr' h'

/-- A descending run, as found by `descRunLength`. -/
lemma eq_append_of_descRunLength : ∀ (c : ℕ) (l : List RawGen),
    l = (List.range' (c - descRunLength c l) (descRunLength c l)).reverse.map .cross ++
      l.drop (descRunLength c l) ∧ descRunLength c l ≤ c
  | 0, l => by simp [descRunLength]
  | c + 1, .cross b :: l => by
    by_cases hb : b = c
    · subst hb
      obtain ⟨h₁, h₂⟩ := eq_append_of_descRunLength b l
      simp only [descRunLength, ↓reduceIte]
      refine ⟨?_, by omega⟩
      rw [show b + 1 - (descRunLength b l + 1) = b - descRunLength b l by omega,
        List.range'_concat, List.reverse_append, show b - descRunLength b l +
          1 * descRunLength b l = b by omega]
      simpa using h₁
    · simp [descRunLength, hb]
  | c + 1, [] => by simp [descRunLength]
  | c + 1, .dot _ :: _ => by simp [descRunLength]

/-- The braid pattern found by `findCross`: `(b+1) b` followed by a descending run of
crossings below `b`, and then `b + 1` (in time order). -/
lemma exists_eq_of_descRunLength {a b : ℕ} {ops : List RawGen}
    (hr : 0 < descRunLength a (.cross b :: ops) ∧
      (ops.drop (descRunLength a (.cross b :: ops) - 1)).head? = some (.cross a)) :
    ∃ (D : List ℕ) (rest : List RawGen), a = b + 1 ∧ (∀ d ∈ D, d < b) ∧
      ops = D.map .cross ++ .cross a :: rest ∧
      descRunLength a (.cross b :: ops) = D.length + 1 := by
  obtain ⟨h₁, h₂⟩ := eq_append_of_descRunLength a (.cross b :: ops)
  obtain ⟨r, hr'⟩ : ∃ r, descRunLength a (.cross b :: ops) = r + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hr.1).symm⟩
  rw [hr'] at h₁ h₂ hr
  rw [List.range'_concat, List.reverse_append, List.map_append, List.drop_succ_cons] at h₁
  simp only [List.reverse_singleton, List.map_singleton,
    List.cons_append, List.cons.injEq, RawGen.cross.injEq] at h₁
  obtain ⟨hn, hget⟩ := List.getElem?_eq_some_iff.1 (by simpa using hr.2)
  refine ⟨(List.range' (a - (r + 1)) r).reverse, ops.drop (r + 1), by omega, fun d hd => ?_, ?_,
    by simpa using hr'⟩
  · rw [List.mem_reverse, List.mem_range'_1] at hd
    omega
  · rw [← hget, ← List.drop_eq_getElem_cons hn]
    simpa using h₁.2

/-- **The plans of `findCross`**, at the time index `j` of the head of `ops`: a bigon, a
commutation `a b` with `b + 1 < a`, or a braid plan `(b+1) b D (b+1)` with crossings `D` below
`b`, which moves the last crossing to the left, past `D`, and then applies a braid move. -/
lemma findCross_eq_some_spec {st : ℕ → List (StrandData V numRed)} {j : ℕ} {ops : List RawGen}
    {steps : List (ℕ × ℕ × LocalRule)} (h : findCross (Γ := Γ) st j ops = some steps) :
    ∃ pre : List RawGen, (∃ a rest, ops = pre ++ .cross a :: .cross a :: rest ∧
      steps = [(j + pre.length, 2, bigonRule (Γ := Γ) (st (j + pre.length)) a)]) ∨
    (∃ a b rest, b + 1 < a ∧ ops = pre ++ .cross a :: .cross b :: rest ∧
      steps = [(j + pre.length, 2, .crossCrossComm)]) ∨
    (∃ (b : ℕ) (D : List ℕ) (rest : List RawGen), (∀ d ∈ D, d < b) ∧
      ops = pre ++ .cross (b + 1) :: .cross b :: (D.map .cross ++ .cross (b + 1) :: rest) ∧
      steps = (List.range D.length).map (fun q => (j + pre.length + D.length + 1 - q, 2,
        LocalRule.crossCrossComm)) ++
          [(j + pre.length, 3, braidRule (Γ := Γ) (st (j + pre.length)) b)]) := by
  fun_induction findCross (Γ := Γ) st j ops generalizing steps with
  | case1 j a ops => exact ⟨[], .inl ⟨a, ops, rfl, by simpa using h.symm⟩⟩
  | case2 j a b ops _ hab =>
    exact ⟨[], .inr (.inl ⟨a, b, ops, hab, rfl, by simpa using h.symm⟩)⟩
  | case3 j a b ops _ _ r hr =>
    obtain ⟨D, rest, rfl, hD, rfl, hlen⟩ := exists_eq_of_descRunLength hr
    have hrD : r = D.length + 1 := hlen
    refine ⟨[], .inr (.inr ⟨b, D, rest, hD, rfl, ?_⟩)⟩
    rw [← Option.some.inj h, hrD]
    simp only [List.length_nil, Nat.add_zero, Nat.add_sub_cancel, Nat.add_assoc]
  | case4 j a b ops _ _ _ _ ih =>
    obtain ⟨pre, hp⟩ := ih h
    refine ⟨.cross a :: pre, ?_⟩
    rw [show j + (RawGen.cross a :: pre).length = j + 1 + pre.length by simp; omega]
    simpa using hp
  | case5 j g ops _ ih =>
    obtain ⟨pre, hp⟩ := ih h
    refine ⟨g :: pre, ?_⟩
    rw [show j + (g :: pre).length = j + 1 + pre.length by simp; omega]
    simpa using hp
  | case6 => simp at h

/-- **The patterns of `findDotBack`**: a crossing followed (in time order) by a dot, with the
rule that `findDotBack` chooses for them. -/
lemma findDotBack_eq_some_spec {st : ℕ → List (StrandData V numRed)} {j : ℕ}
    {ops : List RawGen} {i : ℕ} {r : LocalRule} (h : findDotBack st j ops = some (i, r)) :
    ∃ pre k p rest, ops = pre ++ .cross k :: .dot p :: rest ∧ i = j + pre.length ∧
      r = if p ≠ k ∧ p ≠ k + 1 then .crossDotFarComm else dotBackRule (st i) k p := by
  fun_induction findDotBack st j ops with
  | case1 j k p ops =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨[], k, p, ops, rfl, rfl, rfl⟩
  | case2 j g ops _ ih =>
    obtain ⟨pre, k, p, rest, rfl, rfl, rfl⟩ := ih h
    refine ⟨g :: pre, k, p, rest, rfl, by simp only [List.length_cons]; omega, ?_⟩
    simp only [Nat.add_right_comm j 1]
  | case3 => simp at h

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

/-- The pattern found by `findDotDot`, as a split of the word in time order. -/
lemma exists_eq_append_of_findDotDot_eq_some {ops : List RawGen} {i : ℕ}
    (h : findDotDot 0 ops = some i) :
    ∃ pre a b rest, ops = pre ++ [.dot a, .dot b] ++ rest ∧ pre.length = i := by
  obtain ⟨-, a, b, rest, hd, -⟩ := findDotDot_eq_some h
  rw [Nat.sub_zero] at hd
  have hi : i ≤ ops.length := Nat.le_of_not_lt fun hlt => by
    simp [List.drop_of_length_le hlt.le] at hd
  exact ⟨ops.take i, a, b, rest, by simpa [hd] using (List.take_append_drop i ops).symm,
    by simpa using hi⟩

end Planner

/-! ## Steps -/

section Steps

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- **`applyAt` preserves the source and the target.** The words it produces start and end
where the word it is applied to does: this is its run-time check. -/
lemma src_target?_of_mem_applyAt {rule : LocalRule} {pos len : ℕ} {w : RawWord V numRed}
    {x : RawElt S V numRed} (h : applyAt θ P rule pos len w = some x) :
    ∀ u ∈ x, u.2.src = w.src ∧ u.2.target? = w.target? := by
  simp only [applyAt] at h
  split at h
  · simp at h
  rename_i st hpost
  split at h
  · rename_i tgt rhs hsub hrhs
    split_ifs at h with hall
    cases h
    intro u hu
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hu
    refine ⟨rfl, ?_⟩
    have he' : runGens st e.2 = some tgt := by simpa using List.all_eq_true.1 hall e he
    conv_rhs => rw [RawWord.target?, ← take_append_take_drop_append_drop w.gens pos len]
    simp only [RawWord.target?, runGens_append, hpost, Option.bind_some, he', hsub]
  · simp at h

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
  rw [show pre ++ [RawGen.cross (b + 1), .cross b] ++ .cross (b + 1) :: D.map RawGen.cross ++
    rest = pre ++ [.cross (b + 1), .cross b, .cross (b + 1)] ++ (D.map RawGen.cross ++ rest) by
      simp] at h₂ ⊢
  refine applySteps_singleton_ne_none θ P
    (applyAt_time_ne_none θ P h₂ ?_ (exists_rhs_braidRule θ P _ b) fun a k b' h => ?_)
  · simp
  · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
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
    rw [show pre ++ RawGen.cross a :: .cross a :: rest = pre ++ [.cross a, .cross a] ++ rest by
      simp] at hY ⊢
    obtain ⟨tgt, -, ht, -⟩ := runGens_reverse_append_append hY
    have hk : a + 1 < (pre.foldl (fun s g => g.apply s) src).length := by
      by_contra hk
      simp [runGens, RawGen.inRange, hk] at ht
    refine applySteps_singleton_ne_none θ P (applyAt_time_ne_none θ P hY ?_ ?_ (by simp))
    · simp
    · simpa using exists_rhs_bigonRule θ P hk hr
  · rw [show pre ++ RawGen.cross a :: .cross b :: rest = pre ++ [.cross a, .cross b] ++ rest by
      simp] at hY ⊢
    refine applySteps_singleton_ne_none θ P (applyAt_time_ne_none θ P hY ?_ ?_ (by simp))
    · simp
    · simp [LocalRule.rhs, hab]
  rw [show pre ++ RawGen.cross (b + 1) :: .cross b :: (D.map RawGen.cross ++ .cross (b + 1) ::
    rest) = pre ++ [RawGen.cross (b + 1), .cross b] ++ D.map RawGen.cross ++
      .cross (b + 1) :: rest by simp] at hY hfr ⊢
  convert applySteps_braid_ne_none θ P c hD hY hfr using 3
  all_goals simp
  intro q _
  omega

/-- The step for a red pattern found by `findRed` applies. -/
lemma applySteps_findRed_ne_none {src Y : List (StrandData V numRed)} {ops : List RawGen}
    (c : S) (hY : runGens src ops.reverse = some Y) {j : ℕ} {r : LocalRule}
    (hf : findRed src.length (redPositions 0 src) 0 ops = some (j, r)) :
    applySteps θ P [(ops.length - j - 1, 1, r)] (c, ⟨src, ops.reverse⟩) ≠ none := by
  obtain ⟨pre, g, rest, rfl, rfl, hg⟩ := findRed_eq_some_spec θ P ops (mem_redPositions_iff src) hf
  rw [show pre ++ g :: rest = pre ++ [g] ++ rest by simp] at hY ⊢
  refine applySteps_singleton_ne_none θ P (applyAt_time_ne_none θ P hY ?_ ⟨_, hg⟩ (by simp))
  simp

/-- The step for a dot after a crossing found by `findDotBack` applies. -/
lemma applySteps_findDotBack_ne_none {src Y : List (StrandData V numRed)} {ops : List RawGen}
    (c : S) (hY : runGens src ops.reverse = some Y) {j : ℕ} {r : LocalRule}
    (hf : findDotBack (fun j => (ops.take j).foldl (fun s g => g.apply s) src) 0 ops =
      some (j, r)) :
    applySteps θ P [(ops.length - j - 2, 2, r)] (c, ⟨src, ops.reverse⟩) ≠ none := by
  obtain ⟨pre, k, p, rest, rfl, rfl, rfl⟩ := findDotBack_eq_some_spec hf
  rw [show pre ++ RawGen.cross k :: .dot p :: rest = pre ++ [.cross k, .dot p] ++ rest by
    simp] at hY ⊢
  refine applySteps_singleton_ne_none θ P (applyAt_time_ne_none θ P hY ?_ ?_ (by simp))
  · simp
  · simpa using exists_rhs_dotBack θ P (pre.foldl (fun s g => g.apply s) src) k p

/-- The commutation of two dots found by `findDotDot` applies. -/
lemma applySteps_findDotDot_ne_none {src Y : List (StrandData V numRed)} {ops : List RawGen}
    (c : S) (hY : runGens src ops.reverse = some Y) {i : ℕ} (hf : findDotDot 0 ops = some i) :
    applySteps θ P [(ops.length - i - 2, 2, .dotDotComm)] (c, ⟨src, ops.reverse⟩) ≠ none := by
  obtain ⟨pre, a, b, rest, rfl, rfl⟩ := exists_eq_append_of_findDotDot_eq_some hf
  refine applySteps_singleton_ne_none θ P (applyAt_time_ne_none θ P hY ?_ ?_ (by simp))
  · simp
  · simp [LocalRule.rhs]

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
  · have hY : t.2.target? = some Y := by
      have := List.all_eq_true.1 (isFromTo_normalize θ P hx) t ht
      simp_all
    exact absurd hf (applySteps_plan_ne_none θ P (t := (c, t.2)) hY hp)

end Output

end KLRW.Straightening
