/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.LocalRule

/-! # The planner of straightening

The planner `plan` decides which local rules of `KLRW.Straightening.LocalRule` to apply where in
a raw word, and `applySteps` applies its steps. `KLRW.Straightening.Normalize` uses them to
straighten raw elements; `KLRW.Straightening.Termination` proves that every plan makes the word
smaller in a well-founded order.

## Planner

The planner needs no proof of soundness: every rewriting step goes through `applyAt`, which
checks the side conditions itself, so a wrong plan only makes straightening fail to reach a normal
form, never makes it unsound. The planner works in *time order* (the reverse of the list order of
`RawWord.gens`, so the first generator is applied first) and converts its positions back to list
order. Normal form (time order): all dots first, sorted by position, then a crossing word that is
reduced for the rewriting system

* `k k` → bigon;
* `a b` → `b a` when `a > b + 1`;
* `(i+1) i (i-1) … m (i+1)` → move the last letter left past `m, …, i-1` (distant
  crossings commute), then one braid move `(i+1) i (i+1)` → `i (i+1) i`.

Before that, dots on red strands and crossings of two red strands are removed, and dots that are
applied after a crossing are moved to before it.

The planner runs once for every rewriting step, so it avoids following the state through the
word: the patterns are found on the generators alone, the search for red strands follows only
their positions, and the state at a pattern is computed when a rule depends on it.

## Main statements

* `findRed_eq_some_spec`, `findDotBack_eq_some_spec`, `findCross_eq_some_spec`: the patterns
  that the planner finds, as splits of the word in time order.
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} {numRed : ℕ}

/-! ## The planner -/

section Planner

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- The positions of the red strands of a state whose first strand has the position `j`. -/
def redPositions (j : ℕ) : List (StrandData V numRed) → List ℕ
  | [] => []
  | .red _ :: st => j :: redPositions (j + 1) st
  | .black _ :: st => redPositions (j + 1) st

/-- The first dot on a red strand or crossing of two red strands, with its time index and the
rule that removes it. `ops` is in time order and `j` is the time index of its head. Of the state
before `ops` only the number `n` of strands and the positions `reds` of the red strands are
given: a crossing moves a red strand, and the other strands do not matter here. -/
def findRed (n : ℕ) (reds : List ℕ) (j : ℕ) : List RawGen → Option (ℕ × LocalRule)
  | [] => none
  | .dot p :: ops => if reds.contains p then some (j, .dotOnRed) else findRed n reds (j + 1) ops
  | .cross k :: ops =>
    match reds.contains k, reds.contains (k + 1) with
    | true, true => some (j, .crossTwoRed)
    | true, false =>
      let reds' := if k + 1 < n then reds.map fun r => if r = k then k + 1 else r else reds
      findRed n reds' (j + 1) ops
    | false, true => findRed n (reds.map fun r => if r = k + 1 then k else r) (j + 1) ops
    | false, false => findRed n reds (j + 1) ops

/-- The rule that moves a dot on strand `p`, applied after the crossing `k` at the state `st`, to
before the crossing. -/
def dotBackRule (st : List (StrandData V numRed)) (k p : ℕ) : LocalRule :=
  if p ≠ k ∧ p ≠ k + 1 then .crossDotFarComm
  else if p = k then
    if (sameBlackAt st k).isSome then .dotCrossLeft else .dotSlideLeft
  else if (sameBlackAt st k).isSome then .dotCrossRight else .dotSlideRight

/-- The first crossing immediately followed (in time) by a dot, with its time index and the rule
that moves the dot to before the crossing. `st i` is the state before the generator with the time
index `i`; it is computed only if the dot is on a strand of the crossing. -/
def findDotBack (st : ℕ → List (StrandData V numRed)) (j : ℕ) :
    List RawGen → Option (ℕ × LocalRule)
  | .cross k :: .dot p :: _ =>
    some (j, if p ≠ k ∧ p ≠ k + 1 then .crossDotFarComm else dotBackRule (st j) k p)
  | _ :: ops => findDotBack st (j + 1) ops
  | [] => none

/-- The time index of the first two consecutive dots that are not sorted by position, among the
dots at the start of the word; `j` is the time index of the head of the list. (`plan` uses it when
all dots come first.) -/
def findDotDot (j : ℕ) : List RawGen → Option ℕ
  | .dot a :: .dot b :: ops => if b < a then some j else findDotDot (j + 1) (.dot b :: ops)
  | _ => none

/-- The rule that removes the bigon (two crossings at `k`) at the state `st`. -/
def bigonRule (st : List (StrandData V numRed)) (k : ℕ) : LocalRule :=
  match atCross st k with
  | some (.black i, .black j) =>
    if i = j then .bigonSame else if Γ.Adj i j then .bigonAdjacent else .bigonFar
  | some (.red _, _) => .bigonRedLeft
  | _ => .bigonRedRight

/-- The braid rule for the braid at `k` of the state `st`. -/
def braidRule (st : List (StrandData V numRed)) (k : ℕ) : LocalRule :=
  match atBraid st k with
  | some (.black i, .black j, .black i') =>
    if i = i' ∧ Γ.Adj i j then .braidAdjacent else .braid
  | some (.black i, .red _, .black i') => if i = i' then .braidRed else .braid
  | _ => .braid

/-- The length of the longest prefix of `ops` of the form `cross (c - 1), cross (c - 2), …`, which
ends with `cross 0` at the latest. -/
def descRunLength : ℕ → List RawGen → ℕ
  | c + 1, .cross b :: ops => if b = c then descRunLength c ops + 1 else 0
  | _, _ => 0

/-- The plan for the first reducible pattern of the crossing word `ops` (time order; `j` is the
time index of its head), as a list of steps `(time index, length, rule)`. `st i` is the state
before the generator with the time index `i`; it is computed only for a bigon or a braid, whose
rules depend on the strands. -/
def findCross (st : ℕ → List (StrandData V numRed)) (j : ℕ) :
    List RawGen → Option (List (ℕ × ℕ × LocalRule))
  | .cross a :: .cross b :: ops =>
    if b = a then some [(j, 2, bigonRule (Γ := Γ) (st j) a)]
    else if b + 1 < a then some [(j, 2, .crossCrossComm)]
    else
      let r := descRunLength a (.cross b :: ops)
      if 0 < r ∧ (ops.drop (r - 1)).head? = some (.cross a) then
        some (((List.range (r - 1)).map fun q => (j + r - q, 2, LocalRule.crossCrossComm)) ++
          [(j, 3, braidRule (Γ := Γ) (st j) (a - 1))])
      else findCross st (j + 1) (.cross b :: ops)
  | _ :: ops => findCross st (j + 1) ops
  | [] => none

/-- The plan for the raw word `w`: a list of steps `(position, length, rule)`, with positions in
the list order of `w.gens`, to be applied one after the other to the main term; `none` if `w` is
in normal form. -/
def plan (w : RawWord V numRed) : Option (List (ℕ × ℕ × LocalRule)) :=
  let ops := w.gens.reverse
  let toList : ℕ × ℕ × LocalRule → ℕ × ℕ × LocalRule :=
    fun s => (ops.length - s.1 - s.2.1, s.2.1, s.2.2)
  let st : ℕ → List (StrandData V numRed) :=
    fun j => (ops.take j).foldl (fun s g => g.apply s) w.src
  match findRed w.src.length (redPositions 0 w.src) 0 ops with
  | some (j, r) => some [toList (j, 1, r)]
  | none =>
    match findDotBack st 0 ops with
    | some (j, r) => some [toList (j, 2, r)]
    | none =>
      match findDotDot 0 ops with
      | some j => some [toList (j, 2, .dotDotComm)]
      | none => (findCross (Γ := Γ) st 0 ops).map (List.map toList)

/-- The planner has nothing to do on the empty word. -/
lemma plan_nil (src : List (StrandData V numRed)) :
    plan (Γ := Γ) (⟨src, []⟩ : RawWord V numRed) = none := by
  simp [plan, findRed, findDotBack, findDotDot, findCross]

end Planner

/-! ## Applying the steps of a plan -/

section Steps

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S]

/-- Apply the steps `steps` one after the other to the term `t`: each step is applied to the main
term (the first term of the previous result) and the corrections are kept. If a step gives `0`,
there is no main term left and the result is `0`. `none` if some step fails. -/
def applySteps (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) :
    List (ℕ × ℕ × LocalRule) → S × RawWord V numRed → Option (RawElt S V numRed)
  | [], t => some [t]
  | s :: steps, t =>
    match applyAt θ P s.2.2 s.1 s.2.1 t.2 with
    | none => none
    | some [] => some []
    | some (u :: corr) =>
      (applySteps θ P steps (t.1 * u.1, u.2)).map fun x => x ++ RawElt.smul t.1 corr

end Steps

/-! ## The patterns that the planner finds

The patterns that the planner finds, as splits of the word in time order. They are used for the
termination of straightening (`KLRW.Straightening.Termination`) and to show that the steps of a
plan apply (`KLRW.Straightening.Progress`). -/

/-- The red strands after a crossing at `k` of two strands that are not both red. -/
lemma isRedAt_apply_cross_iff {s : List (StrandData V numRed)} {reds : List ℕ} {k : ℕ}
    (hr : ∀ p, p ∈ reds ↔ isRedAt s p = true) (hk : ¬(k ∈ reds ∧ k + 1 ∈ reds))
    (hn : k + 1 < s.length) (p : ℕ) :
    isRedAt ((RawGen.cross k).apply s) p = true ↔
      (if p = k then k + 1 else if p = k + 1 then k else p) ∈ reds := by
  rw [isRedAt_apply_cross (by simpa [hr] using hk) hn, hr]

/-- `findRed` follows the red strands through a crossing of two strands that are not both red:
it continues with the list `reds'` of the red strands after the crossing. -/
lemma findRed_cross_eq {s : List (StrandData V numRed)} {reds : List ℕ} {j k : ℕ}
    {ops : List RawGen} (hr : ∀ p, p ∈ reds ↔ isRedAt s p = true)
    (hk : ¬(k ∈ reds ∧ k + 1 ∈ reds)) :
    ∃ reds' : List ℕ, (∀ p, p ∈ reds' ↔ isRedAt ((RawGen.cross k).apply s) p = true) ∧
      findRed s.length reds j (.cross k :: ops) = findRed s.length reds' (j + 1) ops := by
  have hk1 := hr (k + 1)
  simp only [findRed]
  by_cases hck : k ∈ reds <;> by_cases hck1 : k + 1 ∈ reds <;>
    simp only [List.contains, List.elem_eq_mem, hck, hck1, decide_true, decide_false]
  · exact absurd ⟨hck, hck1⟩ hk
  · by_cases hn : k + 1 < s.length
    · simp only [hn, ↓reduceIte]
      refine ⟨_, fun p => ?_, rfl⟩
      rw [isRedAt_apply_cross_iff hr (by simp [hck1]) hn, List.mem_map]
      grind
    · simp only [hn, ↓reduceIte]
      exact ⟨reds, by rwa [RawGen.apply_cross_of_length_le (by omega)], rfl⟩
  · have hn := lt_length_of_isRedAt (hk1.1 hck1)
    refine ⟨_, fun p => ?_, rfl⟩
    rw [isRedAt_apply_cross_iff hr (by simp [hck]) hn, List.mem_map]
    grind
  · refine ⟨reds, fun p => ?_, rfl⟩
    by_cases hn : k + 1 < s.length
    · rw [isRedAt_apply_cross_iff hr (by simp [hck]) hn]
      grind
    · rw [RawGen.apply_cross_of_length_le (by omega), hr]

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

section Patterns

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
      exact ⟨.dot p :: pre, g, rest, rfl, by simp only [List.length_cons]; omega, hg⟩
  | .cross k :: ops, s, reds, j, i, r, hr, h => by
    by_cases hk : k ∈ reds ∧ k + 1 ∈ reds
    · simp only [findRed, List.contains, List.elem_eq_mem, hk.1, hk.2, decide_true,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨[], .cross k, ops, rfl, rfl, ?_⟩
      simp [LocalRule.rhs, (hr k).1 hk.1, (hr (k + 1)).1 hk.2]
    · obtain ⟨reds', hr', he⟩ := findRed_cross_eq (j := j) (ops := ops) hr hk
      rw [he, ← RawGen.length_apply (.cross k) s] at h
      obtain ⟨pre, g, rest, rfl, rfl, hg⟩ := findRed_eq_some_spec ops hr' h
      exact ⟨.cross k :: pre, g, rest, rfl, by simp only [List.length_cons]; omega, hg⟩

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
    rw [show j + (RawGen.cross a :: pre).length = j + 1 + pre.length by
      simp only [List.length_cons]; omega]
    simpa using hp
  | case5 j g ops _ ih =>
    obtain ⟨pre, hp⟩ := ih h
    refine ⟨g :: pre, ?_⟩
    rw [show j + (g :: pre).length = j + 1 + pre.length by simp only [List.length_cons]; omega]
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

end Patterns

end KLRW.Straightening
