/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.BasisWords
public import KLRW.Straightening.Normalize

/-! # The normal forms of the planner

A raw word on which the planner `plan` has nothing left to do is in normal form: in time order
its dots come first, on black strands and sorted by position, and then a crossing word whose
list-order reverse is a normal word of the basis theorem (`isNormalWordNat`, the raw form of
`KLRW.IsNormalWord`) that never crosses two red strands. So the word is $ψ_u\, y^a$ for a word
`u` of `basisWords` (`isBasisWord`), which `KLRW/Basis/Enumeration.lean` identifies with the
crossing words of the indices `KLRW.normalIndexSet` of the basis theorem.

## Main statements

* `isNormalWordNat_reverse_of_findCross_eq_none`: a crossing word (in time order) in which
  `findCross` finds no pattern is the reverse of a normal word.
* `isCrossableRaw_reverse_of_findRed_eq_none`: a crossing word (in time order) in which
  `findRed` finds no pattern never crosses two red strands.
* `exists_eq_normalForm_of_plan_eq_none`: **the normal forms of the planner**. A word from `X`
  to `Y` without a plan is `u.map .cross ++ ds.map .dot` with `isBasisWord X Y u` and sorted dots
  `ds` on black strands.
* `normalize_spec`: the words of the output of `normalize` are pairwise distinct, and each of
  them has no plan or a plan whose steps fail.
* `exists_eq_normalForm_of_mem_normalize`: hence a word of the output on which no step fails is
  in normal form.

No step fails on a word with a target (`applySteps_plan_ne_none` in
`KLRW/Straightening/Progress.lean`), so the words of the output of normalization of a raw element
from `X` to `Y` are in normal form (`plan_eq_none_of_mem_normalize`), and
`KLRW/Straightening/Completeness.lean` identifies them with the elements of a basis.

## Proof

For the crossings: in time order, a crossing word without the patterns of `findCross` is a
sequence of descending runs `t, t - 1, …, e` whose tops `t` increase strictly: after a run ending
at `e` the next letter `x` is not `e` (a bigon), not below `e - 1` (a distant commutation), and if
it is not `e - 1`, it is not one of `e + 1, …, t` (a braid pattern `a (a-1) … e a`). In list
order, the last run is the first cycle word `[e, …, t]` of a normal word on `t + 2` strands. The
proof goes through the word from its first letter (`exists_eq_append_run`).

For the red strands: `findRed` follows the positions of the red strands through the crossings
(`findRed_cross_eq_none`), so it sees every dot on a red strand and every crossing of two red
strands.
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} {numRed : ℕ}

/-! ## Normal words -/

lemma isNormalWordNat_nil : ∀ m : ℕ, isNormalWordNat m [] = true
  | 0 => rfl
  | m + 1 => by
    simp only [isNormalWordNat, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    exact ⟨m, by omega, by simp, by simpa using isNormalWordNat_nil m⟩

lemma isNormalWordNat_succ_of_isNormalWordNat {m : ℕ} {w : List ℕ}
    (h : isNormalWordNat m w = true) : isNormalWordNat (m + 1) w = true := by
  rw [isNormalWordNat]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  exact ⟨m, by omega, by simp, by simpa using h⟩

lemma isNormalWordNat_of_le {m n : ℕ} {w : List ℕ} (hmn : m ≤ n)
    (h : isNormalWordNat m w = true) : isNormalWordNat n w = true := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact isNormalWordNat_succ_of_isNormalWordNat ih

/-- A cycle word `[e, …, t]` followed by a normal word on `t + 1` strands is a normal word on
`t + 2` strands. -/
lemma isNormalWordNat_range'_append {e t : ℕ} {w : List ℕ} (het : e ≤ t)
    (h : isNormalWordNat (t + 1) w = true) :
    isNormalWordNat (t + 2) (List.range' e (t + 1 - e) ++ w) = true := by
  rw [isNormalWordNat]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  refine ⟨e, by omega, by simp, ?_⟩
  rwa [List.drop_left' (by simp)]

/-! ## Crossing words without patterns -/

section FindCross

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

lemma findCross_eq_none_of_cons {st : ℕ → List (StrandData V numRed)} {j : ℕ} {g : RawGen}
    {l : List RawGen} (h : findCross (Γ := Γ) st j (g :: l) = none) :
    findCross (Γ := Γ) st (j + 1) l = none := by
  rcases g with p | a
  · simpa [findCross] using h
  rcases l with _ | ⟨_ | b, l⟩
  · rfl
  · simpa [findCross] using h
  · simp only [findCross] at h
    split_ifs at h
    exact h

/-- No pattern in a list means no pattern in its suffixes. -/
lemma findCross_eq_none_of_append {st : ℕ → List (StrandData V numRed)} :
    ∀ {j : ℕ} {pre l : List RawGen}, findCross (Γ := Γ) st j (pre ++ l) = none →
      findCross (Γ := Γ) st (j + pre.length) l = none
  | _, [], _, h => h
  | j, g :: pre, l, h => by
    have := findCross_eq_none_of_append (findCross_eq_none_of_cons h)
    rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]

/-- A descending run `e + c - 1, …, e`, followed by a letter that does not continue it. -/
lemma descRunLength_run {e x : ℕ} (hx : x + 1 ≠ e) (tail : List RawGen) :
    ∀ c : ℕ, descRunLength (e + c)
      ((List.range' e c).reverse.map .cross ++ .cross x :: tail) = c
  | 0 => by
    rcases e with _ | e
    · rfl
    · simp only [Nat.add_zero, List.range'_zero, List.reverse_nil, List.map_nil,
        List.nil_append, descRunLength]
      rw [ite_eq_right_iff]
      omega
  | c + 1 => by
    rw [show List.range' e (c + 1) = List.range' e c ++ [e + c] by simp [List.range'_concat],
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      List.cons_append, ← Nat.add_assoc, descRunLength]
    simp only [↓reduceIte, descRunLength_run hx tail c]

lemma range'_reverse_split {e a t : ℕ} (hea : e ≤ a) (hat : a ≤ t) :
    (List.range' e (t + 1 - e)).reverse =
      (List.range' (a + 1) (t - a)).reverse ++ (List.range' e (a + 1 - e)).reverse := by
  have h := List.range'_append_1 (s := e) (m := a + 1 - e) (n := t - a)
  rw [show e + (a + 1 - e) = a + 1 by omega, show a + 1 - e + (t - a) = t + 1 - e by omega] at h
  rw [← List.reverse_append, h]

variable {st : ℕ → List (StrandData V numRed)}

/-- A pattern-free crossing word does not contain a bigon or a distant commutation. -/
lemma findCross_pair_eq_none {j e x : ℕ} {tail : List RawGen}
    (h : findCross (Γ := Γ) st j (.cross e :: .cross x :: tail) = none) : x ≠ e ∧ e ≤ x + 1 := by
  simp only [findCross] at h
  split_ifs at h with h₁ h₂
  exact ⟨h₁, by omega⟩

/-- A pattern-free crossing word does not contain a braid pattern `a (a-1) … e a`. -/
lemma ne_of_findCross_run_eq_none {j e d x : ℕ} {tail : List RawGen} (hx : x + 1 ≠ e)
    (h : findCross (Γ := Γ) st j
      ((List.range' e (d + 2)).reverse.map .cross ++ .cross x :: tail) = none) :
    x ≠ e + d + 1 := by
  rintro rfl
  rw [show List.range' e (d + 2) = List.range' e d ++ [e + d, e + d + 1] by
    simp [List.range'_concat, Nat.add_assoc]] at h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map_cons, findCross] at h
  have hr := descRunLength_run hx tail (d + 1)
  rw [show List.range' e (d + 1) = List.range' e d ++ [e + d] by simp [List.range'_concat],
    List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
    List.cons_append, ← Nat.add_assoc] at hr
  rw [hr] at h
  simp at h

/-- The run that ends a pattern-free crossing word is followed by a letter that continues it or
lies above its top. -/
lemma succ_eq_or_lt_of_findCross_eq_none {j e t x : ℕ} {tail : List RawGen} (het : e ≤ t)
    (h : findCross (Γ := Γ) st j
      ((List.range' e (t + 1 - e)).reverse.map .cross ++ .cross x :: tail) = none) :
    x + 1 = e ∨ t < x := by
  have h₁ := h
  rw [range'_reverse_split le_rfl het] at h₁
  simp only [Nat.add_sub_cancel_left, List.range'_one, List.reverse_singleton, List.map_append,
    List.map_singleton, List.append_assoc, List.singleton_append] at h₁
  have hp := findCross_pair_eq_none (findCross_eq_none_of_append h₁)
  by_cases hxe : x + 1 = e
  · exact .inl hxe
  refine .inr (Nat.lt_of_not_le fun hxt => ?_)
  rw [range'_reverse_split (a := x) (by omega) hxt, List.map_append, List.append_assoc] at h
  have h' := findCross_eq_none_of_append h
  rw [show x + 1 - e = x - e - 1 + 2 by omega] at h'
  exact ne_of_findCross_run_eq_none hxe h' (by omega)

/-- **The structure of a pattern-free crossing word.** A crossing word (in time order) that
starts a list without the patterns of `findCross` is empty, or a word whose reverse is normal on
`t + 1` strands followed by a descending run `t, …, e`. -/
theorem exists_eq_append_run {j : ℕ} :
    ∀ (cs tail : List ℕ), findCross (Γ := Γ) st j ((cs ++ tail).map .cross) = none →
      cs = [] ∨ ∃ rest t e, e ≤ t ∧ cs = rest ++ (List.range' e (t + 1 - e)).reverse ∧
        isNormalWordNat (t + 1) rest.reverse = true := by
  intro cs
  induction cs using List.reverseRecOn with
  | nil => exact fun _ _ => .inl rfl
  | append_singleton cs x ih =>
    intro tail h
    rw [List.append_assoc, List.singleton_append] at h
    refine .inr ?_
    rcases ih (x :: tail) h with rfl | ⟨rest, t, e, het, rfl, hn⟩
    · exact ⟨[], x, x, le_rfl, by simp, isNormalWordNat_nil _⟩
    rw [List.append_assoc, List.map_append] at h
    rcases succ_eq_or_lt_of_findCross_eq_none het (by simpa using findCross_eq_none_of_append h)
      with hxe | htx
    · refine ⟨rest, t, x, by omega, ?_, hn⟩
      rw [List.append_assoc, show t + 1 - x = (t + 1 - e) + 1 by omega, List.range'_succ, hxe]
      simp
    · refine ⟨rest ++ (List.range' e (t + 1 - e)).reverse, x, x, le_rfl, by simp, ?_⟩
      rw [List.reverse_append, List.reverse_reverse]
      exact isNormalWordNat_of_le (by omega) (isNormalWordNat_range'_append het hn)

/-- **A pattern-free crossing word is normal.** A crossing word (in time order) in which
`findCross` finds no pattern, with crossings among the first `n` strands, is the reverse of a
normal word on `n` strands. -/
theorem isNormalWordNat_reverse_of_findCross_eq_none {j n : ℕ} {cs : List ℕ}
    (h : findCross (Γ := Γ) st j (cs.map .cross) = none) (hn : ∀ k ∈ cs, k + 2 ≤ n) :
    isNormalWordNat n cs.reverse = true := by
  rcases exists_eq_append_run cs [] (by simpa using h) with rfl | ⟨rest, t, e, het, rfl, hr⟩
  · exact isNormalWordNat_nil n
  rw [List.reverse_append, List.reverse_reverse]
  exact isNormalWordNat_of_le (hn t (by simp; omega)) (isNormalWordNat_range'_append het hr)

end FindCross

/-! ## Dots first, sorted -/

section Dots

variable [DecidableEq V] {st : ℕ → List (StrandData V numRed)}

/-- Without a crossing followed by a dot (in time order), the dots come first. -/
lemma exists_eq_append_of_findDotBack_eq_none :
    ∀ {j : ℕ} {ops : List RawGen}, findDotBack st j ops = none →
      ∃ ds cs : List ℕ, ops = ds.map .dot ++ cs.map .cross
  | _, [], _ => ⟨[], [], rfl⟩
  | j, .dot p :: ops, h => by
    obtain ⟨ds, cs, rfl⟩ := exists_eq_append_of_findDotBack_eq_none (j := j + 1) (by
      simpa [findDotBack] using h)
    exact ⟨p :: ds, cs, rfl⟩
  | j, .cross k :: ops, h => by
    have h' : findDotBack st (j + 1) ops = none := by
      rcases ops with _ | ⟨_ | _, _⟩ <;> simp_all [findDotBack]
    obtain ⟨ds, cs, rfl⟩ := exists_eq_append_of_findDotBack_eq_none h'
    rcases ds with _ | ⟨p, ds⟩
    · exact ⟨[], k :: cs, rfl⟩
    · simp [findDotBack] at h

/-- Without two unsorted consecutive dots, the dots at the start are sorted. -/
lemma pairwise_of_findDotDot_eq_none :
    ∀ {j : ℕ} {ds : List ℕ} {cs : List ℕ},
      findDotDot j (ds.map .dot ++ cs.map .cross) = none → ds.Pairwise (· ≤ ·)
  | _, [], _, _ => .nil
  | _, [_], _, _ => List.pairwise_singleton _ _
  | j, a :: b :: ds, cs, h => by
    simp only [List.map_cons, List.cons_append, findDotDot] at h
    split_ifs at h with hab
    have := pairwise_of_findDotDot_eq_none (j := j + 1) (ds := b :: ds) (cs := cs) h
    refine List.Pairwise.cons (fun c hc => ?_) this
    rcases List.mem_cons.1 hc with rfl | hc
    · omega
    · exact le_trans (by omega) (List.rel_of_pairwise_cons this hc)

end Dots

/-! ## Red strands -/

section Red

lemma contains_redPositions (p : ℕ) :
    ∀ (j : ℕ) (s : List (StrandData V numRed)),
      (redPositions j s).contains p = (decide (j ≤ p) && isRedAt s (p - j))
  | j, [] => by simp [redPositions, isRedAt]
  | j, d :: s => by
    have ih := contains_redPositions p (j + 1) s
    have hp : j + 1 ≤ p ↔ j < p := Nat.succ_le_iff
    rcases Nat.lt_trichotomy p j with h | rfl | h
    · have h' : ¬ j < p := by omega
      rcases d with i | m <;> simp_all [redPositions, Nat.ne_of_lt h]
    · rcases d with i | m <;> simp_all [redPositions, isRedAt]
    · obtain ⟨q, rfl⟩ : ∃ q, p = j + 1 + q := ⟨p - (j + 1), by omega⟩
      have hq : j + 1 + q - j = q + 1 := by omega
      have hq' : j + 1 + q - (j + 1) = q := by omega
      have h1 : j ≤ j + 1 + q := by omega
      have h2 : j + 1 + q ≠ j := by omega
      rcases d with i | m <;> simp_all [redPositions, isRedAt]

/-- A crossing at `k` of two strands that are not both red moves the red strands as a swap. -/
lemma isRedAt_apply_cross {s : List (StrandData V numRed)} {k : ℕ}
    (hk : (isRedAt s k && isRedAt s (k + 1)) = false) (hn : k + 1 < s.length) (p : ℕ) :
    isRedAt ((RawGen.cross k).apply s) p =
      isRedAt s (if p = k then k + 1 else if p = k + 1 then k else p) := by
  simp only [RawGen.apply, hk, Bool.false_eq_true, ↓reduceIte]
  simp only [isRedAt, getElem?_swapAdj k s p hn]
  split_ifs <;> rfl

/-- A crossing out of range does not move the strands. -/
lemma apply_cross_of_length_le {s : List (StrandData V numRed)} {k : ℕ} (hn : s.length ≤ k + 1) :
    (RawGen.cross k).apply s = s := by
  simp [RawGen.apply, swapAdj_of_length_le hn]

lemma length_apply (g : RawGen) (s : List (StrandData V numRed)) :
    (g.apply s).length = s.length := by
  rcases g with p | k
  · rfl
  · simp only [RawGen.apply]
    split_ifs <;> simp [length_swapAdj]

/-- The positions of the red strands, as found by `redPositions`. -/
lemma mem_redPositions_iff (s : List (StrandData V numRed)) (p : ℕ) :
    p ∈ redPositions 0 s ↔ isRedAt s p = true := by
  simpa using congrArg (· = true) (contains_redPositions p 0 s)

lemma lt_length_of_isRedAt {s : List (StrandData V numRed)} {p : ℕ} (h : isRedAt s p = true) :
    p < s.length := by
  by_contra hp
  simp [isRedAt, List.getElem?_eq_none (Nat.le_of_not_lt hp)] at h

/-- The red strands after a crossing at `k` of two strands that are not both red. -/
lemma isRedAt_apply_cross_iff {s : List (StrandData V numRed)} {reds : List ℕ} {k : ℕ}
    (hr : ∀ p, p ∈ reds ↔ isRedAt s p = true) (hk : ¬(k ∈ reds ∧ k + 1 ∈ reds))
    (hn : k + 1 < s.length) (p : ℕ) :
    isRedAt ((RawGen.cross k).apply s) p = true ↔
      (if p = k then k + 1 else if p = k + 1 then k else p) ∈ reds := by
  rw [isRedAt_apply_cross (by simpa [hr] using hk) hn, hr]

/-- A dot on a strand that is not red, in a list without red patterns. -/
lemma findRed_dot_eq_none {n : ℕ} {reds : List ℕ} {j p : ℕ} {ops : List RawGen}
    (h : findRed n reds j (.dot p :: ops) = none) :
    p ∉ reds ∧ findRed n reds (j + 1) ops = none := by
  simp only [findRed] at h
  split_ifs at h with hp
  exact ⟨by simpa using hp, h⟩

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
      exact ⟨reds, by rwa [apply_cross_of_length_le (by omega)], rfl⟩
  · have hn := lt_length_of_isRedAt (hk1.1 hck1)
    refine ⟨_, fun p => ?_, rfl⟩
    rw [isRedAt_apply_cross_iff hr (by simp [hck]) hn, List.mem_map]
    grind
  · refine ⟨reds, fun p => ?_, rfl⟩
    by_cases hn : k + 1 < s.length
    · rw [isRedAt_apply_cross_iff hr (by simp [hck]) hn]
      grind
    · rw [apply_cross_of_length_le (by omega), hr]

/-- `findRed` follows the red strands through a crossing: the list `reds'` it continues with is
the list of the red strands after the crossing. -/
lemma findRed_cross_eq_none {s : List (StrandData V numRed)} {reds : List ℕ} {j k : ℕ}
    {ops : List RawGen} (hr : ∀ p, p ∈ reds ↔ isRedAt s p = true)
    (h : findRed s.length reds j (.cross k :: ops) = none) :
    (isRedAt s k && isRedAt s (k + 1)) = false ∧ ∃ reds' : List ℕ,
      (∀ p, p ∈ reds' ↔ isRedAt ((RawGen.cross k).apply s) p = true) ∧
        findRed s.length reds' (j + 1) ops = none := by
  have hk : ¬(k ∈ reds ∧ k + 1 ∈ reds) := fun h' => by
    simp [findRed, h'.1, h'.2] at h
  obtain ⟨reds', hr', he⟩ := findRed_cross_eq (j := j) (ops := ops) hr hk
  refine ⟨Bool.eq_false_iff.2 fun hb => hk ?_, reds', hr', he ▸ h⟩
  simp only [Bool.and_eq_true] at hb
  exact ⟨(hr k).2 hb.1, (hr (k + 1)).2 hb.2⟩

/-- A crossing word (in time order) without red patterns never crosses two red strands. -/
theorem isCrossableRaw_reverse_of_findRed_eq_none :
    ∀ (cs : List ℕ) {s : List (StrandData V numRed)} {reds : List ℕ} {j : ℕ},
      (∀ p, p ∈ reds ↔ isRedAt s p = true) →
        findRed s.length reds j (cs.map .cross) = none → isCrossableRaw s cs.reverse = true
  | [], _, _, _, _, _ => rfl
  | k :: cs, s, reds, j, hr, h => by
    obtain ⟨hk, reds', hr', h'⟩ := findRed_cross_eq_none hr h
    rw [← length_apply (.cross k) s] at h'
    rw [List.reverse_cons, isCrossableRaw_append]
    simp [isCrossableRaw, endState, hk, isCrossableRaw_reverse_of_findRed_eq_none cs hr' h']

/-- Dots (in time order) at the start of a list without red patterns are not on red strands. -/
lemma not_isRedAt_of_findRed_eq_none {s : List (StrandData V numRed)} {n : ℕ} {reds : List ℕ}
    (hr : ∀ p, p ∈ reds ↔ isRedAt s p = true) :
    ∀ (ds : List ℕ) {j : ℕ} {rest : List RawGen},
      findRed n reds j (ds.map .dot ++ rest) = none →
        (∀ p ∈ ds, isRedAt s p = false) ∧ findRed n reds (j + ds.length) rest = none
  | [], _, _, h => ⟨by simp, h⟩
  | p :: ds, j, rest, h => by
    obtain ⟨hp, h'⟩ := findRed_dot_eq_none h
    obtain ⟨hds, h''⟩ := not_isRedAt_of_findRed_eq_none hr ds h'
    refine ⟨?_, by rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]⟩
    simpa [Bool.eq_false_iff.2 (mt (hr p).2 hp)] using hds

end Red

/-! ## Words without a plan -/

lemma length_endState (s : List (StrandData V numRed)) :
    ∀ gens : List RawGen, (endState s gens).length = s.length
  | [] => rfl
  | g :: gs => by rw [endState_cons, length_apply, length_endState s gs]

/-- Generators that run from `src` to `Y` end at `Y`, and their crossings are in range. -/
lemma endState_eq_of_runGens_eq_some {src Y : List (StrandData V numRed)} :
    ∀ {gens : List RawGen}, runGens src gens = some Y →
      endState src gens = Y ∧ ∀ k, RawGen.cross k ∈ gens → k + 1 < src.length
  | [], h => by simp_all [runGens, endState_nil]
  | g :: gs, h => by
    simp only [runGens] at h
    split at h
    · rename_i st hst
      obtain ⟨he, hk⟩ := endState_eq_of_runGens_eq_some hst
      split_ifs at h with hg
      cases h
      refine ⟨by rw [endState_cons, he], fun k hk' => ?_⟩
      rcases List.mem_cons.1 hk' with rfl | hk'
      · simpa [RawGen.inRange, ← he, length_endState] using hg
      · exact hk k hk'
    · simp at h

section Plan

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- **The normal forms of the planner.** A raw word from `w.src` to `Y` on which the planner has
nothing left to do is a crossing word `u` of the basis (normal, never crossing two red strands,
from `w.src` to `Y`) after dots, which are on black strands and applied in increasing order of
position (in list order: decreasing). -/
theorem exists_eq_normalForm_of_plan_eq_none {w : RawWord V numRed}
    {Y : List (StrandData V numRed)} (hY : w.target? = some Y) (h : plan (Γ := Γ) w = none) :
    ∃ u ds : List ℕ, w.gens = u.map .cross ++ ds.map .dot ∧ ds.Pairwise (· ≥ ·) ∧
      (∀ p ∈ ds, isRedAt w.src p = false) ∧ isBasisWord w.src Y u = true := by
  dsimp only [plan] at h
  split at h
  · simp at h
  rename_i hred
  split at h
  · simp at h
  rename_i hback
  split at h
  · simp at h
  rename_i hdd
  obtain ⟨ds, cs, hops⟩ := exists_eq_append_of_findDotBack_eq_none hback
  have hw : w.gens = cs.reverse.map .cross ++ ds.reverse.map .dot := by
    rw [← List.reverse_reverse w.gens, hops]
    simp
  rw [hops] at hred hdd h
  obtain ⟨hdots, hred'⟩ := not_isRedAt_of_findRed_eq_none (mem_redPositions_iff w.src) ds hred
  rw [RawWord.target?, hw] at hY
  obtain ⟨he, hk⟩ := endState_eq_of_runGens_eq_some hY
  refine ⟨cs.reverse, ds.reverse, hw, List.pairwise_reverse.2
    (pairwise_of_findDotDot_eq_none hdd), by simpa using hdots, ?_⟩
  simp only [isBasisWord, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨isNormalWordNat_reverse_of_findCross_eq_none
    (findCross_eq_none_of_append (Option.map_eq_none_iff.1 h)) fun k hk' => hk k (by simpa),
    isCrossableRaw_reverse_of_findRed_eq_none cs (mem_redPositions_iff w.src) hred'⟩, ?_⟩
  rwa [endState_append, endState_map_dot] at he

end Plan

/-! ## The output of normalization -/

section Output

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S] [DecidableEq S] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

omit [DecidableEq S] in
lemma mem_addTerm {t u : S × RawWord V numRed} :
    ∀ {x : RawElt S V numRed}, u ∈ addTerm t x → u ∈ x ∨ u.2 = t.2
  | [], h => .inr (by simp_all [addTerm])
  | v :: x, h => by
    simp only [addTerm] at h
    split_ifs at h with hv
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr hv
      · exact .inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inl List.mem_cons_self
      · exact (mem_addTerm h).imp (List.mem_cons_of_mem _) id

omit [DecidableEq S] in
lemma pairwise_addTerm (t : S × RawWord V numRed) :
    ∀ {x : RawElt S V numRed}, x.Pairwise (·.2 ≠ ·.2) → (addTerm t x).Pairwise (·.2 ≠ ·.2)
  | [], _ => List.pairwise_singleton _ _
  | v :: x, h => by
    rw [List.pairwise_cons] at h
    simp only [addTerm]
    split_ifs with hv
    · exact List.pairwise_cons.2 h
    · refine List.pairwise_cons.2 ⟨fun u hu => ?_, pairwise_addTerm t h.2⟩
      rcases mem_addTerm hu with hu | hu
      · exact h.1 u hu
      · rwa [hu]

/-- The normalization loop collects pairwise distinct words, each of which has no plan or one
whose steps fail. -/
theorem normalizeLoop_spec (work done : RawElt S V numRed)
    (hd : done.Pairwise (·.2 ≠ ·.2)) (hg : ∀ t ∈ done, plan (Γ := Γ) t.2 = none ∨
      ∃ (c : S) (steps : _), plan (Γ := Γ) t.2 = some steps ∧
        applySteps θ P steps (c, t.2) = none) :
    (normalizeLoop θ P work done).Pairwise (·.2 ≠ ·.2) ∧
      ∀ t ∈ normalizeLoop θ P work done, plan (Γ := Γ) t.2 = none ∨
        ∃ (c : S) (steps : _), plan (Γ := Γ) t.2 = some steps ∧
          applySteps θ P steps (c, t.2) = none := by
  fun_induction normalizeLoop θ P work done with
  | case1 => exact ⟨hd, hg⟩
  | case2 _ _ _ _ ih => exact ih hd hg
  | case4 _ _ _ _ _ _ _ _ ih => exact ih hd hg
  | case3 _ t _ _ hp ih =>
    refine ih (pairwise_addTerm t hd) fun u hu => (mem_addTerm hu).elim (hg u) fun h => ?_
    exact .inl (h ▸ hp)
  | case5 _ t _ _ steps hp hs ih =>
    refine ih (pairwise_addTerm t hd) fun u hu => (mem_addTerm hu).elim (hg u) fun h => ?_
    exact .inr ⟨t.1, steps, h ▸ hp, h ▸ hs⟩

/-- **The output of normalization.** Its words are pairwise distinct, and each of them has no plan
(so is in normal form, `exists_eq_normalForm_of_plan_eq_none`) or has a plan whose steps fail. -/
theorem normalize_spec (x : RawElt S V numRed) :
    (normalize θ P x).Pairwise (·.2 ≠ ·.2) ∧
      ∀ t ∈ normalize θ P x, plan (Γ := Γ) t.2 = none ∨
        ∃ (c : S) (steps : _), plan (Γ := Γ) t.2 = some steps ∧
          applySteps θ P steps (c, t.2) = none :=
  normalizeLoop_spec θ P x [] .nil (by simp)

/-- A word in the output of normalization, on which the steps of the plan do not fail, is a
crossing word of the basis after sorted dots on black strands. -/
theorem exists_eq_normalForm_of_mem_normalize {x : RawElt S V numRed}
    {t : S × RawWord V numRed} (ht : t ∈ normalize θ P x) {Y : List (StrandData V numRed)}
    (hY : t.2.target? = some Y) (hs : ∀ (c : S) steps, plan (Γ := Γ) t.2 = some steps →
      applySteps θ P steps (c, t.2) ≠ none) :
    ∃ u ds : List ℕ, t.2.gens = u.map .cross ++ ds.map .dot ∧ ds.Pairwise (· ≥ ·) ∧
      (∀ p ∈ ds, isRedAt t.2.src p = false) ∧ isBasisWord t.2.src Y u = true := by
  rcases (normalize_spec θ P x).2 t ht with h | ⟨c, steps, hp, hf⟩
  · exact exists_eq_normalForm_of_plan_eq_none hY h
  · exact absurd hf (hs c steps hp)

end Output

end KLRW.Straightening
