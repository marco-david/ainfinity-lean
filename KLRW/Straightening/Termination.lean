/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.Planner
public import Mathlib.Data.List.Shortlex

/-! # Termination of straightening

Every plan of the planner `plan` makes the raw word smaller in a well-founded order, together
with all the correction terms its rules produce. So the normalization loop of
`KLRW.Straightening.Normalize` terminates without fuel.

## The order

Generators are ordered by `RawGen.KeyLT`: dots before crossings, dots by position, crossings by
position. Generator lists are ordered by `StraightenLT`: first by the number of crossings, then,
in *time order* (the reverse of the list order, so the first generator applied comes first), by
the shortlex order (`List.Shortlex`) for `RawGen.KeyLT`. It is well-founded
(`wellFounded_straightenLT`). The rules decrease it as follows (in time order):

* `dotOnRed`, `crossTwoRed`: no term is left;
* the rules that move a dot to before a crossing: the first changed letter goes from a crossing
  to a dot; the corrections have one crossing less;
* `dotDotComm`, applied to two unsorted dots, and `crossCrossComm`, applied to crossings
  `a b` with `a > b + 1`: the first letter becomes smaller;
* bigons: the replacements have no crossing;
* braids: `(k+1) k (k+1)` → `k (k+1) k` starts with a smaller letter; the corrections have no
  crossing.

The braid plan `(i+1) i (i-1) … m (i+1)` first commutes the last letter to the left, which makes
the word larger, but only after the place where the braid move then makes it smaller; so the
plan as a whole decreases. Such a step, which replaces a sub-word by one with fewer crossings or
with the same length and number of crossings and a smaller first letter (in time order), is a
`StepLT`, and the decrease is shown at the first letter of the sub-word in time order
(`straightenLT_of_stepLT`).

## Main statements

* `wellFounded_straightenLT`: the order is well-founded.
* `LocalRule.stepLT_of_rhs`: every rule replaces its sub-word by smaller words, the two
  commutations provided they are applied in the decreasing direction.
* `straightenLT_of_mem_applySteps_plan`: every word produced by a plan of the planner is smaller
  than the word it was applied to.
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} {numRed : ℕ}

/-! ## The order -/

/-- Whether the raw generator is a crossing. -/
def RawGen.isCross : RawGen → Bool
  | .dot _ => false
  | .cross _ => true

/-- The key that orders raw generators: `(0, p)` for a dot on the strand `p` and `(1, k)` for the
crossing at `k`. -/
def RawGen.key : RawGen → ℕ × ℕ
  | .dot p => (0, p)
  | .cross k => (1, k)

/-- The order on raw generators: dots before crossings, dots by position and crossings by
position (the lexicographic order of `RawGen.key`). -/
def RawGen.KeyLT : RawGen → RawGen → Prop :=
  InvImage (Prod.Lex (· < ·) (· < ·)) RawGen.key

lemma RawGen.wellFounded_keyLT : WellFounded RawGen.KeyLT :=
  InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt)

lemma RawGen.keyLT_dot_cross (p k : ℕ) : RawGen.KeyLT (.dot p) (.cross k) :=
  Prod.Lex.left _ _ Nat.zero_lt_one

lemma RawGen.keyLT_dot_dot {p q : ℕ} (h : p < q) : RawGen.KeyLT (.dot p) (.dot q) :=
  Prod.Lex.right _ h

lemma RawGen.keyLT_cross_cross {k l : ℕ} (h : k < l) : RawGen.KeyLT (.cross k) (.cross l) :=
  Prod.Lex.right _ h

/-- The order of straightening on lists of generators (in list order, the head applied last):
`u` is smaller than `v` if it has fewer crossings, or as many crossings and its reverse (the
generators in time order) is smaller in the shortlex order for `RawGen.KeyLT`. -/
def StraightenLT (u v : List RawGen) : Prop :=
  Prod.Lex (· < ·) (List.Shortlex RawGen.KeyLT) (u.countP RawGen.isCross, u.reverse)
    (v.countP RawGen.isCross, v.reverse)

/-- **The order of straightening is well-founded.** -/
theorem wellFounded_straightenLT : WellFounded StraightenLT :=
  InvImage.wf (fun u : List RawGen => (u.countP RawGen.isCross, u.reverse))
    (WellFounded.prod_lex wellFounded_lt (List.Shortlex.wf RawGen.wellFounded_keyLT))

lemma straightenLT_of_countP_lt {u v : List RawGen}
    (h : u.countP RawGen.isCross < v.countP RawGen.isCross) : StraightenLT u v :=
  Prod.Lex.left _ _ h

/-- Two lists of the same length and number of crossings that agree after a position, where the
first has a smaller generator: the first is smaller. -/
lemma straightenLT_of_eq_append {A A' B : List RawGen} {a a' : RawGen}
    (hl : A'.length = A.length)
    (hc : (A' ++ a' :: B).countP RawGen.isCross = (A ++ a :: B).countP RawGen.isCross)
    (h : RawGen.KeyLT a' a) : StraightenLT (A' ++ a' :: B) (A ++ a :: B) := by
  unfold StraightenLT
  rw [hc]
  refine Prod.Lex.right _ (List.Shortlex.of_lex (by simp [hl]) ?_)
  simpa only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
    using List.Lex.append_left _ (List.Lex.rel h) B.reverse

/-! ## Steps that decrease in every context -/

/-- The sub-word `s` may be replaced by `s'` in a decreasing step: `s'` has fewer crossings, or it
has the same length and number of crossings and a smaller last generator (the first one applied).
Such a replacement makes every word that contains `s` smaller (`straightenLT_of_stepLT`). -/
def StepLT (s' s : List RawGen) : Prop :=
  s'.countP RawGen.isCross < s.countP RawGen.isCross ∨
    s'.length = s.length ∧ s'.countP RawGen.isCross = s.countP RawGen.isCross ∧
      ∃ A' A a' a, s' = A' ++ [a'] ∧ s = A ++ [a] ∧ RawGen.KeyLT a' a

lemma stepLT_pair {x x' y y' : RawGen}
    (hc : [x', y'].countP RawGen.isCross = [x, y].countP RawGen.isCross)
    (h : RawGen.KeyLT y' y) : StepLT [x', y'] [x, y] :=
  .inr ⟨rfl, hc, [x'], [x], y', y, rfl, rfl, h⟩

lemma stepLT_triple {x x' y y' z z' : RawGen}
    (hc : [x', y', z'].countP RawGen.isCross = [x, y, z].countP RawGen.isCross)
    (h : RawGen.KeyLT z' z) : StepLT [x', y', z'] [x, y, z] :=
  .inr ⟨rfl, hc, [x', y'], [x, y], z', z, rfl, rfl, h⟩

section Rules

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- **Every rule decreases.** Each replacement word of a rule is a decreasing step for its
sub-word; for the two commutations this needs that they are applied in the decreasing direction,
i.e. that the first generator of the sub-word (in list order) is the smaller one. -/
theorem LocalRule.stepLT_of_rhs {rule : LocalRule} {st : List (StrandData V numRed)}
    {sub : List RawGen} {rhs : List (S × List RawGen)} (h : rule.rhs θ P st sub = some rhs)
    (hsym : rule = .crossCrossComm ∨ rule = .dotDotComm →
      ∀ a b, sub = [a, b] → RawGen.KeyLT a b) :
    ∀ e ∈ rhs, StepLT e.2 sub := by
  cases rule <;> unfold LocalRule.rhs at h <;> split at h <;> try simp only [reduceCtorEq,
    or_self, or_false, or_true, false_implies, forall_const] at hsym
  all_goals
    repeat' split at h
  all_goals try contradiction
  all_goals
    try simp only [Option.some.injEq] at h
  all_goals
    subst h
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at he
  all_goals try obtain ⟨rfl, rfl, -⟩ : _ = _ + 1 ∧ _ = _ + 1 ∧ _ := by assumption
  all_goals
    rcases he with rfl | he
    all_goals try obtain ⟨_, -, rfl⟩ := he
    all_goals first
    | (refine .inl ?_; simp [RawGen.isCross, List.countP_replicate]; done)
    | exact stepLT_pair rfl (RawGen.keyLT_dot_cross _ _)
    | exact stepLT_pair rfl (hsym _ _ rfl)
    | exact stepLT_triple rfl (RawGen.keyLT_cross_cross (Nat.lt_succ_self _))

end Rules

lemma take_append_take_drop_append_drop (l : List RawGen) (pos len : ℕ) :
    l.take pos ++ (l.drop pos).take len ++ l.drop (pos + len) = l := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

lemma drop_append_eq_drop_append {A B D : List RawGen} {q : ℕ} (hl : A.length = B.length)
    (hq : A.length ≤ q) : (A ++ D).drop q = (B ++ D).drop q := by
  have h1 : A.drop q = [] := List.drop_eq_nil_of_le hq
  have h2 : B.drop q = [] := List.drop_eq_nil_of_le (hl ▸ hq)
  rw [List.drop_append, List.drop_append, h1, h2, hl]

lemma countP_replace (l e : List RawGen) (pos len : ℕ) :
    (l.take pos ++ e ++ l.drop (pos + len)).countP RawGen.isCross +
      ((l.drop pos).take len).countP RawGen.isCross =
    l.countP RawGen.isCross + e.countP RawGen.isCross := by
  conv_rhs => rw [← take_append_take_drop_append_drop l pos len]
  simp only [List.countP_append]
  omega

/-- If the sub-list of length `len` at `pos` ends with `a`, then the list from position
`pos + len - 1` on is `a` followed by the list after the sub-list. -/
lemma drop_add_sub_one_eq_cons {l A : List RawGen} {a : RawGen} {pos len : ℕ}
    (hs : (l.drop pos).take len = A ++ [a]) (hA : A.length + 1 = len) :
    l.drop (pos + len - 1) = a :: l.drop (pos + len) := by
  have hl := congrArg List.length hs
  simp only [List.length_take, List.length_drop, List.length_append,
    List.length_singleton] at hl
  conv_lhs => rw [← take_append_take_drop_append_drop l pos len, hs, List.append_assoc,
    List.append_assoc, List.singleton_append, ← List.append_assoc]
  exact List.drop_left' (by simp; omega)

/-- **A decreasing step decreases the word.** Replacing the sub-list of length `len` at `pos` of
`g'` by `e`, a decreasing step for it, gives a list smaller than every list `g` with the length and
number of crossings of `g'` that agrees with `g'` from the last generator of the sub-list on. -/
theorem straightenLT_of_stepLT {g g' e : List RawGen} {pos len : ℕ}
    (hlen : pos + len ≤ g'.length) (hl : g'.length = g.length)
    (hc : g'.countP RawGen.isCross = g.countP RawGen.isCross)
    (hd : g'.drop (pos + len - 1) = g.drop (pos + len - 1))
    (h : StepLT e ((g'.drop pos).take len)) :
    StraightenLT (g'.take pos ++ e ++ g'.drop (pos + len)) g := by
  have hcnt := countP_replace g' e pos len
  rcases h with h | ⟨hle, hce, A', A, a', a, rfl, hs, ha⟩
  · exact straightenLT_of_countP_lt (by omega)
  have hA := congrArg List.length hs
  simp only [List.length_append, List.length_singleton, List.length_take,
    List.length_drop] at hA hle
  have hD : g'.drop (pos + len - 1) = a :: g'.drop (pos + len) :=
    drop_add_sub_one_eq_cons hs (by omega)
  have hg : g = g.take (pos + len - 1) ++ a :: g'.drop (pos + len) := by
    rw [← hD, hd, List.take_append_drop]
  have he : g'.take pos ++ (A' ++ [a']) ++ g'.drop (pos + len) =
      (g'.take pos ++ A') ++ a' :: g'.drop (pos + len) := by simp
  rw [he, hg]
  refine straightenLT_of_eq_append (by simp; omega) ?_ ha
  rw [← he, ← hg]
  omega

/-! ## Applying the steps of a plan -/

section Steps

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- The words produced by `applyAt` replace the sub-word by the words of the right-hand side. -/
lemma applyAt_eq_some {rule : LocalRule} {pos len : ℕ} {w : RawWord V numRed}
    {x : RawElt S V numRed} (h : applyAt θ P rule pos len w = some x) :
    ∃ st rhs, rule.rhs θ P st ((w.gens.drop pos).take len) = some rhs ∧
      x = rhs.map fun e => (e.1, ⟨w.src, w.gens.take pos ++ e.2 ++ w.gens.drop (pos + len)⟩) := by
  simp only [applyAt] at h
  split at h
  · simp at h
  · split at h
    · split_ifs at h
      cases h
      exact ⟨_, _, by assumption, rfl⟩
    · simp at h

lemma LocalRule.rhs_crossCrossComm {st : List (StrandData V numRed)} {sub : List RawGen}
    {rhs : List (S × List RawGen)} (h : LocalRule.crossCrossComm.rhs θ P st sub = some rhs) :
    ∃ k l, sub = [.cross l, .cross k] ∧ rhs = [(1, [.cross k, .cross l])] := by
  unfold LocalRule.rhs at h
  split at h <;> try contradiction
  split_ifs at h
  cases h
  exact ⟨_, _, rfl, rfl⟩

/-- A step of a plan with a single step: the words it produces are among those of `applyAt`. -/
lemma applySteps_singleton {s : ℕ × ℕ × LocalRule} {t : S × RawWord V numRed}
    {x : RawElt S V numRed} (h : applySteps θ P [s] t = some x) :
    ∃ y, applyAt θ P s.2.2 s.1 s.2.1 t.2 = some y ∧ ∀ u ∈ x, ∃ v ∈ y, u.2 = v.2 := by
  simp only [applySteps] at h
  split at h
  · simp at h
  · cases h
    exact ⟨_, by assumption, by simp⟩
  · refine ⟨_, by assumption, fun u hu => ?_⟩
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    simp only [RawElt.smul, List.singleton_append, List.mem_cons, List.mem_map] at hu
    rcases hu with rfl | ⟨v, hv, rfl⟩
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨v, List.mem_cons_of_mem _ hv, rfl⟩

/-- A commutation applied at `p` keeps the length, the number of crossings and the generators
from `p + 2` on. -/
lemma applyAt_crossCrossComm {p q : ℕ} {w : RawWord V numRed} {x : RawElt S V numRed}
    (h : applyAt θ P .crossCrossComm p 2 w = some x) (hq : p + 2 ≤ q) :
    ∃ w', x = [(1, w')] ∧ w'.gens.length = w.gens.length ∧
      w'.gens.countP RawGen.isCross = w.gens.countP RawGen.isCross ∧
      w'.gens.drop q = w.gens.drop q := by
  obtain ⟨st, rhs, hrhs, rfl⟩ := applyAt_eq_some θ P h
  obtain ⟨k, l, hs, rfl⟩ := LocalRule.rhs_crossCrossComm θ P hrhs
  have hc := countP_replace w.gens [.cross k, .cross l] p 2
  have hl := congrArg List.length hs
  have hkl : [RawGen.cross l, .cross k].countP RawGen.isCross =
      [RawGen.cross k, .cross l].countP RawGen.isCross := rfl
  rw [hs] at hc
  simp only [List.length_take, List.length_drop, List.length_cons, List.length_nil] at hl
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_take, List.length_cons, List.length_nil,
      List.length_drop]
    omega
  · change (w.gens.take p ++ [RawGen.cross k, .cross l] ++ w.gens.drop (p + 2)).countP _ = _
    omega
  conv_rhs => rw [← take_append_take_drop_append_drop w.gens p 2, hs]
  exact drop_append_eq_drop_append (by simp) (by simp; omega)

/-- Commutations applied at positions before `q - 1` keep the length, the number of crossings and
the generators from `q` on; the remaining steps then apply to the resulting main term. -/
lemma applySteps_append_of_crossCrossComm {q : ℕ} :
    ∀ {comms rest : List (ℕ × ℕ × LocalRule)} {t : S × RawWord V numRed} {x : RawElt S V numRed},
    (∀ s ∈ comms, s.2 = (2, .crossCrossComm) ∧ s.1 + 2 ≤ q) →
    applySteps θ P (comms ++ rest) t = some x →
    ∃ t' : S × RawWord V numRed, (comms = [] → t' = t) ∧
      t'.2.gens.length = t.2.gens.length ∧
      t'.2.gens.countP RawGen.isCross = t.2.gens.countP RawGen.isCross ∧
      t'.2.gens.drop q = t.2.gens.drop q ∧ applySteps θ P rest t' = some x
  | [], _, t, _, _, h => ⟨t, fun _ => rfl, rfl, rfl, rfl, h⟩
  | ⟨p, len, r⟩ :: comms, rest, t, x, hc, h => by
    obtain ⟨hs, hpq⟩ := hc _ List.mem_cons_self
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    cases hy : applyAt θ P .crossCrossComm p 2 t.2 with
    | none => simp [applySteps, hy] at h
    | some y =>
      obtain ⟨w', rfl, hl, hcnt, hd⟩ := applyAt_crossCrossComm θ P hy hpq
      simp only [List.cons_append, applySteps, hy, RawElt.smul, List.map_nil,
        List.append_nil, Option.map_id'] at h
      obtain ⟨t', -, hl', hc', hd', h'⟩ :=
        applySteps_append_of_crossCrossComm (fun s hs => hc s (List.mem_cons_of_mem _ hs)) h
      exact ⟨t', by simp, hl'.trans hl, hc'.trans hcnt, hd'.trans hd, h'⟩

/-- **The steps of a plan decrease.** Steps that consist of commutations before the position
`pos + len - 1` and then a rule at `pos` give words smaller than the word they are applied to,
provided the rule is applied in the decreasing direction if it is a commutation (then without
commutations before it). -/
theorem straightenLT_of_applySteps {comms : List (ℕ × ℕ × LocalRule)} {pos len : ℕ}
    {rule : LocalRule} {t : S × RawWord V numRed} {x : RawElt S V numRed}
    (hc : ∀ s ∈ comms, s.2 = (2, .crossCrossComm) ∧ s.1 + 2 ≤ pos + len - 1)
    (hlen : pos + len ≤ t.2.gens.length)
    (hsym : rule = .crossCrossComm ∨ rule = .dotDotComm →
      comms = [] ∧ ∀ a b, (t.2.gens.drop pos).take len = [a, b] → RawGen.KeyLT a b)
    (h : applySteps θ P (comms ++ [(pos, len, rule)]) t = some x) :
    ∀ u ∈ x, StraightenLT u.2.gens t.2.gens := by
  intro u hu
  obtain ⟨t', ht, hl, hcnt, hd, h'⟩ := applySteps_append_of_crossCrossComm θ P hc h
  obtain ⟨y, hy, huy⟩ := applySteps_singleton θ P h'
  obtain ⟨st, rhs, hrhs, rfl⟩ := applyAt_eq_some θ P hy
  obtain ⟨v, hv, huv⟩ := huy u hu
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
  rw [huv]
  refine straightenLT_of_stepLT (hl ▸ hlen) hl hcnt hd (LocalRule.stepLT_of_rhs θ P hrhs ?_ e he)
  intro hr
  obtain ⟨hn, hs⟩ := hsym hr
  rw [ht hn]
  exact hs

end Steps

/-! ## The plans of the planner -/

section Planner

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

lemma findRed_eq_some {n : ℕ} :
    ∀ {reds : List ℕ} {j : ℕ} {ops : List RawGen} {i : ℕ} {r : LocalRule},
    findRed n reds j ops = some (i, r) →
      (r = .dotOnRed ∨ r = .crossTwoRed) ∧ j ≤ i ∧ i < j + ops.length
  | _, _, [], _, _, h => by simp [findRed] at h
  | reds, j, .dot p :: ops, i, r, h => by
    simp only [findRed] at h
    split_ifs at h
    · cases h
      simp
    · have := findRed_eq_some h
      exact ⟨this.1, by simp; omega⟩
  | reds, j, .cross k :: ops, i, r, h => by
    simp only [findRed] at h
    split at h
    · cases h
      simp
    all_goals
      have := findRed_eq_some h
      exact ⟨this.1, by simp; omega⟩

lemma dotBackRule_ne (st : List (StrandData V numRed)) (k p : ℕ) :
    dotBackRule st k p ≠ .crossCrossComm ∧ dotBackRule st k p ≠ .dotDotComm := by
  unfold dotBackRule
  split_ifs <;> simp

lemma findDotBack_eq_some {st : ℕ → List (StrandData V numRed)} {j : ℕ} {ops : List RawGen}
    {i : ℕ} {r : LocalRule} (h : findDotBack st j ops = some (i, r)) :
    (r ≠ .crossCrossComm ∧ r ≠ .dotDotComm) ∧ j ≤ i ∧ i + 2 ≤ j + ops.length := by
  fun_induction findDotBack st j ops with
  | case1 =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, le_rfl, by simp⟩
    split_ifs
    · simp
    · exact dotBackRule_ne _ _ _
  | case2 _ _ _ _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih h
    exact ⟨h₁, by omega, by simp; omega⟩
  | case3 => simp at h

lemma findDotDot_eq_some {j : ℕ} {ops : List RawGen} {i : ℕ} (h : findDotDot j ops = some i) :
    j ≤ i ∧ ∃ a b rest, ops.drop (i - j) = .dot a :: .dot b :: rest ∧ b < a := by
  fun_induction findDotDot j ops with
  | case1 j a b ops hab =>
    obtain rfl := Option.some.inj h
    exact ⟨le_rfl, a, b, ops, by simp, hab⟩
  | case2 j a b ops _ ih =>
    obtain ⟨h₁, a', b', rest, hd, hab⟩ := ih h
    refine ⟨by omega, a', b', rest, ?_, hab⟩
    rw [show i - j = i - (j + 1) + 1 by omega, List.drop_succ_cons]
    exact hd
  | case3 => simp at h

lemma bigonRule_ne (st : List (StrandData V numRed)) (k : ℕ) :
    bigonRule (Γ := Γ) st k ≠ .crossCrossComm ∧ bigonRule (Γ := Γ) st k ≠ .dotDotComm := by
  unfold bigonRule
  split <;> (try split_ifs) <;> simp

lemma braidRule_ne (st : List (StrandData V numRed)) (k : ℕ) :
    braidRule (Γ := Γ) st k ≠ .crossCrossComm ∧ braidRule (Γ := Γ) st k ≠ .dotDotComm := by
  unfold braidRule
  split <;> (try split_ifs) <;> simp

/-- The description of the plans of `findCross` (`findCross_eq_some`) passes from the tail of a
list to the list. -/
lemma findCross_spec_cons {steps : List (ℕ × ℕ × LocalRule)} {j : ℕ} {g : RawGen}
    {ops : List RawGen}
    (h : (∃ i r, steps = [(i, 2, r)] ∧ j + 1 ≤ i ∧ i + 2 ≤ j + 1 + ops.length ∧
        ((r ≠ .crossCrossComm ∧ r ≠ .dotDotComm) ∨ r = .crossCrossComm ∧
          ∃ a b rest, ops.drop (i - (j + 1)) = .cross a :: .cross b :: rest ∧ b < a)) ∨
      ∃ i n r, steps = ((List.range (n - 1)).map fun q => (i + n - q, 2, .crossCrossComm)) ++
        [(i, 3, r)] ∧ (r ≠ .crossCrossComm ∧ r ≠ .dotDotComm) ∧ j + 1 ≤ i ∧
          i + 3 ≤ j + 1 + ops.length) :
    (∃ i r, steps = [(i, 2, r)] ∧ j ≤ i ∧ i + 2 ≤ j + (g :: ops).length ∧
      ((r ≠ .crossCrossComm ∧ r ≠ .dotDotComm) ∨ r = .crossCrossComm ∧
        ∃ a b rest, (g :: ops).drop (i - j) = .cross a :: .cross b :: rest ∧ b < a)) ∨
    ∃ i n r, steps = ((List.range (n - 1)).map fun q => (i + n - q, 2, .crossCrossComm)) ++
      [(i, 3, r)] ∧ (r ≠ .crossCrossComm ∧ r ≠ .dotDotComm) ∧ j ≤ i ∧
        i + 3 ≤ j + (g :: ops).length := by
  rcases h with ⟨i, r, rfl, h₁, h₂, h₃⟩ | ⟨i, n, r, rfl, h₁, h₂, h₃⟩
  · refine .inl ⟨i, r, rfl, by omega, by simp; omega, ?_⟩
    rwa [show i - j = i - (j + 1) + 1 by omega, List.drop_succ_cons]
  · exact .inr ⟨i, n, r, rfl, h₁, by omega, by simp; omega⟩

/-- The plans of `findCross`: a single step (a bigon, or a commutation `a b` → `b a` with
`b < a` in time order), or the commutations and the braid move of a braid plan. -/
lemma findCross_eq_some {st : ℕ → List (StrandData V numRed)} {j : ℕ} {ops : List RawGen}
    {steps : List (ℕ × ℕ × LocalRule)} (h : findCross (Γ := Γ) st j ops = some steps) :
    (∃ i r, steps = [(i, 2, r)] ∧ j ≤ i ∧ i + 2 ≤ j + ops.length ∧
      ((r ≠ .crossCrossComm ∧ r ≠ .dotDotComm) ∨
        r = .crossCrossComm ∧ ∃ a b rest, ops.drop (i - j) = .cross a :: .cross b :: rest ∧
          b < a)) ∨
    ∃ i n r, steps = ((List.range (n - 1)).map fun q => (i + n - q, 2, .crossCrossComm)) ++
      [(i, 3, r)] ∧ (r ≠ .crossCrossComm ∧ r ≠ .dotDotComm) ∧ j ≤ i ∧ i + 3 ≤ j + ops.length := by
  fun_induction findCross (Γ := Γ) st j ops with
  | case1 => exact .inl ⟨_, _, (Option.some.inj h).symm, le_rfl, by simp, .inl (bigonRule_ne _ _)⟩
  | case2 j a b ops _ hab =>
    exact .inl ⟨_, _, (Option.some.inj h).symm, le_rfl, by simp,
      .inr ⟨rfl, a, b, ops, by simp, by omega⟩⟩
  | case3 j a b ops _ _ r hr =>
    have hlen : r - 1 < ops.length :=
      (List.getElem?_eq_some_iff.1 ((List.head?_drop ..).symm.trans hr.2)).1
    exact .inr ⟨_, _, _, (Option.some.inj h).symm, braidRule_ne _ _, le_rfl, by simp; omega⟩
  | case4 _ _ _ _ _ _ _ _ ih => exact findCross_spec_cons (ih h)
  | case5 _ _ _ _ ih => exact findCross_spec_cons (ih h)
  | case6 => simp at h

end Planner

/-! ## Plans decrease -/

section Plan

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- Two generators at the time index `i` are the sub-list of length `2` at the list position
`g.length - i - 2`, in the other order. -/
lemma take_drop_eq_of_drop_reverse {g rest : List RawGen} {i : ℕ} {x y : RawGen}
    (h : g.reverse.drop i = x :: y :: rest) : (g.drop (g.length - i - 2)).take 2 = [y, x] := by
  rw [List.drop_reverse, List.reverse_eq_iff] at h
  have hl := congrArg List.length h
  simp only [List.length_take, List.reverse_cons, List.length_append, List.length_reverse,
    List.length_singleton] at hl
  have ht : (g.take (g.length - i)).drop (g.length - i - 2) =
      (g.drop (g.length - i - 2)).take 2 := by
    rw [List.drop_take, show g.length - i - (g.length - i - 2) = 2 by omega]
  rw [← ht, h, show g.length - i - 2 = rest.reverse.length by simp; omega]
  simp

/-- A plan with one step, given in time order: the step decreases. -/
lemma straightenLT_of_applySteps_singleton {i len : ℕ} {rule : LocalRule}
    {t : S × RawWord V numRed} {x : RawElt S V numRed} (hlen : i + len ≤ t.2.gens.length)
    (hsym : rule = .crossCrossComm ∨ rule = .dotDotComm → ∀ a b,
      (t.2.gens.drop (t.2.gens.length - i - len)).take len = [a, b] → RawGen.KeyLT a b)
    (h : applySteps θ P [(t.2.gens.length - i - len, len, rule)] t = some x) :
    ∀ u ∈ x, StraightenLT u.2.gens t.2.gens :=
  straightenLT_of_applySteps θ P (comms := []) (by simp) (by omega) (fun hr => ⟨rfl, hsym hr⟩) h

/-- A commutation of two generators found at the time index `i` is applied in the decreasing
direction. -/
lemma keyLT_of_drop_reverse {g rest : List RawGen} {i : ℕ} {x y : RawGen}
    (h : g.reverse.drop i = x :: y :: rest) (hxy : RawGen.KeyLT y x) :
    ∀ a b, (g.drop (g.length - i - 2)).take 2 = [a, b] → RawGen.KeyLT a b := by
  intro a b hab
  rw [take_drop_eq_of_drop_reverse h, List.cons.injEq, List.cons.injEq] at hab
  obtain ⟨rfl, rfl, -⟩ := hab
  exact hxy

/-- The step for a red pattern found by `findRed` decreases. -/
lemma straightenLT_of_findRed {n : ℕ} {reds : List ℕ} {t : S × RawWord V numRed} {j : ℕ}
    {r : LocalRule} {x : RawElt S V numRed} (hf : findRed n reds 0 t.2.gens.reverse = some (j, r))
    (h : applySteps θ P [(t.2.gens.length - j - 1, 1, r)] t = some x) :
    ∀ u ∈ x, StraightenLT u.2.gens t.2.gens := by
  obtain ⟨hr, -, hi⟩ := findRed_eq_some hf
  refine straightenLT_of_applySteps_singleton θ P (by simp at hi; omega) ?_ h
  rcases hr with rfl | rfl <;> simp

/-- The step for a dot after a crossing found by `findDotBack` decreases. -/
lemma straightenLT_of_findDotBack {st : ℕ → List (StrandData V numRed)}
    {t : S × RawWord V numRed} {j : ℕ} {r : LocalRule} {x : RawElt S V numRed}
    (hf : findDotBack st 0 t.2.gens.reverse = some (j, r))
    (h : applySteps θ P [(t.2.gens.length - j - 2, 2, r)] t = some x) :
    ∀ u ∈ x, StraightenLT u.2.gens t.2.gens := by
  obtain ⟨hr, -, hi⟩ := findDotBack_eq_some hf
  refine straightenLT_of_applySteps_singleton θ P (by simp at hi; omega) ?_ h
  simp [hr.1, hr.2]

/-- The commutation of two dots found by `findDotDot` decreases. -/
lemma straightenLT_of_findDotDot {t : S × RawWord V numRed} {i : ℕ} {x : RawElt S V numRed}
    (hf : findDotDot 0 t.2.gens.reverse = some i)
    (h : applySteps θ P [(t.2.gens.length - i - 2, 2, .dotDotComm)] t = some x) :
    ∀ u ∈ x, StraightenLT u.2.gens t.2.gens := by
  obtain ⟨-, a, b, rest, hd, hab⟩ := findDotDot_eq_some hf
  simp only [Nat.sub_zero] at hd
  refine straightenLT_of_applySteps_singleton θ P ?_
    (fun _ => keyLT_of_drop_reverse hd (RawGen.keyLT_dot_dot hab)) h
  have := congrArg List.length hd
  simp only [List.length_drop, List.length_reverse, List.length_cons] at this
  omega

/-- The plans of `findCross` decrease. -/
lemma straightenLT_of_findCross {st : ℕ → List (StrandData V numRed)}
    {t : S × RawWord V numRed} {cs : List (ℕ × ℕ × LocalRule)} {x : RawElt S V numRed}
    (hcs : findCross (Γ := Γ) st 0 t.2.gens.reverse = some cs)
    (h : applySteps θ P (cs.map fun s => (t.2.gens.length - s.1 - s.2.1, s.2.1, s.2.2)) t =
      some x) :
    ∀ u ∈ x, StraightenLT u.2.gens t.2.gens := by
  rcases findCross_eq_some hcs with ⟨i, r, rfl, -, hi, hr⟩ | ⟨i, n, r, rfl, hr, -, hi⟩
  · refine straightenLT_of_applySteps_singleton θ P (by simpa using hi) ?_ h
    rcases hr with hr | ⟨rfl, a, b, rest, hd, hab⟩
    · simp [hr.1, hr.2]
    · simp only [Nat.sub_zero] at hd
      exact fun _ => keyLT_of_drop_reverse hd (RawGen.keyLT_cross_cross hab)
  simp only [List.length_reverse] at hi
  rw [List.map_append, List.map_singleton] at h
  refine straightenLT_of_applySteps θ P ?_ (by simp; omega) (by simp [hr.1, hr.2]) h
  intro s hs
  simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hs
  obtain ⟨q, hq, rfl⟩ := hs
  exact ⟨rfl, by simp; omega⟩

/-- **Every plan decreases.** The words produced by the steps of a plan of `plan` are smaller in
the order of straightening than the word they are applied to. -/
theorem straightenLT_of_mem_applySteps_plan {t : S × RawWord V numRed}
    {steps : List (ℕ × ℕ × LocalRule)} {x : RawElt S V numRed}
    (hp : plan (Γ := Γ) t.2 = some steps) (h : applySteps θ P steps t = some x) :
    ∀ u ∈ x, StraightenLT u.2.gens t.2.gens := by
  simp only [plan, List.length_reverse] at hp
  split at hp
  · cases Option.some.inj hp
    exact straightenLT_of_findRed θ P ‹_› h
  split at hp
  · cases Option.some.inj hp
    exact straightenLT_of_findDotBack θ P ‹_› h
  split at hp
  · cases Option.some.inj hp
    exact straightenLT_of_findDotDot θ P ‹_› h
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.1 hp
  exact straightenLT_of_findCross θ P hcs h

end Plan

end KLRW.Straightening
