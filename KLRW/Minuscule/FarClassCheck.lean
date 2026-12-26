/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.HeapCheck

/-! # Computing the far class of a state

The far class of a state (`KLRW/Minuscule/FarClass.lean`) is computed from its list of strands.
The computation is small enough for the kernel, so the number of states of the far class of a
concrete state is proved by `decide +kernel`, with no compiled evaluation.

The states of the far class are listed by their first strand. A strand can move to the front by
far crossings if it is far from all strands before it. The states of the class that start with
this strand are the strand, followed by a state of the far class of the other strands. So the
class is computed by recursion on the number of strands, without a search for states that were
already found.

## Main definitions

* `KLRW.Straightening.RawState.farHeads Γ st`: the strands of the list `st` that far crossings can
  move to the front, each with the list of the other strands.
* `KLRW.Straightening.RawState.farClass Γ st`: the lists obtained from `st` by exchanging
  neighbours that are far.
* `KLRW.Straightening.RawState.FarSwap Γ l l'`: the list `l'` is obtained from `l` by exchanging
  two neighbours that are far.

## Main statements

* `KLRW.Straightening.RawState.mem_farClass_iff`: the list `farClass` consists of the lists that
  are reached by exchanges of neighbours that are far.
* `KLRW.Straightening.RawState.nodup_farClass`: the list `farClass` has no duplicates.
* `KLRW.KLRWObject.mem_farClass_toList_iff`: for the list of strands of an object, `farClass`
  consists of the lists of strands of the objects of its far class.
* `KLRW.KLRWObject.card_isFarReachable`: the number of states of the far class of an object is the
  length of `farClass` of its list of strands.

## Proof

If a list starting with `a` is reached from `st` by exchanges of far neighbours, then each of the
exchanges, read backwards from the end, either moves `a` by one position or exchanges two of the
other strands. So `a` is far from all strands before it in `st`, and the other strands of `st`
reach the rest of the list. There are no duplicates because two strands that can move to the front
are different: equal strands are not far.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {numRed : ℕ}

namespace Straightening.RawState

/-- The strands of the list that far crossings can move to the front, each with the list of
the other strands: the strands that are far from all strands before them. -/
def farHeads (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    List (StrandData V numRed) → List (StrandData V numRed × List (StrandData V numRed))
  | [] => []
  | a :: l => (a, l) :: ((farHeads Γ l).filter fun x => isFar Γ a x.1).map fun x => (x.1, a :: x.2)

/-- The lists obtained from a list of strands by exchanging neighbours that are far, computed
with the recursion depth `n` (the length of the list). -/
def farClassAux (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    ℕ → List (StrandData V numRed) → List (List (StrandData V numRed))
  | 0, _ => [[]]
  | n + 1, st => (farHeads Γ st).flatMap fun x => (farClassAux Γ n x.2).map (x.1 :: ·)

/-- The far class of a list of strands: the lists obtained from it by exchanging neighbours that
are far. -/
def farClass (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (st : List (StrandData V numRed)) :
    List (List (StrandData V numRed)) :=
  farClassAux Γ st.length st

omit [DecidableEq V] [DecidableRel Γ.Adj] in
/-- The second list is obtained from the first by exchanging two neighbours that are far. This is
the effect of a far crossing on the list of strands. -/
inductive FarSwap (Γ : SimpleGraph V) :
    List (StrandData V numRed) → List (StrandData V numRed) → Prop
  /-- The first two strands are exchanged. -/
  | swap {a b : StrandData V numRed} (h : StrandData.IsFar Γ a b) (l : List (StrandData V numRed)) :
    FarSwap Γ (a :: b :: l) (b :: a :: l)
  /-- Two strands after the first one are exchanged. -/
  | cons (a : StrandData V numRed) {l l' : List (StrandData V numRed)} (h : FarSwap Γ l l') :
    FarSwap Γ (a :: l) (a :: l')

variable {a b : StrandData V numRed} {l l' r st : List (StrandData V numRed)}

/-! ## Exchanges of neighbours that are far -/

section FarSwap

omit [DecidableEq V] [DecidableRel Γ.Adj]

/-- An exchange does not change the number of strands. -/
lemma FarSwap.length_eq (h : FarSwap Γ l l') : l'.length = l.length := by
  induction h with
  | swap => rfl
  | cons _ _ ih => simp [ih]

/-- Exchanges do not change the number of strands. -/
lemma length_eq_of_reflTransGen_farSwap (h : Relation.ReflTransGen (FarSwap Γ) l l') :
    l'.length = l.length := by
  induction h with
  | refl => rfl
  | tail _ h ih => rw [h.length_eq, ih]

/-- Exchanges after the first strand. -/
lemma reflTransGen_farSwap_cons (a : StrandData V numRed)
    (h : Relation.ReflTransGen (FarSwap Γ) l l') :
    Relation.ReflTransGen (FarSwap Γ) (a :: l) (a :: l') :=
  h.lift (a :: ·) fun _ _ => .cons a

/-- Exchanging the neighbours at the positions `k` and `k + 1` is an exchange if they are far. -/
lemma farSwap_swapAdj {k : ℕ} (ha : l[k]? = some a) (hb : l[k + 1]? = some b)
    (hab : StrandData.IsFar Γ a b) : FarSwap Γ l (swapAdj k l) := by
  induction k generalizing l with
  | zero =>
    match l, ha, hb with
    | _ :: _ :: l, rfl, rfl => exact .swap hab l
  | succ k ih =>
    match l, ha, hb with
    | c :: l, ha, hb => exact .cons c (ih ha hb)

/-- An exchange, described by its position. -/
lemma farSwap_iff_exists_swapAdj :
    FarSwap Γ l l' ↔
      ∃ k a b, l[k]? = some a ∧ l[k + 1]? = some b ∧ StrandData.IsFar Γ a b ∧
        l' = swapAdj k l := by
  refine ⟨fun h => ?_, fun ⟨_, _, _, ha, hb, hab, h⟩ => h ▸ farSwap_swapAdj ha hb hab⟩
  induction h with
  | @swap a b h l => exact ⟨0, a, b, rfl, rfl, h, rfl⟩
  | cons c _ ih =>
    obtain ⟨k, a, b, ha, hb, hab, rfl⟩ := ih
    exact ⟨k + 1, a, b, ha, hb, hab, rfl⟩

end FarSwap

/-! ## The strands that can move to the front -/

/-- A strand that can move to the front is the first one, or it is far from the first one and can
move to the front of the other strands. -/
lemma mem_farHeads_cons_iff :
    (b, r) ∈ farHeads Γ (a :: l) ↔
      (b = a ∧ r = l) ∨ ∃ r', (b, r') ∈ farHeads Γ l ∧ StrandData.IsFar Γ a b ∧ r = a :: r' := by
  simp only [farHeads, List.mem_cons, Prod.mk.injEq, List.mem_map, List.mem_filter, isFar_iff,
    Prod.exists]
  grind

/-- A strand that can move to the front leaves one strand less. -/
lemma length_of_mem_farHeads (h : (b, r) ∈ farHeads Γ st) : r.length + 1 = st.length := by
  induction st generalizing r with
  | nil => simp [farHeads] at h
  | cons a l ih =>
    obtain ⟨-, rfl⟩ | ⟨r', hr', -, rfl⟩ := mem_farHeads_cons_iff.1 h
    · rfl
    · simp [ih hr']

/-- The strands in `farHeads` move to the front by exchanges. -/
lemma reflTransGen_farSwap_of_mem_farHeads (h : (b, r) ∈ farHeads Γ st) :
    Relation.ReflTransGen (FarSwap Γ) st (b :: r) := by
  induction st generalizing r with
  | nil => simp [farHeads] at h
  | cons a l ih =>
    obtain ⟨rfl, rfl⟩ | ⟨r', hr', hab, rfl⟩ := mem_farHeads_cons_iff.1 h
    · rfl
    · exact (reflTransGen_farSwap_cons a (ih hr')).tail (.swap hab r')

/-- If a strand can move to the front after an exchange, it can do so before the exchange, and the
other strands before and after the exchange differ by at most one exchange. -/
lemma FarSwap.exists_mem_farHeads (h : FarSwap Γ l l') (hr : (b, r) ∈ farHeads Γ l') :
    ∃ r', (b, r') ∈ farHeads Γ l ∧ Relation.ReflTransGen (FarSwap Γ) r' r := by
  induction h generalizing r with
  | @swap c d hcd l =>
    simp only [mem_farHeads_cons_iff] at hr ⊢
    obtain ⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨r', hr', hcb, rfl⟩, hdb, rfl⟩ := hr
    · exact ⟨c :: l, .inr ⟨l, .inl ⟨rfl, rfl⟩, hcd, rfl⟩, .refl⟩
    · exact ⟨_, .inl ⟨rfl, rfl⟩, .refl⟩
    · exact ⟨c :: d :: r', .inr ⟨_, .inr ⟨r', hr', hdb, rfl⟩, hcb, rfl⟩, .single (.swap hcd r')⟩
  | @cons c l l' h ih =>
    simp only [mem_farHeads_cons_iff] at hr ⊢
    obtain ⟨rfl, rfl⟩ | ⟨r', hr', hcb, rfl⟩ := hr
    · exact ⟨l, .inl ⟨rfl, rfl⟩, .single h⟩
    · obtain ⟨s, hs, hsr⟩ := ih hr'
      exact ⟨c :: s, .inr ⟨s, hs, hcb, rfl⟩, reflTransGen_farSwap_cons c hsr⟩

/-- A list starting with `b` is reached by exchanges if and only if `b` can move to the front and
the other strands reach the rest of the list. -/
lemma reflTransGen_farSwap_cons_iff :
    Relation.ReflTransGen (FarSwap Γ) st (b :: l) ↔
      ∃ r, (b, r) ∈ farHeads Γ st ∧ Relation.ReflTransGen (FarSwap Γ) r l := by
  refine ⟨fun h => ?_, fun ⟨r, hr, hrl⟩ =>
    (reflTransGen_farSwap_of_mem_farHeads hr).trans (reflTransGen_farSwap_cons b hrl)⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨l, mem_farHeads_cons_iff.2 (.inl ⟨rfl, rfl⟩), .refl⟩
  | head h _ ih =>
    obtain ⟨r, hr, hrl⟩ := ih
    obtain ⟨r', hr', hrr⟩ := h.exists_mem_farHeads hr
    exact ⟨r', hr', hrr.trans hrl⟩

/-- The strands that can move to the front are different. -/
lemma pairwise_fst_ne_farHeads (st : List (StrandData V numRed)) :
    (farHeads Γ st).Pairwise fun x y => x.1 ≠ y.1 := by
  induction st with
  | nil => exact .nil
  | cons a l ih =>
    refine List.pairwise_cons.2 ⟨fun x hx => ?_, List.pairwise_map.2 (ih.filter _)⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, j, ⟨rfl, hj⟩, hne, -⟩ := isFar_iff.1 (List.mem_filter.1 hy).2
    simpa [hj] using hne

/-! ## The far class -/

/-- The list `farClassAux Γ n st` consists of the lists reached from `st` by exchanges, if `n` is
the length of `st`. -/
lemma mem_farClassAux_iff {n : ℕ} (hn : st.length = n) :
    l ∈ farClassAux Γ n st ↔ Relation.ReflTransGen (FarSwap Γ) st l := by
  induction n generalizing st l with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hn
    rw [farClassAux, List.mem_singleton]
    exact ⟨fun h => h ▸ .refl, fun h =>
      List.length_eq_zero_iff.1 (length_eq_of_reflTransGen_farSwap h)⟩
  | succ n ih =>
    cases l with
    | nil =>
      refine iff_of_false (by simp [farClassAux]) fun h => ?_
      simpa [hn] using length_eq_of_reflTransGen_farSwap h
    | cons b l =>
      have h (r) (hr : (b, r) ∈ farHeads Γ st) := ih (l := l) (st := r)
        (by have := length_of_mem_farHeads hr; omega)
      simp only [farClassAux, List.mem_flatMap, List.mem_map, List.cons.injEq, Prod.exists,
        reflTransGen_farSwap_cons_iff]
      grind

/-- The list `farClass Γ st` consists of the lists reached from `st` by exchanges of neighbours
that are far. -/
theorem mem_farClass_iff :
    l ∈ farClass Γ st ↔ Relation.ReflTransGen (FarSwap Γ) st l :=
  mem_farClassAux_iff rfl

/-- The list `farClassAux Γ n st` has no duplicates. -/
lemma nodup_farClassAux (n : ℕ) (st : List (StrandData V numRed)) :
    (farClassAux Γ n st).Nodup := by
  induction n generalizing st with
  | zero => exact List.nodup_singleton _
  | succ n ih =>
    refine List.nodup_flatMap.2 ⟨fun x _ => (ih x.2).map List.cons_injective,
      (pairwise_fst_ne_farHeads st).imp fun {x y} hxy => ?_⟩
    rw [Function.onFun, List.disjoint_left]
    simp only [List.mem_map, not_exists, not_and]
    rintro _ ⟨l, -, rfl⟩ l' - h
    exact hxy (List.cons.inj h).1.symm

/-- The list `farClass Γ st` has no duplicates. -/
theorem nodup_farClass (st : List (StrandData V numRed)) : (farClass Γ st).Nodup :=
  nodup_farClassAux _ st

end Straightening.RawState

open Straightening

namespace KLRWObject

variable [Fintype V] {P : KLRWStructure Γ numRed} (X : KLRWObject P)

omit [DecidableRel Γ.Adj] in
/-- A crossing that is not of two red strands exchanges two entries of the list of strands. -/
lemma toList_afterCross {k : Fin (P.numStrands - 1)} (h : ¬ X.BothRed k) :
    (X.afterCross k).toList = swapAdj k X.toList := by
  rw [toList, toList, X.afterCross_strandSeq h, swapAdj_ofFn]

omit [DecidableRel Γ.Adj] in
/-- The exchanges of neighbours that are far in the list of strands of an object are its far
crossings. -/
lemma farSwap_toList_iff {l : List (StrandData V numRed)} :
    RawState.FarSwap Γ X.toList l ↔ ∃ k, X.IsFarCross k ∧ (X.afterCross k).toList = l := by
  rw [RawState.farSwap_iff_exists_swapAdj]
  constructor
  · rintro ⟨k, a, b, ha, hb, ⟨i, j, ⟨rfl, rfl⟩, hij⟩, rfl⟩
    have hk : k + 1 < P.numStrands := by simpa using (List.getElem?_eq_some_iff.1 hb).1
    lift k to Fin (P.numStrands - 1) using by omega
    have hf : X.IsFarCross k := ⟨i, j, (atCross_toList_eq_some_iff X k _ _).1
      (by simp [atCross, ha, hb]), hij⟩
    exact ⟨k, hf, X.toList_afterCross hf.not_bothRed⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨i, j, hat, hij⟩ := id hk
    exact ⟨k, _, _, (X.getElem?_toList_fin (adjLeft k)).trans (congrArg some hat.1),
      (X.getElem?_toList_fin (adjRight k)).trans (congrArg some hat.2),
      ⟨i, j, ⟨rfl, rfl⟩, hij⟩, X.toList_afterCross hk.not_bothRed⟩

variable {X} in
omit [DecidableRel Γ.Adj] in
/-- A word of far crossings exchanges neighbours that are far in the list of strands. -/
lemma IsFarWord.reflTransGen_farSwap {w : List (Fin (P.numStrands - 1))} (hw : X.IsFarWord w) :
    Relation.ReflTransGen (RawState.FarSwap Γ) X.toList
      (strandGenSeqEnd X (w.map .cross)).toList := by
  induction w with
  | nil => rfl
  | cons k w ih => exact (ih hw.1).tail ((farSwap_toList_iff _).2 ⟨k, hw.2, rfl⟩)

/-- For the list of strands of an object, `farClass` consists of the lists of strands of the
objects of its far class. -/
theorem mem_farClass_toList_iff {l : List (StrandData V numRed)} :
    l ∈ RawState.farClass Γ X.toList ↔ ∃ Y : KLRWObject P, X.IsFarReachable Y ∧ Y.toList = l := by
  rw [RawState.mem_farClass_iff]
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | refl => exact ⟨X, .refl X, rfl⟩
    | tail _ h ih =>
      obtain ⟨Y, hY, rfl⟩ := ih
      obtain ⟨k, hk, rfl⟩ := Y.farSwap_toList_iff.1 h
      exact ⟨Y.afterCross k, hY.afterCross hk, rfl⟩
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hY.symm
    exact hw.reflTransGen_farSwap

/-- The list `farClass` of the list of strands of an object consists of the lists of strands of the
objects of its far class. -/
lemma coe_toFinset_farClass :
    ((RawState.farClass Γ X.toList).toFinset : Set (List (StrandData V numRed))) =
      toList '' {Y | X.IsFarReachable Y} := by
  ext l
  simp [mem_farClass_toList_iff]

/-- The number of states of the far class of `X` is the number of lists in the far class of its
list of strands. -/
theorem card_isFarReachable :
    Nat.card {Y // X.IsFarReachable Y} = (RawState.farClass Γ X.toList).length := by
  rw [← List.toFinset_card_of_nodup (RawState.nodup_farClass _), ← Set.ncard_coe_finset,
    X.coe_toFinset_farClass, Set.ncard_image_of_injective _ toList_injective]
  exact Nat.card_coe_set_eq _

/-- The number of states of the far class of the object of a list of strands. -/
theorem card_isFarReachable_ofList {st : List (StrandData V numRed)}
    (hv : RawState.isValid P st = true) {n : ℕ} (h : (RawState.farClass Γ st).length = n) :
    Nat.card {Y // (ofList st hv).IsFarReachable Y} = n := by
  rw [card_isFarReachable, toList_ofList, h]

end KLRWObject

end KLRW
