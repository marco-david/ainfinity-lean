/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.Soundness
public import Std.Data.HashMap

/-! # Straightening one generator at a time, with a table

`normalize` rewrites every word of a raw element from scratch. The words of one check share most
of their sub-words, so most of that work is repeated: at 10 strands a component of 300 terms goes
through 100 000 terms. This file straightens a word one generator at a time instead. The part of
the word that has been read is kept as a combination `N` of straightened words, and the next
generator `g` replaces each word `u` of `N` by the straightening of `u` followed by `g`
(`normalizeCons`). These straightenings of "a straightened word, then one generator" are few and
cheap, and a table keeps them (`NormalTable`), so that each is computed once for all the words that
are straightened with the same table.

## Main definitions and statements

* `normalizeStepwise θ P x`: the raw element `x` straightened one generator at a time. It is the
  specification: no table occurs in it.
* `NormalTable θ P src`: a table of straightenings of words from the state `src`. It carries the
  proof that every stored value is `normalize` of its word, so a value read from the table is the
  value that would have been computed (`NormalTable.lookup_fst`).
* `normalizeStepwiseWith θ P x T`: the same computation with the table `T`, which is returned for
  the next raw element. Its result is that of `normalizeStepwise`
  (`normalizeStepwiseWith_fst`), whatever the table.
* `allZeroStepwise θ P src xs`: whether all raw elements of a list straighten to zero, with one
  table for the list; it is the test without a table (`allZeroStepwise_eq_all`).
* `allZeroStepwiseBatches θ P src f l`: the same for the lists `f a`, `a` in `l`, with one table
  for all of them; a list `f a` is computed when its turn comes
  (`allZeroStepwiseBatches_eq_all`).
* `interp_normalizeStepwise`: **soundness**. Straightening one generator at a time does not change
  the value of a raw element.
* `interp_eq_zero_of_isZero_normalizeStepwise`: so an element that straightens to zero is zero.

## Proof of soundness

The generator `g` is the element `interpGen θ P g` of the KLRW algebra: the sum of the diagrams of
`g` at all objects. A raw word followed by `g` is `interpGen θ P g` times the word
(`interpGen_mul_interp`), since the diagram of `g` at any object other than the end of the word
multiplies it to zero. So `normalizeCons` multiplies the value by `interpGen θ P g`
(`interp_normalizeCons`), by the soundness of `normalize`.

Nothing is proved here about the form of the result. Its words are words of results of
`normalize`.
-/

@[expose] public section

namespace KLRW.Straightening

open KLRWObject

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {numRed : ℕ}
variable {S : Type*}

/-! ## Adding terms -/

section AddTerms

variable [Add S]

/-- Add the terms of `x` to the raw element `acc`, one after the other, merging equal words. -/
def addTerms (x acc : RawElt S V numRed) : RawElt S V numRed :=
  x.foldl (fun acc u => addTerm u acc) acc

/-- A word of `addTerms x acc` is a word of `acc` or of `x`. -/
lemma mem_addTerms {x acc : RawElt S V numRed} {u : S × RawWord V numRed}
    (hu : u ∈ addTerms x acc) : u ∈ acc ∨ ∃ t ∈ x, u.2 = t.2 := by
  induction x generalizing acc with
  | nil => exact .inl hu
  | cons t x ih =>
    rcases ih (acc := addTerm t acc) hu with h | ⟨v, hv, h⟩
    · exact (mem_addTerm h).imp id fun h => ⟨t, List.mem_cons_self, h⟩
    · exact .inr ⟨v, List.mem_cons_of_mem _ hv, h⟩

/-- Adding terms keeps the words pairwise distinct. -/
lemma pairwise_addTerms (x : RawElt S V numRed) {acc : RawElt S V numRed}
    (h : acc.Pairwise (·.2 ≠ ·.2)) : (addTerms x acc).Pairwise (·.2 ≠ ·.2) := by
  induction x generalizing acc with
  | nil => exact h
  | cons t x ih => exact ih (pairwise_addTerm t h)

/-- A word of a sum of raw elements `f a`, collected with `addTerms`, is a word of the start or
of one of the `f a`. -/
lemma mem_foldl_addTerms {α : Type*} (f : α → RawElt S V numRed) :
    ∀ (l : List α) {acc : RawElt S V numRed} {u : S × RawWord V numRed},
      u ∈ l.foldl (fun acc a => addTerms (f a) acc) acc →
        u ∈ acc ∨ ∃ a ∈ l, ∃ v ∈ f a, u.2 = v.2
  | [], _, _, h => .inl h
  | a :: l, _, _, h => by
    rcases mem_foldl_addTerms f l h with h | ⟨b, hb, h⟩
    · exact (mem_addTerms h).imp id fun ⟨v, hv, h⟩ => ⟨a, List.mem_cons_self, v, hv, h⟩
    · exact .inr ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- A sum of raw elements collected with `addTerms` has pairwise distinct words. -/
lemma pairwise_foldl_addTerms {α : Type*} (f : α → RawElt S V numRed) :
    ∀ (l : List α) {acc : RawElt S V numRed}, acc.Pairwise (·.2 ≠ ·.2) →
      (l.foldl (fun acc a => addTerms (f a) acc) acc).Pairwise (·.2 ≠ ·.2)
  | [], _, h => h
  | a :: l, _, h => pairwise_foldl_addTerms f l (pairwise_addTerms (f a) h)

end AddTerms

variable [CommRing S] [DecidableEq S]

/-! ## The computation without a table -/

section Spec

variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- The raw element `N` followed by the generator `g`, straightened word by word: a term `(a, u)`
of `N` gives `a` times the straightening of the word `u` followed by `g`. -/
def normalizeCons (g : RawGen) (N : RawElt S V numRed) : RawElt S V numRed :=
  N.foldl (fun acc t => if t.1 = 0 then acc else
    addTerms (RawElt.smul t.1 (normalize θ P [(1, ⟨t.2.src, g :: t.2.gens⟩)])) acc) []

/-- The term `t` straightened one generator at a time: the generators of its word are read in
the order in which they are applied, and the part that has been read is kept straightened. -/
def normalizeWord (t : S × RawWord V numRed) : RawElt S V numRed :=
  t.2.gens.foldr (normalizeCons θ P) [(t.1, ⟨t.2.src, []⟩)]

/-- The raw element `x` straightened one generator at a time: the sum of its straightened
terms. -/
def normalizeStepwise (x : RawElt S V numRed) : RawElt S V numRed :=
  x.foldl (fun acc t => addTerms (normalizeWord θ P t) acc) []

end Spec

/-! ## The table -/

section Table

variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- A table of straightened words from the state `src`: the value at the generators `k` is the
straightening of the word `⟨src, k⟩`. -/
structure NormalTable (src : List (StrandData V numRed)) where
  /-- The stored straightenings, by the generators of their words. -/
  map : Std.HashMap (List RawGen) (RawElt S V numRed)
  /-- Every stored value is the straightening of its word. -/
  eq_normalize : ∀ k v, map[k]? = some v → v = normalize θ P [(1, ⟨src, k⟩)]

variable {θ P} {src : List (StrandData V numRed)}

variable (θ P src) in
/-- The empty table. -/
def NormalTable.empty : NormalTable θ P src :=
  ⟨∅, by simp⟩

/-- The straightening of the word `⟨src, k⟩`: read from the table, or computed and stored. -/
def NormalTable.lookup (T : NormalTable θ P src) (k : List RawGen) :
    RawElt S V numRed × NormalTable θ P src :=
  match h : T.map[k]? with
  | some v => (v, T)
  | none =>
    (normalize θ P [(1, ⟨src, k⟩)], ⟨T.map.insert k (normalize θ P [(1, ⟨src, k⟩)]), by
      intro k' v' h'
      rw [Std.HashMap.getElem?_insert] at h'
      split_ifs at h' with hk
      · obtain rfl := beq_iff_eq.1 hk
        exact (Option.some_inj.1 h').symm
      · exact T.eq_normalize k' v' h'⟩)

/-- **The table of straightened words.** A value read from the table is the straightening of its
word. -/
@[simp] lemma NormalTable.lookup_fst (T : NormalTable θ P src) (k : List RawGen) :
    (T.lookup k).1 = normalize θ P [(1, ⟨src, k⟩)] := by
  unfold NormalTable.lookup
  split
  · next v h => exact T.eq_normalize k v h
  · rfl

/-- `normalizeCons` with a table: the straightenings of the words from `src` are read from the
table `T`, and stored in it when they are new. -/
def normalizeConsWith (g : RawGen) (N : RawElt S V numRed) (T : NormalTable θ P src) :
    RawElt S V numRed × NormalTable θ P src :=
  N.foldl (fun (r : RawElt S V numRed × NormalTable θ P src) (t : S × RawWord V numRed) =>
    match r with
    | (acc, T) =>
      if t.1 = 0 then (acc, T)
      else if t.2.src = src then
        match T.lookup (g :: t.2.gens) with
        | (v, T) => (addTerms (RawElt.smul t.1 v) acc, T)
      else
        (addTerms (RawElt.smul t.1 (normalize θ P [(1, ⟨t.2.src, g :: t.2.gens⟩)])) acc, T))
    ([], T)

lemma normalizeConsWith_fst (g : RawGen) (N : RawElt S V numRed) (T : NormalTable θ P src) :
    (normalizeConsWith g N T).1 = normalizeCons θ P g N := by
  refine (List.foldl_hom Prod.fst (init := ([], T)) fun r t => ?_).symm
  obtain ⟨acc, T⟩ := r
  dsimp only
  split_ifs with h0 hs
  · rfl
  · rw [NormalTable.lookup_fst, hs]
  · rfl

/-- `normalizeWord` with a table. -/
def normalizeWordWith (t : S × RawWord V numRed) (T : NormalTable θ P src) :
    RawElt S V numRed × NormalTable θ P src :=
  t.2.gens.foldr (fun g r => normalizeConsWith g r.1 r.2) ([(t.1, ⟨t.2.src, []⟩)], T)

lemma normalizeWordWith_fst (t : S × RawWord V numRed) (T : NormalTable θ P src) :
    (normalizeWordWith t T).1 = normalizeWord θ P t := by
  unfold normalizeWordWith normalizeWord
  exact (List.foldr_hom Prod.fst fun g r => (normalizeConsWith_fst g r.1 r.2).symm).symm

/-- `normalizeStepwise` with a table: the raw element `x` straightened one generator at a time,
and the table `T` with the straightenings that were new. -/
def normalizeStepwiseWith (x : RawElt S V numRed) (T : NormalTable θ P src) :
    RawElt S V numRed × NormalTable θ P src :=
  x.foldl (fun (r : RawElt S V numRed × NormalTable θ P src) t =>
    match r with
    | (acc, T) =>
      match normalizeWordWith t T with
      | (v, T) => (addTerms v acc, T))
    ([], T)

/-- **The table does not change the result.** Straightening with a table gives the result of
`normalizeStepwise`, whatever the table. -/
theorem normalizeStepwiseWith_fst (x : RawElt S V numRed) (T : NormalTable θ P src) :
    (normalizeStepwiseWith x T).1 = normalizeStepwise θ P x := by
  refine (List.foldl_hom Prod.fst (init := ([], T)) fun r t => ?_).symm
  obtain ⟨acc, T⟩ := r
  exact congrArg (addTerms · acc) (normalizeWordWith_fst t T).symm

/-- The test whether every raw element of the list `xs` straightens to zero, one generator at a
time with the table `T`, together with the table at the end. After an element that does not
straighten to zero the others are skipped. -/
def allZeroStepwiseWith (xs : List (RawElt S V numRed)) (T : NormalTable θ P src) :
    Bool × NormalTable θ P src :=
  xs.foldl (fun (r : Bool × NormalTable θ P src) x =>
    match r with
    | (false, T) => (false, T)
    | (true, T) =>
      match normalizeStepwiseWith x T with
      | (y, T) => (y.isZero, T)) (true, T)

/-- The test with a table does not depend on the table. -/
lemma allZeroStepwiseWith_fst (xs : List (RawElt S V numRed)) (T : NormalTable θ P src) :
    (allZeroStepwiseWith xs T).1 = xs.all fun x => (normalizeStepwise θ P x).isZero := by
  rw [← Bool.true_and (List.all _ _), ← List.foldl_and_eq_and_all, allZeroStepwiseWith]
  refine (List.foldl_hom Prod.fst fun r x => ?_).symm
  obtain ⟨_ | _, T⟩ := r
  · rfl
  · dsimp only
    rw [← normalizeStepwiseWith_fst x T]
    generalize normalizeStepwiseWith x T = p
    rfl

/-- Whether every raw element of the list `xs` straightens to zero. The elements are
straightened one generator at a time, with one table for all their words from the state `src`
(words from other states are straightened without it). The table does not change the result
(`allZeroStepwise_eq_all`). -/
def allZeroStepwise (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)
    (src : List (StrandData V numRed)) (xs : List (RawElt S V numRed)) : Bool :=
  (allZeroStepwiseWith xs (NormalTable.empty θ P src)).1

/-- **The table of the zero test.** The test with a table is the test whether every element
straightens to zero one generator at a time. -/
theorem allZeroStepwise_eq_all (src : List (StrandData V numRed))
    (xs : List (RawElt S V numRed)) :
    allZeroStepwise θ P src xs = xs.all fun x => (normalizeStepwise θ P x).isZero :=
  allZeroStepwiseWith_fst xs _

/-- Whether every raw element of every batch `f a`, for `a` in the list `l`, straightens to
zero, with one table for the words from the state `src` in all batches. A batch is computed when
its turn comes, and after a batch that fails the others are skipped. -/
def allZeroStepwiseBatches {α : Type*} (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)
    (src : List (StrandData V numRed)) (f : α → List (RawElt S V numRed)) (l : List α) : Bool :=
  (l.foldl (fun (r : Bool × NormalTable θ P src) a =>
    match r with
    | (false, T) => (false, T)
    | (true, T) => allZeroStepwiseWith (f a) T) (true, NormalTable.empty θ P src)).1

/-- The test of batches with one table is the test whether every element of every batch
straightens to zero one generator at a time. -/
theorem allZeroStepwiseBatches_eq_all {α : Type*} (src : List (StrandData V numRed))
    (f : α → List (RawElt S V numRed)) (l : List α) :
    allZeroStepwiseBatches θ P src f l =
      l.all fun a => (f a).all fun x => (normalizeStepwise θ P x).isZero := by
  rw [← Bool.true_and (List.all _ _), ← List.foldl_and_eq_and_all, allZeroStepwiseBatches]
  refine (List.foldl_hom Prod.fst fun r a => ?_).symm
  obtain ⟨_ | _, T⟩ := r
  · rfl
  · exact (Bool.true_and _).trans (allZeroStepwiseWith_fst (f a) T).symm

end Table

/-! ## Soundness -/

section Soundness

variable [Fintype V]

/-- The element of the KLRW algebra of a raw generator: the sum of its diagrams at all
objects. -/
noncomputable def interpGen (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) (g : RawGen) :
    KLRWAlg θ P :=
  ∑ N : KLRWObject P, interpGens θ N [g]

variable {P : KLRWStructure Γ numRed} (θ : KLRWParams S Γ)

omit [DecidableRel Γ.Adj] [DecidableEq S] in
lemma interp_addTerms (x acc : RawElt S V numRed) :
    RawElt.interp θ P (addTerms x acc) = RawElt.interp θ P x + RawElt.interp θ P acc := by
  induction x generalizing acc with
  | nil => simp [addTerms]
  | cons u x ih =>
    rw [addTerms, List.foldl_cons, ← addTerms, ih, interp_addTerm, RawElt.interp_cons]
    abel

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- The diagram of a generator at the object `N` times a raw word: the word followed by the
generator if the word ends at `N`, and zero otherwise. -/
lemma interpGens_singleton_mul_interp (N : KLRWObject P) (g : RawGen) (w : RawWord V numRed) :
    interpGens θ N [g] * w.interp θ P =
      if endState w.src w.gens = N.toList then
        (⟨w.src, g :: w.gens⟩ : RawWord V numRed).interp θ P else 0 := by
  rw [← RawWord.interp_mk_toList, RawWord.interp_mul_interp]
  rfl

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- A raw word followed by a generator is the product of the generator and the word. -/
theorem interpGen_mul_interp (g : RawGen) (w : RawWord V numRed) :
    interpGen θ P g * w.interp θ P = (⟨w.src, g :: w.gens⟩ : RawWord V numRed).interp θ P := by
  rw [interpGen, Finset.sum_mul]
  simp_rw [interpGens_singleton_mul_interp]
  rcases exists_toList_eq_or_isValid_eq_false (P := P) w.src with ⟨M, hM⟩ | hv
  · cases hops : toOps? P w.gens with
    | none =>
      rw [RawWord.interp_of_toOps?_eq_none θ (w := ⟨w.src, g :: w.gens⟩)
        (toOps?_append_eq_none_iff (l₁ := [g]).2 (.inr hops))]
      simp
    | some ops =>
      rw [← hM, endState_toList M hops, Finset.sum_eq_single (strandGenSeqEnd M ops)]
      · rw [ite_eq_left rfl]
      · exact fun N _ hN => ite_eq_right fun h => hN (toList_injective h).symm
      · exact fun h => absurd (Finset.mem_univ _) h
  · rw [RawWord.interp_of_isValid_eq_false θ (w := ⟨w.src, g :: w.gens⟩) hv]
    simp

/-- `normalizeCons` multiplies the value by the generator. -/
theorem interp_normalizeCons (g : RawGen) (N : RawElt S V numRed) :
    RawElt.interp θ P (normalizeCons θ P g N) = interpGen θ P g * RawElt.interp θ P N := by
  suffices h : ∀ acc : RawElt S V numRed, RawElt.interp θ P (N.foldl (fun acc t =>
      if t.1 = 0 then acc else addTerms (RawElt.smul t.1
        (normalize θ P [(1, ⟨t.2.src, g :: t.2.gens⟩)])) acc) acc) =
      interpGen θ P g * RawElt.interp θ P N + RawElt.interp θ P acc by
    rw [normalizeCons, h, RawElt.interp_nil, add_zero]
  induction N with
  | nil => simp
  | cons t N ih =>
    intro acc
    rw [List.foldl_cons, ih, RawElt.interp_cons, mul_add, mul_smul_comm, interpGen_mul_interp]
    split_ifs with h0
    · rw [h0, zero_smul, zero_add]
    · rw [interp_addTerms, RawElt.interp_smul, interp_normalize, RawElt.interp_singleton, one_smul]
      abel

/-- Straightening a term one generator at a time does not change its value. -/
theorem interp_normalizeWord (t : S × RawWord V numRed) :
    RawElt.interp θ P (normalizeWord θ P t) = t.1 • t.2.interp θ P := by
  obtain ⟨c, src, gens⟩ := t
  induction gens with
  | nil => exact RawElt.interp_singleton θ c _
  | cons g gens ih =>
    change RawElt.interp θ P (normalizeCons θ P g (normalizeWord θ P (c, ⟨src, gens⟩))) = _
    rw [interp_normalizeCons, ih, mul_smul_comm, interpGen_mul_interp]

/-- **Soundness of straightening one generator at a time.** It does not change the value of a raw
element. -/
theorem interp_normalizeStepwise (x : RawElt S V numRed) :
    RawElt.interp θ P (normalizeStepwise θ P x) = RawElt.interp θ P x := by
  suffices h : ∀ acc : RawElt S V numRed, RawElt.interp θ P
      (x.foldl (fun acc t => addTerms (normalizeWord θ P t) acc) acc) =
      RawElt.interp θ P x + RawElt.interp θ P acc by
    rw [normalizeStepwise, h, RawElt.interp_nil, add_zero]
  induction x with
  | nil => simp
  | cons t x ih =>
    intro acc
    rw [List.foldl_cons, ih, interp_addTerms, interp_normalizeWord, RawElt.interp_cons]
    abel

/-- If the raw element `x`, straightened one generator at a time, has only vanishing
coefficients, then `x` is zero in the KLRW algebra. -/
theorem interp_eq_zero_of_isZero_normalizeStepwise {x : RawElt S V numRed}
    (h : RawElt.isZero (normalizeStepwise θ P x) = true) : RawElt.interp θ P x = 0 := by
  rw [← interp_normalizeStepwise θ x]
  exact RawElt.interp_eq_zero_of_isZero θ h

end Soundness

end KLRW.Straightening
