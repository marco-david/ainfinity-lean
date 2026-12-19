/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Enumeration
public import KLRW.Basis.ReducedBasis
public import KLRW.Straightening.Progress
public import KLRW.Straightening.StepTable

/-! # Completeness of straightening

Normalization of a raw element from `X` to `Y` computes its expansion in a basis of the
morphisms from `X` to `Y`. So the zero test `RawElt.isZero (normalize θ P x)` is complete: it
succeeds on exactly the raw elements that are zero in the KLRW algebra.

## Main definitions

* `normalFormBasis θ X Y`: the basis of `klrwHom θ X Y` of the diagrams $ψ_u\, y^a e_X$, with
  the dots at the source and `u` a normal word from `X` to `Y` that never crosses two red
  strands. It is `KLRW.coreducedBasis θ Y X` for the reverses of the normal words of the inverse
  permutations, indexed by `KLRW.normalIndexSet Y X`.
* `normalFormGens i`: the raw word of the element of index `i` of `normalFormBasis`.

## Main statements

* `interp_normalFormGens`: the raw word `normalFormGens i` is the basis element of index `i`.
* `normalFormGens_injOn`: different indices have different raw words.
* `exists_normalFormGens_eq_of_plan_eq_none`: **the normal forms are the raw words of the
  basis**: a raw word from `X` to `Y` on which the planner has nothing left to do is
  `normalFormGens i` for an index `i`.
* `exists_normalFormGens_eq_of_mem_normalize`: so are the words of the output of normalization
  of a raw element from `X` to `Y` (`plan_eq_none_of_mem_normalize`).
* `repr_interp_eq_sum_normalize`, `repr_interp_eq_of_mem_normalize`: **the output of
  normalization is the expansion in the basis**: the coefficient of a term is the coordinate at
  the index of its word, and the coordinates at the other indices vanish.
* `isZero_normalize_iff`: **completeness of the zero test**.
* `normalizeStepwise_spec`, `isZero_normalizeStepwise_iff`: the same for straightening one
  generator at a time (`KLRW/Straightening/StepTable.lean`), which is what the checks of large
  certificates evaluate: its output has pairwise distinct words in normal form, and its zero
  test is complete.

## Proof

A normal form of the planner (`exists_eq_normalForm_of_plan_eq_none`) is, in list order,
`u.map .cross ++ ds.map .dot` with a normal word `u` from `X` to `Y` that never crosses two red
strands and sorted dots `ds` on black strands: the diagram `KLRW.conormalMorph θ X ds u.reverse`.
Its index is `(a, v)`, with `a` the counts of `ds` and `v` the normal word of the permutation of
`u.reverse`, a normal word from `Y` to `X`; the normal word of the inverse permutation of `v` is
`u` again (`KLRW.normalWord_wordPerm`). The words of the output of normalization are pairwise
distinct (`normalize_spec`), so they have pairwise distinct indices, and the value of the output
(`interp_normalize`) is a combination of distinct basis elements.
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}

/-! ## Reversed words -/

/-- The reverse of a reduced word that never crosses two red strands of `X` never crosses two
red strands of the object where it ends. -/
lemma isCrossable_reverse_of_isReducedWord {X : KLRWObject P} {u : List (Fin (P.numStrands - 1))}
    (hu : IsReducedWord u) (hc : X.IsCrossable u) :
    (strandGenSeqEnd X (u.map .cross)).IsCrossable u.reverse := by
  rw [isCrossable_iff_of_isReducedWord hu.reverse, wordPerm_reverse,
    strandSeq_strandGenSeqEnd_map_cross hc]
  intro x hx hred
  rw [mem_inversions] at hx
  refine (isCrossable_iff_of_isReducedWord hu).1 hc ((wordPerm u)⁻¹ x.2, (wordPerm u)⁻¹ x.1) ?_
    ⟨hred.2, hred.1⟩
  rw [mem_inversions]
  simpa using ⟨hx.2, hx.1⟩

/-- Sorted lists of positions are determined by their counts. -/
lemma reverse_flatMap_finRange_replicate_count {n : ℕ} {l : List (Fin n)}
    (hl : l.Pairwise (· ≥ ·)) :
    ((List.finRange n).flatMap fun p => List.replicate (l.count p) p).reverse = l := by
  refine List.Perm.eq_of_pairwise' (r := (· ≥ ·)) ?_ hl
    (List.perm_iff_count.2 fun p => by rw [List.count_reverse, count_flatMap_finRange_replicate])
  refine List.pairwise_reverse.2 (List.pairwise_flatMap.2 ⟨fun p _ => ?_, ?_⟩)
  · exact List.pairwise_replicate.2 (.inr le_rfl)
  · refine (List.pairwise_lt_finRange n).imp fun hpq x hx y hy => ?_
    rw [(List.eq_of_mem_replicate hx), (List.eq_of_mem_replicate hy)]
    exact hpq.le

/-- A crossing word after dots determines the crossings and the dots. -/
lemma map_cross_append_map_dot_inj : ∀ {u u' ds ds' : List ℕ},
    u.map RawGen.cross ++ ds.map RawGen.dot = u'.map RawGen.cross ++ ds'.map RawGen.dot →
      u = u' ∧ ds = ds'
  | [], [], _, _, h => ⟨rfl, List.map_injective_iff.2 (fun _ _ => RawGen.dot.inj) h⟩
  | [], _ :: _, ds, _, h => by cases ds <;> simp at h
  | _ :: _, [], _, ds', h => by cases ds' <;> simp at h
  | k :: u, k' :: u', ds, ds', h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq, RawGen.cross.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact (map_cross_append_map_dot_inj h).imp (congrArg _) id

omit [DecidableEq V] [Fintype V] in
/-- Dots that run are at existing positions. -/
lemma lt_length_of_runGens_map_dot {st tgt : List (StrandData V numRed)} :
    ∀ {ds : List ℕ}, runGens st (ds.map RawGen.dot) = some tgt → ∀ p ∈ ds, p < st.length
  | [], _ => by simp
  | p :: ds, h => by
    obtain ⟨st', h', hp, -⟩ := runGens_cons_eq_some_iff.1 h
    obtain rfl : st' = st := (endState_eq_of_runGens_eq_some h').1.symm.trans (endState_map_dot _ _)
    simp only [RawGen.inRange, decide_eq_true_eq] at hp
    simpa [hp] using lt_length_of_runGens_map_dot h'

omit [DecidableEq V] [Fintype V] in
/-- Dots that run first are at existing positions. -/
lemma lt_length_of_runGens_append_map_dot {st tgt : List (StrandData V numRed)} {l : List RawGen}
    {ds : List ℕ} (h : runGens st (l ++ ds.map RawGen.dot) = some tgt) :
    ∀ p ∈ ds, p < st.length := by
  rw [runGens_append, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, -⟩ := h
  exact lt_length_of_runGens_map_dot ht

/-! ## The basis of the normal forms -/

section Basis

variable (X Y : KLRWObject P)

/-- **The basis of the normal forms of straightening.** The basis of the morphisms from `X` to
`Y` of the diagrams $ψ_{u}\, y^a e_X$ with the dots at the source `X`, where `u` is a normal
word from `X` to `Y` that never crosses two red strands: the reflected basis
`KLRW.coreducedBasis` of the indices from `Y` to `X`, for the reverses of the normal words of
the inverse permutations. -/
noncomputable def normalFormBasis : Module.Basis (normalIndexSet Y X) S (klrwHom θ X Y) :=
  coreducedBasis θ Y X (fun i => (normalWord (wordPerm i.1.2)⁻¹).reverse)
    (fun _ => (isReducedWord_normalWord _).reverse) (fun _ => by simp)

/-- The raw word of the element of index `i` of `normalFormBasis` (in list order): the crossings
of the normal word `u` of the inverse of the permutation of `i`, after the dots of `i`, sorted
by decreasing position. -/
noncomputable def normalFormGens (i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))) :
    List RawGen :=
  ((normalWord (wordPerm i.2)⁻¹).map (·.val)).map RawGen.cross ++
    ((((List.finRange P.numStrands).flatMap fun p => List.replicate (i.1 p) p).reverse).map
      (·.val)).map RawGen.dot

/-- **The elements of `normalFormBasis` are raw words.** -/
theorem interp_normalFormGens (i : normalIndexSet Y X) :
    RawWord.interp θ P ⟨X.toList, normalFormGens i.1⟩ = normalFormBasis θ X Y i := by
  rw [RawWord.interp_mk_toList, normalFormGens, interpGens_of_toOps?_eq_some θ
    (toOps?_append_of_eq (toOps?_map_cross _) (toOps?_map_dot _)), normalFormBasis,
    coe_coreducedBasis θ Y X _ _ _ i fun p => by
      rw [List.count_reverse, count_flatMap_finRange_replicate],
    conormalMorph, List.map_reverse (f := StrandGenOp.cross), List.reverse_reverse]

/-- Different indices of `normalFormBasis` have different raw words. -/
theorem normalFormGens_injOn : Set.InjOn normalFormGens (normalIndexSet Y X) := by
  intro i hi j hj h
  obtain ⟨h₁, h₂⟩ := map_cross_append_map_dot_inj h
  have hw := congrArg (fun v => (wordPerm v)⁻¹) (map_val_injective h₁)
  simp only [wordPerm_normalWord, inv_inv] at hw
  refine Prod.ext (funext fun p => ?_) ((normalWord_wordPerm hi.1).symm.trans ?_)
  · rw [← count_flatMap_finRange_replicate i.1 p, ← count_flatMap_finRange_replicate j.1 p,
      List.reverse_injective (map_val_injective h₂)]
  · rw [hw, normalWord_wordPerm hj.1]

/-- The end of the reverse of a normal word from `X` to `Y`, written as a normal word. -/
lemma strandGenSeqEnd_normalWord_wordPerm_reverse {v : List (Fin (P.numStrands - 1))}
    (hn : IsNormalWord P.numStrands v) (hc : X.IsCrossable v)
    (he : strandGenSeqEnd X (v.map .cross) = Y) :
    Y.IsCrossable (normalWord (wordPerm v.reverse)) ∧
      strandGenSeqEnd Y ((normalWord (wordPerm v.reverse)).map .cross) = X := by
  have hc' : Y.IsCrossable v.reverse :=
    he ▸ isCrossable_reverse_of_isReducedWord hn.isReducedWord hc
  have hc'' := (isCrossable_iff_of_wordPerm_eq (isReducedWord_normalWord _)
    hn.isReducedWord.reverse (wordPerm_normalWord _)).2 hc'
  refine ⟨hc'', ?_⟩
  have h₁ : strandGenSeqEnd Y (v.reverse.map StrandGenOp.cross) = X := by
    rw [← he, List.map_reverse, strandGenSeqEnd_reverse]
  rw [← h₁]
  ext1
  rw [strandSeq_strandGenSeqEnd_map_cross hc'', strandSeq_strandGenSeqEnd_map_cross hc',
    wordPerm_normalWord]

variable [DecidableRel Γ.Adj]

/-- **The normal forms are the raw words of the basis.** A raw word from `X` to `Y` on which the
planner has nothing left to do is the raw word `normalFormGens i` of an element of
`normalFormBasis θ X Y` (`interp_normalFormGens`); different words give different indices
(`normalFormGens_injOn`). -/
theorem exists_normalFormGens_eq_of_plan_eq_none {w : RawWord V numRed} (hX : w.src = X.toList)
    (hY : w.target? = some Y.toList) (h : plan (Γ := Γ) w = none) :
    ∃ i ∈ normalIndexSet Y X, w.gens = normalFormGens i := by
  obtain ⟨u, ds, hw, hds, hred, hb⟩ := exists_eq_normalForm_of_plan_eq_none hY h
  rw [hX, isBasisWord_iff_mem, mem_basisWords_toList_iff] at hb
  obtain ⟨v, rfl, hn, hc, he⟩ := hb
  rw [RawWord.target?, hw, hX] at hY
  have hlt : ∀ p ∈ ds, p < P.numStrands := by
    simpa using lt_length_of_runGens_append_map_dot hY
  obtain ⟨dsF, rfl⟩ : ∃ dsF : List (Fin P.numStrands), dsF.map (·.val) = ds :=
    ⟨ds.pmap Fin.mk hlt, by simp [List.map_pmap]⟩
  obtain ⟨hc', he'⟩ := strandGenSeqEnd_normalWord_wordPerm_reverse X Y hn hc he
  refine ⟨(fun p => dsF.count p, normalWord (wordPerm v.reverse)),
    ⟨isNormalWord_normalWord _, hc', he', fun p hp => List.count_eq_zero.2 fun hm => ?_⟩, ?_⟩
  · have := hred p.val (List.mem_map_of_mem hm)
    rw [hX, isRedAt_toList _ _ p.2] at this
    simp_all
  · have hs : dsF.Pairwise (· ≥ ·) := 
      hds.of_map (fun x : Fin P.numStrands => x.val) fun _ _ h => h
    rw [hw, normalFormGens, reverse_flatMap_finRange_replicate_count hs]
    simp [wordPerm_reverse, normalWord_wordPerm hn]

end Basis

/-! ## The output of normalization is the expansion in the basis -/

omit [DecidableEq V] [Fintype V] in
/-- Raw words with the same source and the same generators are equal. -/
lemma RawWord.ext {w w' : RawWord V numRed} (h₁ : w.src = w'.src) (h₂ : w.gens = w'.gens) :
    w = w' := by
  cases w
  cases w'
  simp_all

omit [DecidableEq V] [Fintype V] in
/-- In a raw element with pairwise distinct words from the same source, the terms with the
generators of the term `t` are `t` alone. -/
lemma sum_map_fst_filter_gens_eq {X' : List (StrandData V numRed)} :
    ∀ {l : RawElt S V numRed}, l.Pairwise (·.2 ≠ ·.2) → (∀ u ∈ l, u.2.src = X') →
      ∀ {t : S × RawWord V numRed}, t ∈ l →
        ((l.filter fun u => u.2.gens = t.2.gens).map (·.1)).sum = t.1
  | [], _, _, _, ht => by simp at ht
  | a :: l, hl, hs, t, ht => by
    rw [List.pairwise_cons] at hl
    have hne : ∀ u ∈ l, a.2.gens ≠ u.2.gens := fun u hu h =>
      hl.1 u hu (RawWord.ext ((hs a List.mem_cons_self).trans (hs u (by simp [hu])).symm) h)
    rcases List.mem_cons.1 ht with rfl | ht
    · rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2 fun u hu => by
        simpa using (hne u hu).symm]
      simp
    · rw [List.filter_cons_of_neg (by simpa using hne t ht)]
      exact sum_map_fst_filter_gens_eq hl.2 (fun u hu => hs u (List.mem_cons_of_mem _ hu)) ht

section Expansion

variable (X Y : KLRWObject P)

/-- **Coordinates of raw words of the basis.** The coordinate at the index `i` of a raw element
whose words are raw words of `normalFormBasis` is the sum of the coefficients of the word of
`i`. -/
lemma repr_interp_eq_sum {y : RawElt S V numRed}
    (hy : ∀ t ∈ y, t.2.src = X.toList ∧ ∃ i ∈ normalIndexSet Y X, t.2.gens = normalFormGens i)
    (hmem : RawElt.interp θ P y ∈ klrwHom θ X Y) (i : normalIndexSet Y X) :
    (normalFormBasis θ X Y).repr ⟨_, hmem⟩ i =
      ((y.filter fun t => t.2.gens = normalFormGens i.1).map (·.1)).sum := by
  induction y with
  | nil =>
    have h0 : (⟨_, hmem⟩ : klrwHom θ X Y) = 0 := rfl
    rw [h0, map_zero]
    rfl
  | cons t y ih =>
    obtain ⟨hs, j, hj, hg⟩ := hy t List.mem_cons_self
    have ht : t.2.interp θ P = normalFormBasis θ X Y ⟨j, hj⟩ := by
      rw [← interp_normalFormGens, ← hs, ← hg]
    have hm : RawElt.interp θ P y ∈ klrwHom θ X Y := by
      simpa [ht] using sub_mem hmem (Submodule.smul_mem _ t.1 (normalFormBasis θ X Y ⟨j, hj⟩).2)
    have he : (⟨_, hmem⟩ : klrwHom θ X Y) = t.1 • normalFormBasis θ X Y ⟨j, hj⟩ + ⟨_, hm⟩ :=
      Subtype.ext (by simp [ht])
    rw [he, map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply,
      ih (fun u hu => hy u (List.mem_cons_of_mem _ hu)) hm, List.filter_cons]
    by_cases hji : (⟨j, hj⟩ : normalIndexSet Y X) = i
    · subst hji
      simp [hg]
    · have hn : ¬ t.2.gens = normalFormGens i.1 := fun h =>
        hji (Subtype.ext (normalFormGens_injOn X Y hj i.2 (hg.symm.trans h)))
      simp [hn, hji]

/-- **Coefficients of a raw element in normal form.** In a raw element with pairwise distinct
words that are raw words of `normalFormBasis`, the coefficient of a term is the coordinate at the
index of its word. -/
lemma repr_interp_eq_coeff_of_normalForm {y : RawElt S V numRed} (hp : y.Pairwise (·.2 ≠ ·.2))
    (hy : ∀ t ∈ y, t.2.src = X.toList ∧ ∃ i ∈ normalIndexSet Y X, t.2.gens = normalFormGens i)
    (hmem : RawElt.interp θ P y ∈ klrwHom θ X Y) {t : S × RawWord V numRed} (ht : t ∈ y)
    {i : normalIndexSet Y X} (hi : t.2.gens = normalFormGens i.1) :
    (normalFormBasis θ X Y).repr ⟨_, hmem⟩ i = t.1 := by
  rw [repr_interp_eq_sum θ X Y hy hmem i, ← hi]
  exact sum_map_fst_filter_gens_eq hp (fun u hu => (hy u hu).1) ht

/-- **The zero test on normal forms.** A raw element with pairwise distinct words that are raw
words of `normalFormBasis` is zero in the KLRW algebra if and only if all its coefficients
vanish. -/
theorem isZero_iff_interp_eq_zero_of_normalForm [DecidableEq S] {y : RawElt S V numRed}
    (hp : y.Pairwise (·.2 ≠ ·.2))
    (hy : ∀ t ∈ y, t.2.src = X.toList ∧ ∃ i ∈ normalIndexSet Y X, t.2.gens = normalFormGens i) :
    y.isZero = true ↔ RawElt.interp θ P y = 0 := by
  refine ⟨RawElt.interp_eq_zero_of_isZero θ, fun h => ?_⟩
  simp only [RawElt.isZero, List.all_eq_true, decide_eq_true_eq]
  intro t ht
  obtain ⟨-, i, hi, hg⟩ := hy t ht
  have hmem : RawElt.interp θ P y ∈ klrwHom θ X Y := h ▸ zero_mem _
  rw [← repr_interp_eq_coeff_of_normalForm θ X Y hp hy hmem ht (i := ⟨i, hi⟩) hg]
  have h0 : (⟨_, hmem⟩ : klrwHom θ X Y) = 0 := Subtype.ext h
  rw [h0, map_zero]
  rfl

variable [DecidableRel Γ.Adj] [DecidableEq S]

/-- **The output of normalization is in normal form.** The words of the output of normalization
of a raw element from `X` to `Y` are raw words of `normalFormBasis`. -/
theorem exists_normalFormGens_eq_of_mem_normalize {x : RawElt S V numRed}
    (hx : RawElt.isFromTo X.toList Y.toList x = true) {t : S × RawWord V numRed}
    (ht : t ∈ normalize θ P x) :
    t.2.src = X.toList ∧ ∃ i ∈ normalIndexSet Y X, t.2.gens = normalFormGens i := by
  have h := List.all_eq_true.1 (isFromTo_normalize θ P hx) t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, exists_normalFormGens_eq_of_plan_eq_none X Y h.1 h.2
    (plan_eq_none_of_mem_normalize θ P hx ht)⟩

/-- **Normalization computes coordinates.** For a raw element `x` from `X` to `Y`, the coordinate
of `x` at the index `i` of `normalFormBasis` is the sum of the coefficients of the word of `i` in
the output of normalization (which has at most one such term). -/
theorem repr_interp_eq_sum_normalize {x : RawElt S V numRed}
    (hx : RawElt.isFromTo X.toList Y.toList x = true) (i : normalIndexSet Y X) :
    (normalFormBasis θ X Y).repr ⟨_, RawElt.interp_mem_klrwHom θ hx⟩ i =
      (((normalize θ P x).filter fun t => t.2.gens = normalFormGens i.1).map (·.1)).sum := by
  have hmem := RawElt.interp_mem_klrwHom θ (isFromTo_normalize θ P hx)
  have he : (⟨_, RawElt.interp_mem_klrwHom θ hx⟩ : klrwHom θ X Y) = ⟨_, hmem⟩ :=
    Subtype.ext (interp_normalize θ x).symm
  rw [he, repr_interp_eq_sum θ X Y fun t ht =>
    exists_normalFormGens_eq_of_mem_normalize θ X Y hx ht]

/-- **The output of normalization is the expansion in the basis.** The coefficient of a term of
the output of normalization of a raw element `x` from `X` to `Y` is the coordinate of `x` in
`normalFormBasis` at the index of its word. -/
theorem repr_interp_eq_of_mem_normalize {x : RawElt S V numRed}
    (hx : RawElt.isFromTo X.toList Y.toList x = true) {t : S × RawWord V numRed}
    (ht : t ∈ normalize θ P x) {i : normalIndexSet Y X} (hi : t.2.gens = normalFormGens i.1) :
    (normalFormBasis θ X Y).repr ⟨_, RawElt.interp_mem_klrwHom θ hx⟩ i = t.1 := by
  rw [repr_interp_eq_sum_normalize θ X Y hx i, ← hi]
  exact sum_map_fst_filter_gens_eq (normalize_spec θ P x).1
    (fun u hu => (exists_normalFormGens_eq_of_mem_normalize θ X Y hx hu).1) ht

/-- **Completeness of the zero test.** A raw element from `X` to `Y` is zero in the KLRW algebra
if and only if all coefficients of its normalization vanish. -/
theorem isZero_normalize_iff {x : RawElt S V numRed}
    (hx : RawElt.isFromTo X.toList Y.toList x = true) :
    (normalize θ P x).isZero = true ↔ RawElt.interp θ P x = 0 := by
  rw [isZero_iff_interp_eq_zero_of_normalForm θ X Y (normalize_spec θ P x).1 fun t ht =>
    exists_normalFormGens_eq_of_mem_normalize θ X Y hx ht, interp_normalize]

end Expansion

/-! ## Straightening one generator at a time -/

section Stepwise

variable [DecidableRel Γ.Adj] [DecidableEq S]

omit [Fintype V] [DecidableEq S] in
/-- A word of `addTerms x acc` is a word of `acc` or of `x`. -/
lemma mem_addTerms {x acc : RawElt S V numRed} {u : S × RawWord V numRed}
    (hu : u ∈ addTerms x acc) : u ∈ acc ∨ ∃ t ∈ x, u.2 = t.2 := by
  induction x generalizing acc with
  | nil => exact .inl hu
  | cons t x ih =>
    rcases ih (acc := addTerm t acc) hu with h | ⟨v, hv, h⟩
    · exact (mem_addTerm h).imp id fun h => ⟨t, List.mem_cons_self, h⟩
    · exact .inr ⟨v, List.mem_cons_of_mem _ hv, h⟩

omit [Fintype V] [DecidableEq S] in
/-- Adding terms keeps the words pairwise distinct. -/
lemma pairwise_addTerms (x : RawElt S V numRed) {acc : RawElt S V numRed}
    (h : acc.Pairwise (·.2 ≠ ·.2)) : (addTerms x acc).Pairwise (·.2 ≠ ·.2) := by
  induction x generalizing acc with
  | nil => exact h
  | cons t x ih => exact ih (pairwise_addTerm t h)

omit [Fintype V] [DecidableEq S] in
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

omit [Fintype V] [DecidableEq S] in
/-- A sum of raw elements collected with `addTerms` has pairwise distinct words. -/
lemma pairwise_foldl_addTerms {α : Type*} (f : α → RawElt S V numRed) :
    ∀ (l : List α) {acc : RawElt S V numRed}, acc.Pairwise (·.2 ≠ ·.2) →
      (l.foldl (fun acc a => addTerms (f a) acc) acc).Pairwise (·.2 ≠ ·.2)
  | [], _, h => h
  | a :: l, _, h => pairwise_foldl_addTerms f l (pairwise_addTerms (f a) h)

omit [Fintype V] in
/-- `normalizeCons` adds up, over the terms `(a, u)` of `N`, the multiples by `a` of the
straightenings of `u` followed by `g`, where a term with `a = 0` gives nothing. -/
lemma normalizeCons_eq_foldl (g : RawGen) (N : RawElt S V numRed) :
    normalizeCons θ P g N = N.foldl (fun acc t => addTerms (if t.1 = 0 then [] else
      RawElt.smul t.1 (normalize θ P [(1, ⟨t.2.src, g :: t.2.gens⟩)])) acc) [] := by
  refine congrArg (fun f => N.foldl f []) (funext fun acc => funext fun t => ?_)
  split_ifs <;> rfl

omit [Fintype V] in
/-- A word of `normalizeCons θ P g N` is a word of the normalization of a word of `N` followed
by `g`. -/
lemma exists_mem_normalize_of_mem_normalizeCons {g : RawGen} {N : RawElt S V numRed}
    {u : S × RawWord V numRed} (hu : u ∈ normalizeCons θ P g N) :
    ∃ t ∈ N, ∃ v ∈ normalize θ P [(1, ⟨t.2.src, g :: t.2.gens⟩)], u.2 = v.2 := by
  rw [normalizeCons_eq_foldl] at hu
  obtain h | ⟨t, ht, v, hv, h⟩ := mem_foldl_addTerms _ N hu
  · simp at h
  · split_ifs at hv
    · simp at hv
    · obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hv
      exact ⟨t, ht, v', hv', h⟩

omit [Fintype V] [DecidableEq S] in
/-- The planner has nothing to do on the empty word. -/
lemma plan_nil (src : List (StrandData V numRed)) :
    plan (Γ := Γ) (⟨src, []⟩ : RawWord V numRed) = none := by
  simp [plan, findRed, findDotBack, findDotDot, findCross]

omit [Fintype V] in
/-- **The invariant of straightening one generator at a time.** If the generators `gs` run from
`src` to `Z`, the words of the straightening of `gs`, read one generator at a time, run from
`src` to `Z`, and the planner has nothing to do on them. -/
lemma src_target?_plan_of_mem_foldr_normalizeCons :
    ∀ (gs : List RawGen) {src Z : List (StrandData V numRed)} (c : S), runGens src gs = some Z →
      ∀ u ∈ gs.foldr (normalizeCons θ P) [(c, ⟨src, []⟩)],
        u.2.src = src ∧ u.2.target? = some Z ∧ plan (Γ := Γ) u.2 = none
  | [], src, Z, c, h, u, hu => by
    obtain rfl := List.mem_singleton.1 hu
    exact ⟨rfl, h, plan_nil src⟩
  | g :: gs, src, Z, c, h, u, hu => by
    obtain ⟨st, hst, hin, hap⟩ := runGens_cons_eq_some_iff.1 h
    obtain ⟨t, ht, v, hv, huv⟩ := exists_mem_normalize_of_mem_normalizeCons θ hu
    obtain ⟨hs, htgt, -⟩ := src_target?_plan_of_mem_foldr_normalizeCons gs c hst t ht
    have hrun : runGens t.2.src (g :: t.2.gens) = some Z :=
      runGens_cons_eq_some_iff.2 ⟨st, htgt, hin, hap⟩
    have hx : RawElt.isFromTo src Z
        [((1 : S), (⟨t.2.src, g :: t.2.gens⟩ : RawWord V numRed))] = true :=
      RawElt.isFromTo_singleton.2 ⟨hs, hrun⟩
    have hv' := List.all_eq_true.1 (isFromTo_normalize θ P hx) v hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv'
    exact huv ▸ ⟨hv'.1, hv'.2, plan_eq_none_of_mem_normalize θ P hx hv⟩

omit [Fintype V] in
/-- **The output of straightening one generator at a time is in normal form.** For a raw element
from `X'` to `Y'`, it has pairwise distinct words that run from `X'` to `Y'`, and the planner has
nothing to do on them. -/
theorem normalizeStepwise_spec {X' Y' : List (StrandData V numRed)} {x : RawElt S V numRed}
    (hx : RawElt.isFromTo X' Y' x = true) :
    (normalizeStepwise θ P x).Pairwise (·.2 ≠ ·.2) ∧ ∀ u ∈ normalizeStepwise θ P x,
      u.2.src = X' ∧ u.2.target? = some Y' ∧ plan (Γ := Γ) u.2 = none := by
  refine ⟨pairwise_foldl_addTerms _ x List.Pairwise.nil, fun u hu => ?_⟩
  obtain h | ⟨t, ht, v, hv, h⟩ := mem_foldl_addTerms _ x hu
  · simp at h
  · have hxt := List.all_eq_true.1 hx t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxt
    rw [h, ← hxt.1]
    exact src_target?_plan_of_mem_foldr_normalizeCons θ t.2.gens t.1 hxt.2 v hv

variable (X Y : KLRWObject P)

/-- The words of the output of straightening one generator at a time, of a raw element from `X`
to `Y`, are raw words of `normalFormBasis`. -/
theorem exists_normalFormGens_eq_of_mem_normalizeStepwise {x : RawElt S V numRed}
    (hx : RawElt.isFromTo X.toList Y.toList x = true) {t : S × RawWord V numRed}
    (ht : t ∈ normalizeStepwise θ P x) :
    t.2.src = X.toList ∧ ∃ i ∈ normalIndexSet Y X, t.2.gens = normalFormGens i := by
  obtain ⟨hs, htgt, hplan⟩ := (normalizeStepwise_spec θ hx).2 t ht
  exact ⟨hs, exists_normalFormGens_eq_of_plan_eq_none X Y hs htgt hplan⟩

/-- **Completeness of the zero test, one generator at a time.** A raw element from `X` to `Y` is
zero in the KLRW algebra if and only if all coefficients of its straightening, read one generator
at a time, vanish. This is the test that the checks of a certificate evaluate
(`allZeroStepwise_eq_all`). -/
theorem isZero_normalizeStepwise_iff {x : RawElt S V numRed}
    (hx : RawElt.isFromTo X.toList Y.toList x = true) :
    (normalizeStepwise θ P x).isZero = true ↔ RawElt.interp θ P x = 0 := by
  rw [isZero_iff_interp_eq_zero_of_normalForm θ X Y (normalizeStepwise_spec θ hx).1 fun t ht =>
    exists_normalFormGens_eq_of_mem_normalizeStepwise θ X Y hx ht, interp_normalizeStepwise]

end Stepwise

end KLRW.Straightening
