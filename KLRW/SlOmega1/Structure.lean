/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.Tuple
public import KLRW.MultiplicityFree.Transition

/-! # The KLRW structure of `sl_{n+2}` and `ω₁`, and its objects

The KLRW structure `structureA n` has type `A_{n+1}` (the path graph on `Fin (n + 1)`), one
black strand for each simple root and two red strands, labeled by the first and the last
fundamental weight. Its strands form a path with `n + 3` vertices
(`pathStrand n : Fin (n + 3) → StrandData (Fin (n + 1)) 2`): the first red strand, the black
strands `0, …, n`, and the second red strand. Two strands cross with a nontrivial bigon relation
exactly if they are neighbours on this path, apart from the two red strands.

The *cup object* has the strands in the order of the path. In another object `M` some of the
`n + 2` edges of the path are *reversed*: the later vertex of the edge is left of the earlier
one. Not all edges are reversed, since the first red strand is left of the second, and every
other set of edges is the set of reversed edges of an object.

## Main definitions

* `KLRW.SlOmega1.structureA n`: the KLRW structure.
* `KLRW.SlOmega1.pathStrand n`: the strands along the path.
* `KLRW.SlOmega1.objectOfPerm σ hσ`: the object with the strands of the path in the order `σ`.
* `KLRW.SlOmega1.cupObject n`: the object with the strands in the order of the path.
* `KLRW.SlOmega1.reversedEdges M`: the set of reversed edges of the object `M`.
* `KLRW.SlOmega1.repState R`: an object with set of reversed edges `R`.

## Main statements

* `KLRW.SlOmega1.reversedEdges_ne_univ`: not all edges are reversed.
* `KLRW.SlOmega1.exists_reversedEdges_eq`: every other set of edges is the set of reversed
  edges of an object.
* `KLRW.SlOmega1.reversedEdges_eq_empty_iff`: only the cup object has no reversed edge.
-/

@[expose] public section

namespace KLRW.SlOmega1

/-! ## The structure -/

/-- The KLRW structure of type `A_{n+1}` with black strands `α_0 + ⋯ + α_n` and two red strands,
labeled by the fundamental weights of the two ends of the Dynkin diagram. -/
def structureA (n : ℕ) : KLRWStructure (SimpleGraph.pathGraph (n + 1)) 2 where
  blackStrands := ∑ i, simpleRoot _ i
  redStrands := ![fundamentalWeight _ 0, fundamentalWeight _ (Fin.last n)]

variable (n : ℕ)

/-- Every label occurs on exactly one black strand. -/
lemma blackStrands_structureA (i : Fin (n + 1)) : (structureA n).blackStrands i = 1 := by
  simp [structureA, Pi.single_apply]

lemma redStrands_structureA_zero (i : Fin (n + 1)) :
    (structureA n).redStrands 0 i = if i = 0 then 1 else 0 := by
  simp [structureA, Pi.single_apply]

lemma redStrands_structureA_one (i : Fin (n + 1)) :
    (structureA n).redStrands 1 i = if i = Fin.last n then 1 else 0 := by
  simp [structureA, Pi.single_apply]

lemma numStrands_structureA : (structureA n).numStrands = n + 3 := by
  simp [KLRWStructure.numStrands, BasisSpan.height, blackStrands_structureA]

/-- Every label occurs on at most one black strand. -/
lemma blackStrands_structureA_le_one (i : Fin (n + 1)) : (structureA n).blackStrands i ≤ 1 :=
  (blackStrands_structureA n i).le

/-! ## The path of the strands -/

/-- The strands along the path: the first red strand, the black strands `0, …, n`, and the
second red strand. -/
def pathStrand (k : Fin (n + 3)) : StrandData (Fin (n + 1)) 2 :=
  if k.val = 0 then .red 0
  else if h : k.val ≤ n + 1 then .black ⟨k.val - 1, by omega⟩ else .red 1

@[simp] lemma pathStrand_zero : pathStrand n 0 = .red 0 := by
  simp [pathStrand]

@[simp] lemma pathStrand_last : pathStrand n (Fin.last (n + 2)) = .red 1 := by
  simp [pathStrand]

lemma pathStrand_succ_castSucc (i : Fin (n + 1)) : pathStrand n i.succ.castSucc = .black i :=
  (ite_eq_right (Nat.succ_ne_zero i)).trans (dite_eq_left (Nat.succ_le_of_lt i.2))

@[simp] lemma pathStrand_castSucc_succ (i : Fin (n + 1)) :
    pathStrand n i.castSucc.succ = .black i :=
  pathStrand_succ_castSucc n i

lemma pathStrand_injective : Function.Injective (pathStrand n) := by
  intro k l h
  grind [pathStrand]

lemma pathStrand_surjective : Function.Surjective (pathStrand n) := by
  rintro (i | m)
  · exact ⟨_, pathStrand_succ_castSucc n i⟩
  · fin_cases m
    exacts [⟨_, pathStrand_zero n⟩, ⟨_, pathStrand_last n⟩]

variable {n}

/-- Every strand of an object is a vertex of the path. -/
lemma exists_pathStrand_eq (M : KLRWObject (structureA n)) (p : Fin (structureA n).numStrands) :
    ∃ k, pathStrand n k = M.strandSeq p :=
  pathStrand_surjective n _

/-- Every vertex of the path is a strand of every object. -/
lemma exists_strandSeq_eq_pathStrand (M : KLRWObject (structureA n)) (k : Fin (n + 3)) :
    ∃ p, M.strandSeq p = pathStrand n k := by
  cases h : pathStrand n k with
  | black i => exact M.exists_strandSeq_eq_black (blackStrands_structureA n) i
  | red m => exact M.red_mem m

/-- For two different vertices of the path, not being left of the other means being right of
it. -/
lemma not_before_pathStrand_iff (M : KLRWObject (structureA n)) {k l : Fin (n + 3)}
    (h : k ≠ l) :
    ¬ M.Before (pathStrand n k) (pathStrand n l) ↔
      M.Before (pathStrand n l) (pathStrand n k) := by
  obtain ⟨p, hp⟩ := exists_strandSeq_eq_pathStrand M k
  obtain ⟨q, hq⟩ := exists_strandSeq_eq_pathStrand M l
  rw [← hp, ← hq]
  refine M.not_before_iff (blackStrands_structureA_le_one n) M fun e => h ?_
  exact pathStrand_injective n (by rw [← hp, ← hq, e])

/-! ## The object of a permutation of the path -/

variable (n) in
/-- The content of the path is the content of the structure. -/
lemma content_pathStrand :
    content (SimpleGraph.pathGraph (n + 1)) (pathStrand n) = (structureA n).blackStrands := by
  rw [content, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [pathStrand_last, pathStrand_succ_castSucc, Fin.castSucc_zero, pathStrand_zero,
    StrandData.content_red, StrandData.content_black, zero_add, add_zero]
  rfl

/-- A red strand is the first or the last vertex of the path. -/
lemma pathStrand_eq_red {k : Fin (n + 3)} {m : Fin 2} (h : pathStrand n k = .red m) :
    m = 0 ∧ k = 0 ∨ m = 1 ∧ k = Fin.last (n + 2) := by
  fin_cases m
  · exact .inl ⟨rfl, pathStrand_injective n (h.trans (pathStrand_zero n).symm)⟩
  · exact .inr ⟨rfl, pathStrand_injective n (h.trans (pathStrand_last n).symm)⟩

/-- The object whose strand at position `p` is the vertex `σ p` of the path, for a permutation
`σ` that puts the first vertex left of the last one. -/
def objectOfPerm (σ : Equiv.Perm (Fin (n + 3))) (hσ : σ.symm 0 < σ.symm (Fin.last (n + 2))) :
    KLRWObject (structureA n) where
  strandSeq p := pathStrand n (σ (Fin.cast (numStrands_structureA n) p))
  content_eq := by
    rw [← content_pathStrand]
    exact Equiv.sum_comp ((finCongr (numStrands_structureA n)).trans σ)
      fun k => (pathStrand n k).content _
  red_ordered p q m m' hp hq hpq := by
    replace hpq : Fin.cast (numStrands_structureA n) p < Fin.cast (numStrands_structureA n) q := hpq
    rcases pathStrand_eq_red hp with ⟨rfl, hp'⟩ | ⟨rfl, hp'⟩ <;>
      rcases pathStrand_eq_red hq with ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ <;>
      rw [← Equiv.eq_symm_apply] at hp' hq' <;> rw [hp', hq'] at hpq
    exacts [absurd hpq (lt_irrefl _), Fin.zero_lt_one, absurd hpq hσ.asymm,
      absurd hpq (lt_irrefl _)]

/-- The vertices of the path are in the object of `σ` in the order of their positions. -/
lemma before_objectOfPerm_iff {σ : Equiv.Perm (Fin (n + 3))}
    {hσ : σ.symm 0 < σ.symm (Fin.last (n + 2))} {k l : Fin (n + 3)} :
    (objectOfPerm σ hσ).Before (pathStrand n k) (pathStrand n l) ↔ σ.symm k < σ.symm l := by
  have h (k) : pathStrand n k = (objectOfPerm σ hσ).strandSeq
      (Fin.cast (numStrands_structureA n).symm (σ.symm k)) := by simp [objectOfPerm]
  rw [h k, h l, KLRWObject.before_strandSeq_iff (blackStrands_structureA_le_one n)]
  rfl

/-! ## The cup object -/

variable (n) in
/-- The cup object: the strands in the order of the path. -/
noncomputable def cupObject : KLRWObject (structureA n) :=
  objectOfPerm (Equiv.refl _) Fin.last_pos'

lemma strandSeq_cupObject (p : Fin (structureA n).numStrands) :
    (cupObject n).strandSeq p = pathStrand n (Fin.cast (numStrands_structureA n) p) :=
  rfl

/-- In the cup object the vertices of the path are in their order. -/
lemma before_cupObject_iff {k l : Fin (n + 3)} :
    (cupObject n).Before (pathStrand n k) (pathStrand n l) ↔ k < l :=
  before_objectOfPerm_iff

/-- The cup object is not violated: its first and its last strand are red. -/
lemma not_isViolated_cupObject : ¬ IsViolated (cupObject n) := by
  have hn := numStrands_structureA n
  rintro (⟨h, hc⟩ | ⟨h, hc⟩) <;> rw [strandSeq_cupObject] at hc
  · rw [show Fin.cast hn _ = Fin.last (n + 2) from Fin.ext (by simp [hn])] at hc
    simp at hc
  · rw [show Fin.cast hn _ = 0 from Fin.ext (by simp)] at hc
    simp at hc

/-! ## Reversed edges -/

open Classical in
/-- The set of reversed edges of the object `M`: the edges `e` of the path whose later vertex
`e + 1` is left of the earlier vertex `e` in `M`. -/
noncomputable def reversedEdges (M : KLRWObject (structureA n)) : Finset (Fin (n + 2)) :=
  Finset.univ.filter fun e => M.Before (pathStrand n e.succ) (pathStrand n e.castSucc)

lemma mem_reversedEdges {M : KLRWObject (structureA n)} {e : Fin (n + 2)} :
    e ∈ reversedEdges M ↔ M.Before (pathStrand n e.succ) (pathStrand n e.castSucc) := by
  simp [reversedEdges]

lemma notMem_reversedEdges {M : KLRWObject (structureA n)} {e : Fin (n + 2)} :
    e ∉ reversedEdges M ↔ M.Before (pathStrand n e.castSucc) (pathStrand n e.succ) := by
  rw [mem_reversedEdges, not_before_pathStrand_iff M Fin.castSucc_lt_succ.ne']

/-- The order of the strands of an object is transitive. -/
instance (M : KLRWObject (structureA n)) : IsTrans _ M.Before :=
  ⟨fun _ _ _ => KLRWObject.Before.trans (blackStrands_structureA_le_one n)⟩

/-- **Not all edges are reversed**: the first red strand is left of the second. -/
theorem reversedEdges_ne_univ (M : KLRWObject (structureA n)) :
    reversedEdges M ≠ Finset.univ := by
  intro h
  have hrev := (Fin.liftFun_iff_succ (Function.swap M.Before) (f := pathStrand n)).2
    fun e => mem_reversedEdges.1 (h ▸ Finset.mem_univ e)
  have hlast := hrev (Fin.last_pos (n := n + 1))
  rw [pathStrand_zero, pathStrand_last, Function.swap, M.before_red_red_iff] at hlast
  exact absurd hlast (by decide)

/-- If no edge between the vertices `a < b` of the path is reversed, then `a` is left of `b`. -/
lemma before_pathStrand_of_forall_notMem {M : KLRWObject (structureA n)} {a b : Fin (n + 3)}
    (hab : a < b) (h : ∀ e : Fin (n + 2), a ≤ e.castSucc → e.succ ≤ b → e ∉ reversedEdges M) :
    M.Before (pathStrand n a) (pathStrand n b) := by
  induction b using Fin.induction with
  | zero => exact absurd hab (Fin.not_lt_zero a)
  | succ c ih =>
    have hc := notMem_reversedEdges.1 (h c (Fin.le_castSucc_iff.2 hab) le_rfl)
    rcases (Fin.le_castSucc_iff.2 hab).eq_or_lt with rfl | hac
    · exact hc
    · exact (ih hac fun e h₁ h₂ => h e h₁ (h₂.trans c.castSucc_lt_succ.le)).trans
        (blackStrands_structureA_le_one n) hc

/-- If `e` is the only reversed edge, two vertices on the same side of `e` are in their order. -/
lemma before_of_reversedEdges_eq_singleton {M : KLRWObject (structureA n)} {e : Fin (n + 2)}
    (hM : reversedEdges M = {e}) {a b : Fin (n + 3)} (hab : a < b)
    (h : b ≤ e.castSucc ∨ e.succ ≤ a) : M.Before (pathStrand n a) (pathStrand n b) := by
  refine before_pathStrand_of_forall_notMem hab fun f hf hfb hfe => ?_
  obtain rfl := Finset.mem_singleton.1 (hM ▸ hfe)
  rcases h with h | h
  · exact (hfb.trans h).not_gt f.castSucc_lt_succ
  · exact (h.trans hf).not_gt f.castSucc_lt_succ

/-- If no edge is reversed, the vertices of the path are in their order. -/
lemma before_of_reversedEdges_eq_empty {M : KLRWObject (structureA n)} (h : reversedEdges M = ∅)
    {k l : Fin (n + 3)} (hkl : k < l) : M.Before (pathStrand n k) (pathStrand n l) :=
  before_pathStrand_of_forall_notMem hkl fun e _ _ => h ▸ Finset.notMem_empty e

/-! ### The object with given reversed edges

The vertices are sorted by the number of edges before them that are not in `R`, and in the
opposite order of the path where these numbers agree. -/

/-- The number of edges before the vertex `k` that are not in `R`. -/
def unreversedEdgeCount (R : Finset (Fin (n + 2))) (k : Fin (n + 3)) : ℕ :=
  (Rᶜ.filter fun e => e.castSucc < k).card

@[deprecated (since := "2026-12-28")]
alias edgeCount := unreversedEdgeCount

lemma unreversedEdgeCount_succ_of_mem {R : Finset (Fin (n + 2))} {e : Fin (n + 2)} (he : e ∈ R) :
    unreversedEdgeCount R e.succ = unreversedEdgeCount R e.castSucc := by
  refine congrArg Finset.card (Finset.filter_congr fun e' he' => ?_)
  have hne : e' ≠ e := fun h => Finset.mem_compl.1 he' (h ▸ he)
  rw [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff, hne.le_iff_lt]

@[deprecated (since := "2026-12-28")]
alias edgeCount_succ_of_mem := unreversedEdgeCount_succ_of_mem

lemma unreversedEdgeCount_lt {R : Finset (Fin (n + 2))} {e : Fin (n + 2)} (he : e ∉ R)
    {k l : Fin (n + 3)} (hk : k ≤ e.castSucc) (hl : e.castSucc < l) :
    unreversedEdgeCount R k < unreversedEdgeCount R l := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨e, ?_, ?_⟩)
  · exact Finset.monotone_filter_right _ fun e' _ h => h.trans_le (hk.trans hl.le)
  · simp [he, hl]
  · simp [hk]

@[deprecated (since := "2026-12-28")]
alias edgeCount_lt := unreversedEdgeCount_lt

/-- The key by which the vertices of the path are sorted: the number of edges before the vertex
that are not in `R`, then the opposite order of the path. -/
def vertexKey (R : Finset (Fin (n + 2))) (k : Fin (n + 3)) : ℕ ×ₗ (Fin (n + 3))ᵒᵈ :=
  toLex (unreversedEdgeCount R k, OrderDual.toDual k)

lemma vertexKey_injective (R : Finset (Fin (n + 2))) : Function.Injective (vertexKey R) :=
  fun _ _ h => congrArg (fun x : ℕ ×ₗ (Fin (n + 3))ᵒᵈ => OrderDual.ofDual (ofLex x).2) h

lemma vertexKey_lt_of_notMem {R : Finset (Fin (n + 2))} {e : Fin (n + 2)} (he : e ∉ R)
    {k l : Fin (n + 3)} (hk : k ≤ e.castSucc) (hl : e.castSucc < l) :
    vertexKey R k < vertexKey R l :=
  Prod.Lex.toLex_lt_toLex.2 (.inl (unreversedEdgeCount_lt he hk hl))

/-- The edge `e` is reversed in the order of the keys exactly if it is in `R`. -/
lemma vertexKey_succ_lt_iff {R : Finset (Fin (n + 2))} {e : Fin (n + 2)} :
    vertexKey R e.succ < vertexKey R e.castSucc ↔ e ∈ R := by
  refine ⟨fun h => by_contra fun he => ?_, fun he => ?_⟩
  · exact h.asymm (vertexKey_lt_of_notMem he le_rfl Fin.castSucc_lt_succ)
  · exact Prod.Lex.toLex_lt_toLex.2 (.inr
      ⟨unreversedEdgeCount_succ_of_mem he, Fin.castSucc_lt_succ⟩)

/-- **Every set of edges other than the set of all edges is the set of reversed edges of an
object.** -/
theorem exists_reversedEdges_eq {R : Finset (Fin (n + 2))} (hR : R ≠ Finset.univ) :
    ∃ M : KLRWObject (structureA n), reversedEdges M = R := by
  obtain ⟨f, hf⟩ : ∃ f, f ∉ R := by simpa [Finset.eq_univ_iff_forall] using hR
  have hinj := vertexKey_injective R
  refine ⟨objectOfPerm (Tuple.sort (vertexKey R))
    ((Tuple.sort_symm_lt_sort_symm_iff hinj).2 ?_), ?_⟩
  · exact vertexKey_lt_of_notMem hf (Fin.zero_le _) (Fin.castSucc_lt_last f)
  · ext e
    rw [mem_reversedEdges, before_objectOfPerm_iff, Tuple.sort_symm_lt_sort_symm_iff hinj,
      vertexKey_succ_lt_iff]

/-- **Only the cup object has no reversed edge.** -/
theorem reversedEdges_eq_empty_iff (M : KLRWObject (structureA n)) :
    reversedEdges M = ∅ ↔ M = cupObject n := by
  refine ⟨fun h => ?_, ?_⟩
  · refine (KLRWObject.eq_of_before_imp (blackStrands_structureA_le_one n) fun d d' hd => ?_).symm
    obtain ⟨k, rfl⟩ := pathStrand_surjective n d
    obtain ⟨l, rfl⟩ := pathStrand_surjective n d'
    exact before_of_reversedEdges_eq_empty h (before_cupObject_iff.1 hd)
  · rintro rfl
    refine Finset.eq_empty_of_forall_notMem fun e => ?_
    exact notMem_reversedEdges.2 (before_cupObject_iff.2 Fin.castSucc_lt_succ)

@[simp] lemma reversedEdges_cupObject : reversedEdges (cupObject n) = ∅ :=
  (reversedEdges_eq_empty_iff _).2 rfl

instance : Nonempty (KLRWObject (structureA n)) := ⟨cupObject n⟩

/-- An object with set of reversed edges `R` (for the set of all edges, which is not the set of
reversed edges of an object, some object). -/
noncomputable def repState (R : Finset (Fin (n + 2))) : KLRWObject (structureA n) :=
  Function.invFun reversedEdges R

lemma reversedEdges_repState {R : Finset (Fin (n + 2))} (hR : R ≠ Finset.univ) :
    reversedEdges (repState R) = R :=
  Function.invFun_eq (exists_reversedEdges_eq hR)

/-- A set with at most `n + 1` edges is the set of reversed edges of its object. -/
lemma reversedEdges_repState_of_card {R : Finset (Fin (n + 2))} (hR : R.card ≤ n + 1) :
    reversedEdges (repState R) = R := by
  refine reversedEdges_repState ?_
  rintro rfl
  simp at hR

@[simp] lemma repState_empty : repState (∅ : Finset (Fin (n + 2))) = cupObject n :=
  (reversedEdges_eq_empty_iff _).1 (reversedEdges_repState Finset.univ_nonempty.ne_empty.symm)

/-- An object other than the cup object has a reversed edge and an edge that is not
reversed. -/
lemma exists_mem_reversedEdges_and_notMem {M : KLRWObject (structureA n)}
    (hM : M ≠ cupObject n) : ∃ g f, g ∈ reversedEdges M ∧ f ∉ reversedEdges M := by
  obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.2 (mt (reversedEdges_eq_empty_iff M).1 hM)
  obtain ⟨f, hf⟩ := not_forall.1 (mt Finset.eq_univ_iff_forall.2 (reversedEdges_ne_univ M))
  exact ⟨g, f, hg, hf⟩

end KLRW.SlOmega1
