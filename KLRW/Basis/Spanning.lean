/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.LocalReduction

/-! # The normal words span

The spanning half of the basis theorem for the KLRW algebra: the elements
`normalMorph θ X a v` $= y^a ψ_v e_X$, with `v` a normal word, span the words started at `X`, and
those indexed by `normalIndexSet X Y` span the morphisms from `X` to `Y`.

## Main definitions

* `KLRW.normalSpan θ X m c`: the combinations of words in normal form on the first `m` strands
  with at most `c` crossings, modulo words with fewer than `c` crossings.

## Main results

* `KLRW.wordMorph_cross_mem_of_isNormalWord`: a crossing on top of a normal word is a combination
  of normal words with dots on top, up to words with fewer crossings.
* `KLRW.wordMorph_mem_span_normalMorph`: every word started at `X` is a combination of the
  elements `normalMorph θ X a v` with `v` normal.
* `KLRW.klrwHom_eq_span_normalMorph`: the morphisms from `X` to `Y` are spanned by the elements
  `normalMorph θ X a v` with `(a, v) ∈ normalIndexSet X Y`.

## Implementation notes

The proof is by induction on the number of crossings `c` of a word. Dots move to the top
(`wordMorph_map_cross_dots_mem`), up to words with fewer crossings, so it suffices to put one
crossing `ψ_k` on top of a normal word. A normal word on the first `m + 1` strands is
`cycleWord j m ++ w` with `w` normal on the first `m` strands, and `ψ_k` passes the cycle word
(commuting with it, extending it, forming a bigon with it, or passing it with one braid relation)
to land on `w`, where the induction on `m` applies.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]

/-! ## Words in normal form -/

variable (P) in
/-- The words in normal form on the first `m` strands with at most `c` crossings: dots on top of
a normal word `v` on the first `m` strands of length at most `c`. -/
def normalFormWords (m c : ℕ) : Set (List (StrandGenOp P)) :=
  {ops | ∃ (ds : List (Fin P.numStrands)) (v : List (Fin (P.numStrands - 1))),
    IsNormalWord m v ∧ v.length ≤ c ∧ ops = ds.map .dot ++ v.map .cross}

omit [DecidableEq V] in
lemma normalFormWords_mono {m c d : ℕ} (h : c ≤ d) :
    normalFormWords P m c ⊆ normalFormWords P m d := by
  rintro _ ⟨ds, v, hv, hlen, rfl⟩
  exact ⟨ds, v, hv, hlen.trans h, rfl⟩

omit [DecidableEq V] in
lemma map_dot_append_mem_normalFormWords {m c : ℕ} {ops : List (StrandGenOp P)}
    (ds : List (Fin P.numStrands)) (h : ops ∈ normalFormWords P m c) :
    ds.map .dot ++ ops ∈ normalFormWords P m c := by
  obtain ⟨ds', v, hv, hlen, rfl⟩ := h
  exact ⟨ds ++ ds', v, hv, hlen, by simp⟩

/-! ## Normal forms modulo fewer crossings -/

section NormalSpan

variable (θ : KLRWParams S Γ) (X : KLRWObject P)

/-- The span of the words in normal form on the first `m` strands with at most `c` crossings,
started at `X`, together with all words started at `X` with fewer than `c` crossings: the
combinations of normal forms with at most `c` crossings, modulo words with fewer crossings. The
spanning argument puts a word with `c` crossings into `normalSpan θ X P.numStrands c`. -/
def normalSpan (m c : ℕ) : Submodule S (KLRWAlg θ P) :=
  wordSpan θ X (normalFormWords P m c) ⊔ lowerSpan θ X c

variable {θ X}

lemma wordMorph_mem_normalSpan {m c : ℕ} {ops : List (StrandGenOp P)}
    (h : ops ∈ normalFormWords P m c) : wordMorph θ X ops ∈ normalSpan θ X m c :=
  Submodule.mem_sup_left (wordMorph_mem_wordSpan h)

lemma lowerSpan_le_normalSpan {m c d : ℕ} (h : d ≤ c) : lowerSpan θ X d ≤ normalSpan θ X m c :=
  (lowerSpan_mono h).trans le_sup_right

lemma normalSpan_mono {m c d : ℕ} (h : c ≤ d) : normalSpan θ X m c ≤ normalSpan θ X m d :=
  sup_le_sup (wordSpan_mono (normalFormWords_mono h)) (lowerSpan_mono h)

lemma normalSpan_le_iff {m c : ℕ} {T : Submodule S (KLRWAlg θ P)} :
    normalSpan θ X m c ≤ T ↔ wordSpan θ X (normalFormWords P m c) ≤ T ∧ lowerSpan θ X c ≤ T :=
  sup_le_iff

/-- Dots on top of a combination of words in normal form, up to words with fewer than `c`
crossings, give such a combination. -/
lemma dot_mul_mem_normalSpan {N : KLRWObject P} {m c : ℕ} (ds : List (Fin P.numStrands))
    {x : KLRWAlg θ P} (hx : x ∈ normalSpan θ X m c) :
    wordMorph θ N (ds.map .dot) * x ∈ normalSpan θ X m c := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [mul_add]
  refine add_mem (wordMorph_mul_mem_of_forall (fun ops hops =>
    wordMorph_mem_normalSpan (map_dot_append_mem_normalFormWords ds hops)) hy)
    (lowerSpan_le_normalSpan le_rfl ?_)
  simpa using wordMorph_mul_mem_lowerSpan (pre := ds.map .dot) hz

end NormalSpan

/-! ## A crossing on top of a normal word -/

section Key

variable {θ : KLRWParams S Γ} {X : KLRWObject P}

/-- **A cycle word on top.** If the crossing word `u` is a combination of words in normal form
on the first `m` strands, up to lower terms, then so is `cycleWord j m ++ u`, on the first
`m + 1` strands. The dots are moved above the cycle word. -/
lemma wordMorph_cycleWord_append_mem {m j c : ℕ} (hj : j ≤ m) (hm : m < P.numStrands)
    {u : List (Fin (P.numStrands - 1))} (hu : wordMorph θ X (u.map .cross) ∈ normalSpan θ X m c) :
    wordMorph θ X ((cycleWord j m ++ u).map .cross) ∈
      normalSpan θ X (m + 1) ((cycleWord j m : List (Fin (P.numStrands - 1))).length + c) := by
  rw [List.map_append, wordMorph_append]
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hu
  rw [← hyz, mul_add]
  refine add_mem (wordMorph_mul_mem_of_forall ?_ hy) (lowerSpan_le_normalSpan le_rfl ?_)
  · rintro _ ⟨ds, w, hw, hlen, rfl⟩
    refine wordMorph_map_cross_dots_mem X (cycleWord j m) ds (w.map .cross) [] (fun ds' => ?_)
      (lowerSpan_le_normalSpan (by
        simp only [crossCount_nil, zero_add, crossCount_map_cross]
        omega))
    refine wordMorph_mem_normalSpan ⟨ds', _, .succ j hj hm hw, ?_, ?_⟩
    · simp only [List.length_append]
      omega
    · simp
  · have h := wordMorph_mul_mem_lowerSpan (N := strandGenSeqEnd X (u.map .cross))
      (pre := (cycleWord j m).map .cross) hz
    rwa [crossCount_map_cross] at h

variable (X) in
/-- A crossing `ψ_k` far from the crossings of a cycle word `cycleWord a b` commutes with it. -/
lemma wordMorph_cross_cycleWord_comm (pre post : List (StrandGenOp P))
    (k : Fin (P.numStrands - 1)) (a b : ℕ) (hk : k.val + 1 < a ∨ b < k.val) :
    wordMorph θ X (pre ++ .cross k :: ((cycleWord a b).map .cross ++ post)) =
      wordMorph θ X (pre ++ ((cycleWord a b).map .cross ++ .cross k :: post)) :=
  wordMorph_cross_map_cross_comm X pre post k _ fun l hl => by
    have := mem_cycleWord.mp hl
    omega

/-- A crossing far to the left of a cycle word commutes with it, and lands on the normal word
below. -/
lemma wordMorph_cross_cycleWord_mem_of_lt {m j : ℕ} {w : List (Fin (P.numStrands - 1))}
    (hj : j ≤ m) (hm : m < P.numStrands) {k : Fin (P.numStrands - 1)} (hkj : k.val + 1 < j)
    (hk : wordMorph θ X ((k :: w).map .cross) ∈ normalSpan θ X m (w.length + 1)) :
    wordMorph θ X ((k :: (cycleWord j m ++ w)).map .cross) ∈
      normalSpan θ X (m + 1) ((cycleWord j m ++ w).length + 1) := by
  have hcomm := wordMorph_cross_cycleWord_comm (θ := θ) X [] (w.map .cross) k j m (.inl hkj)
  have h := wordMorph_cycleWord_append_mem hj hm hk
  simp only [List.map_cons, List.map_append, List.nil_append, List.length_append] at hcomm h ⊢
  rw [hcomm]
  simpa only [Nat.add_assoc] using h

/-- A crossing just left of a cycle word extends it to a cycle word. -/
lemma wordMorph_cross_cycleWord_mem_of_succ_eq {m j : ℕ} {w : List (Fin (P.numStrands - 1))}
    (hj : j ≤ m) (hm : m < P.numStrands) (hw : IsNormalWord m w) {k : Fin (P.numStrands - 1)}
    (hkj : k.val + 1 = j) :
    wordMorph θ X ((k :: (cycleWord j m ++ w)).map .cross) ∈
      normalSpan θ X (m + 1) ((cycleWord j m ++ w).length + 1) := by
  have hcyc : k :: cycleWord j m = cycleWord k.val m := by
    rw [cycleWord_eq_cons (by omega : k.val < m), hkj]
  refine wordMorph_mem_normalSpan ⟨[], cycleWord k.val m ++ w, .succ k.val (by omega) hm hw, ?_, ?_⟩
  · simp [← hcyc]
  · simp [← hcyc]

/-- A crossing at the first position of a cycle word forms a bigon with it, which has fewer
crossings. -/
lemma wordMorph_cross_cycleWord_mem_lowerSpan {m : ℕ} {w : List (Fin (P.numStrands - 1))}
    {k : Fin (P.numStrands - 1)} (hkm : k.val < m) :
    wordMorph θ X ((k :: (cycleWord k.val m ++ w)).map .cross) ∈
      lowerSpan θ X ((cycleWord k.val m ++ w).length + 1) := by
  rw [cycleWord_eq_cons hkm]
  obtain ⟨rhs, hrule, hrhs⟩ :=
    exists_wordRule_bigon θ (strandGenSeqEnd X ((cycleWord (k.val + 1) m ++ w).map .cross)) k
  have h := wordMorph_mem_lowerSpan_of_wordRule X (pre := []) hrule hrhs
  simp only [List.map_cons, List.map_append, List.nil_append, List.cons_append,
    crossCount_append, crossCount_map_cross, crossCount_nil] at h ⊢
  exact lowerSpan_mono (by simp) h

/-- A crossing at the first position of a cycle word forms a bigon with it. -/
lemma wordMorph_cross_cycleWord_mem_of_eq {m : ℕ} {w : List (Fin (P.numStrands - 1))}
    {k : Fin (P.numStrands - 1)} (hkm : k.val < m) :
    wordMorph θ X ((k :: (cycleWord k.val m ++ w)).map .cross) ∈
      normalSpan θ X (m + 1) ((cycleWord k.val m ++ w).length + 1) :=
  lowerSpan_le_normalSpan le_rfl (wordMorph_cross_cycleWord_mem_lowerSpan hkm)

/-- **A crossing inside a cycle word** passes it with one braid relation, becoming the crossing
one position to the left, up to words with fewer crossings. -/
lemma wordMorph_cross_cycleWord_sub_mem_lowerSpan {m j : ℕ} {w : List (Fin (P.numStrands - 1))}
    {k' k : Fin (P.numStrands - 1)} (hk : k'.val + 1 = k.val) (hjk : j ≤ k'.val)
    (hkm : k.val < m) :
    wordMorph θ X ((k :: (cycleWord j m ++ w)).map .cross) -
        wordMorph θ X ((cycleWord j m ++ k' :: w).map .cross) ∈
      lowerSpan θ X ((cycleWord j m ++ w).length + 1) := by
  obtain ⟨rest, hrule, hrest⟩ := exists_wordRule_braid_of_succ_eq θ
    (strandGenSeqEnd X ((cycleWord (k.val + 1) m ++ w).map .cross)) hk
  have h1 := wordMorph_cross_cycleWord_comm (θ := θ) X []
    ((k' :: k :: (cycleWord (k.val + 1) m ++ w)).map .cross) k j k'.val (.inr (by omega))
  have h3 := wordMorph_cross_cycleWord_comm (θ := θ) X
    ((cycleWord j k'.val).map .cross ++ [.cross k', .cross k]) (w.map .cross) k' (k.val + 1) m
    (.inl (by omega))
  have h2 := wordMorph_sub_mem_lowerSpan_of_wordRule X (pre := (cycleWord j k'.val).map .cross)
    hrule hrest
  rw [cycleWord_eq_append_cons_cons hk hjk hkm]
  simp only [List.map_cons, List.map_append, List.nil_append, List.cons_append,
    List.append_assoc, List.length_append, List.length_cons, crossCount_append,
    crossCount_map_cross] at h1 h2 h3 ⊢
  rw [h1, ← h3]
  exact lowerSpan_mono (by omega) h2

/-- A crossing inside a cycle word passes it with one braid relation, becoming the crossing
one position to the left, and lands on the normal word below. -/
lemma wordMorph_cross_cycleWord_mem_of_gt {m j : ℕ} {w : List (Fin (P.numStrands - 1))}
    (hj : j ≤ m) (hm : m < P.numStrands) {k' k : Fin (P.numStrands - 1)}
    (hk : k'.val + 1 = k.val) (hjk : j ≤ k'.val) (hkm : k.val < m)
    (hk' : wordMorph θ X ((k' :: w).map .cross) ∈ normalSpan θ X m (w.length + 1)) :
    wordMorph θ X ((k :: (cycleWord j m ++ w)).map .cross) ∈
      normalSpan θ X (m + 1) ((cycleWord j m ++ w).length + 1) := by
  have h4 := wordMorph_cycleWord_append_mem hj hm hk'
  refine (Submodule.sub_mem_iff_left _ ?_).mp
    (lowerSpan_le_normalSpan le_rfl (wordMorph_cross_cycleWord_sub_mem_lowerSpan hk hjk hkm))
  simpa only [List.length_append, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h4

/-- **A crossing on top of a normal word.** If `w` is a normal word on the first `m` strands and
the crossing `ψ_k` is among the first `m` strands, then `ψ_k w` is a combination of words in
normal form on the first `m` strands with at most one crossing more than `w`, up to words with at
most as many crossings as `w`. -/
theorem wordMorph_cross_mem_of_isNormalWord {m : ℕ} {w : List (Fin (P.numStrands - 1))}
    (hw : IsNormalWord m w) (k : Fin (P.numStrands - 1)) (hk : k.val + 1 < m) :
    wordMorph θ X ((k :: w).map .cross) ∈ normalSpan θ X m (w.length + 1) := by
  induction hw generalizing k with
  | zero => omega
  | succ j hj hm hv ih =>
    rcases lt_or_ge (k.val + 1) j with hkj | hkj
    · exact wordMorph_cross_cycleWord_mem_of_lt hj hm hkj (ih k (by omega))
    rcases hkj.eq_or_lt with hkj | hkj
    · exact wordMorph_cross_cycleWord_mem_of_succ_eq hj hm hv hkj.symm
    rcases (Nat.lt_succ_iff.mp hkj).eq_or_lt with hkj | hkj
    · subst hkj
      exact wordMorph_cross_cycleWord_mem_of_eq (by omega)
    · exact wordMorph_cross_cycleWord_mem_of_gt (k' := ⟨k.val - 1, by omega⟩) hj hm
        (by dsimp only; omega) (by dsimp only; omega) (by omega) (ih _ (by dsimp only; omega))

end Key

/-! ## The induction on the number of crossings -/

section Induction

variable {θ : KLRWParams S Γ} {X : KLRWObject P}

/-- A crossing on top of dots on top of a normal word: the dots move above the crossing, up to
words with fewer crossings. -/
lemma wordMorph_cross_normalForm_mem {c : ℕ}
    (hlow : lowerSpan θ X c ≤ wordSpan θ X (normalFormWords P P.numStrands c))
    (k : Fin (P.numStrands - 1)) (ds : List (Fin P.numStrands))
    {v : List (Fin (P.numStrands - 1))} (hv : IsNormalWord P.numStrands v)
    (hlen : v.length + 1 ≤ c) :
    wordMorph θ X ([.cross k] ++ (ds.map .dot ++ v.map .cross)) ∈
      wordSpan θ X (normalFormWords P P.numStrands c) := by
  have hsup : normalSpan θ X P.numStrands (v.length + 1) ≤
      wordSpan θ X (normalFormWords P P.numStrands c) :=
    normalSpan_le_iff.2
      ⟨wordSpan_mono (normalFormWords_mono hlen), (lowerSpan_mono hlen).trans hlow⟩
  refine wordMorph_cross_dots_mem X k (v.map .cross) ds [] (fun ds' => hsup ?_)
    (((lowerSpan_mono (by simpa using hlen))).trans hlow)
  rw [List.nil_append, wordMorph_append]
  exact dot_mul_mem_normalSpan ds' (wordMorph_cross_mem_of_isNormalWord hv k (by omega))

/-- **Words with at most `c` crossings are spanned by words in normal form** with at most `c`
crossings. -/
theorem wordMorph_mem_wordSpan_normalFormWords (c : ℕ) (ops : List (StrandGenOp P))
    (hc : crossCount ops ≤ c) :
    wordMorph θ X ops ∈ wordSpan θ X (normalFormWords P P.numStrands c) := by
  induction c using Nat.strong_induction_on generalizing ops with
  | _ c ihc =>
  have hlow : lowerSpan θ X c ≤ wordSpan θ X (normalFormWords P P.numStrands c) :=
    wordSpan_le_iff.mpr fun u (hu : _ < c) =>
      wordSpan_mono (normalFormWords_mono hu.le) (ihc _ hu u le_rfl)
  induction ops with
  | nil => exact wordMorph_mem_wordSpan ⟨[], [], .nil le_rfl, by simp, by simp⟩
  | cons op ops ih =>
    rw [wordMorph_cons]
    cases op with
    | dot p =>
      exact wordMorph_mul_mem_of_forall (fun u hu => wordMorph_mem_wordSpan
        (map_dot_append_mem_normalFormWords [p] hu)) (ih (by simpa using hc))
    | idem =>
      rw [← wordMorph_cons, wordMorph_cons_idem]
      exact ih (by simpa using hc)
    | cross k =>
      simp only [crossCount_cons_cross] at hc
      refine wordMorph_mul_mem_of_forall ?_ (ihc (c - 1) (by omega) ops (by omega))
      rintro _ ⟨ds, v, hv, hlen, rfl⟩
      exact wordMorph_cross_normalForm_mem hlow k ds hv (by omega)

end Induction

/-! ## The normal words span -/

section Span

variable (θ : KLRWParams S Γ)

/-- **The normal words span.** Every word started at `X` is a combination of the elements
`normalMorph θ X a v` $= y^a ψ_v e_X$ with `v` a normal word. -/
theorem wordMorph_mem_span_normalMorph (X : KLRWObject P) (ops : List (StrandGenOp P)) :
    wordMorph θ X ops ∈ Submodule.span S {x | ∃ (a : Fin P.numStrands → ℕ)
      (v : List (Fin (P.numStrands - 1))), IsNormalWord P.numStrands v ∧
        x = normalMorph θ X a v} := by
  refine wordSpan_le_iff.mpr ?_ (wordMorph_mem_wordSpan_normalFormWords _ ops le_rfl)
  rintro _ ⟨ds, v, hv, -, rfl⟩
  exact Submodule.subset_span ⟨_, v, hv, wordMorph_map_dot_append_eq_normalMorph X ds v⟩

/-- The span of the words is closed under multiplication: a product of two words is `0` or a
word. -/
lemma mul_mem_span_wordMorph {x y : KLRWAlg θ P}
    (hx : x ∈ Submodule.span S {z | ∃ (M : KLRWObject P) (ops : List (StrandGenOp P)),
      z = wordMorph θ M ops})
    (hy : y ∈ Submodule.span S {z | ∃ (M : KLRWObject P) (ops : List (StrandGenOp P)),
      z = wordMorph θ M ops}) :
    x * y ∈ Submodule.span S {z | ∃ (M : KLRWObject P) (ops : List (StrandGenOp P)),
      z = wordMorph θ M ops} := by
  have h := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨_, ⟨N, ops₁, rfl⟩, _, ⟨M, ops₂, rfl⟩, rfl⟩
  change wordMorph θ N ops₁ * wordMorph θ M ops₂ ∈ _
  by_cases hM : strandGenSeqEnd M ops₂ = N
  · rw [wordMorph_mul_wordMorph θ M N hM]
    exact Submodule.subset_span ⟨M, _, rfl⟩
  · rw [wordMorph_mul_wordMorph_of_ne θ M N hM]
    exact zero_mem _

/-- The image of every element of the free algebra is a combination of words. -/
lemma mk'_mem_span_wordMorph (x : KLRWFreeAlg S P) :
    (klrwRel θ P).mk' x ∈ Submodule.span S
      {z | ∃ (M : KLRWObject P) (ops : List (StrandGenOp P)), z = wordMorph θ M ops} := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, klrwRel_mk'_smul, map_one,
      ← (completeOrthogonalIdempotents_idemMorph (θ := θ)).complete]
    exact Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun M _ => Submodule.subset_span ⟨M, [], (wordMorph_nil θ M).symm⟩)
  | grade1 g =>
    refine Submodule.subset_span ⟨g.domain, [g.op], ?_⟩
    rw [wordMorph, strandGenSeq, strandGenSeq, map_mul]
    exact (generator_mul_idemMorph g).symm
  | mul a b ha hb =>
    rw [map_mul]
    exact mul_mem_span_wordMorph θ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact add_mem ha hb

/-- **The words span the KLRW algebra.** -/
theorem span_wordMorph_eq_top :
    Submodule.span S {z | ∃ (M : KLRWObject P) (ops : List (StrandGenOp P)),
      z = wordMorph θ M ops} = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨x, rfl⟩ := (klrwRel θ P).mk'_surjective x
  exact mk'_mem_span_wordMorph θ x

/-- A crossing word that crosses two red strands is zero, in any context. -/
lemma wordMorph_append_map_cross_eq_zero {X : KLRWObject P} {v : List (Fin (P.numStrands - 1))}
    (h : ¬ X.IsCrossable v) (pre : List (StrandGenOp P)) :
    wordMorph θ X (pre ++ v.map .cross) = 0 := by
  induction v generalizing pre with
  | nil => exact absurd trivial h
  | cons k v ih =>
    by_cases hv : X.IsCrossable v
    · have hb : (strandGenSeqEnd X (v.map .cross)).BothRed k := by
        simpa [hv] using h
      rw [List.map_cons, ← List.singleton_append, ← List.append_assoc]
      exact wordMorph_append_append_eq_zero θ X pre _ _ (wordMorph_cross_two_red θ hb)
    · rw [List.map_cons, ← List.singleton_append, ← List.append_assoc]
      exact ih hv _

/-- A basis candidate with a dot on a red strand of its end object is zero. -/
lemma normalMorph_eq_zero_of_red {X : KLRWObject P} {a : Fin P.numStrands → ℕ}
    {v : List (Fin (P.numStrands - 1))} {p : Fin P.numStrands}
    (hp : ((strandGenSeqEnd X (v.map .cross)).strandSeq p).color = .red) (ha : a p ≠ 0) :
    normalMorph θ X a v = 0 := by
  set L := (List.finRange P.numStrands).flatMap fun q => List.replicate (a q) q
  have hmem : p ∈ L :=
    List.mem_flatMap.mpr ⟨p, List.mem_finRange p, List.mem_replicate.mpr ⟨ha, rfl⟩⟩
  rw [normalMorph, dotsWord_eq_map, wordMorph_map_dot_append_of_perm X
    ((List.perm_cons_erase hmem).trans (List.perm_append_singleton _ _).symm), List.map_append,
    List.map_singleton]
  exact wordMorph_append_append_eq_zero θ X _ _ _ (wordMorph_dot_on_red θ hp)

/-- A basis candidate `normalMorph θ X a v` ending at `Y` is in the span of the basis elements
of the morphisms from `X` to `Y` of any set `s` that contains those with the word `v`: it is one
of them, or zero. -/
lemma normalMorph_mem_span_image {X Y : KLRWObject P}
    {s : Set ((Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)))} (a : Fin P.numStrands → ℕ)
    {v : List (Fin (P.numStrands - 1))} (hv : IsNormalWord P.numStrands v)
    (hY : strandGenSeqEnd X (v.map .cross) = Y)
    (hs : ∀ a', (a', v) ∈ normalIndexSet X Y → (a', v) ∈ s) :
    normalMorph θ X a v ∈ Submodule.span S
      ((fun i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ X i.1 i.2) '' s) := by
  by_cases hc : X.IsCrossable v
  · by_cases ha : ∀ p, (Y.strandSeq p).color = .red → a p = 0
    · exact Submodule.subset_span ⟨(a, v), hs a ⟨hv, hc, hY, ha⟩, rfl⟩
    · push Not at ha
      obtain ⟨p, hp, hap⟩ := ha
      rw [normalMorph_eq_zero_of_red θ (hY ▸ hp) hap]
      exact zero_mem _
  · rw [normalMorph, wordMorph_append_map_cross_eq_zero θ hc]
    exact zero_mem _

/-- `e_Y` times a basis candidate `normalMorph θ X a v` is in the span of the basis elements of
the morphisms from `X` to `Y` of any set `s` that contains those with the word `v`. -/
lemma idemMorph_mul_normalMorph_mem_span_image {X Y : KLRWObject P}
    {s : Set ((Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)))} (a : Fin P.numStrands → ℕ)
    {v : List (Fin (P.numStrands - 1))} (hv : IsNormalWord P.numStrands v)
    (hs : ∀ a', (a', v) ∈ normalIndexSet X Y → (a', v) ∈ s) :
    idemMorph θ Y * normalMorph θ X a v ∈ Submodule.span S
      ((fun i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ X i.1 i.2) '' s) := by
  rw [← wordMorph_nil θ Y, normalMorph]
  by_cases hY : strandGenSeqEnd X (dotsWord a ++ v.map .cross) = Y
  · rw [wordMorph_mul_wordMorph θ X Y hY, List.nil_append, ← normalMorph]
    rw [strandGenSeqEnd_dotsWord_append] at hY
    exact normalMorph_mem_span_image θ a hv hY hs
  · rw [wordMorph_mul_wordMorph_of_ne θ X Y hY]
    exact zero_mem _

/-- Multiplying a combination of basis candidates started at `X` by `e_Y` on the left gives a
combination of the basis elements of the morphisms from `X` to `Y`. -/
lemma idemMorph_mul_mem_span_image {X Y : KLRWObject P} {x : KLRWAlg θ P}
    (hx : x ∈ Submodule.span S {x | ∃ (a : Fin P.numStrands → ℕ)
      (v : List (Fin (P.numStrands - 1))), IsNormalWord P.numStrands v ∧
        x = normalMorph θ X a v}) :
    idemMorph θ Y * x ∈ Submodule.span S
      ((fun i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ X i.1 i.2) '' normalIndexSet X Y) := by
  refine (Submodule.map_span_le (LinearMap.mulLeft S (idemMorph θ Y)) _ _).mpr ?_
    (Submodule.mem_map_of_mem hx)
  rintro _ ⟨a, v, hv, rfl⟩
  exact idemMorph_mul_normalMorph_mem_span_image θ a hv fun _ h => h

/-- **The basis candidates span the morphisms.** The morphisms from `X` to `Y` are spanned by
the elements `normalMorph θ X a v` $= y^a ψ_v e_X$ with `(a, v) ∈ normalIndexSet X Y`. -/
theorem klrwHom_le_span_normalMorph (X Y : KLRWObject P) :
    klrwHom θ X Y ≤ Submodule.span S
      ((fun i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ X i.1 i.2) '' normalIndexSet X Y) := by
  rw [klrwHom, LinearMap.range_eq_map, ← span_wordMorph_eq_top, Submodule.map_span_le]
  rintro _ ⟨M, ops, rfl⟩
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  rw [← wordMorph_nil θ X]
  by_cases hM : strandGenSeqEnd X [] = M
  · rw [wordMorph_mul_wordMorph θ X M hM, List.append_nil]
    exact idemMorph_mul_mem_span_image θ (wordMorph_mem_span_normalMorph θ X ops)
  · rw [wordMorph_mul_wordMorph_of_ne θ X M hM, mul_zero]
    exact zero_mem _

/-- The basis elements of the morphisms from `X` to `Y` are morphisms from `X` to `Y`. -/
theorem normalMorph_mem_klrwHom {X Y : KLRWObject P}
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))}
    (hi : i ∈ normalIndexSet X Y) : normalMorph θ X i.1 i.2 ∈ klrwHom θ X Y := by
  have hend : strandGenSeqEnd X (dotsWord i.1 ++ i.2.map .cross) = Y := by
    rw [strandGenSeqEnd_dotsWord_append, hi.2.2.1]
  exact hend ▸ wordMorph_mem_klrwHom θ X _

/-- **Spanning half of the basis theorem.** The morphisms from `X` to `Y` are the span of the
elements `normalMorph θ X a v` $= y^a ψ_v e_X$ with `(a, v) ∈ normalIndexSet X Y`. -/
theorem klrwHom_eq_span_normalMorph (X Y : KLRWObject P) :
    klrwHom θ X Y = Submodule.span S
      ((fun i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ X i.1 i.2) '' normalIndexSet X Y) :=
  le_antisymm (klrwHom_le_span_normalMorph θ X Y)
    (Submodule.span_le.mpr (by rintro _ ⟨i, hi, rfl⟩; exact normalMorph_mem_klrwHom θ hi))

/-- The family of normal diagrams from `X` to `Y` spans the morphisms from `X` to `Y`. -/
lemma span_range_normalMorph (X Y : KLRWObject P) :
    Submodule.span S (Set.range fun i : normalIndexSet X Y => normalMorph θ X i.1.1 i.1.2) =
      klrwHom θ X Y := by
  rw [klrwHom_eq_span_normalMorph, Set.image_eq_range]

end Span

end KLRW
