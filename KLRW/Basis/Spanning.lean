/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.CrossNormalWord
public import KLRW.Basis.LocalReduction
public import KLRW.Basis.WordSpan

/-! # The normal words span

The spanning half of the basis theorem for the KLRW algebra: the elements
`normalMorph θ X a v` $= y^a ψ_v e_X$, with `v` a normal word, span the words started at `X`, and
those indexed by `normalIndexSet X Y` span the morphisms from `X` to `Y`. The argument works
relative to a set `K` of allowed crossing positions: the words that only cross at positions in `K`
are spanned by the elements `normalMorph θ X a v` with `v` a normal word with letters in `K`.

## Main definitions

* `KLRW.normalFormWords P K m c`: the words in normal form on the first `m` strands with at most
  `c` crossings, all at positions in `K`.
* `KLRW.normalSpan θ X K m c`: the combinations of words in normal form on the first `m` strands
  with at most `c` crossings, modulo words with fewer than `c` crossings, all crossing at
  positions in `K`.

## Main results

* `KLRW.wordMorph_cross_mem_of_isNormalWord`: a crossing on top of a normal word is a combination
  of normal words with dots on top, up to words with fewer crossings.
* `KLRW.wordMorph_mem_span_normalMorph_of_crossingsIn`: every word started at `X` that only
  crosses at positions in `K` is a combination of the elements `normalMorph θ X a v` with `v`
  normal with letters in `K`.
* `KLRW.wordMorph_mem_span_normalMorph`: every word started at `X` is a combination of the
  elements `normalMorph θ X a v` with `v` normal.
* `KLRW.klrwHom_eq_span_normalMorph`: the morphisms from `X` to `Y` are spanned by the elements
  `normalMorph θ X a v` with `(a, v) ∈ normalIndexSet X Y`.

## Implementation notes

The proof is by induction on the number of crossings of a word. Dots move to the top
(`wordMorph_cross_dots_mem`), so it suffices to put one crossing `ψ_k` on top of a normal word.
Modulo words with fewer crossings this is a normal word or zero, and no step leaves the set `K`
(`CrossNormalWord.lean`). The basis theorem uses `K = Set.univ`.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]

/-! ## Words in normal form -/

section NormalForm

variable (P) in
/-- The words in normal form on the first `m` strands with at most `c` crossings, all at
positions in `K`: dots on top of a normal word `v` on the first `m` strands of length at most
`c` with letters in `K`. -/
def normalFormWords (K : Set (Fin (P.numStrands - 1))) (m c : ℕ) : Set (List (StrandGenOp P)) :=
  {ops | ∃ (ds : List (Fin P.numStrands)) (v : List (Fin (P.numStrands - 1))),
    IsNormalWord m v ∧ (∀ k ∈ v, k ∈ K) ∧ v.length ≤ c ∧ ops = ds.map .dot ++ v.map .cross}

variable {K : Set (Fin (P.numStrands - 1))}

omit [DecidableEq V] in
lemma normalFormWords_mono {m c d : ℕ} (h : c ≤ d) :
    normalFormWords P K m c ⊆ normalFormWords P K m d := by
  rintro _ ⟨ds, v, hv, hvK, hlen, rfl⟩
  exact ⟨ds, v, hv, hvK, hlen.trans h, rfl⟩

omit [DecidableEq V] in
lemma map_dot_append_mem_normalFormWords {m c : ℕ} {ops : List (StrandGenOp P)}
    (ds : List (Fin P.numStrands)) (h : ops ∈ normalFormWords P K m c) :
    ds.map .dot ++ ops ∈ normalFormWords P K m c := by
  obtain ⟨ds', v, hv, hvK, hlen, rfl⟩ := h
  exact ⟨ds ++ ds', v, hv, hvK, hlen, by simp⟩

/-! ## Normal forms modulo fewer crossings -/

section NormalSpan

variable (θ : KLRWParams S Γ) (X : KLRWObject P)

/-- The combinations of words in normal form on the first `m` strands with at most `c`
crossings, modulo words with fewer than `c` crossings; all words start at `X` and only cross at
positions in `K`. -/
def normalSpan (K : Set (Fin (P.numStrands - 1))) (m c : ℕ) : Submodule S (KLRWAlg θ P) :=
  wordSpan θ X (normalFormWords P K m c) ⊔ lowerSpan θ X K c

variable {θ X}

lemma wordMorph_mem_normalSpan {m c : ℕ} {ops : List (StrandGenOp P)}
    (h : ops ∈ normalFormWords P K m c) : wordMorph θ X ops ∈ normalSpan θ X K m c :=
  Submodule.mem_sup_left (wordMorph_mem_wordSpan h)

lemma lowerSpan_le_normalSpan {m c d : ℕ} (h : d ≤ c) :
    lowerSpan θ X K d ≤ normalSpan θ X K m c :=
  (lowerSpan_mono h).trans le_sup_right

lemma normalSpan_mono {m c d : ℕ} (h : c ≤ d) : normalSpan θ X K m c ≤ normalSpan θ X K m d :=
  sup_le_sup (wordSpan_mono (normalFormWords_mono h)) (lowerSpan_mono h)

lemma normalSpan_le_iff {m c : ℕ} {T : Submodule S (KLRWAlg θ P)} :
    normalSpan θ X K m c ≤ T ↔
      wordSpan θ X (normalFormWords P K m c) ≤ T ∧ lowerSpan θ X K c ≤ T :=
  sup_le_iff

/-- If words with fewer than `d` crossings are combinations of words in normal form with at most `d`
crossings, then `normalSpan` consists of such combinations. -/
lemma normalSpan_le_wordSpan_normalFormWords {m c d : ℕ} (h : c ≤ d)
    (hlow : lowerSpan θ X K d ≤ wordSpan θ X (normalFormWords P K m d)) :
    normalSpan θ X K m c ≤ wordSpan θ X (normalFormWords P K m d) :=
  (normalSpan_mono h).trans (normalSpan_le_iff.2 ⟨le_rfl, hlow⟩)

/-- Dots on top of a combination of words in normal form, up to words with fewer than `c`
crossings, give such a combination. -/
lemma dot_mul_mem_normalSpan {N : KLRWObject P} {m c : ℕ} (ds : List (Fin P.numStrands))
    {x : KLRWAlg θ P} (hx : x ∈ normalSpan θ X K m c) :
    wordMorph θ N (ds.map .dot) * x ∈ normalSpan θ X K m c := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [mul_add]
  refine add_mem (wordMorph_mul_mem_of_forall (fun ops hops =>
    wordMorph_mem_normalSpan (map_dot_append_mem_normalFormWords ds hops)) hy)
    (lowerSpan_le_normalSpan le_rfl ?_)
  simpa using wordMorph_mul_mem_lowerSpan (pre := ds.map .dot) (crossingsIn_map_dot ds) hz

end NormalSpan

end NormalForm

/-! ## A crossing on top of a normal word -/

section Key

variable {θ : KLRWParams S Γ} {X : KLRWObject P} {K : Set (Fin (P.numStrands - 1))}

/-- **A cycle word on top.** If the crossing word `u` is a combination of words in normal form
on the first `m` strands, up to lower terms, then so is `cycleWord j m ++ u`, on the first
`m + 1` strands. The dots are moved above the cycle word. -/
lemma wordMorph_cycleWord_append_mem {m j c : ℕ} (hj : j ≤ m) (hm : m < P.numStrands)
    (hK : ∀ l ∈ (cycleWord j m : List (Fin (P.numStrands - 1))), l ∈ K)
    {u : List (Fin (P.numStrands - 1))}
    (hu : wordMorph θ X (u.map .cross) ∈ normalSpan θ X K m c) :
    wordMorph θ X ((cycleWord j m ++ u).map .cross) ∈
      normalSpan θ X K (m + 1) ((cycleWord j m : List (Fin (P.numStrands - 1))).length + c) := by
  rw [List.map_append, wordMorph_append]
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hu
  rw [← hyz, mul_add]
  refine add_mem (wordMorph_mul_mem_of_forall ?_ hy) (lowerSpan_le_normalSpan le_rfl ?_)
  · rintro _ ⟨ds, w, hw, hwK, hlen, rfl⟩
    refine wordMorph_map_cross_dots_mem X (cycleWord j m) ds (w.map .cross) [] hK crossingsIn_nil
      ((crossingsIn_map_cross w).2 hwK) (fun ds' => ?_) (lowerSpan_le_normalSpan (by
        simp only [crossCount_nil, zero_add, crossCount_map_cross]
        omega))
    refine wordMorph_mem_normalSpan ⟨ds', _, .succ j hj hm hw,
      fun l hl => (List.mem_append.mp hl).elim (hK l) (hwK l), ?_, ?_⟩
    · simp only [List.length_append]
      omega
    · simp
  · have h := wordMorph_mul_mem_lowerSpan (N := strandGenSeqEnd X (u.map .cross))
      (pre := (cycleWord j m).map .cross) ((crossingsIn_map_cross _).2 hK) hz
    rwa [crossCount_map_cross] at h

/-- A crossing far to the left of a cycle word commutes with it, and lands on the normal word
below. -/
lemma wordMorph_cross_cycleWord_mem_of_lt {m j : ℕ} {w : List (Fin (P.numStrands - 1))}
    (hj : j ≤ m) (hm : m < P.numStrands)
    (hK : ∀ l ∈ (cycleWord j m : List (Fin (P.numStrands - 1))), l ∈ K)
    {k : Fin (P.numStrands - 1)} (hkj : k.val + 1 < j)
    (hk : wordMorph θ X ((k :: w).map .cross) ∈ normalSpan θ X K m (w.length + 1)) :
    wordMorph θ X ((k :: (cycleWord j m ++ w)).map .cross) ∈
      normalSpan θ X K (m + 1) ((cycleWord j m ++ w).length + 1) := by
  have hcomm := wordMorph_cross_cycleWord_comm (θ := θ) X [] (w.map .cross) k j m (.inl hkj)
  have h := wordMorph_cycleWord_append_mem hj hm hK hk
  simp only [List.map_cons, List.map_append, List.nil_append, List.length_append] at hcomm h ⊢
  rw [hcomm]
  simpa only [Nat.add_assoc] using h

/-- A crossing just left of a cycle word extends it to a cycle word. -/
lemma wordMorph_cross_cycleWord_mem_of_succ_eq {m j : ℕ} {w : List (Fin (P.numStrands - 1))}
    (hj : j ≤ m) (hm : m < P.numStrands) (hw : IsNormalWord m w)
    (hK : ∀ l ∈ cycleWord j m ++ w, l ∈ K) {k : Fin (P.numStrands - 1)} (hkK : k ∈ K)
    (hkj : k.val + 1 = j) :
    wordMorph θ X ((k :: (cycleWord j m ++ w)).map .cross) ∈
      normalSpan θ X K (m + 1) ((cycleWord j m ++ w).length + 1) := by
  have hcyc := cons_cycleWord hkj hj
  refine wordMorph_mem_normalSpan ⟨[], cycleWord k.val m ++ w, .succ k.val (by omega) hm hw,
    ?_, ?_, ?_⟩
  · rw [← hcyc, List.cons_append]
    exact List.forall_mem_cons.mpr ⟨hkK, hK⟩
  · simp [← hcyc]
  · simp [← hcyc]

/-- A crossing at the first position of a cycle word forms a bigon with it. -/
lemma wordMorph_cross_cycleWord_mem_of_eq {m : ℕ} {w : List (Fin (P.numStrands - 1))}
    {k : Fin (P.numStrands - 1)} (hkm : k.val < m) (hK : ∀ l ∈ cycleWord k.val m ++ w, l ∈ K) :
    wordMorph θ X ((k :: (cycleWord k.val m ++ w)).map .cross) ∈
      normalSpan θ X K (m + 1) ((cycleWord k.val m ++ w).length + 1) :=
  lowerSpan_le_normalSpan le_rfl (wordMorph_cross_cycleWord_mem_lowerSpan hkm hK)

/-- A crossing inside a cycle word passes it with one braid relation, becoming the crossing
one position to the left, and lands on the normal word below. -/
lemma wordMorph_cross_cycleWord_mem_of_gt {m j : ℕ} {w : List (Fin (P.numStrands - 1))}
    (hj : j ≤ m) (hm : m < P.numStrands) {k' k : Fin (P.numStrands - 1)}
    (hk : k'.val + 1 = k.val) (hjk : j ≤ k'.val) (hkm : k.val < m)
    (hK : ∀ l ∈ cycleWord j m ++ w, l ∈ K)
    (hk' : wordMorph θ X ((k' :: w).map .cross) ∈ normalSpan θ X K m (w.length + 1)) :
    wordMorph θ X ((k :: (cycleWord j m ++ w)).map .cross) ∈
      normalSpan θ X K (m + 1) ((cycleWord j m ++ w).length + 1) := by
  have h4 := wordMorph_cycleWord_append_mem hj hm
    (fun l hl => hK l (List.mem_append_left _ hl)) hk'
  refine (Submodule.sub_mem_iff_left _ ?_).mp (lowerSpan_le_normalSpan le_rfl
    (wordMorph_cross_cycleWord_sub_mem_lowerSpan hk hjk hkm hK))
  simpa only [List.length_append, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h4

/-- **A crossing on top of a normal word.** If `w` is a normal word on the first `m` strands and
the crossing `ψ_k` is among the first `m` strands, then `ψ_k w` is a combination of words in
normal form on the first `m` strands with at most one crossing more than `w`, up to words with at
most as many crossings as `w`. If `k` and the letters of `w` are in `K`, then so are the letters
of all these words. -/
theorem wordMorph_cross_mem_of_isNormalWord {m : ℕ} {w : List (Fin (P.numStrands - 1))}
    (hw : IsNormalWord m w) (hwK : ∀ l ∈ w, l ∈ K) (k : Fin (P.numStrands - 1)) (hkK : k ∈ K)
    (hk : k.val + 1 < m) :
    wordMorph θ X ((k :: w).map .cross) ∈ normalSpan θ X K m (w.length + 1) := by
  by_cases hasc : IsLeftAscent (wordPerm w) k
  · obtain ⟨w', hw', hlen, -, hK', hsub⟩ :=
      exists_isNormalWord_cross_sub_mem_lowerSpan_of_mem (θ := θ) (X := X) hw hwK k hkK hk hasc
    exact (Submodule.sub_mem_iff_left _ (wordMorph_mem_normalSpan
      ⟨[], w', hw', hK', hlen.le, by simp⟩)).mp (lowerSpan_le_normalSpan le_rfl hsub)
  · exact lowerSpan_le_normalSpan le_rfl
      (wordMorph_cross_mem_lowerSpan_of_not_isLeftAscent_of_mem hw hwK k hkK hk hasc)

end Key

/-! ## The induction on the number of crossings -/

section Induction

variable {θ : KLRWParams S Γ} {X : KLRWObject P} {K : Set (Fin (P.numStrands - 1))}

/-- A crossing on top of dots on top of a normal word: the dots move above the crossing, up to
words with fewer crossings. -/
lemma wordMorph_cross_normalForm_mem {c : ℕ}
    (hlow : lowerSpan θ X K c ≤ wordSpan θ X (normalFormWords P K P.numStrands c))
    (k : Fin (P.numStrands - 1)) (hkK : k ∈ K) (ds : List (Fin P.numStrands))
    {v : List (Fin (P.numStrands - 1))} (hv : IsNormalWord P.numStrands v)
    (hvK : ∀ l ∈ v, l ∈ K) (hlen : v.length + 1 ≤ c) :
    wordMorph θ X ([.cross k] ++ (ds.map .dot ++ v.map .cross)) ∈
      wordSpan θ X (normalFormWords P K P.numStrands c) := by
  have hsup := normalSpan_le_wordSpan_normalFormWords hlen hlow
  refine wordMorph_cross_dots_mem X k (v.map .cross) ds [] crossingsIn_nil
    ((crossingsIn_map_cross v).2 hvK) (fun ds' => hsup ?_)
    (((lowerSpan_mono (by simpa using hlen))).trans hlow)
  rw [List.nil_append, wordMorph_append]
  exact dot_mul_mem_normalSpan ds' (wordMorph_cross_mem_of_isNormalWord hv hvK k hkK (by omega))

/-- **Words with at most `c` crossings are spanned by words in normal form** with at most `c`
crossings. If the word only crosses at positions in `K`, then so do these words in normal
form. -/
theorem wordMorph_mem_wordSpan_normalFormWords (c : ℕ) (ops : List (StrandGenOp P))
    (hc : crossCount ops ≤ c) (hK : CrossingsIn K ops) :
    wordMorph θ X ops ∈ wordSpan θ X (normalFormWords P K P.numStrands c) := by
  induction c using Nat.strong_induction_on generalizing ops with
  | _ c ihc =>
  have hlow : lowerSpan θ X K c ≤ wordSpan θ X (normalFormWords P K P.numStrands c) :=
    wordSpan_le_iff.mpr fun u hu =>
      wordSpan_mono (normalFormWords_mono hu.1.le) (ihc _ hu.1 u le_rfl hu.2)
  induction ops with
  | nil => exact wordMorph_mem_wordSpan ⟨[], [], .nil le_rfl, by simp, by simp, by simp⟩
  | cons op ops ih =>
    rw [wordMorph_cons]
    cases op with
    | dot p =>
      exact wordMorph_mul_mem_of_forall (fun u hu => wordMorph_mem_wordSpan
        (map_dot_append_mem_normalFormWords [p] hu))
        (ih (by simpa using hc) ((crossingsIn_cons_dot p ops).1 hK))
    | idem =>
      rw [← wordMorph_cons, wordMorph_cons_idem]
      exact ih (by simpa using hc) ((crossingsIn_cons_idem ops).1 hK)
    | cross k =>
      rw [crossingsIn_cons_cross] at hK
      simp only [crossCount_cons_cross] at hc
      refine wordMorph_mul_mem_of_forall ?_ (ihc (c - 1) (by omega) ops (by omega) hK.2)
      rintro _ ⟨ds, v, hv, hvK, hlen, rfl⟩
      exact wordMorph_cross_normalForm_mem hlow k hK.1 ds hv hvK (by omega)

/-- The words in normal form are the elements `normalMorph θ X a v`. -/
lemma wordSpan_normalFormWords_le (K : Set (Fin (P.numStrands - 1))) (m c : ℕ) :
    wordSpan θ X (normalFormWords P K m c) ≤ Submodule.span S {x | ∃ (a : Fin P.numStrands → ℕ)
      (v : List (Fin (P.numStrands - 1))), IsNormalWord m v ∧ (∀ k ∈ v, k ∈ K) ∧ v.length ≤ c ∧
        x = normalMorph θ X a v} := by
  refine wordSpan_le_iff.mpr ?_
  rintro _ ⟨ds, v, hv, hvK, hlen, rfl⟩
  exact Submodule.subset_span
    ⟨_, v, hv, hvK, hlen, wordMorph_map_dot_append_eq_normalMorph X ds v⟩

end Induction

/-! ## The normal words span -/

section Span

variable (θ : KLRWParams S Γ)

/-- **The normal words span, relative to a set of crossings.** Every word started at `X` that
only crosses at positions in `K` is a combination of the elements `normalMorph θ X a v`
$= y^a ψ_v e_X$ with `v` a normal word with letters in `K`. -/
theorem wordMorph_mem_span_normalMorph_of_crossingsIn (X : KLRWObject P)
    {K : Set (Fin (P.numStrands - 1))} {ops : List (StrandGenOp P)} (hK : CrossingsIn K ops) :
    wordMorph θ X ops ∈ Submodule.span S {x | ∃ (a : Fin P.numStrands → ℕ)
      (v : List (Fin (P.numStrands - 1))), IsNormalWord P.numStrands v ∧ (∀ k ∈ v, k ∈ K) ∧
        x = normalMorph θ X a v} :=
  Submodule.span_mono (by rintro _ ⟨a, v, hv, hvK, -, hx⟩; exact ⟨a, v, hv, hvK, hx⟩)
    (wordSpan_normalFormWords_le K _ _ (wordMorph_mem_wordSpan_normalFormWords _ ops le_rfl hK))

/-- **The normal words span.** Every word started at `X` is a combination of the elements
`normalMorph θ X a v` $= y^a ψ_v e_X$ with `v` a normal word. -/
theorem wordMorph_mem_span_normalMorph (X : KLRWObject P) (ops : List (StrandGenOp P)) :
    wordMorph θ X ops ∈ Submodule.span S {x | ∃ (a : Fin P.numStrands → ℕ)
      (v : List (Fin (P.numStrands - 1))), IsNormalWord P.numStrands v ∧
        x = normalMorph θ X a v} :=
  Submodule.span_mono (by rintro _ ⟨a, v, hv, -, hx⟩; exact ⟨a, v, hv, hx⟩)
    (wordMorph_mem_span_normalMorph_of_crossingsIn θ X (crossingsIn_univ ops))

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

/-- `e_Y` times a combination of basis candidates started at `X` whose words satisfy `p` is a
combination of the basis elements from `X` to `Y` whose words satisfy `p`. -/
lemma idemMorph_mul_mem_span_image_of_forall {X Y : KLRWObject P}
    {p : List (Fin (P.numStrands - 1)) → Prop} {x : KLRWAlg θ P}
    (hx : x ∈ Submodule.span S {x | ∃ (a : Fin P.numStrands → ℕ)
      (v : List (Fin (P.numStrands - 1))), IsNormalWord P.numStrands v ∧ p v ∧
        x = normalMorph θ X a v}) :
    idemMorph θ Y * x ∈ Submodule.span S
      ((fun i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ X i.1 i.2) '' {i | i ∈ normalIndexSet X Y ∧ p i.2}) := by
  refine (Submodule.map_span_le (LinearMap.mulLeft S (idemMorph θ Y)) _ _).mpr ?_
    (Submodule.mem_map_of_mem hx)
  rintro _ ⟨a, v, hv, hp, rfl⟩
  exact idemMorph_mul_normalMorph_mem_span_image θ a hv fun _ h => ⟨h, hp⟩

/-- Multiplying a combination of basis candidates started at `X` by `e_Y` on the left gives a
combination of the basis elements of the morphisms from `X` to `Y`. -/
lemma idemMorph_mul_mem_span_image {X Y : KLRWObject P} {x : KLRWAlg θ P}
    (hx : x ∈ Submodule.span S {x | ∃ (a : Fin P.numStrands → ℕ)
      (v : List (Fin (P.numStrands - 1))), IsNormalWord P.numStrands v ∧
        x = normalMorph θ X a v}) :
    idemMorph θ Y * x ∈ Submodule.span S
      ((fun i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ X i.1 i.2) '' normalIndexSet X Y) := by
  simpa only [true_and, and_true, Set.ofPred_mem_eq] using
    idemMorph_mul_mem_span_image_of_forall θ (Y := Y) (p := fun _ => True)
      (by simpa only [true_and] using hx)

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

section Crossings

variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

/-- `e_Y` times a word from `Z` with crossings in `K` is a combination of the normal diagrams from
`Z` to `Y` with crossings in `K`. -/
lemma idemMorph_mul_wordMorph_mem_span_of_crossingsIn {K : Set (Fin (P.numStrands - 1))}
    {Y Z : KLRWObject P} {ops : List (StrandGenOp P)} (h : CrossingsIn K ops) :
    idemMorph θ Y * wordMorph θ Z ops ∈ Submodule.span S
      ((fun i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ Z i.1 i.2) '' {i | i ∈ normalIndexSet Z Y ∧ ∀ k ∈ i.2, k ∈ K}) :=
  idemMorph_mul_mem_span_image_of_forall θ (p := fun v => ∀ k ∈ v, k ∈ K)
    (wordMorph_mem_span_normalMorph_of_crossingsIn θ Z h)

end Crossings

end KLRW
