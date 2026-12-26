/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Grading.Degree
public import KLRW.Straightening.RawState

/-! # Raw words in the KLRW algebra

A computable, kernel-evaluable model of words in the generators of the KLRW algebra
(`KLRW.KLRWAlg`), used to check certificates (computed complexes) by straightening.

* A *raw state* is a `List (StrandData V numRed)`: the strands from left to right. A *raw
  generator* (`RawGen`) is a dot on, or a crossing at, a position of a state. Both are defined in
  `KLRW/Straightening/RawState.lean`.
* `endState src gens` and `runGens src gens` run a list of raw generators from a state, without
  and with a check of the positions.
* A *raw word* (`RawWord`) is a source state and a list of raw generators.
* A *raw element* (`RawElt`) is a formal linear combination of raw words.

## Order convention

The generators of a raw word are listed **in the same order as in `KLRW.strandGenSeq`**: the list
is applied right to left, so the **last** entry is applied **first** and the **head** is applied
**last**. For instance `⟨M, [.cross 0, .dot 1]⟩` first puts a dot on strand `1` of `M`, then
crosses strands `0` and `1`. Its intended interpretation is `strandGenSeq S M [.cross 0, .dot 1]`.
(This is the opposite of *time order*, used by the Python reference checker and by the data
files, in which the first generator is applied first.)

Composition is written in diagrammatic order: `RawElt.comp x y` is "first `x`, then `y`", i.e.
`x ≫ y` in `KLRWCat`, i.e. the product `y * x` in the algebra. Its words are `y.gens ++ x.gens`.

## Grading

`RawWord.degree` is the syntactic `q`-degree of a word: a dot has degree `2` and a crossing of
the strands `a` and `b` has degree `KLRW.crossDegree P a b` (see `KLRW.Grading.Degree`), the
degrees of a simply laced Dynkin diagram. `KLRW.Straightening.RawWord.interp_mem_grading` (in
`KLRW.Straightening.Grading`) shows that the interpretation of a raw word in `KLRW.KLRWAlg` lies in
the graded piece of its degree.
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} {numRed : ℕ}

/-! ## Running generators -/

/-- The state reached from `src` by applying `gens` right to left (the last generator first), as
in `KLRW.strandGenSeqEnd`. No range check. -/
def endState (src : List (StrandData V numRed)) (gens : List RawGen) :
    List (StrandData V numRed) :=
  gens.foldr RawGen.apply src

lemma endState_nil (st : List (StrandData V numRed)) : endState st [] = st := rfl

lemma endState_cons (st : List (StrandData V numRed)) (g : RawGen) (gens : List RawGen) :
    endState st (g :: gens) = g.apply (endState st gens) := rfl

lemma endState_append (st : List (StrandData V numRed)) (u v : List RawGen) :
    endState st (u ++ v) = endState (endState st v) u := by
  simp [endState, List.foldr_append]

/-- Dots do not change the state. -/
lemma endState_map_dot (st : List (StrandData V numRed)) (ds : List ℕ) :
    endState st (ds.map .dot) = st := by
  induction ds with
  | nil => rfl
  | cons p ds ih => rw [List.map_cons, endState_cons, ih]; rfl

/-- Running a crossing word and then its reverse gives back the state. -/
lemma endState_reverse_endState (st : List (StrandData V numRed)) (u : List ℕ) :
    endState (endState st (u.map .cross)) (u.reverse.map .cross) = st := by
  induction u with
  | nil => rfl
  | cons k u ih =>
    simpa only [List.reverse_cons, List.map_append, endState_append, List.map_cons, List.map_nil,
      endState_cons, endState_nil, RawGen.apply_cross_apply_cross] using ih

/-- A crossing word takes `W` to `Y` exactly when its reverse takes `Y` to `W`. -/
lemma endState_eq_iff_eq_endState_reverse (W Y : List (StrandData V numRed)) (u : List ℕ) :
    endState W (u.map .cross) = Y ↔ W = endState Y (u.reverse.map .cross) := by
  constructor
  · rintro rfl
    exact (endState_reverse_endState W u).symm
  · rintro rfl
    simpa using endState_reverse_endState Y u.reverse

/-- A crossing word on the first `p` strands does not move the strand at the position `p`. -/
lemma getElem?_endState_of_forall_succ_lt (st : List (StrandData V numRed)) {w : List ℕ} {p : ℕ}
    (h : ∀ k ∈ w, k + 1 < p) : (endState st (w.map .cross))[p]? = st[p]? := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    rw [List.map_cons, endState_cons, RawGen.getElem?_apply_cross_of_lt _ (h k (by simp))]
    exact ih fun k hk => h k (by simp [hk])

lemma length_endState (s : List (StrandData V numRed)) :
    ∀ gens : List RawGen, (endState s gens).length = s.length
  | [] => rfl
  | g :: gs => by rw [endState_cons, RawGen.length_apply, length_endState s gs]

/-- The state reached by generators in time order (the head applied first), as computed by the
planner. -/
lemma foldl_eq_endState_reverse (src : List (StrandData V numRed)) (ops : List RawGen) :
    ops.foldl (fun s g => g.apply s) src = endState src ops.reverse := by
  simp [endState, List.foldr_reverse]

/-- Crossings at positions below `p - 1` do not change the colour at `p`. -/
lemma isRedAt_foldl_map_cross {p : ℕ} (D : List ℕ) (st : List (StrandData V numRed))
    (h : ∀ d ∈ D, d + 1 < p) :
    isRedAt ((D.map RawGen.cross).foldl (fun s g => g.apply s) st) p = isRedAt st p := by
  rw [foldl_eq_endState_reverse, ← List.map_reverse, isRedAt,
    getElem?_endState_of_forall_succ_lt st (by simpa using h)]
  rfl

/-- The state reached from `src` by applying `gens` right to left, or `none` if some generator
uses a position that does not exist in the state at which it is applied. -/
def runGens (src : List (StrandData V numRed)) : List RawGen → Option (List (StrandData V numRed))
  | [] => some src
  | g :: gs =>
    match runGens src gs with
    | some st => if g.inRange st then some (g.apply st) else none
    | none => none

@[simp] lemma runGens_nil (src : List (StrandData V numRed)) : runGens src [] = some src :=
  rfl

lemma runGens_cons (src : List (StrandData V numRed)) (g : RawGen) (gs : List RawGen) :
    runGens src (g :: gs) =
      (runGens src gs).bind fun st => if g.inRange st then some (g.apply st) else none := by
  simp only [runGens]
  cases runGens src gs <;> rfl

lemma runGens_cons_eq_some_iff {src tgt : List (StrandData V numRed)} {g : RawGen}
    {gs : List RawGen} :
    runGens src (g :: gs) = some tgt ↔
      ∃ st, runGens src gs = some st ∧ g.inRange st = true ∧ g.apply st = tgt := by
  rw [runGens_cons, Option.bind_eq_some_iff]
  simp

/-- Two generators run if their positions exist in the state they start at. -/
lemma runGens_pair_eq_some_iff {src tgt : List (StrandData V numRed)} {g g' : RawGen} :
    runGens src [g, g'] = some tgt ↔
      g'.inRange src = true ∧ g.inRange src = true ∧ g.apply (g'.apply src) = tgt := by
  simp [runGens_cons_eq_some_iff, RawGen.inRange_apply]

lemma runGens_append (src : List (StrandData V numRed)) (l₁ l₂ : List RawGen) :
    runGens src (l₁ ++ l₂) = (runGens src l₂).bind fun st => runGens st l₁ := by
  induction l₁ with
  | nil => simp [runGens]
  | cons g l₁ ih => simp [runGens_cons, ih, Option.bind_assoc]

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

lemma runGens_map_dot {st : List (StrandData V numRed)} {ds : List ℕ}
    (h : ∀ p ∈ ds, p < st.length) : runGens st (ds.map .dot) = some st := by
  induction ds with
  | nil => rfl
  | cons p ds ih =>
    simp only [List.map_cons, runGens, ih fun q hq => h q (by simp [hq])]
    simp [RawGen.inRange, RawGen.apply, h p (by simp)]

lemma runGens_replicate_dot {st : List (StrandData V numRed)} {p : ℕ} (h : p < st.length)
    (n : ℕ) : runGens st (List.replicate n (.dot p)) = some st := by
  rw [← List.map_replicate]
  exact runGens_map_dot fun q hq => (List.eq_of_mem_replicate hq) ▸ h

/-- Dots that run are at existing positions. -/
lemma lt_length_of_runGens_map_dot {st tgt : List (StrandData V numRed)} :
    ∀ {ds : List ℕ}, runGens st (ds.map RawGen.dot) = some tgt → ∀ p ∈ ds, p < st.length
  | [], _ => by simp
  | p :: ds, h => by
    obtain ⟨st', h', hp, -⟩ := runGens_cons_eq_some_iff.1 h
    obtain rfl : st' = st := (endState_eq_of_runGens_eq_some h').1.symm.trans (endState_map_dot _ _)
    simp only [RawGen.inRange, decide_eq_true_eq] at hp
    simpa [hp] using lt_length_of_runGens_map_dot h'

/-- The positions of a braid that runs exist. -/
lemma add_two_lt_length_of_runGens_braid {st tgt : List (StrandData V numRed)} {k : ℕ}
    (h : runGens st [.cross (k + 1), .cross k, .cross (k + 1)] = some tgt) :
    k + 2 < st.length := by
  simp only [runGens] at h
  split_ifs at h with h₁
  simp_all [RawGen.inRange]

/-- Dots that run first are at existing positions. -/
lemma lt_length_of_runGens_append_map_dot {st tgt : List (StrandData V numRed)} {l : List RawGen}
    {ds : List ℕ} (h : runGens st (l ++ ds.map RawGen.dot) = some tgt) :
    ∀ p ∈ ds, p < st.length := by
  rw [runGens_append, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, -⟩ := h
  exact lt_length_of_runGens_map_dot ht

/-! ### Crossing words after dots -/

/-- A crossing word after dots determines the crossings and the dots. -/
lemma map_cross_append_map_dot_inj {u u' ds ds' : List ℕ} :
    u.map RawGen.cross ++ ds.map RawGen.dot = u'.map RawGen.cross ++ ds'.map RawGen.dot ↔
      u = u' ∧ ds = ds' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  induction u generalizing u' with
  | nil =>
    cases u' with
    | nil => exact ⟨rfl, List.map_injective_iff.2 (fun _ _ => RawGen.dot.inj) h⟩
    | cons => cases ds <;> simp at h
  | cons k u ih =>
    cases u' with
    | nil => cases ds' <;> simp at h
    | cons k' u' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, RawGen.cross.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact (ih h).imp (congrArg _) id

/-! ### Generators that run from the same state to the same state -/

/-- Dots that run also run in the other order, to the same state. -/
lemma runGens_dot_comm {st tgt : List (StrandData V numRed)} {p q : ℕ}
    (hr : runGens st [.dot q, .dot p] = some tgt) : runGens st [.dot p, .dot q] = some tgt := by
  obtain ⟨hp, hq, rfl⟩ := runGens_pair_eq_some_iff.1 hr
  exact runGens_pair_eq_some_iff.2 ⟨hq, hp, rfl⟩

/-- Distant crossings that run also run in the other order, to the same state. -/
lemma runGens_cross_comm {st tgt : List (StrandData V numRed)} {k l : ℕ}
    (h : k + 1 < l ∨ l + 1 < k) (hr : runGens st [.cross l, .cross k] = some tgt) :
    runGens st [.cross k, .cross l] = some tgt := by
  obtain ⟨hk, hl, rfl⟩ := runGens_pair_eq_some_iff.1 hr
  exact runGens_pair_eq_some_iff.2 ⟨hl, hk, (RawGen.apply_cross_comm_of_or h st).symm⟩

/-- If a dot after the crossing `k` runs, then the crossing after a dot runs to the same state, for
a dot at the same position or on one of the two crossed strands. -/
lemma runGens_cross_dot {st tgt : List (StrandData V numRed)} {k p q : ℕ}
    (hq : q = p ∨ q = k ∨ q = k + 1) (hr : runGens st [.dot p, .cross k] = some tgt) :
    runGens st [.cross k, .dot q] = some tgt := by
  obtain ⟨hk, hp, rfl⟩ := runGens_pair_eq_some_iff.1 hr
  refine runGens_pair_eq_some_iff.2 ⟨?_, hk, rfl⟩
  simp only [RawGen.inRange, decide_eq_true_eq] at hk hp ⊢
  omega

/-- A dot after a crossing of two equal black strands ends where it starts. -/
lemma eq_of_runGens_dot_cross_of_sameBlackAt [DecidableEq V] {st tgt : List (StrandData V numRed)}
    {k p : ℕ} {i : V} (hi : sameBlackAt st k = some i)
    (hr : runGens st [.dot p, .cross k] = some tgt) : tgt = st := by
  obtain ⟨-, -, rfl⟩ := runGens_pair_eq_some_iff.1 hr
  exact RawGen.apply_cross_of_sameBlackAt hi

/-- A bigon that runs ends where it starts, and its strands exist. -/
lemma eq_of_runGens_bigon {st tgt : List (StrandData V numRed)} {k : ℕ}
    (hr : runGens st [.cross k, .cross k] = some tgt) : tgt = st ∧ k + 1 < st.length := by
  obtain ⟨hk, -, rfl⟩ := runGens_pair_eq_some_iff.1 hr
  exact ⟨RawGen.apply_cross_apply_cross k st, by simpa [RawGen.inRange] using hk⟩

/-- Dots on the outer strands of a braid do not change the state. -/
lemma runGens_replicate_dot_append {st : List (StrandData V numRed)} {k : ℕ}
    (h : k + 2 < st.length) (a b : ℕ) :
    runGens st (List.replicate a (.dot k) ++ List.replicate b (.dot (k + 2))) = some st := by
  rw [runGens_append, runGens_replicate_dot h, Option.bind_some, runGens_replicate_dot (by omega)]

/-! ## Raw words and elements -/

variable (V numRed) in
/-- A raw word: the source state `src` and the generators `gens`, applied right to left (the
**head is applied last**, as in `KLRW.strandGenSeq`). -/
@[ext]
structure RawWord where
  /-- The state the word starts at. -/
  src : List (StrandData V numRed)
  /-- The generators, applied right to left. -/
  gens : List RawGen
  deriving DecidableEq, Repr

/-- The state a raw word ends at, or `none` if it uses an out-of-range position. -/
def RawWord.target? (w : RawWord V numRed) : Option (List (StrandData V numRed)) :=
  runGens w.src w.gens

/-- A raw element: a formal `S`-linear combination of raw words, as a list of terms. Repeated
words are allowed; the element is the sum of all its terms. -/
abbrev RawElt (S : Type*) (V : Type*) (numRed : ℕ) := List (S × RawWord V numRed)

section Elt

variable {S : Type*} [CommRing S]

/-- Composition of raw elements in diagrammatic order: first `x`, then `y`. Only composable
pairs of words (the first ends where the second starts) contribute; the composite of words
`w` and `v` has the generators `v.gens ++ w.gens` (`v` is applied last). In the algebra this is
the product `y * x`. -/
def RawElt.comp [DecidableEq V] (x y : RawElt S V numRed) : RawElt S V numRed :=
  x.flatMap fun t =>
    y.filterMap fun u =>
      if endState t.2.src t.2.gens = u.2.src then some (t.1 * u.1, ⟨t.2.src, u.2.gens ++ t.2.gens⟩)
      else none

/-- The difference `x - y` of raw elements. -/
def RawElt.sub (x y : RawElt S V numRed) : RawElt S V numRed :=
  x ++ y.map fun t => (-t.1, t.2)

/-- The multiple `c • x` of a raw element. -/
def RawElt.smul (c : S) (x : RawElt S V numRed) : RawElt S V numRed :=
  x.map fun t => (c * t.1, t.2)

/-- The image of a raw element under a map of coefficients (for instance `Int.cast`). -/
def RawElt.mapCoeff {R : Type*} (f : R → S) (x : RawElt R V numRed) : RawElt S V numRed :=
  x.map fun t => (f t.1, t.2)

/-- Whether every word of `x` starts at `a`, ends at `b` and uses only positions in range. -/
def RawElt.isFromTo [DecidableEq V] (a b : List (StrandData V numRed)) (x : RawElt S V numRed) :
    Bool :=
  x.all fun t => t.2.src = a && t.2.target? = some b

omit [CommRing S] in
lemma RawElt.isFromTo_singleton [DecidableEq V] {a b : List (StrandData V numRed)} {c : S}
    {w : RawWord V numRed} :
    RawElt.isFromTo a b [(c, w)] = true ↔ w.src = a ∧ w.target? = some b := by
  simp [RawElt.isFromTo]

omit [CommRing S] in
/-- The words of a raw element from `a` to `b` start at `a` and end at `b`. -/
lemma RawElt.src_target?_of_mem [DecidableEq V] {a b : List (StrandData V numRed)}
    {x : RawElt S V numRed} (hx : RawElt.isFromTo a b x = true) {t : S × RawWord V numRed}
    (ht : t ∈ x) : t.2.src = a ∧ t.2.target? = some b := by
  simpa [RawElt.isFromTo] using List.all_eq_true.1 hx t ht

/-- The composite of raw elements from `X` to `Y` and from `Y` to `Z` goes from `X` to `Z`. -/
lemma RawElt.isFromTo_comp {V : Type*} [DecidableEq V] {numRed : ℕ} {S : Type*} [CommRing S]
    {X Y Z : List (StrandData V numRed)} {x y : RawElt S V numRed}
    (hx : RawElt.isFromTo X Y x = true) (hy : RawElt.isFromTo Y Z y = true) :
    RawElt.isFromTo X Z (x.comp y) = true := by
  simp only [RawElt.isFromTo, RawElt.comp, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_flatMap, List.mem_filterMap] at hx hy ⊢
  rintro _ ⟨t, ht, u, hu, h⟩
  split_ifs at h
  cases h
  refine ⟨(hx t ht).1, ?_⟩
  have h₁ : runGens t.2.src t.2.gens = some Y := (hx t ht).2
  have h₂ : runGens u.2.src u.2.gens = some Z := (hy u hu).2
  rw [RawWord.target?, runGens_append, h₁, Option.bind_some, ← (hy u hu).1, h₂]

end Elt

/-! ## Degrees -/

section Degree

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- The `q`-degree of the generator `g` applied at the state `st`: `2` for a dot,
`KLRW.crossDegree` of the two strands for a crossing (`0` if they do not exist). -/
def RawGen.degree (P : KLRWStructure Γ numRed) (st : List (StrandData V numRed)) : RawGen → ℤ
  | .dot _ => 2
  | .cross k =>
    match atCross st k with
    | some (a, b) => crossDegree P a b
    | none => 0

/-- The `q`-degree of the generators `gens` applied right to left from `src`. -/
def gensDegree (P : KLRWStructure Γ numRed) (src : List (StrandData V numRed)) :
    List RawGen → ℤ
  | [] => 0
  | g :: gs => gensDegree P src gs + g.degree P (endState src gs)

/-- The `q`-degree of a raw word. -/
def RawWord.degree (P : KLRWStructure Γ numRed) (w : RawWord V numRed) : ℤ :=
  gensDegree P w.src w.gens

/-- Whether every word of the raw element `x` has `q`-degree `d`. -/
def RawElt.isHomogeneous {S : Type*} (P : KLRWStructure Γ numRed) (d : ℤ)
    (x : RawElt S V numRed) : Bool :=
  x.all fun t => t.2.degree P = d

end Degree

end KLRW.Straightening
