/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.RowInsertion
public import KLRW.Certificate.Soundness
public import KLRW.ForMathlib.List
public import KLRW.Straightening.Completeness
public import KLRW.Straightening.InsertionSoundness

/-! # Soundness of the test of a row by inserting generators

## Main statements

* `sum_interp_eq_zero_of_checkRowByInsertion`: if a row passes `checkRowByInsertion`, the
  composites of two components add up to zero for every target.
* `checkRow_of_checkRowByInsertion`: a row of a certificate that passes `checkRowByInsertion` passes
  `checkRow`, if the summands and the components of the certificate pass their tests.

## Proof

The entries of the table `rowEntries` have the values of the composites (`entryValue_rowEntries`),
since inserting generators keeps the value. So the composites are zero in the KLRW algebra. The
completeness of straightening (`isZero_normalizeStepwise_iff`) then gives `checkRow`; it needs
composites that go from one object to another, which the tests of the summands and of the
components show.
-/

public section

namespace KLRW.Certificate

open KLRW.Straightening KLRWObject

variable {S V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {numRed : ℕ} [CommRing S] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}
variable {src : List (StrandData V numRed)}

/-! ## Words with a red pattern -/

/-- A word with a red pattern, applied after the word `w`, is zero. -/
lemma gensValue_append_eq_zero_of_hasRedPattern {w gens : List RawGen}
    (h : hasRedPattern (redPositions 0 (endState src w)) src.length gens = true) :
    gensValue θ P src (gens ++ w) = 0 := by
  obtain ⟨⟨i, r⟩, hf⟩ := Option.isSome_iff_exists.1 h
  rw [← length_endState src w] at hf
  obtain ⟨pre, g, rest, hg, -, hr⟩ :=
    findRed_eq_some_spec θ P gens.reverse (mem_redPositions_iff _) hf
  obtain rfl : gens = rest.reverse ++ g :: pre.reverse := by
    simpa using congrArg List.reverse hg
  rw [List.append_assoc]
  refine gensValue_append_eq_zero θ P _ (gensValue_eq_zero_of_rule θ (rule := r) ?_)
  change r.rhs θ P (endState src (pre.reverse ++ w)) [g] = some []
  rwa [endState_append, endState, List.foldr_reverse]

/-! ## The values of the entries -/

/-- The value of a sum of words from the state `src`. -/
noncomputable def TermTree.value (P : KLRWStructure Γ numRed) (src : List (StrandData V numRed)) :
    TermTree S → KLRWAlg θ P
  | .leaf => 0
  | .node _ c w l r => c • gensValue θ P src w + l.value P src + r.value P src

omit [DecidableRel Γ.Adj] in
lemma TermTree.value_addTerm (h : UInt64) (c : S) (w : List RawGen) (t : TermTree S) :
    (t.addTerm h c w).value θ P src = c • gensValue θ P src w + t.value θ P src := by
  induction t with
  | leaf => simp [addTerm, value]
  | node h' c' w' l r ihl ihr =>
    simp only [addTerm]
    split_ifs with _ _ hw
    · simp only [value, ihl]; abel
    · simp only [value, ihr]; abel
    · simp only [value, hw, add_smul]; abel
    · simp only [value, ihr]; abel

omit [DecidableRel Γ.Adj] in
lemma TermTree.value_addSMul (c : S) (t : TermTree S) (r : InsertResult S) :
    (t.addSMul c r).value θ P src = c • r.value θ P src + t.value θ P src := by
  cases r with
  | word w => rw [addSMul, value_addTerm, InsertResult.value_word]
  | comb x =>
    rw [addSMul, InsertResult.value_comb, GenComb.value, List.smul_sum, List.map_map]
    refine List.map_foldl_eq_sum_add (value θ P src) (fun u _ t => ?_) t
    rw [value_addTerm, mul_smul, Function.comp_apply]

omit [DecidableRel Γ.Adj] in
lemma TermTree.value_eq_zero_of_allZero [DecidableEq S] {t : TermTree S}
    (h : t.allZero = true) : t.value θ P src = 0 := by
  induction t with
  | leaf => rw [value]
  | node h' c w l r ihl ihr =>
    simp only [allZero, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [value, h.1.1, ihl h.1.2, ihr h.2, zero_smul, add_zero, add_zero]

/-- The value of the entry `c` of a table of sums of words from `src`. -/
noncomputable def entryValue (P : KLRWStructure Γ numRed) (src : List (StrandData V numRed))
    (T : Std.HashMap ℕ (TermTree S)) (c : ℕ) : KLRWAlg θ P :=
  (T.getD c .leaf).value θ P src

/-- The sum of the values of the components in `ys` with the target `c`. -/
noncomputable def valueTo (P : KLRWStructure Γ numRed) (ys : List (RawComponent S V numRed))
    (c : ℕ) : KLRWAlg θ P :=
  ((ys.filter fun y => y.tgt = c).map fun y => RawElt.interp θ P y.elt).sum

variable [DecidableEq S]

/-- The value of `addComposite`, for a result `N` with the value of the word `w`. -/
lemma value_addComposite {w : List RawGen} {N : InsertResult S}
    (hN : N.value θ P src = gensValue θ P src w) (c : S) (y : RawElt S V numRed)
    (acc : TermTree S) :
    (addComposite (.ofParams θ P) src.toArray (endState src w)
      (redPositions 0 (endState src w)) N c y acc).value θ P src =
      RawElt.interp θ P y * (c • gensValue θ P src w) + acc.value θ P src := by
  rw [RawElt.interp, ← List.sum_map_mul_right]
  refine List.map_foldl_eq_sum_add (TermTree.value θ P src) (fun u _ acc => ?_) acc
  have hu := RawWord.interp_mul_interp θ (P := P) u.2 ⟨src, w⟩
  simp only [interp_eq_gensValue θ P ⟨_, _⟩] at hu
  rw [smul_mul_smul_comm, interp_eq_gensValue θ P u.2, hu, mul_comm u.1, List.size_toArray]
  split_ifs with h₁ h₂
  · rw [gensValue_append_eq_zero_of_hasRedPattern θ h₂, smul_zero, zero_add]
  · rw [TermTree.value_addSMul, value_insertWord, hN, ← gensValue_append]
  · rw [smul_zero, zero_add]

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- Adding values to the entries of a table by the targets of the components `ys`. -/
lemma entryValue_foldl_alter {f : RawElt S V numRed → TermTree S → TermTree S} {A : KLRWAlg θ P}
    (hf : ∀ y acc, (f y acc).value θ P src = RawElt.interp θ P y * A + acc.value θ P src)
    (ys : List (RawComponent S V numRed)) (T : Std.HashMap ℕ (TermTree S)) (c : ℕ) :
    entryValue θ P src (ys.foldl (fun T y =>
      T.alter y.tgt fun o => some (f y.elt (o.getD .leaf))) T) c =
      valueTo θ P ys c * A + entryValue θ P src T c := by
  induction ys generalizing T with
  | nil => simp [valueTo]
  | cons y ys ih =>
    rw [List.foldl_cons, ih]
    simp only [entryValue, Std.HashMap.getD_alter, valueTo, List.filter_cons]
    by_cases hy : y.tgt = c
    · simp only [hy, beq_self_eq_true, ↓reduceIte, decide_true, Option.getD_some, List.map_cons,
        List.sum_cons, add_mul, hf, ← Std.HashMap.getD_eq_getD_getElem?]
      abel
    · simp [hy]

/-- The value of `addComposites`: the composites of the term `t` with the components are added. -/
lemma entryValue_addComposites {t : S × RawWord V numRed} (ht : t.2.src = src)
    (ys : List (RawComponent S V numRed)) (T : Std.HashMap ℕ (TermTree S)) (c : ℕ) :
    entryValue θ P src
      (addComposites (.ofParams θ P) src.toArray (redPositions 0 src) t ys T) c =
      valueTo θ P ys c * (t.1 • t.2.interp θ P) + entryValue θ P src T c := by
  rw [interp_eq_gensValue, ht, addComposites, List.size_toArray]
  split_ifs with hr
  · have hz := gensValue_append_eq_zero_of_hasRedPattern θ (P := P) (w := []) hr
    rw [List.append_nil] at hz
    rw [hz, smul_zero, mul_zero, zero_add]
  · rw [ht]
    refine entryValue_foldl_alter θ (value_addComposite θ ?_ t.1) ys T c
    rw [value_insertWord, InsertResult.value_word, ← gensValue_append, List.append_nil]

/-- The value of adding the composites of all terms of `x`. -/
lemma entryValue_foldl_addComposites (ys : List (RawComponent S V numRed)) (c : ℕ)
    {x : RawElt S V numRed} (hx : ∀ t ∈ x, t.2.src = src) (T : Std.HashMap ℕ (TermTree S)) :
    entryValue θ P src (x.foldl (fun T t =>
      addComposites (.ofParams θ P) src.toArray (redPositions 0 src) t ys T) T) c =
      valueTo θ P ys c * RawElt.interp θ P x + entryValue θ P src T c := by
  rw [RawElt.interp, ← List.sum_map_mul_left]
  exact List.map_foldl_eq_sum_add (entryValue θ P src · c)
    (fun t ht T => entryValue_addComposites θ (hx t ht) ys T c) T

/-- **The values of the entries of a row** are those of the composites of two components. -/
lemma entryValue_rowEntries {out : List (RawComponent S V numRed)}
    (hs : ∀ x ∈ out, ∀ t ∈ x.elt, t.2.src = src) (next : ℕ → List (RawComponent S V numRed))
    (c : ℕ) :
    entryValue θ P src
      (rowEntries (.ofParams θ P) src.toArray (redPositions 0 src) out next) c =
      (out.map fun x => valueTo θ P (next x.tgt) c * RawElt.interp θ P x.elt).sum := by
  refine (List.map_foldl_eq_sum_add (entryValue θ P src · c)
    (fun x hx T => entryValue_foldl_addComposites θ (next x.tgt) c (hs x hx) T) ∅).trans ?_
  simp [entryValue, TermTree.value]

/-! ## Soundness -/

/-- **Soundness of the test of a row.** If a row passes `checkRowByInsertion`, its composites of two
components add up to zero, for every target `c`. -/
theorem sum_interp_eq_zero_of_checkRowByInsertion {out : List (RawComponent S V numRed)}
    {next : ℕ → List (RawComponent S V numRed)}
    (h : checkRowByInsertion θ P src out next = true) (c : ℕ) :
    (out.map fun x => ((((next x.tgt).filter fun y => y.tgt = c).map fun y =>
      RawElt.interp θ P y.elt).sum * RawElt.interp θ P x.elt)).sum = 0 := by
  simp only [checkRowByInsertion, checkRowByInsertionWith, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  refine (entryValue_rowEntries θ h.1 next c).symm.trans ?_
  have hT := Std.HashMap.all_eq_true_iff_forall_mem_getElem.1 h.2
  rw [entryValue, Std.HashMap.getD_eq_getD_getElem?]
  cases hc : (rowEntries (.ofParams θ P) src.toArray (redPositions 0 src) out next)[c]? with
  | none => rw [Option.getD_none, TermTree.value]
  | some x =>
    obtain ⟨hm, rfl⟩ := Std.HashMap.getElem?_eq_some_iff.1 hc
    exact TermTree.value_eq_zero_of_allZero θ (hT c hm)

section Certificate

variable {θ} {cert : RawCertificate S V numRed}

omit [Fintype V] in
/-- The composites of two components go from the state of `a` to the state of `c`. -/
lemma isFromTo_twoStep (hc : checkComponents θ P cert = true) {a c : ℕ}
    {sa sc : RawSummand S V numRed} (ha : cert.summands[a]? = some sa)
    (hsc : cert.summands[c]? = some sc) :
    RawElt.isFromTo sa.state sc.state (cert.twoStep a c) = true := by
  rw [RawCertificate.twoStep_eq_flatMap]
  simp only [RawElt.isFromTo, List.all_flatMap, List.all_eq_true]
  intro x hx y hy
  obtain ⟨hxc, hxa⟩ := List.mem_filter.1 hx
  obtain ⟨hyc, hyx, rfl⟩ := RawCertificate.mem_filter_outgoing.1 hy
  obtain rfl := of_decide_eq_true hxa
  have cx := checkComponent_of_mem hc hxc
  have hb := List.getElem?_eq_getElem (tgt_lt_of_checkComponent cx)
  have cy := checkComponent_spec (checkComponent_of_mem hc hyc) (by rw [hyx]; exact hb) hsc
  exact List.all_eq_true.1 (RawElt.isFromTo_comp (checkComponent_spec cx ha hb).2.1 cy.2.1)

omit [Fintype V] in
/-- A target that is reached in two steps from `a` is a summand, and so is `a`. -/
lemma exists_getElem?_of_mem_twoStepTargets (hc : checkComponents θ P cert = true) {a c : ℕ}
    (h : c ∈ cert.twoStepTargets a) :
    ∃ sa sc, cert.summands[a]? = some sa ∧ cert.summands[c]? = some sc := by
  simp only [RawCertificate.twoStepTargets, List.mem_dedup, List.mem_map,
    RawCertificate.twoStepPaths, List.mem_flatMap] at h
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩ := h
  obtain ⟨hxc, hxa⟩ := List.mem_filter.1 hx
  obtain rfl := of_decide_eq_true hxa
  exact ⟨_, _, List.getElem?_eq_getElem (src_lt_of_checkComponent (checkComponent_of_mem hc hxc)),
    List.getElem?_eq_getElem (tgt_lt_of_mem_outgoing hc hy)⟩

/-- The state of a checked summand is an object. -/
lemma exists_toList_eq_of_checkSummands (hs : checkSummands θ P cert = true) {a : ℕ}
    {sa : RawSummand S V numRed} (ha : cert.summands[a]? = some sa) :
    ∃ X : KLRWObject P, X.toList = sa.state := by
  have h := List.all_eq_true.1 hs sa (List.mem_of_getElem? ha)
  exact (isValid_iff_exists_toList_eq _).1 (isValid_of_checkSummand h)

/-- **A row that passes `checkRowByInsertion` passes `checkRow`**, if the summands and the
components of the certificate pass their tests. The state `src` need not be known to be that of the
summand `a`: with a wrong state the test fails, unless the row has no terms. -/
theorem checkRow_of_checkRowByInsertion (hs : checkSummands θ P cert = true)
    (hc : checkComponents θ P cert = true) {a : ℕ}
    (h : checkRowByInsertion θ P src (cert.outgoing a) cert.outgoing = true) :
    checkRow θ P cert a = true := by
  rw [checkRow_eq, List.all_eq_true]
  intro c hct
  obtain ⟨sa, sc, ha, hsc⟩ := exists_getElem?_of_mem_twoStepTargets hc hct
  obtain ⟨X, hX⟩ := exists_toList_eq_of_checkSummands hs ha
  obtain ⟨Y, hY⟩ := exists_toList_eq_of_checkSummands hs hsc
  have hxy := isFromTo_twoStep hc ha hsc
  rw [← hX, ← hY] at hxy
  rw [isZero_normalizeStepwise_iff θ X Y hxy, cert.interp_twoStep]
  simpa only [cert.interp_dElt] using sum_interp_eq_zero_of_checkRowByInsertion θ h c

end Certificate

end KLRW.Certificate
