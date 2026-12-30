/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.InsertionRelations
public import KLRW.Straightening.StrandTreeSoundness

/-! # The relations of the KLRW algebra for trees of strands

Soundness of straightening on trees of strands (`KLRW/Straightening/StrandTreeSoundness.lean`) is
about an algebra with elements that satisfy `StrandRules.Relations`. This file shows that the KLRW
algebra with the elements `interpGen θ P g` of the generators is such an algebra. The relations come
from `KLRW/Straightening/InsertionRelations.lean`, where they are stated for the values of words.

## Main definitions

* `coloredSpan θ P src R L`: the span of the values of the words from the state `src` after which
  the strands have the colors `L` at the places.

## Main statements

* `StrandRules.crossAt_ofState`, `StrandRules.dotAt_ofState`: the rules for the colors of two
  strands are those for their labels.
* `eq_of_forall_mul_gensValue_nil`: an element of the KLRW algebra is given by its products with the
  idempotents of all states.
* `mul_eq_mul_of_mem_coloredSpan`: a relation for words holds for all elements of `coloredSpan`.
* `relations_ofState`: the relations of the KLRW algebra in the form that the program uses.
-/

public section

namespace KLRW.Straightening

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} {numRed : ℕ} {S : Type*} [CommRing S]

/-! ## The constants for the strands of a state -/

namespace StrandRules

variable (Q : InsertRules S V numRed) {st : List (StrandData V numRed)} {a b : StrandData V numRed}

lemma colorAt_ofState {p : ℕ} (h : st[p]? = some a) :
    (ofState Q st).colorAt p = st.dedup.idxOf a := by
  simp [ofState, colorAt, h]

lemma dotAt_ofState (ha : a ∈ st) : (ofState Q st).dotAt (st.dedup.idxOf a) = Q.dotRule a := by
  have h := List.getElem?_idxOf (List.mem_dedup.2 ha)
  simp [ofState, dotAt, h]

lemma crossAt_ofState (ha : a ∈ st) (hb : b ∈ st) :
    (ofState Q st).crossAt (st.dedup.idxOf a) (st.dedup.idxOf b) = Q.crossRule a b := by
  have h := List.getElem?_idxOf (List.mem_dedup.2 ha)
  have h' := List.getElem?_idxOf (List.mem_dedup.2 hb)
  simp [ofState, crossAt, h, h']

end StrandRules

section Algebra

variable [Fintype V] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}
variable {src : List (StrandData V numRed)}

/-! ## The algebra and the values of words -/

lemma sum_gensValue_nil : ∑ N : KLRWObject P, gensValue θ P N.toList [] = 1 := by
  rw [← (completeOrthogonalIdempotents_idemMorph (P := P) (θ := θ)).complete]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [gensValue, RawWord.interp_mk_toList, interpGens_of_toOps?_eq_some θ (ops := []) rfl,
    wordMorph_nil]

/-- Two elements of the algebra are equal if their products with all words are. -/
lemma eq_of_forall_mul_gensValue_nil {a b : KLRWAlg θ P}
    (h : ∀ src, a * gensValue θ P src [] = b * gensValue θ P src []) : a = b := by
  rw [← mul_one a, ← mul_one b, ← sum_gensValue_nil θ, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun N _ => h _

/-- The value of products of dots after a word. -/
lemma value_toGenComb (ts : DotComb S) (w : List RawGen) :
    GenComb.value θ P src (ts.toGenComb.map fun t => (t.1, t.2 ++ w)) =
      (ts.map fun t => t.1 • gensProd θ P (t.2.map .dot)).sum * gensValue θ P src w := by
  simp [GenComb.value, DotComb.toGenComb, ← List.sum_map_mul_right, Function.comp_def,
    gensValue_append]

/-- The correction for a dot at a crossing of two strands. -/
lemma value_dotTerms {c : V → S} {f : StrandData V numRed → S} (hf : ∀ i, f (.black i) = c i)
    (hf' : ∀ m, f (.red m) = 0) (a b : StrandData V numRed) (w : List RawGen) :
    GenComb.value θ P src ((InsertRules.dotTerms c (some a) (some b)).toGenComb.map
      fun t => (t.1, t.2 ++ w)) = if a = b then f b • gensValue θ P src w else 0 := by
  rcases a with i | m <;> rcases b with j | m' <;>
    simp only [InsertRules.dotTerms, StrandData.black.injEq, reduceCtorEq, ite_false, hf, hf',
      zero_smul, ite_self]
  · split_ifs with h <;> simp [DotComb.toGenComb, h]
  all_goals simp [DotComb.toGenComb]

variable [DecidableRel Γ.Adj]

/-- The value of a bigon, for the strands `a`, `b` before the two crossings. -/
lemma value_bigonTerms {a b : StrandData V numRed} {h : ℕ} {ts : DotComb S}
    (hts : (InsertRules.ofParams θ P).bigonTerms h (some a) (some b) = some ts) (w : List RawGen) :
    GenComb.value θ P src (ts.toGenComb.map fun t => (t.1, t.2 ++ w)) =
      ((InsertRules.ofParams θ P).crossRule b a).bigon.eval (interpGen θ P (.dot h))
        (interpGen θ P (.dot (h + 1))) * gensValue θ P src w := by
  rw [value_toGenComb]
  congr 1
  rcases a with i | m <;> rcases b with j | m' <;>
    simp only [InsertRules.bigonTerms, InsertRules.crossRule, reduceCtorEq,
      Option.some.injEq] at hts ⊢
  · have hadj : (InsertRules.ofParams θ P).adj j i = (InsertRules.ofParams θ P).adj i j :=
      decide_eq_decide.2 (Γ.adj_comm j i)
    rw [hadj]
    clear hadj
    split_ifs at hts ⊢ <;> cases hts <;> simp_all [DotPoly.eval, gensProd]
  · subst hts; simp [DotPoly.eval, gensProd]
  · subst hts; simp [DotPoly.eval, gensProd]

/-- The correction of a braid relation, for the strands `a`, `b`, `c` before the crossings. -/
lemma value_braidTerms (a b c : StrandData V numRed) (h : ℕ) (w : List RawGen) :
    GenComb.value θ P src (((InsertRules.ofParams θ P).braidTerms h (some a) (some b)
        (some c)).toGenComb.map fun t => (t.1, t.2 ++ w)) =
      if c = a then ((InsertRules.ofParams θ P).crossRule a b).braid.eval (interpGen θ P (.dot h))
        (interpGen θ P (.dot (h + 2))) * gensValue θ P src w else 0 := by
  rw [value_toGenComb]
  rcases a with i | m <;> rcases b with j | m' <;> rcases c with i' | m'' <;>
    simp only [InsertRules.braidTerms, InsertRules.crossRule, StrandData.black.injEq, reduceCtorEq,
      ite_false, List.map_nil, List.sum_nil, zero_mul]
  · have hadj : (InsertRules.ofParams θ P).adj i i = false := decide_eq_false (Γ.irrefl)
    split_ifs <;> simp_all [DotPoly.eval, gensProd]
  · split_ifs <;> simp [DotPoly.eval, gensProd, Function.comp_def]
  all_goals simp [DotPoly.eval]

/-! ## Diagrams with given colors -/

variable (P src) in
/-- The span of the values of the words from `src` after which the strands have the colors `L`. -/
def coloredSpan (R : StrandRules S) (L : ℕ → ℕ) : Submodule S (KLRWAlg θ P) :=
  Submodule.span S (gensValue θ P src '' {w | ∀ p, R.colorAt (sourcePos w p) = L p})

variable {θ} {R : StrandRules S} {L : ℕ → ℕ}

omit [DecidableRel Γ.Adj] in
lemma gensValue_nil_mem_coloredSpan : gensValue θ P src [] ∈ coloredSpan θ P src R R.colorAt :=
  Submodule.subset_span ⟨[], fun _ => rfl, rfl⟩

omit [DecidableRel Γ.Adj] in
lemma interpGen_mul_mem_coloredSpan {L' : ℕ → ℕ} {g : RawGen}
    (hg : ∀ w, (∀ p, R.colorAt (sourcePos w p) = L p) →
      ∀ p, R.colorAt (sourcePos (g :: w) p) = L' p)
    {v : KLRWAlg θ P} (hv : v ∈ coloredSpan θ P src R L) :
    interpGen θ P g * v ∈ coloredSpan θ P src R L' := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl⟩ := hv
    exact Submodule.subset_span ⟨g :: w, hg w hw, gensValue_cons θ P src g w⟩
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- Two elements have the same products with `coloredSpan` if they have the same products with the
words that run to an object. -/
lemma mul_eq_mul_of_mem_coloredSpan {a b : KLRWAlg θ P}
    (h : ∀ {w : List RawGen} {N : KLRWObject P}, WordRunsTo src w N →
      (∀ p, R.colorAt (sourcePos w p) = L p) →
      a * gensValue θ P src w = b * gensValue θ P src w)
    {v : KLRWAlg θ P} (hv : v ∈ coloredSpan θ P src R L) : a * v = b * v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl⟩ := hv
    obtain h0 | ⟨N, hN⟩ := gensValue_eq_zero_or_wordRunsTo θ (P := P) (src := src) w
    · rw [h0, mul_zero, mul_zero]
    · exact h hN hw
  | zero => rw [mul_zero, mul_zero]
  | add x y _ _ hx hy => rw [mul_add, mul_add, hx, hy]
  | smul c x _ hx => rw [mul_smul_comm, mul_smul_comm, hx]

/-- `mul_eq_mul_of_mem_coloredSpan` for a relation with a correction. -/
lemma mul_eq_add_ite_of_mem_coloredSpan {a b c : KLRWAlg θ P} {p : Prop} [Decidable p]
    (h : ∀ {w : List RawGen} {N : KLRWObject P}, WordRunsTo src w N →
      (∀ p, R.colorAt (sourcePos w p) = L p) → a * gensValue θ P src w =
        b * gensValue θ P src w + if p then c * gensValue θ P src w else 0)
    {v : KLRWAlg θ P} (hv : v ∈ coloredSpan θ P src R L) :
    a * v = b * v + if p then c * v else 0 := by
  have := mul_eq_mul_of_mem_coloredSpan (a := a) (b := b + if p then c else 0)
    (fun hN hw => by simpa [add_mul, ite_mul] using h hN hw) hv
  simpa [add_mul, ite_mul] using this

omit [DecidableRel Γ.Adj] in
/-- The strand at the place `p` after a word that runs to an object. -/
lemma WordRunsTo.exists_strand {w : List RawGen} {N : KLRWObject P} (hN : WordRunsTo src w N)
    (Q : InsertRules S V numRed) {p : ℕ} (hp : p < src.length) :
    ∃ a ∈ src, strandAfter src.toArray w p = some a ∧
      (StrandRules.ofState Q src).colorAt (sourcePos w p) = src.dedup.idxOf a := by
  have hl : p < N.toList.length := by rwa [← hN.endState_eq, length_endState]
  have ha := hN.strand p
  rw [List.getElem?_eq_getElem hl] at ha
  exact ⟨_, List.mem_of_getElem? ha.symm, by rw [hN.strandAfter_eq, List.getElem?_eq_getElem hl],
    StrandRules.colorAt_ofState Q ha.symm⟩

/-! ## The relations -/

variable {v : KLRWAlg θ P} {h : ℕ}

local notation "R₀" => StrandRules.ofState (InsertRules.ofParams θ P) src

/-- A dot at a crossing, in terms of the colors of the strands. -/
lemma dot_mul_cross_mul {p q : ℕ} {c : V → S} {f : StrandData V numRed → S} {F : ℕ → S}
    (hf : ∀ i, f (.black i) = c i) (hf' : ∀ m, f (.red m) = 0)
    (hF : ∀ a ∈ src, F (src.dedup.idxOf a) = f a) (hp : p ≤ h + 1)
    (hr : ∀ st : List (StrandData V numRed), ∃ rule : LocalRule,
      rule.rhs θ P st [.dot p, .cross h] = some ((1, [.cross h, .dot q]) ::
        (InsertRules.dotTerms c st[h]? st[h + 1]?).toGenComb))
    (hh : h + 1 < src.length) (hv : v ∈ coloredSpan θ P src R₀ L) :
    interpGen θ P (.dot p) * (interpGen θ P (.cross h) * v) =
      interpGen θ P (.cross h) * (interpGen θ P (.dot q) * v) +
        if L h = L (h + 1) then F (L (h + 1)) • v else 0 := by
  simp only [← mul_assoc, Algebra.smul_def]
  refine mul_eq_add_ite_of_mem_coloredSpan (fun {w N} hN hw => ?_) hv
  obtain ⟨a, ha, hsa, hca⟩ := hN.exists_strand (.ofParams θ P) (Nat.lt_of_succ_lt hh)
  obtain ⟨b, hb, hsb, hcb⟩ := hN.exists_strand (.ofParams θ P) hh
  have hr' := gensValue_dot_cross θ (src := src) hp hr w
  rw [hsa, hsb, value_dotTerms θ hf hf'] at hr'
  rw [← hw h, ← hw (h + 1), hca, hcb, hF b hb]
  simpa only [mul_assoc, ← Algebra.smul_def, gensValue_cons,
    List.idxOf_inj (List.mem_dedup.2 ha)] using hr'

/-- A crossing of two strands without a bigon relation is zero: both strands are red. -/
lemma gensValue_cross_eq_zero {w : List RawGen} {N : KLRWObject P} (hN : WordRunsTo src w N)
    {a b : StrandData V numRed} (ha : N.toList[h]? = some a) (hb : N.toList[h + 1]? = some b)
    (hts : (InsertRules.ofParams θ P).bigonTerms h (some a) (some b) = none) :
    gensValue θ P src (.cross h :: w) = 0 ∧
      ((InsertRules.ofParams θ P).crossRule b a).bigon = [] := by
  rcases a with i | m <;> rcases b with j | m' <;>
    simp only [InsertRules.bigonTerms, reduceCtorEq] at hts
  · split_ifs at hts
  · refine ⟨gensValue_eq_zero_of_rule θ (rule := .crossTwoRed) ?_, rfl⟩
    simp [LocalRule.rhs, hN.endState_eq, isRedAt, ha, hb]

/-- The bigon relation, in terms of the colors of the strands. -/
lemma cross_mul_cross_mul_self (hh : h + 1 < src.length) (hv : v ∈ coloredSpan θ P src R₀ L) :
    interpGen θ P (.cross h) * (interpGen θ P (.cross h) * v) =
      ((R₀).crossAt (L (h + 1)) (L h)).bigon.eval (interpGen θ P (.dot h))
        (interpGen θ P (.dot (h + 1))) * v := by
  rw [← mul_assoc]
  refine mul_eq_mul_of_mem_coloredSpan (fun {w N} hN hw => ?_) hv
  obtain ⟨a, ha, hsa, hca⟩ := hN.exists_strand (.ofParams θ P) (Nat.lt_of_succ_lt hh)
  obtain ⟨b, hb, hsb, hcb⟩ := hN.exists_strand (.ofParams θ P) hh
  rw [← hw h, ← hw (h + 1), hca, hcb, StrandRules.crossAt_ofState _ hb ha, mul_assoc,
    ← gensValue_cons, ← gensValue_cons]
  cases hts : (InsertRules.ofParams θ P).bigonTerms h (some a) (some b) with
  | some ts => rw [gensValue_bigon θ (by rw [hsa, hsb, hts]), value_bigonTerms θ hts]
  | none =>
    have h0 := gensValue_cross_eq_zero hN (hN.strandAfter_eq h ▸ hsa)
      (hN.strandAfter_eq (h + 1) ▸ hsb) hts
    rw [gensValue_cons, h0.1, mul_zero, h0.2]
    simp [DotPoly.eval]

/-- The braid relation, in terms of the colors of the strands. -/
lemma cross_mul_cross_mul_cross_mul (hh : h + 2 < src.length)
    (hv : v ∈ coloredSpan θ P src R₀ L) :
    interpGen θ P (.cross (h + 1)) * (interpGen θ P (.cross h) *
      (interpGen θ P (.cross (h + 1)) * v)) =
      interpGen θ P (.cross h) * (interpGen θ P (.cross (h + 1)) * (interpGen θ P (.cross h) * v)) +
        if L (h + 2) = L h then ((R₀).crossAt (L h) (L (h + 1))).braid.eval (interpGen θ P (.dot h))
          (interpGen θ P (.dot (h + 2))) * v else 0 := by
  simp only [← mul_assoc]
  refine mul_eq_add_ite_of_mem_coloredSpan (fun {w N} hN hw => ?_) hv
  obtain ⟨a, ha, hsa, hca⟩ := hN.exists_strand (.ofParams θ P) (by omega : h < src.length)
  obtain ⟨b, hb, hsb, hcb⟩ := hN.exists_strand (.ofParams θ P) (Nat.lt_of_succ_lt hh)
  obtain ⟨c, hc, hsc, hcc⟩ := hN.exists_strand (.ofParams θ P) hh
  have hr := gensValue_braid θ (P := P) (src := src) h w
  rw [hsa, hsb, hsc, value_braidTerms] at hr
  rw [← hw h, ← hw (h + 1), ← hw (h + 2), hca, hcb, hcc, StrandRules.crossAt_ofState _ ha hb]
  simpa only [mul_assoc, gensValue_cons, List.idxOf_inj (List.mem_dedup.2 hc)] using hr

omit [DecidableRel Γ.Adj] in
variable (θ) in
lemma interpGen_eq_zero {g : RawGen} (hg : g.toOp? P = none) : interpGen θ P g = 0 :=
  Finset.sum_eq_zero fun N _ => interpGens_of_toOps?_eq_none θ (by simp [hg])

omit [DecidableRel Γ.Adj] in
variable (θ P) in
/-- Generators commute if they do so after every word. -/
lemma commute_interpGen {g g' : RawGen}
    (h : ∀ src w, gensValue θ P src (g :: g' :: w) = gensValue θ P src (g' :: g :: w)) :
    Commute (interpGen θ P g) (interpGen θ P g') :=
  eq_of_forall_mul_gensValue_nil θ fun src => by
    simpa only [gensValue_cons, ← mul_assoc] using h src []

variable (θ P src) in
/-- **The relations of the KLRW algebra** for the words from the state `src` of an object. -/
theorem relations_ofState (hsrc : src.length = P.numStrands) :
    (R₀).Relations src.length (fun p => interpGen θ P (.dot p)) (fun k => interpGen θ P (.cross k))
      (coloredSpan θ P src R₀) where
  dot_mem p := interpGen_mul_mem_coloredSpan (g := .dot p) fun w hw => hw
  cross_mem k := interpGen_mul_mem_coloredSpan (g := .cross k) fun w hw p =>
    (hw _).trans (by rw [Function.comp_apply, Equiv.swap_apply_def])
  dot_eq_zero hp := interpGen_eq_zero θ (by simpa [RawGen.toOp?, hsrc] using hp)
  cross_eq_zero hk := interpGen_eq_zero θ (toOp?_cross_eq_none_iff.2 (hsrc ▸ hk))
  commute_dot p q := commute_interpGen θ P fun _ w => gensValue_dot_dot θ p q w
  commute_cross hk := commute_interpGen θ P fun _ w => gensValue_cross_cross θ (.inl hk) w
  commute_dot_cross hp hp' := commute_interpGen θ P fun _ w => gensValue_dot_cross_of_ne θ hp hp' w
  dot_left hh hv := dot_mul_cross_mul (F := fun a => ((R₀).dotAt a).left)
    (f := fun a => ((InsertRules.ofParams θ P).dotRule a).left) (fun _ => rfl) (fun _ => rfl)
    (fun a ha => by rw [StrandRules.dotAt_ofState _ ha]) (Nat.le_succ _)
    (fun st => exists_rule_dot_left θ P st _) hh hv
  dot_right hh hv := by
    refine (dot_mul_cross_mul (F := fun a => ((R₀).dotAt a).right)
      (f := fun a => ((InsertRules.ofParams θ P).dotRule a).right) (fun _ => rfl) (fun _ => rfl)
      (fun a ha => by rw [StrandRules.dotAt_ofState _ ha]) le_rfl
      (fun st => exists_rule_dot_right θ P st _) hh hv).trans ?_
    congr 1
    split_ifs with h₁ h₂ h₂
    exacts [by rw [h₁], absurd h₁.symm h₂, absurd h₂.symm h₁, rfl]
  bigon hh hv := cross_mul_cross_mul_self hh hv
  braid hh hv := cross_mul_cross_mul_cross_mul hh hv

end Algebra

end KLRW.Straightening
