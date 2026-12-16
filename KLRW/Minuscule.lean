/-
Copyright (c) 2026 Hallvard Hareide. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hallvard Hareide
-/
module

public import KLRW.SimpleReflection

/-!
# Minuscule weights and minuscule words

A weight `μ` is *minuscule* if every weight obtained from `μ` by simple reflections has all its
Dynkin labels in `{-1, 0, 1}`.

A word `w = [i₁, …, iₙ]` of vertices of `Γ` is *minuscule* for a weight `μ` if lowering `μ`
by the simple roots $α_{i_1}, α_{i_2}, …$ in turn only ever lowers a weight along a Dynkin label
equal to `1`:
$$⟨α_{i_k}^∨, μ - α_{i_1} - ⋯ - α_{i_{k-1}}⟩ = 1 \quad \text{for every } k.$$
It is *complete* if it cannot be extended, i.e. no Dynkin label of the final weight
$μ - α_{i_1} - ⋯ - α_{i_n}$ is `1`. A *commutation move* swaps two adjacent letters of a word
that are distinct and not adjacent in `Γ`.

Any two complete minuscule words for a minuscule weight are related by commutation moves. For a
minuscule dominant weight `λ`, the complete minuscule words for `λ` are the labels of the black
strands of the objects $θ$ in the construction of the simple module $L_λ$: they are
Webster's sequences $\mathbf{i}^λ_{\mathbf{w}}$ (Definition 7.1) with the letters of exponent `0`
dropped (see the implementation notes of `KLRW/SimpleReflection.lean`).

## Main definitions

* `KLRW.IsMinuscule μ`: `μ` is a minuscule weight.
* `KLRW.WeightSpan.lowerAlong μ w`: the weight $μ - α_{i_1} - ⋯ - α_{i_n}$ reached by lowering
  `μ` along the word `w = [i₁, …, iₙ]`.
* `KLRW.IsMinusculeWord μ w`: `w` is a minuscule word for `μ`.
* `KLRW.IsCompleteMinusculeWord μ w`: `w` is a minuscule word for `μ` that cannot be extended.
* `KLRW.CommutationMove Γ w₁ w₂`: `w₂` is obtained from `w₁` by one commutation move.
* `KLRW.minusculeWords μ n`, `KLRW.completeMinusculeWords μ n`: the finite sets of (complete)
  minuscule words for `μ` of length `n`.

## Main statements

* `KLRW.IsMinuscule.isCompleteMinusculeWord_iff_reflTransGen`: the complete minuscule words for a
  minuscule weight form a single commutation class.
* `KLRW.IsMinuscule.perm_of_isCompleteMinusculeWord`: complete minuscule words for a minuscule
  weight are permutations of each other, so they have the same length and end at the same weight.
* `KLRW.IsMinuscule.exists_isCompleteMinusculeWord_append`: for a nondegenerate Cartan matrix,
  every minuscule word for a minuscule weight extends to a complete one.
* `KLRW.IsMinuscule.isCompleteMinusculeWord_greedyReflectionWord`: for a nondegenerate Cartan
  matrix, the letters of the greedy reflection word for a minuscule weight form a complete
  minuscule word.
* `KLRW.WeightSpan.map_natCast_dual`: for a nondegenerate Cartan matrix, the dual $λ^*$ of a
  minuscule dominant weight `λ` is the negative of the weight at which any complete minuscule word
  for `λ` ends.

## Implementation notes

* `IsMinuscule` is stated with simple reflections, so it needs neither the roots nor the Weyl
  group. It agrees with the usual definition, $⟨β^∨, μ⟩ ∈ \{-1, 0, 1\}$ for every real root $β$
  (in finite type, every root): the labels of $w μ$ are $⟨α_j^∨, w μ⟩ = ⟨(w^{-1} α_j)^∨, μ⟩$,
  and the real roots are exactly the Weyl group translates of the simple roots. This equivalence
  is not formalized. `IsMinuscule` is not decidable as stated.
* Peterson and Stembridge call an element $w$ of the Weyl group *$μ$-minuscule* if it has a
  reduced expression $w = s_{j_1} ⋯ s_{j_n}$ such that each step
  $s_{j_k} s_{j_{k+1}} ⋯ s_{j_n} μ = s_{j_{k+1}} ⋯ s_{j_n} μ - α_{j_k}$ lowers the weight by
  exactly one simple root. For a dominant weight `μ`, a minuscule word `[i₁, …, iₙ]` for `μ`,
  read backwards, is such a reduced expression $s_{i_n} ⋯ s_{i_1}$. (Reducedness is automatic:
  each step lowers a weight along a positive Dynkin label.) Here the word is read in the order of
  the black strands from left to right, so that `i₁` is the strand next to the red strand
  labeled `μ`.
* Two words are *commutation equivalent* if they are related by
  `Relation.ReflTransGen (CommutationMove Γ)`, which is symmetric (`CommutationMove.symm`). The
  proof that the complete minuscule words for a minuscule weight form one commutation class needs
  no finiteness hypothesis: if the `j`-th Dynkin label of a minuscule weight is `1`, then every
  complete minuscule word contains `j`, and the letters before the first `j` commute with `j`
  (`IsMinuscule.exists_eq_append_cons`).
* The existence of complete minuscule words needs the hypothesis that `BasisSpan.toWeight` is
  injective, i.e. that the Cartan matrix is nondegenerate. This holds in finite type, but is
  weaker. Under it, the weights along a minuscule word for a minuscule weight are pairwise
  distinct and have Dynkin labels in `{-1, 0, 1}`, so the word is shorter than $3^{|V|}$
  (`IsMinuscule.length_lt_of_isMinusculeWord`). `IsMinuscule.exists_isCompleteMinusculeWord_append`
  proves existence without an algorithm, by extending a minuscule word one letter at a time, and
  `IsMinuscule.isCompleteMinusculeWord_greedyReflectionWord` gives a canonical complete word.
* The weights are integral (`WeightSpan Γ ℤ`): a word lowers a dominant weight out of the
  dominant cone.
* The finite sets take the length `n` as an argument, so they need no bound on the length of
  minuscule words. In the KLRW algebra, `n` is the number of black strands. All complete minuscule
  words for a minuscule weight have the same length, so if `n` is the length of one of them,
  `completeMinusculeWords μ n` contains all of them. The finite sets are computed by a depth-first
  search, and can be evaluated with `#eval` or `decide`.

## TODO

* For a minuscule dominant weight `μ` of finite type: every complete minuscule word for `μ` has
  length $⟨2ρ^∨, μ⟩$ and ends at $w_0 μ$.
* Rewrite documentation.

## References

* J. R. Stembridge, *Minuscule elements of Weyl groups*, J. Algebra 235 (2001), 722–743.
* B. Webster, *Knot invariants and higher representation theory*,
  [arXiv:1309.3796v3](https://arxiv.org/abs/1309.3796v3), §7.1.
-/

@[expose] public section

namespace KLRW

variable {V : Type*}

/-! ### Commutation moves -/

section CommutationMove

/-- A *commutation move* swaps two adjacent letters `i ≠ j` of a word that are not adjacent in
`Γ`. -/
inductive CommutationMove (Γ : SimpleGraph V) : List V → List V → Prop
  /-- Swap the adjacent letters `i` and `j` of `u ++ i :: j :: v`. -/
  | swap (u v : List V) {i j : V} (hij : i ≠ j) (hadj : ¬Γ.Adj i j) :
      CommutationMove Γ (u ++ i :: j :: v) (u ++ j :: i :: v)

namespace CommutationMove

variable {Γ : SimpleGraph V} {w₁ w₂ : List V}

/-- Commutation moves are symmetric. -/
lemma symm (h : CommutationMove Γ w₁ w₂) : CommutationMove Γ w₂ w₁ := by
  cases h with
  | swap u v hij hadj => exact .swap u v hij.symm fun h => hadj h.symm

/-- `CommutationMove.symm` as an instance, so that Mathlib's results on symmetric relations
apply. In particular, commutation equivalence is symmetric (`Relation.ReflTransGen.stdSymm`), so
a chain of commutation moves can be reversed with `symm`. -/
instance : Std.Symm (CommutationMove Γ) :=
  ⟨fun _ _ => symm⟩

/-- A commutation move permutes the letters of a word. -/
lemma perm (h : CommutationMove Γ w₁ w₂) : w₁.Perm w₂ := by
  cases h with
  | swap u v => exact (List.Perm.swap _ _ v).append_left u

/-- A commutation move can be applied after a common first letter. -/
lemma cons (i : V) (h : CommutationMove Γ w₁ w₂) : CommutationMove Γ (i :: w₁) (i :: w₂) := by
  cases h with
  | swap u v hij hadj => exact .swap (i :: u) v hij hadj

/-- Commutation-equivalent words are permutations of each other. -/
lemma perm_of_reflTransGen (h : Relation.ReflTransGen (CommutationMove Γ) w₁ w₂) :
    w₁.Perm w₂ := by
  induction h with
  | refl => exact .refl _
  | tail _ hbc ih => exact ih.trans hbc.perm

/-- A letter `j` that commutes with every letter of `a` can be moved to the front of
`a ++ j :: b`. -/
lemma reflTransGen_append_cons {a b : List V} {j : V} (ha : ∀ k ∈ a, k ≠ j ∧ ¬Γ.Adj k j) :
    Relation.ReflTransGen (CommutationMove Γ) (a ++ j :: b) (j :: (a ++ b)) := by
  induction a with
  | nil => exact .refl
  | cons k a ih =>
    obtain ⟨hk, ha⟩ := List.forall_mem_cons.mp ha
    exact ((ih ha).lift (k :: ·) fun _ _ h => h.cons k).tail (.swap [] _ hk.1 hk.2)

end CommutationMove

end CommutationMove

variable [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-! ### Minuscule weights -/

section Minuscule

/-- A weight `μ` is *minuscule* if every weight in its Weyl group orbit has all its Dynkin labels in
`{-1, 0, 1}`. For `l = [i₁, …, iₙ]`, `l.foldr simpleReflection μ` is the weight
$s_{i_1} ⋯ s_{i_n} μ$, and these weights, over all lists `l`, form the orbit $W μ$. This agrees
with the usual definition, $⟨β^∨, μ⟩ ∈ \{-1, 0, 1\}$ for every real root $β$ (see the
implementation notes). -/
def IsMinuscule (μ : WeightSpan Γ ℤ) : Prop :=
  ∀ (l : List V) (j : V), |(l.foldr simpleReflection μ) j| ≤ 1

variable {μ : WeightSpan Γ ℤ}

/-- The Dynkin labels of a minuscule weight lie in `{-1, 0, 1}`. -/
lemma IsMinuscule.abs_apply_le_one (hμ : IsMinuscule μ) (j : V) : |μ j| ≤ 1 :=
  hμ [] j

/-- A positive Dynkin label of a minuscule weight is `1`. -/
lemma IsMinuscule.apply_eq_one_of_pos (hμ : IsMinuscule μ) {i : V} (h : 0 < μ i) : μ i = 1 := by
  have := abs_le.mp (hμ.abs_apply_le_one i)
  omega

/-- Simple reflections preserve minuscule weights. -/
lemma IsMinuscule.simpleReflection (hμ : IsMinuscule μ) (i : V) :
    IsMinuscule (simpleReflection i μ) := fun l j => by
  simpa using hμ (l ++ [i]) j

/-- Lowering a minuscule weight `μ` by a simple root $α_i$ with `μ i = 1` gives a minuscule
weight. -/
lemma IsMinuscule.sub_simpleRoot (hμ : IsMinuscule μ) {i : V} (hi : μ i = 1) :
    IsMinuscule (μ - (simpleRoot Γ i).toWeight) :=
  simpleReflection_of_apply_eq_one hi ▸ hμ.simpleReflection i

/-- Two simple roots that can both lower a minuscule weight are not adjacent: otherwise lowering
by one of them would raise the Dynkin label of the other to `2`. -/
lemma IsMinuscule.not_adj (hμ : IsMinuscule μ) {i j : V} (hi : μ i = 1) (hj : μ j = 1) :
    ¬Γ.Adj i j := fun h => by
  have := (hμ.sub_simpleRoot hi).abs_apply_le_one j
  rw [BasisSpan.sub_apply, BasisSpan.toWeight_simpleRoot_apply, ite_eq_right h.ne',
    ite_eq_left h.symm, hj] at this
  norm_num at this

end Minuscule

/-! ### Lowering a weight along a word -/

section LowerAlong

/-- The weight $μ - α_{i_1} - ⋯ - α_{i_n}$ reached by lowering `μ` along the word
`[i₁, …, iₙ]`, by one simple root for each letter. -/
def WeightSpan.lowerAlong (μ : WeightSpan Γ ℤ) (w : List V) : WeightSpan Γ ℤ :=
  μ - (wordContent Γ w).toWeight

variable (μ : WeightSpan Γ ℤ)

@[simp] lemma WeightSpan.lowerAlong_nil : μ.lowerAlong [] = μ := by
  simp [WeightSpan.lowerAlong]

@[simp] lemma WeightSpan.lowerAlong_cons (i : V) (w : List V) :
    μ.lowerAlong (i :: w) = (μ - (simpleRoot Γ i).toWeight).lowerAlong w := by
  simp [WeightSpan.lowerAlong, sub_sub]

@[simp] lemma WeightSpan.lowerAlong_append (w₁ w₂ : List V) :
    μ.lowerAlong (w₁ ++ w₂) = (μ.lowerAlong w₁).lowerAlong w₂ := by
  simp [WeightSpan.lowerAlong, sub_sub]

/-- Permuting the letters of a word does not change the weight reached along it. -/
lemma _root_.List.Perm.lowerAlong_eq {w₁ w₂ : List V} (h : w₁.Perm w₂) :
    μ.lowerAlong w₁ = μ.lowerAlong w₂ := by
  rw [WeightSpan.lowerAlong, WeightSpan.lowerAlong, h.wordContent_eq]

end LowerAlong

/-! ### Minuscule words -/

section Words

/-- A word `[i₁, …, iₙ]` is *minuscule* for the weight `μ` if lowering `μ` by the simple roots
$α_{i_1}, α_{i_2}, …$ in turn only ever lowers a weight along a Dynkin label equal to `1`. -/
def IsMinusculeWord (μ : WeightSpan Γ ℤ) : List V → Prop
  | [] => True
  | i :: w => μ i = 1 ∧ IsMinusculeWord (μ - (simpleRoot Γ i).toWeight) w

variable {μ : WeightSpan Γ ℤ}

@[simp] lemma isMinusculeWord_nil : IsMinusculeWord μ ([] : List V) :=
  trivial

@[simp] lemma isMinusculeWord_cons {i : V} {w : List V} :
    IsMinusculeWord μ (i :: w) ↔
      μ i = 1 ∧ IsMinusculeWord (μ - (simpleRoot Γ i).toWeight) w :=
  Iff.rfl

/-- Whether a word is minuscule is decidable, by checking its letters one at a time. -/
instance decidableIsMinusculeWord (μ : WeightSpan Γ ℤ) :
    ∀ w : List V, Decidable (IsMinusculeWord μ w)
  | [] => .isTrue trivial
  | i :: w =>
    haveI := decidableIsMinusculeWord (μ - (simpleRoot Γ i).toWeight) w
    inferInstanceAs (Decidable (_ ∧ _))

/-- A concatenation `w₁ ++ w₂` is minuscule for `μ` iff `w₁` is, and `w₂` is minuscule for the
weight `μ.lowerAlong w₁` reached after `w₁`. -/
lemma isMinusculeWord_append {w₁ w₂ : List V} :
    IsMinusculeWord μ (w₁ ++ w₂) ↔ IsMinusculeWord μ w₁ ∧ IsMinusculeWord (μ.lowerAlong w₁) w₂ := by
  induction w₁ generalizing μ with
  | nil => simp
  | cons i w₁ ih => simp [ih, and_assoc]

/-- A prefix of a minuscule word is a minuscule word. -/
lemma IsMinusculeWord.take {w : List V} (hw : IsMinusculeWord μ w) (k : ℕ) :
    IsMinusculeWord μ (w.take k) :=
  ((isMinusculeWord_append (w₂ := w.drop k)).mp (by rwa [List.take_append_drop])).1

/-- A word is a *complete* minuscule word for `μ` if it is minuscule and cannot be extended: no
Dynkin label of the final weight `μ.lowerAlong w` is `1`. -/
def IsCompleteMinusculeWord (μ : WeightSpan Γ ℤ) (w : List V) : Prop :=
  IsMinusculeWord μ w ∧ ∀ i, μ.lowerAlong w i ≠ 1

instance (μ : WeightSpan Γ ℤ) (w : List V) : Decidable (IsCompleteMinusculeWord μ w) :=
  inferInstanceAs (Decidable (_ ∧ _))

lemma IsCompleteMinusculeWord.isMinusculeWord {w : List V} (h : IsCompleteMinusculeWord μ w) :
    IsMinusculeWord μ w :=
  h.1

@[simp] lemma isCompleteMinusculeWord_nil :
    IsCompleteMinusculeWord μ ([] : List V) ↔ ∀ i, μ i ≠ 1 := by
  simp [IsCompleteMinusculeWord]

@[simp] lemma isCompleteMinusculeWord_cons {i : V} {w : List V} :
    IsCompleteMinusculeWord μ (i :: w) ↔
      μ i = 1 ∧ IsCompleteMinusculeWord (μ - (simpleRoot Γ i).toWeight) w := by
  simp [IsCompleteMinusculeWord, and_assoc]

/-- A minuscule word is complete iff no extension by one letter is minuscule. -/
lemma isCompleteMinusculeWord_iff_forall_not_append {w : List V} :
    IsCompleteMinusculeWord μ w ↔ IsMinusculeWord μ w ∧ ∀ i, ¬IsMinusculeWord μ (w ++ [i]) := by
  simp +contextual [IsCompleteMinusculeWord, isMinusculeWord_append]

/-- If the empty word is complete for `μ`, it is the only minuscule word for `μ`. -/
lemma eq_nil_of_isCompleteMinusculeWord_nil {w : List V}
    (h : IsCompleteMinusculeWord μ ([] : List V)) (hw : IsMinusculeWord μ w) : w = [] := by
  obtain _ | ⟨i, w⟩ := w
  · rfl
  · exact absurd hw.1 (isCompleteMinusculeWord_nil.mp h i)

end Words

/-! ### The weights along a minuscule word -/

section Along

variable {μ : WeightSpan Γ ℤ}

/-- Lowering a minuscule weight along a minuscule word gives a minuscule weight. -/
lemma IsMinuscule.lowerAlong (hμ : IsMinuscule μ) {w : List V} (hw : IsMinusculeWord μ w) :
    IsMinuscule (μ.lowerAlong w) := by
  induction w generalizing μ with
  | nil => simpa using hμ
  | cons i w ih => simpa using ih (hμ.sub_simpleRoot hw.1) hw.2

/-- A complete minuscule word for a minuscule weight ends at an antidominant weight: all its
Dynkin labels are `-1` or `0`. -/
lemma IsMinuscule.lowerAlong_apply_nonpos (hμ : IsMinuscule μ) {w : List V}
    (hw : IsCompleteMinusculeWord μ w) (i : V) : μ.lowerAlong w i ≤ 0 := by
  have := abs_le.mp ((hμ.lowerAlong hw.1).abs_apply_le_one i)
  have := hw.2 i
  omega

/-- A minuscule word has no two equal neighbouring letters: the step at a letter `i` is the simple
reflection $s_i$, which turns the `i`-th Dynkin label from `1` into `-1`. -/
lemma IsMinusculeWord.ne_of_append_cons_cons {u v : List V} {i j : V}
    (hw : IsMinusculeWord μ (u ++ i :: j :: v)) : i ≠ j := by
  rintro rfl
  obtain ⟨-, hi, hi', -⟩ := by simpa only [isMinusculeWord_append, isMinusculeWord_cons] using hw
  rw [← simpleReflection_of_apply_eq_one hi, simpleReflection_apply_self, hi] at hi'
  norm_num at hi'

/-- Swapping two neighbouring letters of a minuscule word that are adjacent in `Γ` gives a word
that is not minuscule. -/
lemma IsMinusculeWord.not_isMinusculeWord_of_adj {u v : List V} {i j : V}
    (hw : IsMinusculeWord μ (u ++ i :: j :: v)) (hij : Γ.Adj i j) :
    ¬IsMinusculeWord μ (u ++ j :: i :: v) := by
  simp only [isMinusculeWord_append, isMinusculeWord_cons] at hw ⊢
  rintro ⟨-, hj', -⟩
  have hj := hw.2.2.1
  rw [BasisSpan.sub_apply, BasisSpan.toWeight_simpleRoot_apply, ite_eq_right hij.ne',
    ite_eq_left hij.symm, hj'] at hj
  norm_num at hj

end Along

/-! ### Commutation equivalence of complete minuscule words -/

section CommutationEquivalence

variable {μ : WeightSpan Γ ℤ} {w₁ w₂ : List V}

/-- A commutation move preserves minuscule words. -/
lemma CommutationMove.isMinusculeWord_iff (h : CommutationMove Γ w₁ w₂) :
    IsMinusculeWord μ w₁ ↔ IsMinusculeWord μ w₂ := by
  cases h with
  | @swap u v i j hij hadj =>
    have hji : ¬Γ.Adj j i := fun h => hadj h.symm
    simp only [isMinusculeWord_append, isMinusculeWord_cons, BasisSpan.sub_apply,
      BasisSpan.toWeight_simpleRoot_apply_of_ne_of_not_adj hij hadj,
      BasisSpan.toWeight_simpleRoot_apply_of_ne_of_not_adj hij.symm hji, sub_zero, sub_right_comm _
        (simpleRoot Γ i).toWeight (simpleRoot Γ j).toWeight]
    exact and_congr_right fun _ => and_left_comm

/-- A commutation move preserves complete minuscule words. -/
lemma CommutationMove.isCompleteMinusculeWord_iff (h : CommutationMove Γ w₁ w₂) :
    IsCompleteMinusculeWord μ w₁ ↔ IsCompleteMinusculeWord μ w₂ := by
  rw [IsCompleteMinusculeWord, IsCompleteMinusculeWord, h.isMinusculeWord_iff,
    h.perm.lowerAlong_eq μ]

/-- Commutation-equivalent words are complete minuscule words for the same weights. -/
lemma isCompleteMinusculeWord_iff_of_reflTransGen
    (h : Relation.ReflTransGen (CommutationMove Γ) w₁ w₂) :
    IsCompleteMinusculeWord μ w₁ ↔ IsCompleteMinusculeWord μ w₂ := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans hbc.isCompleteMinusculeWord_iff

/-- If the `j`-th Dynkin label of a minuscule weight `μ` is `1`, every complete minuscule word for
`μ` contains `j`, and the letters before the first `j` commute with `j`. -/
lemma IsMinuscule.exists_eq_append_cons (hμ : IsMinuscule μ) {w : List V}
    (hw : IsCompleteMinusculeWord μ w) {j : V} (hj : μ j = 1) :
    ∃ a b, w = a ++ j :: b ∧ ∀ k ∈ a, k ≠ j ∧ ¬Γ.Adj k j := by
  induction w generalizing μ with
  | nil => exact absurd hj (isCompleteMinusculeWord_nil.mp hw j)
  | cons k w ih =>
    rw [isCompleteMinusculeWord_cons] at hw
    by_cases hkj : k = j
    · exact ⟨[], w, by rw [hkj, List.nil_append], by simp⟩
    have hadj := hμ.not_adj hw.1 hj
    obtain ⟨a, b, rfl, ha⟩ := ih (hμ.sub_simpleRoot hw.1) hw.2
      (by rw [BasisSpan.sub_apply, BasisSpan.toWeight_simpleRoot_apply_of_ne_of_not_adj hkj hadj,
        sub_zero, hj])
    exact ⟨k :: a, b, rfl, List.forall_mem_cons.mpr ⟨⟨hkj, hadj⟩, ha⟩⟩

/-- If the `j`-th Dynkin label of a minuscule weight `μ` is `1`, commutation moves bring every
complete minuscule word for `μ` to the form `j :: w'`, with `w'` complete for $μ - α_j$. -/
lemma IsMinuscule.exists_reflTransGen_cons (hμ : IsMinuscule μ) {w : List V}
    (hw : IsCompleteMinusculeWord μ w) {j : V} (hj : μ j = 1) :
    ∃ w', IsCompleteMinusculeWord (μ - (simpleRoot Γ j).toWeight) w' ∧
      Relation.ReflTransGen (CommutationMove Γ) w (j :: w') := by
  obtain ⟨a, b, rfl, hab⟩ := hμ.exists_eq_append_cons hw hj
  have h := CommutationMove.reflTransGen_append_cons (b := b) hab
  exact ⟨a ++ b, (isCompleteMinusculeWord_cons.mp
    ((isCompleteMinusculeWord_iff_of_reflTransGen h).mp hw)).2, h⟩

/-- Any two complete minuscule words for a minuscule weight are related by commutation moves. -/
theorem IsMinuscule.reflTransGen_commutationMove (hμ : IsMinuscule μ)
    (h₁ : IsCompleteMinusculeWord μ w₁) (h₂ : IsCompleteMinusculeWord μ w₂) :
    Relation.ReflTransGen (CommutationMove Γ) w₁ w₂ := by
  induction w₁ generalizing μ w₂ with
  | nil => exact eq_nil_of_isCompleteMinusculeWord_nil h₁ h₂.isMinusculeWord ▸ .refl
  | cons i w₁ ih =>
    rw [isCompleteMinusculeWord_cons] at h₁
    obtain ⟨w, hw, h⟩ := hμ.exists_reflTransGen_cons h₂ h₁.1
    exact ((ih (hμ.sub_simpleRoot h₁.1) h₁.2 hw).lift _ fun _ _ h => h.cons i).trans (symm h)

/-- For a minuscule weight `μ`, the complete minuscule words for `μ` form one commutation class:
a word is complete minuscule iff it is related by commutation moves to a given one. -/
theorem IsMinuscule.isCompleteMinusculeWord_iff_reflTransGen (hμ : IsMinuscule μ)
    (h₁ : IsCompleteMinusculeWord μ w₁) :
    IsCompleteMinusculeWord μ w₂ ↔ Relation.ReflTransGen (CommutationMove Γ) w₁ w₂ :=
  ⟨hμ.reflTransGen_commutationMove h₁,
    fun h => (isCompleteMinusculeWord_iff_of_reflTransGen h).mp h₁⟩

/-- All complete minuscule words for a minuscule weight are permutations of each other. In
particular they have the same length (`List.Perm.length_eq`) and the same sum of simple roots, so
they end at the same weight. -/
theorem IsMinuscule.perm_of_isCompleteMinusculeWord (hμ : IsMinuscule μ)
    (h₁ : IsCompleteMinusculeWord μ w₁) (h₂ : IsCompleteMinusculeWord μ w₂) : w₁.Perm w₂ :=
  CommutationMove.perm_of_reflTransGen (hμ.reflTransGen_commutationMove h₁ h₂)

end CommutationEquivalence

/-! ### Existence of complete minuscule words

The hypothesis `hΓ : Function.Injective BasisSpan.toWeight` says that the Cartan matrix is
nondegenerate (see the implementation notes). -/

section Existence

variable {μ : WeightSpan Γ ℤ}

/-- For a nondegenerate Cartan matrix, a minuscule word for a minuscule weight is shorter than
$3^{|V|}$: the weights along it are pairwise distinct, and their Dynkin labels lie in
`{-1, 0, 1}`. -/
lemma IsMinuscule.length_lt_of_isMinusculeWord
    (hΓ : Function.Injective (BasisSpan.toWeight (Γ := Γ))) (hμ : IsMinuscule μ) {w : List V}
    (hw : IsMinusculeWord μ w) : w.length < 3 ^ Fintype.card V := by
  let f (k : ℕ) : V → ℤ := ⇑(μ.lowerAlong (w.take k))
  have hf : Set.MapsTo f (Finset.range (w.length + 1))
      (Fintype.piFinset fun _ : V => ({-1, 0, 1} : Finset ℤ)) := fun k _ => by
    simp only [f, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
    intro j
    have := abs_le.mp ((hμ.lowerAlong (hw.take k)).abs_apply_le_one j)
    omega
  have := Finset.card_le_card_of_injOn f hf fun k hk l hl hkl => by
    have h := congrArg BasisSpan.height (hΓ (sub_right_injective (DFunLike.coe_injective hkl)))
    simp only [height_wordContent, List.length_take, Nat.cast_inj] at h
    simp only [Finset.coe_range, Set.mem_Iio] at hk hl
    omega
  simp only [Finset.card_range, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ] at this
  exact Nat.lt_of_succ_le this

/-- For a nondegenerate Cartan matrix, every minuscule word for a minuscule weight extends to a
complete one. -/
lemma IsMinuscule.exists_isCompleteMinusculeWord_append
    (hΓ : Function.Injective (BasisSpan.toWeight (Γ := Γ))) (hμ : IsMinuscule μ) {w : List V}
    (hw : IsMinusculeWord μ w) : ∃ w', IsCompleteMinusculeWord μ (w ++ w') := by
  obtain ⟨n, hn⟩ : ∃ n, 3 ^ Fintype.card V - w.length ≤ n := ⟨_, le_rfl⟩
  induction n generalizing w with
  | zero => exact absurd (hμ.length_lt_of_isMinusculeWord hΓ hw) (by omega)
  | succ n ih =>
    by_cases hc : ∀ i, μ.lowerAlong w i ≠ 1
    · exact ⟨[], by rw [List.append_nil]; exact ⟨hw, hc⟩⟩
    obtain ⟨i, hi⟩ := not_forall_not.mp hc
    obtain ⟨w', hw'⟩ := ih
      (isMinusculeWord_append.mpr ⟨hw, isMinusculeWord_cons.mpr ⟨hi, isMinusculeWord_nil⟩⟩)
      (by simp only [List.length_append, List.length_singleton]; omega)
    exact ⟨i :: w', by simpa using hw'⟩

/-- For a nondegenerate Cartan matrix, every minuscule weight has a complete minuscule word. -/
lemma IsMinuscule.exists_isCompleteMinusculeWord
    (hΓ : Function.Injective (BasisSpan.toWeight (Γ := Γ))) (hμ : IsMinuscule μ) :
    ∃ w : List V, IsCompleteMinusculeWord μ w :=
  hμ.exists_isCompleteMinusculeWord_append hΓ (w := []) isMinusculeWord_nil

end Existence

/-! ### The finite sets of minuscule words -/

section FiniteSets

/-- The minuscule words for `μ` of length `n`, computed by a depth-first search: the first letter
is any `i` with `μ i = 1`, followed by a minuscule word for $μ - α_i$ of length `n - 1`. -/
def minusculeWords (μ : WeightSpan Γ ℤ) : ℕ → Finset (List V)
  | 0 => {[]}
  | n + 1 => (Finset.univ.filter fun i => μ i = 1).biUnion fun i =>
      (minusculeWords (μ - (simpleRoot Γ i).toWeight) n).image (i :: ·)

variable {μ : WeightSpan Γ ℤ}

/-- `minusculeWords μ n` consists of the minuscule words for `μ` of length `n`. -/
@[simp] lemma mem_minusculeWords {n : ℕ} {w : List V} :
    w ∈ minusculeWords μ n ↔ IsMinusculeWord μ w ∧ w.length = n := by
  induction n generalizing μ w with
  | zero => cases w <;> simp [minusculeWords]
  | succ n ih => cases w <;> simp [minusculeWords, ih, and_assoc]

/-- The complete minuscule words for `μ` of length `n`. -/
def completeMinusculeWords (μ : WeightSpan Γ ℤ) (n : ℕ) : Finset (List V) :=
  (minusculeWords μ n).filter (IsCompleteMinusculeWord μ)

/-- `completeMinusculeWords μ n` consists of the complete minuscule words for `μ` of length
`n`. -/
@[simp] lemma mem_completeMinusculeWords {n : ℕ} {w : List V} :
    w ∈ completeMinusculeWords μ n ↔ IsCompleteMinusculeWord μ w ∧ w.length = n := by
  simp +contextual [completeMinusculeWords, IsCompleteMinusculeWord, and_comm]

end FiniteSets

/-! ### The greedy reflection word and the dual of a minuscule weight -/

section Dual

variable [LinearOrder V] {μ : WeightSpan Γ ℤ}

/-- For a minuscule weight, every letter of the greedy reflection word has exponent `1`. -/
lemma IsMinuscule.snd_eq_one_of_mem_greedyReflectionWord (hμ : IsMinuscule μ) {n : ℕ}
    {p : V × ℕ} (hp : p ∈ greedyReflectionWord μ n) : p.2 = 1 := by
  induction n generalizing μ with
  | zero => simp [greedyReflectionWord] at hp
  | succ n ih =>
    rw [greedyReflectionWord] at hp
    split_ifs at hp with h
    · simp only [List.mem_cons] at hp
      obtain rfl | hp := hp
      · simp [hμ.apply_eq_one_of_pos (Finset.mem_filter.mp (Finset.min'_mem _ h)).2]
      · exact ih (hμ.simpleReflection _) hp
    · simp at hp

/-- For a minuscule weight, the letters of the greedy reflection word form a minuscule word. -/
lemma IsMinuscule.isMinusculeWord_greedyReflectionWord (hμ : IsMinuscule μ) (n : ℕ) :
    IsMinusculeWord μ ((greedyReflectionWord μ n).map Prod.fst) := by
  induction n generalizing μ with
  | zero => exact isMinusculeWord_nil
  | succ n ih =>
    rw [greedyReflectionWord]
    split_ifs with h
    · have hi := hμ.apply_eq_one_of_pos (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
      exact ⟨hi, simpleReflection_of_apply_eq_one hi ▸ ih (hμ.simpleReflection _)⟩
    · exact isMinusculeWord_nil

/-- For a minuscule weight, the greedy reflection word lowers the weight by the content of its
letters, since every exponent is `1`. -/
lemma IsMinuscule.sum_smul_simpleRoot_greedyReflectionWord (hμ : IsMinuscule μ) (n : ℕ) :
    ((greedyReflectionWord μ n).map fun p => p.2 • simpleRoot Γ (R := ℤ) p.1).sum =
      wordContent Γ ((greedyReflectionWord μ n).map Prod.fst) := by
  rw [wordContent, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun p hp => by
    simp [hμ.snd_eq_one_of_mem_greedyReflectionWord hp])

/-- For a nondegenerate Cartan matrix, the letters of the greedy reflection word with at most
$3^{|V|}$ letters for a minuscule weight form a complete minuscule word. -/
lemma IsMinuscule.isCompleteMinusculeWord_greedyReflectionWord
    (hΓ : Function.Injective (BasisSpan.toWeight (Γ := Γ))) (hμ : IsMinuscule μ) :
    IsCompleteMinusculeWord μ ((greedyReflectionWord μ (3 ^ Fintype.card V)).map Prod.fst) := by
  have hw := hμ.isMinusculeWord_greedyReflectionWord (3 ^ Fintype.card V)
  refine ⟨hw, fun i => ?_⟩
  obtain h | h := greedyReflectionWord_apply_nonpos_or_length_eq μ (3 ^ Fintype.card V)
  · have := h i
    rw [hμ.sum_smul_simpleRoot_greedyReflectionWord] at this
    exact (this.trans_lt one_pos).ne
  · exact absurd (hμ.length_lt_of_isMinusculeWord hΓ hw) (by simp [h])

/-- For a nondegenerate Cartan matrix and a minuscule dominant weight `λ`, the dual $λ^*$ is the
negative of the weight at which any complete minuscule word for `λ` ends. -/
lemma WeightSpan.map_natCast_dual (hΓ : Function.Injective (BasisSpan.toWeight (Γ := Γ)))
    {lam : DominantWeight Γ} (hlam : IsMinuscule (lam.map ((↑) : ℕ → ℤ))) {w : List V}
    (hw : IsCompleteMinusculeWord (lam.map ((↑) : ℕ → ℤ)) w) :
    lam.dual.map ((↑) : ℕ → ℤ) = -WeightSpan.lowerAlong (lam.map ((↑) : ℕ → ℤ)) w := by
  ext i
  have := hlam.lowerAlong_apply_nonpos hw i
  simp only [WeightSpan.lowerAlong, BasisSpan.sub_apply, BasisSpan.map_apply] at this
  simp only [WeightSpan.dual, WeightSpan.lowerAlong, BasisSpan.map_apply, BasisSpan.sub_apply,
    BasisSpan.neg_apply, hlam.sum_smul_simpleRoot_greedyReflectionWord,
    (hlam.perm_of_isCompleteMinusculeWord (hlam.isCompleteMinusculeWord_greedyReflectionWord hΓ)
      hw).wordContent_eq]
  omega

end Dual

end KLRW
