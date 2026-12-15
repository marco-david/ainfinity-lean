/-
Copyright (c) 2026 Hallvard Hareide. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hallvard Hareide
-/
module

public import KLRW.RootLattice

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
minuscule dominant weight `μ` of finite type, the complete minuscule words for `μ` are the
sequences of black strand labels $θ$ in Webster's simple module $L_μ$ (see the implementation
notes).

## Main definitions

* `KLRW.simpleReflection i μ`: the simple reflection $s_i μ = μ - ⟨α_i^∨, μ⟩ α_i$.
* `KLRW.IsMinuscule μ`: `μ` is a minuscule weight.
* `KLRW.IsMinusculeWord μ w`: `w` is a minuscule word for `μ`.
* `KLRW.IsCompleteMinusculeWord μ w`: `w` is a minuscule word for `μ` that cannot be extended.
* `KLRW.CommutationMove Γ w₁ w₂`: `w₂` is obtained from `w₁` by one commutation move.
* `KLRW.minusculeWords μ n`, `KLRW.completeMinusculeWords μ n`: the finite sets of (complete)
  minuscule words for `μ` of length `n`, computed by a depth-first search.

## Main statements

* `KLRW.IsMinuscule.not_adj`: two simple roots that can both lower a minuscule weight are not
  adjacent.
* `KLRW.isMinusculeWord_append`: a concatenation `w₁ ++ w₂` is minuscule for `μ` iff `w₁` is,
  and `w₂` is minuscule for the weight reached after `w₁`.
* `KLRW.isCompleteMinusculeWord_iff_forall_not_append`: a minuscule word is complete iff no
  extension by one letter is minuscule.
* `KLRW.IsMinuscule.reflTransGen_commutationMove`: any two complete minuscule words for a
  minuscule weight are related by commutation moves. In particular they have the same length
  (`KLRW.IsMinuscule.length_eq_of_isCompleteMinusculeWord`).
* `KLRW.mem_minusculeWords`, `KLRW.mem_completeMinusculeWords`: the finite sets contain exactly
  the (complete) minuscule words of length `n`.

## Implementation notes

* `IsMinuscule` is stated with simple reflections, so it needs neither the roots nor the Weyl
  group. Every real root is conjugate under the Weyl group to a simple root, so it says that
  $⟨β^∨, μ⟩ ∈ \{-1, 0, 1\}$ for every real root $β$, which is the usual definition. It is not
  decidable as stated.
* Peterson and Stembridge call an element $w$ of the Weyl group *$μ$-minuscule* if it has a
  reduced expression $w = s_{j_1} ⋯ s_{j_n}$ such that each step
  $s_{j_k} s_{j_{k+1}} ⋯ s_{j_n} μ = s_{j_{k+1}} ⋯ s_{j_n} μ - α_{j_k}$ lowers the weight by
  exactly one simple root. For a dominant weight `μ`, a minuscule word `[i₁, …, iₙ]` for `μ`,
  read backwards, is such a reduced expression $s_{i_n} ⋯ s_{i_1}$. (Reducedness is automatic:
  each step lowers a weight along a positive Dynkin label.) Here the word is read in the order of
  the black strands from left to right, so that `i₁` is the strand next to the red strand
  labeled `μ`.
* For a minuscule dominant weight `μ` of finite type, the complete minuscule words for `μ` are
  Webster's sequences $\mathbf{i}^μ_{\mathbf{w}}$ (Definition 7.1) for the reduced
  expressions $\mathbf{w}$ of the longest element $w_0$, with the letters of exponent $0$
  dropped: every exponent is `0` or `1` because `μ` is minuscule.
* Two words are *commutation equivalent* if they are related by
  `Relation.ReflTransGen (CommutationMove Γ)`. This relation is symmetric because
  `CommutationMove Γ` is (`CommutationMove.symm`).
* The proof of `IsMinuscule.reflTransGen_commutationMove` needs no finite-type hypothesis and no
  termination argument. If the `j`-th Dynkin label of a minuscule weight is `1`, then every
  complete minuscule word contains `j`, and the letters before the first `j` commute with `j`
  (`IsMinuscule.exists_eq_append_cons`).
* The weights are integral (`WeightSpan Γ ℤ`): a word lowers a dominant weight out of the
  dominant cone.
* The finite sets take the length `n` as an argument. Outside finite type, minuscule words can be
  arbitrarily long. In the KLRW algebra, `n` is the number of black strands.
* `minusculeWords` and `completeMinusculeWords` are computable: they can be evaluated with
  `#eval` or `decide`.

## TODO

* For a minuscule dominant weight `μ` of finite type: every complete minuscule word for `μ` has
  length $⟨2ρ^∨, μ⟩$ and ends at $w_0 μ$.
* `simpleReflection` and `BasisSpan.toWeight_simpleRoot_apply` belong in `KLRW/RootLattice.lean`.
  Move them there once the branches that edit that file have been merged.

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

/-! ### Simple reflections and minuscule weights -/

section Minuscule

/-- The Dynkin labels of the simple root $α_i$: $⟨α_j^∨, α_i⟩$ is `2` for `j = i`, `-1` for `j`
adjacent to `i` and `0` otherwise. -/
lemma BasisSpan.toWeight_simpleRoot_apply (i j : V) :
    BasisSpan.toWeight (simpleRoot Γ i) j = if j = i then 2 else if Γ.Adj j i then -1 else 0 := by
  rw [← SimpleGraph.cartanMatrix_apply]
  exact congrFun (BasisSpan.coe_toWeight_simpleRoot i) j

/-- Lowering a weight by $α_i$ does not change its Dynkin label at a vertex `j ≠ i` that is not
adjacent to `i`. -/
lemma sub_toWeight_simpleRoot_apply_of_ne_of_not_adj {μ : WeightSpan Γ ℤ} {i j : V}
    (hij : i ≠ j) (hadj : ¬Γ.Adj i j) : (μ - BasisSpan.toWeight (simpleRoot Γ i)) j = μ j := by
  rw [BasisSpan.sub_apply, BasisSpan.toWeight_simpleRoot_apply, ite_eq_right hij.symm,
    ite_eq_right fun h => hadj h.symm, sub_zero]

/-- The simple reflection $s_i μ = μ - ⟨α_i^∨, μ⟩ α_i$ of a weight `μ`. In the basis of
fundamental weights, $⟨α_i^∨, μ⟩$ is the Dynkin label `μ i`. -/
def simpleReflection (i : V) (μ : WeightSpan Γ ℤ) : WeightSpan Γ ℤ :=
  μ - μ i • BasisSpan.toWeight (simpleRoot Γ i)

/-- If the `i`-th Dynkin label of `μ` is `1`, the simple reflection $s_i$ lowers `μ` by
$α_i$. -/
lemma simpleReflection_of_apply_eq_one {μ : WeightSpan Γ ℤ} {i : V} (h : μ i = 1) :
    simpleReflection i μ = μ - BasisSpan.toWeight (simpleRoot Γ i) := by
  simp [simpleReflection, h]

/-- A weight `μ` is *minuscule* if every weight obtained from `μ` by simple reflections has all its
Dynkin labels in `{-1, 0, 1}`. Every real root is conjugate to a simple root, so this says that
$⟨β^∨, μ⟩ ∈ \{-1, 0, 1\}$ for every real root $β$. -/
def IsMinuscule (μ : WeightSpan Γ ℤ) : Prop :=
  ∀ (l : List V) (j : V), |(l.foldr simpleReflection μ) j| ≤ 1

variable {μ : WeightSpan Γ ℤ}

/-- The Dynkin labels of a minuscule weight lie in `{-1, 0, 1}`. -/
lemma IsMinuscule.abs_apply_le_one (hμ : IsMinuscule μ) (j : V) : |μ j| ≤ 1 :=
  hμ [] j

/-- Simple reflections preserve minuscule weights. -/
lemma IsMinuscule.simpleReflection (hμ : IsMinuscule μ) (i : V) :
    IsMinuscule (simpleReflection i μ) := fun l j => by
  simpa using hμ (l ++ [i]) j

/-- Lowering a minuscule weight `μ` by a simple root $α_i$ with `μ i = 1` gives a minuscule
weight. -/
lemma IsMinuscule.sub_simpleRoot (hμ : IsMinuscule μ) {i : V} (hi : μ i = 1) :
    IsMinuscule (μ - BasisSpan.toWeight (simpleRoot Γ i)) :=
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

/-! ### Minuscule words -/

section Words

/-- A word `[i₁, …, iₙ]` is *minuscule* for the weight `μ` if lowering `μ` by the simple roots
$α_{i_1}, α_{i_2}, …$ in turn only ever lowers a weight along a Dynkin label equal to `1`. -/
def IsMinusculeWord (μ : WeightSpan Γ ℤ) : List V → Prop
  | [] => True
  | i :: w => μ i = 1 ∧ IsMinusculeWord (μ - BasisSpan.toWeight (simpleRoot Γ i)) w

variable {μ : WeightSpan Γ ℤ}

@[simp] lemma isMinusculeWord_nil : IsMinusculeWord μ ([] : List V) :=
  trivial

@[simp] lemma isMinusculeWord_cons {i : V} {w : List V} :
    IsMinusculeWord μ (i :: w) ↔
      μ i = 1 ∧ IsMinusculeWord (μ - BasisSpan.toWeight (simpleRoot Γ i)) w :=
  Iff.rfl

/-- Whether a word is minuscule is decidable, by checking its letters one at a time. -/
instance decidableIsMinusculeWord (μ : WeightSpan Γ ℤ) :
    ∀ w : List V, Decidable (IsMinusculeWord μ w)
  | [] => .isTrue trivial
  | i :: w =>
    haveI := decidableIsMinusculeWord (μ - BasisSpan.toWeight (simpleRoot Γ i)) w
    inferInstanceAs (Decidable (_ ∧ _))

/-- A concatenation `w₁ ++ w₂` is minuscule for `μ` iff `w₁` is, and `w₂` is minuscule for the
weight $μ - ∑_{i ∈ w_1} α_i$ reached after `w₁`. -/
lemma isMinusculeWord_append {w₁ w₂ : List V} :
    IsMinusculeWord μ (w₁ ++ w₂) ↔ IsMinusculeWord μ w₁ ∧
      IsMinusculeWord (μ - BasisSpan.toWeight (w₁.map (simpleRoot Γ ·)).sum) w₂ := by
  induction w₁ generalizing μ with
  | nil => simp
  | cons i w₁ ih => simp [ih, sub_sub, and_assoc]

/-- A word is a *complete* minuscule word for `μ` if it is minuscule and cannot be extended: no
Dynkin label of the final weight $μ - ∑_{i ∈ w} α_i$ is `1`. -/
def IsCompleteMinusculeWord (μ : WeightSpan Γ ℤ) (w : List V) : Prop :=
  IsMinusculeWord μ w ∧ ∀ i, (μ - BasisSpan.toWeight (w.map (simpleRoot Γ ·)).sum) i ≠ 1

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
      μ i = 1 ∧ IsCompleteMinusculeWord (μ - BasisSpan.toWeight (simpleRoot Γ i)) w := by
  simp [IsCompleteMinusculeWord, sub_sub, and_assoc]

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

/-! ### Commutation equivalence of complete minuscule words -/

section CommutationEquivalence

variable {μ : WeightSpan Γ ℤ} {w₁ w₂ : List V}

/-- A commutation move preserves minuscule words. -/
lemma CommutationMove.isMinusculeWord_iff (h : CommutationMove Γ w₁ w₂) :
    IsMinusculeWord μ w₁ ↔ IsMinusculeWord μ w₂ := by
  cases h with
  | @swap u v i j hij hadj =>
    have hji : ¬Γ.Adj j i := fun h => hadj h.symm
    simp only [isMinusculeWord_append, isMinusculeWord_cons,
      sub_toWeight_simpleRoot_apply_of_ne_of_not_adj hij hadj,
      sub_toWeight_simpleRoot_apply_of_ne_of_not_adj hij.symm hji, sub_right_comm _
        (BasisSpan.toWeight (simpleRoot Γ i)) (BasisSpan.toWeight (simpleRoot Γ j))]
    exact and_congr_right fun _ => and_left_comm

/-- A commutation move preserves complete minuscule words. -/
lemma CommutationMove.isCompleteMinusculeWord_iff (h : CommutationMove Γ w₁ w₂) :
    IsCompleteMinusculeWord μ w₁ ↔ IsCompleteMinusculeWord μ w₂ := by
  rw [IsCompleteMinusculeWord, IsCompleteMinusculeWord, h.isMinusculeWord_iff,
    (h.perm.map _).sum_eq]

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
      ((sub_toWeight_simpleRoot_apply_of_ne_of_not_adj hkj hadj).trans hj)
    exact ⟨k :: a, b, rfl, List.forall_mem_cons.mpr ⟨⟨hkj, hadj⟩, ha⟩⟩

/-- Any two complete minuscule words for a minuscule weight are related by commutation moves. -/
theorem IsMinuscule.reflTransGen_commutationMove (hμ : IsMinuscule μ)
    (h₁ : IsCompleteMinusculeWord μ w₁) (h₂ : IsCompleteMinusculeWord μ w₂) :
    Relation.ReflTransGen (CommutationMove Γ) w₁ w₂ := by
  obtain ⟨n, hn⟩ : ∃ n, w₁.length < n := ⟨_, w₁.length.lt_succ_self⟩
  induction n generalizing μ w₁ w₂ with
  | zero => exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    obtain _ | ⟨i, w₁⟩ := w₁
    · exact eq_nil_of_isCompleteMinusculeWord_nil h₁ h₂.isMinusculeWord ▸ .refl
    obtain _ | ⟨j, w₂⟩ := w₂
    · exact absurd (eq_nil_of_isCompleteMinusculeWord_nil h₂ h₁.isMinusculeWord)
        (List.cons_ne_nil _ _)
    rw [isCompleteMinusculeWord_cons] at h₁ h₂
    obtain rfl | hij := eq_or_ne i j
    · exact (ih (hμ.sub_simpleRoot h₁.1) h₁.2 h₂.2 (by simpa using hn)).lift _
        fun _ _ h => h.cons i
    have hadj := hμ.not_adj h₁.1 h₂.1
    obtain ⟨a, b, rfl, hab⟩ := (hμ.sub_simpleRoot h₁.1).exists_eq_append_cons h₁.2
      ((sub_toWeight_simpleRoot_apply_of_ne_of_not_adj hij hadj).trans h₂.1)
    have h₃ : Relation.ReflTransGen (CommutationMove Γ) (i :: (a ++ j :: b))
        (j :: i :: (a ++ b)) :=
      ((CommutationMove.reflTransGen_append_cons hab).lift (i :: ·) fun _ _ h => h.cons i).tail
        (.swap [] _ hij hadj)
    have h₄ := isCompleteMinusculeWord_cons.mp
      ((isCompleteMinusculeWord_iff_of_reflTransGen h₃).mp (isCompleteMinusculeWord_cons.mpr h₁))
    refine h₃.trans ((ih (hμ.sub_simpleRoot h₂.1) h₄.2 h₂.2 ?_).lift _ fun _ _ h => h.cons j)
    simp only [List.length_cons, List.length_append] at hn ⊢
    omega

/-- All complete minuscule words for a minuscule weight have the same length. -/
theorem IsMinuscule.length_eq_of_isCompleteMinusculeWord (hμ : IsMinuscule μ)
    (h₁ : IsCompleteMinusculeWord μ w₁) (h₂ : IsCompleteMinusculeWord μ w₂) :
    w₁.length = w₂.length :=
  (CommutationMove.perm_of_reflTransGen (hμ.reflTransGen_commutationMove h₁ h₂)).length_eq

end CommutationEquivalence

/-! ### The finite sets of minuscule words -/

section FiniteSets

/-- The minuscule words for `μ` of length `n`, computed by a depth-first search: the first letter
is any `i` with `μ i = 1`, followed by a minuscule word for $μ - α_i$ of length `n - 1`. -/
def minusculeWords (μ : WeightSpan Γ ℤ) : ℕ → Finset (List V)
  | 0 => {[]}
  | n + 1 => (Finset.univ.filter fun i => μ i = 1).biUnion fun i =>
      (minusculeWords (μ - BasisSpan.toWeight (simpleRoot Γ i)) n).image (i :: ·)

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

end KLRW
