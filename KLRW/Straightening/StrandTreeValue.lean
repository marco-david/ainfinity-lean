/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.StrandTree
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Intervals

/-! # The values of trees of strands

This file gives the trees of `KLRW/Straightening/StrandTree.lean` values in an algebra `A`, for any
elements `X p` and `C k` that stand for the dots and the crossings, and states the relations between
these elements that straightening uses.

## Main definitions

* `strandRun C m n`: the product `C m * ... * C (n - 1)`, by which the strand at the place `n` runs
  to the place `m`.
* `StrandRules.Relations R N X C M`: the elements `X p` and `C k` satisfy the relations with the
  constants `R`. Here `M L` consists of the elements in which the strands have the colors `L` at the
  places.
* `StrandTree.value X C e n x`: the value of the tree `x`, where `e` is the value of the diagram
  without dots and crossings.
* `StrandTree.Colored R n x L`: all diagrams of `x` have the colors `L` at the places.
* `StrandTree.Represents R X C e x L v`: the tree `x` has the colors `L` and the value `v`.

## Main statements

* `StrandTree.value_add`, `StrandTree.value_smul`: the value is linear.
* `StrandTree.Colored.colorAt_eq`: the first diagram of a tree gives the colors of all diagrams.
* `StrandTree.Represents.foldr`: how the value changes if every branch is replaced by a tree.
-/

@[expose] public section

namespace KLRW.Straightening

variable {S A : Type*} [CommRing S] [Ring A] [Algebra S A]

/-! ## Branches -/

namespace Branches

variable {α B : Type*} {add : α → α → α} {isZero : α → Bool}

/-- A sum over branches is additive on `merge`, if its terms are additive. -/
lemma foldr_add_merge [AddCommMonoid B] (φ : ℕ → ℕ → α → B)
    (hadd : ∀ m d a b, φ m d (add a b) = φ m d a + φ m d b)
    (h0 : ∀ m d a, isZero a = true → φ m d a = 0) (x y : Branches α) :
    (merge add isZero x y).foldr (fun m d a v => φ m d a + v) 0 =
      x.foldr (fun m d a v => φ m d a + v) 0 + y.foldr (fun m d a v => φ m d a + v) 0 := by
  fun_induction merge add isZero x y with
  | case1 y => rw [foldr, zero_add]
  | case2 m d a x => rw [foldr, foldr, add_zero]
  | case3 m d a x m' d' a' y h b hb ih =>
    obtain ⟨rfl, rfl⟩ := h
    simp only [foldr, ih]
    rw [add_add_add_comm, ← hadd, h0 _ _ _ hb, zero_add]
  | case4 m d a x m' d' a' y h b hb ih =>
    obtain ⟨rfl, rfl⟩ := h
    simp only [foldr, ih]
    rw [add_add_add_comm, ← hadd]
  | case5 m d a x m' d' a' y _ _ ih => simp only [foldr, ih, add_assoc]
  | case6 m d a x m' d' a' y _ _ ih => simp only [foldr, ih, add_left_comm]

/-- A property of all branches holds for `merge`, if it holds for sums that are not zero. -/
lemma foldr_and_merge (p : ℕ → ℕ → α → Prop)
    (hadd : ∀ m d a b, p m d a → p m d b → isZero (add a b) = false → p m d (add a b))
    {x y : Branches α} (hx : x.foldr (fun m d a q => p m d a ∧ q) True)
    (hy : y.foldr (fun m d a q => p m d a ∧ q) True) :
    (merge add isZero x y).foldr (fun m d a q => p m d a ∧ q) True := by
  fun_induction merge add isZero x y with
  | case1 y => exact hy
  | case2 m d a x => exact hx
  | case3 m d a x m' d' a' y h b hb ih => exact ih hx.2 hy.2
  | case4 m d a x m' d' a' y h b hb ih =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hadd _ _ _ _ hx.1 hy.1 (Bool.eq_false_of_not_eq_true hb), ih hx.2 hy.2⟩
  | case5 m d a x m' d' a' y _ _ ih => exact ⟨hx.1, ih hx.2 hy⟩
  | case6 m d a x m' d' a' y _ _ ih => exact ⟨hy.1, ih hx hy.2⟩

end Branches

/-! ## Products of crossings and dots -/

/-- The value of a polynomial in the dots `x` and `y` of two strands. -/
def DotPoly.eval (x y : A) (ts : DotPoly S) : A :=
  (ts.map fun t => t.1 • (x ^ t.2.1 * y ^ t.2.2)).sum

/-- The product of crossings `C m * C (m + 1) * ... * C (n - 1)`, by which the strand at the place
`n` runs to the place `m`. -/
def strandRun (C : ℕ → A) (m n : ℕ) : A :=
  ((List.Ico m n).map C).prod

/-- The place of a strand after another strand has run to the place `m` from the right. -/
def placeAbove (m p : ℕ) : ℕ :=
  if p < m then p else p + 1

section PlaceAbove

variable (L : ℕ → ℕ) {k m : ℕ}

lemma comp_placeAbove_of_lt {p : ℕ} (h : p < m) : (L ∘ placeAbove m) p = L p := by
  rw [Function.comp_apply, placeAbove, ite_eq_left h]

lemma comp_placeAbove_of_le {p : ℕ} (h : m ≤ p) : (L ∘ placeAbove m) p = L (p + 1) := by
  rw [Function.comp_apply, placeAbove, ite_eq_right h.not_gt]

lemma comp_swap_comp_placeAbove_of_lt (h : k + 1 < m) :
    (L ∘ Equiv.swap k (k + 1)) ∘ placeAbove m = (L ∘ placeAbove m) ∘ Equiv.swap k (k + 1) := by
  funext p
  simp only [Function.comp_apply, Equiv.swap_apply_def, placeAbove]
  grind

lemma comp_swap_comp_placeAbove_of_le (h : m ≤ k) :
    (L ∘ Equiv.swap (k + 1) (k + 2)) ∘ placeAbove m =
      (L ∘ placeAbove m) ∘ Equiv.swap k (k + 1) := by
  funext p
  simp only [Function.comp_apply, Equiv.swap_apply_def, placeAbove]
  grind

lemma comp_swap_comp_placeAbove_self :
    (L ∘ Equiv.swap k (k + 1)) ∘ placeAbove k = L ∘ placeAbove (k + 1) := by
  funext p
  simp only [Function.comp_apply, Equiv.swap_apply_def, placeAbove]
  grind

lemma comp_swap_comp_placeAbove_succ :
    (L ∘ Equiv.swap k (k + 1)) ∘ placeAbove (k + 1) = L ∘ placeAbove k := by
  funext p
  simp only [Function.comp_apply, Equiv.swap_apply_def, placeAbove]
  grind

lemma comp_swap_apply_of_ne {p : ℕ} (h : p ≠ k) (h' : p ≠ k + 1) :
    (L ∘ Equiv.swap k (k + 1)) p = L p := by
  rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h h']

/-- The labels at the places around the last strand after the correction of a braid relation, in
which the strand at the place `p` runs to the place `m`. -/
lemma comp_placeAbove_eq_of_eq {p : ℕ} (h : m ≤ p) (hL : L m = L (p + 1)) :
    L ∘ placeAbove (p + 1) = fun q => if q = m then (L ∘ placeAbove m) p
      else if m < q ∧ q ≤ p then (L ∘ placeAbove m) (q - 1) else (L ∘ placeAbove m) q := by
  funext q
  simp only [Function.comp_apply, placeAbove]
  grind

end PlaceAbove

section Run

variable (C : ℕ → A)

@[simp] lemma strandRun_self (m : ℕ) : strandRun C m m = 1 := by simp [strandRun]

lemma strandRun_eq_mul {m n : ℕ} (h : m < n) :
    strandRun C m n = C m * strandRun C (m + 1) n := by
  simp [strandRun, List.Ico.eq_cons h]

lemma strandRun_mul_strandRun {m j n : ℕ} (hj : m ≤ j) (hn : j ≤ n) :
    strandRun C m j * strandRun C j n = strandRun C m n := by
  rw [strandRun, strandRun, ← List.prod_append, ← List.map_append,
    List.Ico.append_consecutive hj hn, strandRun]

lemma strandRun_succ {m n : ℕ} (h : m ≤ n) : strandRun C m (n + 1) = strandRun C m n * C n := by
  rw [← strandRun_mul_strandRun C h n.le_succ, strandRun_eq_mul C n.lt_succ_self, strandRun_self,
    mul_one]

variable {C} in
lemma commute_strandRun {a : A} {m n : ℕ} (h : ∀ i, m ≤ i → i < n → Commute a (C i)) :
    Commute a (strandRun C m n) :=
  Commute.list_prod_right _ _ fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact h i (List.Ico.mem.1 hi).1 (List.Ico.mem.1 hi).2

variable {C} in
/-- An element that commutes with the dots of the strand `n` and with its run moves past them. -/
lemma mul_strandRun_mul {a : A} {j n : ℕ} {X : ℕ → A}
    (hX : Commute a (X n)) (hC : ∀ i, j ≤ i → i < n → Commute a (C i)) (d : ℕ) (v : A) :
    a * (strandRun C j n * (X n ^ d * v)) = strandRun C j n * (X n ^ d * (a * v)) := by
  rw [← mul_assoc, (commute_strandRun hC).eq, mul_assoc, ← mul_assoc a,
    (hX.pow_right d).eq, mul_assoc]

end Run

/-- The elements `X p` for the dots and `C k` for the crossings satisfy the relations of the KLRW
algebra for `N` strands, with the constants `R`. The corrections depend on the labels of the
strands, so these relations are about products with elements of `M L`: the strands have the colors
`L` at the places. -/
structure StrandRules.Relations (R : StrandRules S) (N : ℕ) (X C : ℕ → A)
    (M : (ℕ → ℕ) → Submodule S A) : Prop where
  /-- A dot keeps the colors. -/
  dot_mem {L : ℕ → ℕ} {v : A} (p : ℕ) (hv : v ∈ M L) : X p * v ∈ M L
  /-- A crossing swaps two colors. -/
  cross_mem {L : ℕ → ℕ} {v : A} (k : ℕ) (hv : v ∈ M L) : C k * v ∈ M (L ∘ Equiv.swap k (k + 1))
  /-- There is no dot to the right of all strands. -/
  dot_eq_zero {p : ℕ} (hp : N ≤ p) : X p = 0
  /-- There is no crossing to the right of all strands. -/
  cross_eq_zero {k : ℕ} (hk : N ≤ k + 1) : C k = 0
  /-- Dots commute. -/
  commute_dot (p q : ℕ) : Commute (X p) (X q)
  /-- Distant crossings commute. -/
  commute_cross {k h : ℕ} (hk : k + 1 < h) : Commute (C k) (C h)
  /-- A dot commutes with a crossing of other strands. -/
  commute_dot_cross {p h : ℕ} (hp : p ≠ h) (hp' : p ≠ h + 1) : Commute (X p) (C h)
  /-- A dot on the left strand after a crossing moves to the right strand before it. -/
  dot_left {L : ℕ → ℕ} {v : A} {h : ℕ} (hh : h + 1 < N) (hv : v ∈ M L) :
    X h * (C h * v) = C h * (X (h + 1) * v) +
      if L h = L (h + 1) then (R.dotAt (L (h + 1))).left • v else 0
  /-- A dot on the right strand after a crossing moves to the left strand before it. -/
  dot_right {L : ℕ → ℕ} {v : A} {h : ℕ} (hh : h + 1 < N) (hv : v ∈ M L) :
    X (h + 1) * (C h * v) = C h * (X h * v) +
      if L (h + 1) = L h then (R.dotAt (L h)).right • v else 0
  /-- The bigon relation. -/
  bigon {L : ℕ → ℕ} {v : A} {h : ℕ} (hh : h + 1 < N) (hv : v ∈ M L) :
    C h * (C h * v) = (R.crossAt (L (h + 1)) (L h)).bigon.eval (X h) (X (h + 1)) * v
  /-- The braid relation. -/
  braid {L : ℕ → ℕ} {v : A} {h : ℕ} (hh : h + 2 < N) (hv : v ∈ M L) :
    C (h + 1) * (C h * (C (h + 1) * v)) = C h * (C (h + 1) * (C h * v)) +
      if L (h + 2) = L h then
        (R.crossAt (L h) (L (h + 1))).braid.eval (X h) (X (h + 2)) * v else 0

namespace StrandRules.Relations

variable {R : StrandRules S} {X C : ℕ → A} {M : (ℕ → ℕ) → Submodule S A} {N : ℕ}
variable (hR : R.Relations N X C M)
include hR

lemma pow_dot_mem {L : ℕ → ℕ} {v : A} (p d : ℕ) (hv : v ∈ M L) : X p ^ d * v ∈ M L := by
  induction d with
  | zero => simpa using hv
  | succ d ih => rw [pow_succ', mul_assoc]; exact hR.dot_mem p ih

/-- The colors after the strand at the place `n` has run to the place `m`. -/
lemma strandRun_mem {L : ℕ → ℕ} {v : A} {n : ℕ} (hv : v ∈ M L) : ∀ {c m : ℕ}, m + c = n →
    strandRun C m n * v ∈
      M fun p => if p = m then L n else if m < p ∧ p ≤ n then L (p - 1) else L p
  | 0, m, h => by
    convert hv using 2
    · grind
    · rw [← h, add_zero, strandRun_self, one_mul]
  | c + 1, m, h => by
    have ih := strandRun_mem hv (show m + 1 + c = n by omega)
    rw [strandRun_eq_mul C (by omega), mul_assoc]
    convert hR.cross_mem m ih using 2
    funext p
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    grind

/-- A dot to the left of the run of the strand `n` moves past it. -/
lemma dot_mul_strandRun_mul {p j n : ℕ} (hp : p < j) (d : ℕ) (v : A) :
    X p * (strandRun C j n * (X n ^ d * v)) = strandRun C j n * (X n ^ d * (X p * v)) :=
  mul_strandRun_mul (hR.commute_dot p n)
    (fun _ _ _ => hR.commute_dot_cross (by omega) (by omega)) d v

/-- A crossing to the left of the run of the strand `n` moves past it. -/
lemma cross_mul_strandRun_mul {k j n : ℕ} (hk : k + 1 < j) (hj : j ≤ n) (d : ℕ) (v : A) :
    C k * (strandRun C j n * (X n ^ d * v)) = strandRun C j n * (X n ^ d * (C k * v)) :=
  mul_strandRun_mul (hR.commute_dot_cross (by omega) (by omega)).symm
    (fun _ _ _ => hR.commute_cross (by omega)) d v

/-- A run to the left of the run of the strand `n` moves past it. -/
lemma strandRun_mul_strandRun_mul {m p j n : ℕ} (hp : p < j) (hj : j ≤ n) (d : ℕ) (v : A) :
    strandRun C m p * (strandRun C j n * (X n ^ d * v)) =
      strandRun C j n * (X n ^ d * (strandRun C m p * v)) :=
  mul_strandRun_mul
    (commute_strandRun fun _ _ _ => hR.commute_dot_cross (by omega) (by omega)).symm
    (fun _ _ _ => (commute_strandRun fun _ _ _ => (hR.commute_cross (by omega)).symm).symm) d v

/-- The terms of a bigon or of the correction of a braid relation in the order of the program. -/
lemma pow_dot_mul_strandRun_mul {m p j n : ℕ} (hp : p < j) (hj : j ≤ n) (d i i' : ℕ) (v : A) :
    X j ^ i' * (strandRun C j n * (X n ^ d * (strandRun C m p * (X p ^ i * v)))) =
      strandRun C m p * (X p ^ i * X j ^ i' * (strandRun C j n * (X n ^ d * v))) := by
  have hX (q : ℕ) (hq : p < q) : Commute (strandRun C m p * X p ^ i) (X q) :=
    .mul_left (commute_strandRun fun _ _ _ => hR.commute_dot_cross (by omega) (by omega)).symm
      ((hR.commute_dot p q).pow_left i)
  have hC (h : ℕ) (hh : j ≤ h) : Commute (strandRun C m p * X p ^ i) (C h) :=
    .mul_left (commute_strandRun fun _ _ _ => (hR.commute_cross (by omega)).symm).symm
      ((hR.commute_dot_cross (by omega) (by omega)).pow_left i)
  rw [← mul_assoc (strandRun C m p), ← mul_strandRun_mul (hX n (by omega)) fun h hh _ => hC h hh,
    ← mul_assoc, ← ((hX j hp).pow_right i').eq, mul_assoc, mul_assoc, mul_assoc]

end StrandRules.Relations

namespace StrandTree

variable [DecidableEq S] (R : StrandRules S) (X C : ℕ → A) (e : A)

/-- The value of a tree, for the values `X p` of the dots, `C k` of the crossings and `e` of the
diagram without dots and crossings. -/
def value : (n : ℕ) → StrandTree S n → A
  | 0, (c : S) => c • e
  | n + 1, x => Branches.foldr (fun m d y v =>
      strandRun C m n * (X n ^ d * value n y) + v) 0 x

/-- All diagrams of the tree have the colors `L` at the places, no strand runs to the right, and
no branch is zero. -/
def Colored : (n : ℕ) → StrandTree S n → (ℕ → ℕ) → Prop
  | 0, _, _ => True
  | n + 1, x, L => Branches.foldr (fun m _ y q => (m ≤ n ∧ L m = R.colorAt n ∧
      isZero n y = false ∧ Colored n y (L ∘ placeAbove m)) ∧ q) True x

variable {n : ℕ}

omit [DecidableEq S] in
lemma value_nil : value X C e (n + 1) (Branches.nil : Branches (StrandTree S n)) = 0 := rfl

omit [DecidableEq S] in
lemma value_cons (m d : ℕ) (y : StrandTree S n) (r : Branches (StrandTree S n)) :
    value X C e (n + 1) (Branches.cons m d y r) =
      strandRun C m n * (X n ^ d * value X C e n y) + value X C e (n + 1) r := rfl

lemma value_eq_zero_of_isZero : ∀ {n : ℕ} {x : StrandTree S n}, isZero n x = true →
    value X C e n x = 0
  | 0, (c : S), h => by
    have hc : c = 0 := of_decide_eq_true h
    exact (congrArg (· • e) hc).trans (zero_smul S e)
  | _ + 1, .nil, _ => rfl

lemma value_addBranch (m d : ℕ) (y : StrandTree S n) (r : StrandTree S (n + 1)) :
    value X C e (n + 1) (addBranch m d y r) =
      strandRun C m n * (X n ^ d * value X C e n y) + value X C e (n + 1) r := by
  cases h : isZero n y
  · simp only [addBranch, h, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [addBranch, h, ↓reduceIte, value_eq_zero_of_isZero X C e h, mul_zero, zero_add]

lemma value_add : ∀ (n : ℕ) (x y : StrandTree S n),
    value X C e n (add n x y) = value X C e n x + value X C e n y
  | 0, _, _ => add_smul _ _ e
  | n + 1, x, y => Branches.foldr_add_merge _
      (fun m d a b => by rw [value_add n, mul_add, mul_add])
      (fun m d a h => by rw [value_eq_zero_of_isZero X C e h, mul_zero, mul_zero]) x y

lemma value_mulCoeff (c : S) : ∀ (n : ℕ) (x : StrandTree S n),
    value X C e n (mulCoeff c n x) = c • value X C e n x
  | 0, d => mul_smul c (d : S) e
  | n + 1, x => by
    induction x with
    | nil => exact (smul_zero c).symm
    | cons m d y r ih =>
      refine (value_addBranch X C e m d (mulCoeff c n y) (mulCoeff c (n + 1) r)).trans ?_
      rw [ih, value_mulCoeff c n, value_cons, smul_add, mul_smul_comm, mul_smul_comm]

lemma value_smul (c : S) (x : StrandTree S n) :
    value X C e n (smul c n x) = c • value X C e n x := by
  rw [smul]
  split_ifs with h
  · rw [h, one_smul]
  · exact value_mulCoeff X C e c n x

omit [DecidableEq S] in
lemma value_zero : ∀ n : ℕ, value X C e n (zero S n) = 0
  | 0 => zero_smul S e
  | _ + 1 => rfl

lemma value_one : ∀ n : ℕ, value X C e n (one S n) = e
  | 0 => one_smul S e
  | n + 1 => (value_addBranch X C e n 0 (one S n) Branches.nil).trans <| by
    rw [value_one n, strandRun_self, one_mul, pow_zero, one_mul]
    exact add_zero e

variable {R}

lemma colored_nil (L : ℕ → ℕ) :
    Colored R (n + 1) (Branches.nil : Branches (StrandTree S n)) L := trivial

lemma colored_cons {m d : ℕ} {y : StrandTree S n} {r : Branches (StrandTree S n)} {L : ℕ → ℕ} :
    Colored R (n + 1) (Branches.cons m d y r) L ↔ (m ≤ n ∧ L m = R.colorAt n ∧
      isZero n y = false ∧ Colored R n y (L ∘ placeAbove m)) ∧ Colored R (n + 1) r L := Iff.rfl

lemma colored_of_isZero {L : ℕ → ℕ} : ∀ {n : ℕ} {x : StrandTree S n}, isZero n x = true →
    Colored R n x L
  | 0, _, _ => trivial
  | _ + 1, .nil, _ => trivial

lemma Colored.addBranch {m d : ℕ} {y : StrandTree S n} {r : StrandTree S (n + 1)} {L : ℕ → ℕ}
    (hm : m ≤ n) (hL : L m = R.colorAt n) (hy : Colored R n y (L ∘ placeAbove m))
    (hr : Colored R (n + 1) r L) : Colored R (n + 1) (addBranch m d y r) L := by
  cases h : isZero n y
  · simp only [StrandTree.addBranch, h, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨hm, hL, h, hy⟩, hr⟩
  · simpa only [StrandTree.addBranch, h, ↓reduceIte] using hr

lemma colored_one : ∀ {n : ℕ} {L : ℕ → ℕ}, (∀ p < n, L p = R.colorAt p) → Colored R n (one S n) L
  | 0, _, _ => trivial
  | n + 1, L, h => .addBranch le_rfl (h n n.lt_succ_self)
      (colored_one fun p hp => by simp [placeAbove, hp, h p (by omega)]) trivial

lemma Colored.add : ∀ {n : ℕ} {x y : StrandTree S n} {L : ℕ → ℕ}, Colored R n x L →
    Colored R n y L → Colored R n (add n x y) L
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, hx, hy => Branches.foldr_and_merge _
      (fun _ _ _ _ ha hb h => ⟨ha.1, ha.2.1, h, .add ha.2.2.2 hb.2.2.2⟩) hx hy

lemma Colored.mulCoeff (c : S) : ∀ {n : ℕ} {x : StrandTree S n} {L : ℕ → ℕ}, Colored R n x L →
    Colored R n (mulCoeff c n x) L
  | 0, _, _, _ => trivial
  | n + 1, x, L, hx => by
    induction x with
    | nil => trivial
    | cons m d y r ih =>
      obtain ⟨⟨hm, hL, -, hy⟩, hr⟩ := hx
      exact .addBranch hm hL (hy.mulCoeff c) (ih hr)

lemma Colored.smul (c : S) {x : StrandTree S n} {L : ℕ → ℕ} (hx : Colored R n x L) :
    Colored R n (smul c n x) L := by
  rw [StrandTree.smul]
  split_ifs
  exacts [hx, hx.mulCoeff c]

lemma Colored.colorAt_eq : ∀ {n : ℕ} {x : StrandTree S n} {L : ℕ → ℕ}, Colored R n x L →
    isZero n x = false → ∀ {p : ℕ}, p < n → colorAt R n x p = L p
  | n + 1, .cons m d y r, L, hx, _, p, hp => by
    obtain ⟨⟨hm, hL, h0, hy⟩, -⟩ := colored_cons.1 hx
    rw [colorAt]
    split_ifs with h₁ h₂
    · rw [hy.colorAt_eq h0 (by omega)]; simp [placeAbove, h₁]
    · rw [h₂, hL]
    · rw [hy.colorAt_eq h0 (by omega), Function.comp_apply, placeAbove, ite_eq_right (by omega),
        Nat.sub_add_cancel (by omega)]

/-! ## Trees with given colors and values -/

variable (R) in
/-- The tree `x` has the colors `L` and the value `v`. -/
structure Represents (x : StrandTree S n) (L : ℕ → ℕ) (v : A) : Prop where
  /-- The colors of the tree. -/
  colored : Colored R n x L
  /-- The value of the tree. -/
  value_eq : value X C e n x = v

namespace Represents

variable {X C e} {x y : StrandTree S n} {L : ℕ → ℕ} {v w : A}

lemma add (hx : Represents R X C e x L v) (hy : Represents R X C e y L w) :
    Represents R X C e (StrandTree.add n x y) L (v + w) :=
  ⟨hx.1.add hy.1, by rw [value_add, hx.2, hy.2]⟩

lemma smul (c : S) (hx : Represents R X C e x L v) :
    Represents R X C e (StrandTree.smul c n x) L (c • v) :=
  ⟨hx.1.smul c, by rw [value_smul, hx.2]⟩

lemma addBranch {m d : ℕ} {r : StrandTree S (n + 1)} (hm : m ≤ n) (hL : L m = R.colorAt n)
    (hx : Represents R X C e x (L ∘ placeAbove m) v) (hr : Represents R X C e r L w) :
    Represents R X C e (StrandTree.addBranch m d x r) L
      (strandRun C m n * (X n ^ d * v) + w) :=
  ⟨.addBranch hm hL hx.1 hr.1, by rw [value_addBranch, hx.2, hr.2]⟩

lemma cons {m d : ℕ} {r : StrandTree S (n + 1)} (hm : m ≤ n) (hL : L m = R.colorAt n)
    (h0 : isZero n x = false) (hx : Represents R X C e x (L ∘ placeAbove m) v)
    (hr : Represents R X C e r L w) :
    Represents R X C e (n := n + 1) (Branches.cons m d x r) L
      (strandRun C m n * (X n ^ d * v) + w) :=
  ⟨⟨⟨hm, hL, h0, hx.1⟩, hr.1⟩, by rw [← hx.2, ← hr.2]; rfl⟩

lemma zero : Represents R X C e (StrandTree.zero S n) L 0 :=
  ⟨by cases n <;> trivial, value_zero X C e n⟩

lemma nil : Represents R X C e (n := n + 1) (Branches.nil : Branches (StrandTree S n)) L 0 :=
  ⟨trivial, rfl⟩

lemma singleBranch {m d : ℕ} (hm : m ≤ n) (hL : L m = R.colorAt n)
    (hx : Represents R X C e x (L ∘ placeAbove m) v) :
    Represents R X C e (StrandTree.addBranch m d x Branches.nil) L
      (strandRun C m n * (X n ^ d * v)) := by
  simpa only [add_zero] using hx.addBranch hm hL (d := d) nil

lemma of_eq {L' : ℕ → ℕ} {v' : A} (hx : Represents R X C e x L v) (hL : L' = L) (hv : v' = v) :
    Represents R X C e x L' v' := by
  rwa [hL, hv]

lemma ite_left {p : Prop} [Decidable p] (h : p) (hx : Represents R X C e x L v) :
    Represents R X C e (if p then x else y) L v := by
  rwa [ite_eq_left h]

lemma ite_right {p : Prop} [Decidable p] (h : ¬p) (hx : Represents R X C e y L v) :
    Represents R X C e (if p then x else y) L v := by
  rwa [ite_eq_right h]

end Represents

variable {X C e}

/-- If every branch is replaced by a tree with the value `a` times that of the branch, then the
value is multiplied by `a`. -/
lemma Represents.foldr {f : ℕ → ℕ → StrandTree S n → StrandTree S (n + 1) → StrandTree S (n + 1)}
    {L L' : ℕ → ℕ} {a : A}
    (hf : ∀ {m d y r w}, m ≤ n → L m = R.colorAt n → isZero n y = false →
      Colored R n y (L ∘ placeAbove m) → Represents R X C e r L' w →
      Represents R X C e (f m d y r) L'
        (a * (strandRun C m n * (X n ^ d * value X C e n y)) + w)) :
    ∀ {x : StrandTree S (n + 1)} {v : A}, Represents R X C e x L v →
      Represents R X C e (n := n + 1) (Branches.foldr f Branches.nil x) L' (a * v) := by
  rintro x _ ⟨hx, rfl⟩
  induction x with
  | nil => exact Represents.nil.of_eq rfl (mul_zero a)
  | cons m d y r ih =>
    obtain ⟨⟨hm, hL, h0, hy⟩, hr⟩ := hx
    exact (hf hm hL h0 hy (ih hr)).of_eq rfl (by rw [value_cons, mul_add])

end StrandTree

end KLRW.Straightening
