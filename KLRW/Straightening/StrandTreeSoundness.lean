/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.StrandTreeValue

/-! # Soundness of straightening on trees of strands

The functions `insertCross`, `insertDot` and `insertWord` of `KLRW/Straightening/StrandTree.lean`
multiply the value of a tree by a crossing, a dot or a word, in every algebra with elements that
satisfy the relations (`StrandRules.Relations`). By `KLRW/Straightening/StrandTreeRelations.lean`
the KLRW algebra is such an algebra.

## Main statements

* `StrandTree.insertsCross_and_insertsDot`: `insertCross` and `insertDot` multiply the value by a
  crossing and by a dot.
* `StrandTree.represents_insertWord`: `insertWord` multiplies the value by a word.

## Proof

The two statements for a generator (`InsertsCross` and `InsertsDot`) are proved together by
induction on the number of strands, like the functions are defined. At the last strand `n`, the
branch `(m, d, y)` has the value `strandRun C m n * (X n ^ d * v)`, where `v` is the value of `y`.
There are two kinds of facts.

* Relations for such products, for example `Represents.dot_mul_strandRun_mul`: a dot moves past the
  run of a strand, with a correction if the labels are equal. They need elements of `M L`, since the
  corrections depend on the labels (`Represents.exists_strandRun_mem`).
* The values of the parts of the program, for example `Represents.addProducts`. They need
  `InsertsCross` and `InsertsDot` for the other strands.
-/

@[expose] public section

namespace KLRW.Straightening

variable {S A : Type*} [CommRing S] [Ring A] [Algebra S A] [DecidableEq S]

namespace StrandTree

variable {R : StrandRules S} {X C : ℕ → A} {e : A} {n : ℕ}

/-! ## Inserting a generator -/

variable (R X C e) in
/-- `insertCross` at `n` strands multiplies the value by the crossing. -/
def InsertsCross (n : ℕ) : Prop :=
  ∀ ⦃k : ℕ⦄ ⦃x : StrandTree S n⦄ ⦃L : ℕ → ℕ⦄ ⦃v : A⦄, k + 1 < n → Represents R X C e x L v →
    Represents R X C e (insertCross R n (L k) (L (k + 1)) k x) (L ∘ Equiv.swap k (k + 1)) (C k * v)

variable (R X C e) in
/-- `insertDot` at `n` strands multiplies the value by the dot. -/
def InsertsDot (n : ℕ) : Prop :=
  ∀ ⦃p : ℕ⦄ ⦃x : StrandTree S n⦄ ⦃L : ℕ → ℕ⦄ ⦃v : A⦄, p < n → Represents R X C e x L v →
    Represents R X C e (insertDot R n (L p) p x) L (X p * v)

lemma insertCross_eq_self {a b k : ℕ} : ∀ {n : ℕ} {x : StrandTree S n}, isZero n x = true →
    insertCross R n a b k x = x
  | 0, _, _ => rfl
  | _ + 1, .nil, _ => rfl

section Step

variable {N : ℕ} {M : (ℕ → ℕ) → Submodule S A}

/-- `InsertsCross`, with the colors that the tree itself gives. -/
lemma InsertsCross.colorAt (hc : InsertsCross R X C e n) {k : ℕ} {x : StrandTree S n}
    {L : ℕ → ℕ} {v : A} (hk : k + 1 < n) (hx : Represents R X C e x L v) :
    Represents R X C e
      (insertCross R n (StrandTree.colorAt R n x k) (StrandTree.colorAt R n x (k + 1)) k x)
      (L ∘ Equiv.swap k (k + 1)) (C k * v) := by
  cases h : isZero n x
  · rw [hx.1.colorAt_eq h hk, hx.1.colorAt_eq h (by omega)]
    exact hc hk hx
  · rw [insertCross_eq_self h, ← hx.2, value_eq_zero_of_isZero X C e h, mul_zero]
    exact ⟨colored_of_isZero h, value_eq_zero_of_isZero X C e h⟩

/-- The value and the colors after `carry`. -/
lemma InsertsCross.carry (hc : InsertsCross R X C e n) (m : ℕ) : ∀ {c : ℕ} {x : StrandTree S n}
    {L : ℕ → ℕ} {v : A}, m + c < n → Represents R X C e x L v →
      Represents R X C e (StrandTree.carry R (insertCross R n) m c x)
        (fun p => if p = m then L (m + c) else if m < p ∧ p ≤ m + c then L (p - 1) else L p)
        (strandRun C m (m + c) * v)
  | 0, x, L, v, _, hx => hx.of_eq (by grind) (by simp)
  | c + 1, x, L, v, hn, hx => by
    refine (hc.carry m (by omega) (hc.colorAt hn hx)).of_eq ?_ ?_
    · funext p
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      grind
    · rw [← add_assoc, strandRun_succ C (Nat.le_add_right m c), mul_assoc]
      rfl

/-- The value after several dots at the same place. -/
lemma InsertsDot.repeat (hd : InsertsDot R X C e n) {p : ℕ} (hp : p < n) {x : StrandTree S n}
    {L : ℕ → ℕ} {v : A} (hx : Represents R X C e x L v) : ∀ i : ℕ,
      Represents R X C e (Nat.repeat (insertDot R n (L p) p) i x) L (X p ^ i * v)
  | 0 => hx.of_eq rfl (by simp)
  | i + 1 => (hd hp (hd.repeat hp hx i)).of_eq rfl (by rw [pow_succ', mul_assoc])

/-! ## The relations for runs of strands -/

variable (hR : R.Relations N X C M)
include hR

/-- The value of a colored tree is a combination of diagrams with these colors, if the other strands
have not moved. -/
lemma Colored.value_mem (he : e ∈ M R.colorAt) : ∀ {n : ℕ} {x : StrandTree S n} {L : ℕ → ℕ},
    Colored R n x L → value X C e n x ∈ M fun p => if p < n then L p else R.colorAt p
  | 0, (c : S), _, _ => (M R.colorAt).smul_mem c he
  | n + 1, x, L, hx => by
    induction x with
    | nil => exact Submodule.zero_mem _
    | cons m d y r ih =>
      obtain ⟨⟨hm, hL, -, hy⟩, hr⟩ := hx
      refine Submodule.add_mem _ ?_ (ih hr)
      convert hR.strandRun_mem (hR.pow_dot_mem n d (hy.value_mem he))
        (Nat.add_sub_cancel' hm) using 2
      funext p
      simp only [Function.comp_apply, placeAbove]
      grind

/-- The colors at the strand `n` and below it, after it has run to the place `j`. -/
lemma Represents.exists_strandRun_mem (he : e ∈ M R.colorAt) {x : StrandTree S n} {L : ℕ → ℕ}
    {v : A} (hx : Represents R X C e x L v) {j : ℕ} (d : ℕ) (hj : j ≤ n) :
    ∃ L', strandRun C j n * (X n ^ d * v) ∈ M L' ∧ L' j = R.colorAt n ∧ ∀ i < j, L' i = L i := by
  refine ⟨_, hR.strandRun_mem (hR.pow_dot_mem n d (hx.2 ▸ hx.1.value_mem hR he))
    (Nat.add_sub_cancel' hj), by simp, fun i hi => ?_⟩
  grind

/-- The correction for a dot at the crossing `m + c` of the strand `n` that runs to the place `m`.
The crossing is removed, and the strand that it has crossed there runs to the place `m`. -/
lemma Represents.addDotCorrection (hc : InsertsCross R X C e n) {y : StrandTree S n}
    {r : StrandTree S (n + 1)} {L : ℕ → ℕ} {v w : A} {m c : ℕ} (d : ℕ) (b : S) (hn : m + c < n)
    (hL : L m = R.colorAt n) (hL' : L (m + c + 1) = R.colorAt n)
    (hy : Represents R X C e y (L ∘ placeAbove m) v) (hr : Represents R X C e r L w) :
    Represents R X C e (StrandTree.add (n + 1) (StrandTree.addBranch (m + c + 1) d
        (StrandTree.carry R (insertCross R n) m c (StrandTree.smul b n y)) Branches.nil) r) L
      (strandRun C m (m + c) * (b • (strandRun C (m + c + 1) n * (X n ^ d * v))) + w) := by
  refine (Represents.singleBranch hn hL' ((hc.carry m hn (hy.smul b)).of_eq ?_ rfl)).add hr
    |>.of_eq rfl ?_
  · funext p
    simp only [Function.comp_apply, placeAbove]
    grind
  · rw [← hR.strandRun_mul_strandRun_mul (Nat.lt_succ_self _) hn]
    simp only [mul_smul_comm]

/-- The value of `addDotCorrections`: all corrections for a dot that moves along the run of the
strand `n` from the place `m` to the place `m + c`. -/
lemma Represents.addDotCorrections (he : e ∈ M R.colorAt) (hN : n < N)
    (hc : InsertsCross R X C e n) {y : StrandTree S n} {L : ℕ → ℕ} {v : A} {m : ℕ} (d : ℕ)
    (hL : L m = R.colorAt n) (h0 : isZero n y = false)
    (hy : Represents R X C e y (L ∘ placeAbove m) v) :
    ∀ {c : ℕ} {r : StrandTree S (n + 1)} {w : A}, m + c ≤ n → Represents R X C e r L w →
      Represents R X C e (StrandTree.addDotCorrections R (insertCross R n) (L m) m d y c r) L
        (w + (X m * (strandRun C m n * (X n ^ d * v)) -
          strandRun C m (m + c) * (X (m + c) * (strandRun C (m + c) n * (X n ^ d * v)))))
  | 0, r, w, _, hr => hr.of_eq rfl (by simp)
  | c + 1, r, w, hn, hr => by
    rw [← Nat.add_assoc] at hn ⊢
    obtain ⟨L', hu, hj, hi⟩ := hy.exists_strandRun_mem hR he d hn
    have hl := hR.dot_left (h := m + c) (by omega) hu
    rw [← mul_assoc (C _), ← strandRun_eq_mul C hn, hi _ (Nat.lt_succ_self _), hj, ← hL] at hl
    rw [StrandTree.addDotCorrections, hy.1.colorAt_eq h0 hn, strandRun_succ C (by omega)]
    split_ifs at hl ⊢ with h
    · have hL' : L (m + c + 1) = R.colorAt n := by
        rw [← hL, ← h, Function.comp_apply, placeAbove, ite_eq_right (by omega)]
      refine (Represents.addDotCorrections he hN hc d hL h0 hy (Nat.le_of_lt hn)
        (.addDotCorrection hR hc d _ hn hL hL' hy hr)).of_eq rfl ?_
      rw [hl, mul_add, mul_assoc]
      abel
    · refine (Represents.addDotCorrections he hN hc d hL h0 hy (Nat.le_of_lt hn) hr).of_eq rfl ?_
      rw [hl, add_zero, mul_assoc]

/-- A dot moves past the run of the strand `n` from the right side of the crossing `m + j`. -/
lemma Represents.dot_mul_strandRun_mul (he : e ∈ M R.colorAt) (hN : n < N) {y : StrandTree S n}
    {L : ℕ → ℕ} {v : A} {m j : ℕ} (d : ℕ) (hj : m + j < n)
    (hy : Represents R X C e y (L ∘ placeAbove m) v) :
    X (m + j + 1) * (strandRun C m n * (X n ^ d * v)) =
      strandRun C m n * (X n ^ d * (X (m + j) * v)) + if R.colorAt n = L (m + j + 1) then
        strandRun C m (m + j) * ((R.dotAt (L (m + j + 1))).right •
          (strandRun C (m + j + 1) n * (X n ^ d * v))) else 0 := by
  have hm := Nat.le_add_right m j
  obtain ⟨L', hu, hj', hi⟩ := hy.exists_strandRun_mem hR he d hj
  have hl := hR.dot_right (h := m + j) (by omega) hu
  rw [hi _ (Nat.lt_succ_self _), hj', comp_placeAbove_of_le L hm,
    hR.dot_mul_strandRun_mul (Nat.lt_succ_self _),
    ← mul_assoc (C _), ← mul_assoc (C _), ← strandRun_eq_mul C hj] at hl
  have h₁ := commute_strandRun (C := C) (a := X (m + j + 1)) (m := m) (n := m + j)
    fun _ _ _ => hR.commute_dot_cross (by omega) (by omega)
  rw [← strandRun_mul_strandRun C hm hj.le, mul_assoc, ← mul_assoc (X _), h₁.eq, mul_assoc, hl,
    mul_add, ← mul_assoc, mul_ite, mul_zero]

/-- `insertDot` at one more strand. -/
lemma InsertsDot.succ (he : e ∈ M R.colorAt) (hN : n < N) (hc : InsertsCross R X C e n)
    (hd : InsertsDot R X C e n) : InsertsDot R X C e (n + 1) := by
  intro p x L v hp hx
  refine Represents.foldr (fun {m d y r w} hm hL h0 hy hr => ?_) hx
  obtain h | rfl | h := lt_trichotomy p m
  · refine .ite_left h ?_
    rw [← comp_placeAbove_of_lt L h, hR.dot_mul_strandRun_mul h]
    exact .addBranch hm hL (hd (by omega) ⟨hy, rfl⟩) hr
  · refine .ite_right (lt_irrefl p) (.ite_left rfl ?_)
    refine (Represents.cons hm hL h0 ⟨hy, rfl⟩ (.addDotCorrections hR he hN hc d hL h0 ⟨hy, rfl⟩
      (Nat.add_sub_cancel' hm).le hr)).of_eq rfl ?_
    rw [Nat.add_sub_cancel' hm, strandRun_self, one_mul, pow_succ', mul_assoc]
    abel
  · refine .ite_right h.not_gt (.ite_right h.ne' ?_)
    obtain ⟨j, rfl⟩ : ∃ j, p = m + j + 1 := ⟨p - m - 1, by omega⟩
    have hj : m + j < n := by omega
    have hd' := hd hj ⟨hy, rfl⟩
    rw [comp_placeAbove_of_le L (Nat.le_add_right m j)] at hd'
    rw [Represents.dot_mul_strandRun_mul hR he hN d hj ⟨hy, rfl⟩, add_assoc (_ * _),
      show m + j + 1 - 1 - m = j by omega]
    refine .addBranch hm hL hd' ?_
    split_ifs with h
    · exact .addDotCorrection hR hc d _ hj hL h.symm ⟨hy, rfl⟩ hr
    · rwa [zero_add]

/-- The value of `addProducts`. -/
lemma Represents.addProducts (hc : InsertsCross R X C e n) (hd : InsertsDot R X C e n)
    (hd' : InsertsDot R X C e (n + 1)) {y : StrandTree S n} {L L' : ℕ → ℕ} {v : A} {j p m : ℕ}
    (d : ℕ) (h0 : isZero n y = false) (hy : Represents R X C e y L v) (hm : m ≤ p) (hp : p < j)
    (hj : j ≤ n) (hL : L' j = R.colorAt n) (hL' : L' ∘ placeAbove j = fun q =>
      if q = m then L p else if m < q ∧ q ≤ p then L (q - 1) else L q) :
    ∀ {ts : DotPoly S} {r : StrandTree S (n + 1)} {w : A}, Represents R X C e r L' w →
      Represents R X C e
        (StrandTree.addProducts R (insertCross R n) (insertDot R n) j d p m y ts r) L'
        (w + strandRun C m p * (ts.eval (X p) (X j) * (strandRun C j n * (X n ^ d * v))))
  | [], r, w, hr => hr.of_eq rfl (by simp [DotPoly.eval])
  | t :: ts, r, w, hr => by
    have h₁ := hd.repeat (hp.trans_le hj) (hy.smul t.1) t.2.1
    have h₂ := hc.carry m (c := p - m) (by omega) h₁
    rw [Nat.add_sub_cancel' hm, ← hL'] at h₂
    have h₃ := hd'.repeat (p := j) (by omega) (.singleBranch hj hL h₂ (d := d)) t.2.2
    rw [hL, ← hy.1.colorAt_eq h0 (hp.trans_le hj)] at h₃
    refine (Represents.addProducts hc hd hd' d h0 hy hm hp hj hL hL' (h₃.add hr)).of_eq rfl ?_
    rw [hR.pow_dot_mul_strandRun_mul hp hj]
    simp only [DotPoly.eval, List.map_cons, List.sum_cons, add_mul, mul_add, mul_smul_comm,
      smul_mul_assoc]
    abel

/-- A crossing moves past the run of the strand `n` from the right side of the crossing `m + j`. -/
lemma Represents.cross_mul_strandRun_mul (he : e ∈ M R.colorAt) (hN : n < N) {y : StrandTree S n}
    {L : ℕ → ℕ} {v : A} {m j : ℕ} (d : ℕ) (hj : m + j + 1 < n)
    (hy : Represents R X C e y (L ∘ placeAbove m) v) :
    C (m + j + 1) * (strandRun C m n * (X n ^ d * v)) =
      strandRun C m n * (X n ^ d * (C (m + j) * v)) + if R.colorAt n = L (m + j + 1) then
        strandRun C m (m + j) * ((R.crossAt (L (m + j + 1)) (L (m + j + 2))).braid.eval
          (X (m + j)) (X (m + j + 2)) * (strandRun C (m + j + 2) n * (X n ^ d * v))) else 0 := by
  have hm := Nat.le_add_right m j
  have hj₂ : m + j + 2 ≤ n := hj
  obtain ⟨L', hu, hj', hi⟩ := hy.exists_strandRun_mem hR he d hj₂
  have hl := hR.braid (h := m + j) (by omega) hu
  rw [hi (m + j) (by omega), hi (m + j + 1) (by omega), hj', comp_placeAbove_of_le L hm,
    comp_placeAbove_of_le L (Nat.le_succ_of_le hm),
    hR.cross_mul_strandRun_mul (Nat.lt_succ_self _) hj₂,
    ← mul_assoc (C (m + j + 1)) (strandRun _ _ _), ← mul_assoc (C (m + j + 1)) (strandRun _ _ _),
    ← strandRun_eq_mul C hj, ← mul_assoc (C (m + j)), ← mul_assoc (C (m + j)),
    ← strandRun_eq_mul C (by omega)] at hl
  have h₃ := commute_strandRun (C := C) (a := C (m + j + 1)) (m := m) (n := m + j)
    fun _ _ _ => (hR.commute_cross (by omega)).symm
  rw [← strandRun_mul_strandRun C hm (by omega : m + j ≤ n), mul_assoc,
    ← mul_assoc (C _), h₃.eq, mul_assoc, hl, mul_add, ← mul_assoc, mul_ite, mul_zero]

/-- The value of a branch in which the strand `n` crosses the strand `k` twice. -/
lemma Represents.cross_mul_strandRun_mul_self (he : e ∈ M R.colorAt) (hN : n < N)
    {y : StrandTree S n} {L : ℕ → ℕ} {v : A} {k : ℕ} (d : ℕ) (hk : k < n)
    (hy : Represents R X C e y (L ∘ placeAbove k) v) :
    C k * (strandRun C k n * (X n ^ d * v)) = (R.crossAt (R.colorAt n) (L (k + 1))).bigon.eval
      (X k) (X (k + 1)) * (strandRun C (k + 1) n * (X n ^ d * v)) := by
  obtain ⟨L', hu, hj, hi⟩ := hy.exists_strandRun_mem hR he d hk
  have hl := hR.bigon (h := k) (by omega) hu
  rw [hi _ (Nat.lt_succ_self _), hj, ← mul_assoc (C k) (strandRun _ _ _),
    ← strandRun_eq_mul C hk] at hl
  rw [hl, comp_placeAbove_of_le L le_rfl]

omit hR in
/-- A crossing to the left of the place `m` of the last strand. -/
lemma InsertsCross.placeAbove_of_lt (hc : InsertsCross R X C e n) {y : StrandTree S n} {L : ℕ → ℕ}
    {v : A} {k m : ℕ} (h : k + 1 < m) (hm : m ≤ n)
    (hy : Represents R X C e y (L ∘ placeAbove m) v) :
    Represents R X C e (insertCross R n (L k) (L (k + 1)) k y)
      ((L ∘ Equiv.swap k (k + 1)) ∘ placeAbove m) (C k * v) := by
  have := hc (h.trans_le hm) hy
  rwa [← comp_swap_comp_placeAbove_of_lt L h, comp_placeAbove_of_lt L h,
    comp_placeAbove_of_lt L (k.lt_succ_self.trans h)] at this

omit hR in
/-- A crossing to the right of the place `m` of the last strand. -/
lemma InsertsCross.placeAbove_of_le (hc : InsertsCross R X C e n) {y : StrandTree S n} {L : ℕ → ℕ}
    {v : A} {k m : ℕ} (h : m ≤ k) (hk : k + 1 < n)
    (hy : Represents R X C e y (L ∘ placeAbove m) v) :
    Represents R X C e (insertCross R n (L (k + 1)) (L (k + 2)) k y)
      ((L ∘ Equiv.swap (k + 1) (k + 2)) ∘ placeAbove m) (C k * v) := by
  have := hc hk hy
  rwa [← comp_swap_comp_placeAbove_of_le L h, comp_placeAbove_of_le L h,
    comp_placeAbove_of_le L (Nat.le_succ_of_le h)] at this

/-- `insertCross` at one more strand. -/
lemma InsertsCross.succ (he : e ∈ M R.colorAt) (hN : n < N) (hc : InsertsCross R X C e n)
    (hd : InsertsDot R X C e n) (hd' : InsertsDot R X C e (n + 1)) :
    InsertsCross R X C e (n + 1) := by
  intro k x L v hk hx
  refine Represents.foldr (fun {m d y r w} hm hL h0 hy hr => ?_) hx
  obtain h | rfl | rfl | h : k + 1 < m ∨ k + 1 = m ∨ k = m ∨ m < k := by omega
  · rw [hR.cross_mul_strandRun_mul h hm]
    exact .ite_left h (.addBranch hm ((comp_swap_apply_of_ne L (by omega) (by omega)).trans hL)
      (hc.placeAbove_of_lt h hm ⟨hy, rfl⟩) hr)
  · refine .ite_right (lt_irrefl _) (.ite_left rfl ?_)
    refine (Represents.cons (by omega) (by simpa using hL) h0 ⟨?_, rfl⟩ hr).of_eq rfl ?_
    · rwa [comp_swap_comp_placeAbove_self]
    · rw [strandRun_eq_mul C (by omega : k < n), mul_assoc]
  · refine .ite_right (by omega) (.ite_right (by omega) (.ite_left rfl ?_))
    rw [Represents.cross_mul_strandRun_mul_self hR he hN d (by omega) ⟨hy, rfl⟩, ← hL,
      add_comm (_ * _)]
    refine (Represents.addProducts hR hc hd hd' d h0 ⟨hy, rfl⟩ le_rfl (Nat.lt_succ_self k)
      (by omega) (by simpa using hL) ?_ hr).of_eq rfl (by simp)
    rw [comp_swap_comp_placeAbove_succ]
    grind
  · obtain ⟨j, rfl⟩ : ∃ j, k = m + j + 1 := ⟨k - m - 1, by omega⟩
    have hj : m + j + 1 < n := by omega
    rw [Represents.cross_mul_strandRun_mul hR he hN d hj ⟨hy, rfl⟩, add_assoc (_ * _)]
    refine .ite_right (by omega) (.ite_right (by omega) (.ite_right (by omega) (.addBranch hm
      ((comp_swap_apply_of_ne L (by omega) (by omega)).trans hL)
      (hc.placeAbove_of_le (Nat.le_add_right m j) hj ⟨hy, rfl⟩) ?_)))
    split_ifs with h'
    · rw [add_comm (_ * _)]
      refine .addProducts hR hc hd hd' d h0 ⟨hy, rfl⟩ (Nat.le_add_right m j) (by omega) hj
        (by simpa using h'.symm) ?_ hr
      rw [comp_swap_comp_placeAbove_succ,
        comp_placeAbove_eq_of_eq L (Nat.le_add_right m j) (hL.trans h')]
    · rwa [zero_add]

/-- `insertCross` and `insertDot` multiply the value by a crossing and by a dot. -/
theorem insertsCross_and_insertsDot (he : e ∈ M R.colorAt) :
    ∀ {n : ℕ}, n ≤ N → InsertsCross R X C e n ∧ InsertsDot R X C e n
  | 0, _ => ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | _ + 1, hn =>
    have ⟨hc, hd⟩ := insertsCross_and_insertsDot he (Nat.le_of_succ_le hn)
    have hd' := hd.succ hR he hn hc
    ⟨hc.succ hR he hn hd hd', hd'⟩

end Step

/-! ## Inserting a word -/

section Word

variable {N : ℕ} {M : (ℕ → ℕ) → Submodule S A} {G : RawGen → A}

omit [DecidableEq S] in
lemma getD_swapIfInBounds {L : Array ℕ} {k : ℕ} (hk : k + 1 < L.size) :
    ((L.swapIfInBounds k (k + 1)).getD · 0) = (L.getD · 0) ∘ Equiv.swap k (k + 1) := by
  funext p
  simp only [Function.comp_apply, Equiv.swap_apply_def, Array.getD_eq_getD_getElem?]
  grind

/-- **Inserting a word.** The colors after the word are `placeColors`, and the value is multiplied
by the generators of the word. -/
theorem represents_insertWord
    (hR : R.Relations N (fun p => G (.dot p)) (fun k => G (.cross k)) M) (he : e ∈ M R.colorAt)
    {L : Array ℕ} (hL : L.size = N) {x : StrandTree S N} {v : A}
    (hx : Represents R (fun p => G (.dot p)) (fun k => G (.cross k)) e x (L.getD · 0) v) :
    ∀ gens : List RawGen, (insertWord R N gens L x).1 = placeColors gens L ∧
      (placeColors gens L).size = N ∧
      Represents R (fun p => G (.dot p)) (fun k => G (.cross k)) e (insertWord R N gens L x).2
        ((placeColors gens L).getD · 0) ((gens.map G).prod * v)
  | [] => ⟨rfl, hL, hx.of_eq rfl (one_mul v)⟩
  | .dot p :: gens => by
    obtain ⟨h₁, h₂, h₃⟩ := represents_insertWord hR he hL hx gens
    refine ⟨h₁, h₂, ?_⟩
    rw [List.map_cons, List.prod_cons, mul_assoc]
    by_cases hp : p < N
    · rw [← h₁] at h₃
      exact .ite_left hp (((insertsCross_and_insertsDot hR he le_rfl).2 hp h₃).of_eq
        (by rw [h₁]; rfl) rfl)
    · refine .ite_right hp (Represents.zero.of_eq rfl ?_)
      rw [hR.dot_eq_zero (not_lt.1 hp), zero_mul]
  | .cross k :: gens => by
    obtain ⟨h₁, h₂, h₃⟩ := represents_insertWord hR he hL hx gens
    refine ⟨congrArg (·.swapIfInBounds k (k + 1)) h₁, by simpa [placeColors] using h₂, ?_⟩
    rw [List.map_cons, List.prod_cons, mul_assoc]
    by_cases hk : k + 1 < N
    · rw [← h₁] at h₃
      exact .ite_left hk (((insertsCross_and_insertsDot hR he le_rfl).1 hk h₃).of_eq
        (by rw [h₁]; exact getD_swapIfInBounds (h₂ ▸ hk)) rfl)
    · refine .ite_right hk (Represents.zero.of_eq rfl ?_)
      rw [hR.cross_eq_zero (not_lt.1 hk), zero_mul]

end Word

end StrandTree

end KLRW.Straightening
