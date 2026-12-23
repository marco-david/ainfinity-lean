/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.BlockSpan
public import KLRW.Minuscule.Basic

/-! # Sliding dots and crossings through a strand that moves to the right

Let `W` be a state and `a ≤ q` two positions. This file studies the diagram in which the strand
that ends at the position `q` of `W` starts at the position `a` and moves to the right, across the
strands that end at the positions `a, …, q - 1` of `W`. It proves how a crossing or a dot at the
top of this diagram moves to its bottom. All statements are identities in the KLRW algebra.

## Main definitions

* `KLRW.KLRWObject.pullLeft W a q`: the state `W` with the strand at `q` moved left to `a`.
* `KLRW.pushRightMorph θ W a q`: the diagram from `W.pullLeft a q` to `W` in which this strand
  moves right, from `a` to `q`.

## Main statements

* `KLRW.wordMorph_map_cross_append_comm`: two words of crossings that are pairwise two or more
  apart commute.
* `KLRW.wordMorph_cross_mul_pushRightMorph_of_eq`,
  `KLRW.wordMorph_cross_mul_pushRightMorph_of_succ_eq`: a crossing of the moving strand, at the end
  of its path, extends the path or gives a double crossing.
* `KLRW.wordMorph_cross_mul_pushRightMorph_of_far`: a crossing away from the path commutes with it.
* `KLRW.wordMorph_cross_mul_pushRightMorph_of_mem`: a crossing of two strands that the moving strand
  has passed moves to the bottom if the braid relation of the three strands has no correction term;
  `KLRW.wordMorph_cross_mul_pushRightMorph_of_isFarCross` is the case of a far crossing.
* `KLRW.wordMorph_dot_mul_pushRightMorph_of_far`: a dot away from the path commutes with it.

The cases with correction terms are in `KLRW/Standard/CycleSlideCorrection.lean`.

## Implementation notes

The state `W.pullLeft a q` is defined for all `a` and `q`, and most identities do not need the
moving strand to be black. This is only needed to describe the strands of `W.pullLeft a q`: a
crossing of two red strands does not move them.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]

/-! ## Words of crossings that are far apart -/

section FarWords

variable {u v : List (Fin (P.numStrands - 1))}

/-- **Words of crossings that are pairwise two or more apart commute**, inside a longer word. -/
lemma wordMorph_append_map_cross_append_comm (θ : KLRWParams S Γ) (M : KLRWObject P)
    (pre post : List (StrandGenOp P))
    (h : ∀ k ∈ u, ∀ l ∈ v, k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    wordMorph θ M (pre ++ (u.map .cross ++ (v.map .cross ++ post))) =
      wordMorph θ M (pre ++ (v.map .cross ++ (u.map .cross ++ post))) := by
  induction u generalizing pre with
  | nil => rfl
  | cons k u ih =>
    have h' := ih (pre ++ [.cross k]) fun k' hk' => h k' (List.mem_cons_of_mem _ hk')
    rw [List.append_assoc, List.append_assoc] at h'
    exact h'.trans (wordMorph_cross_map_cross_comm M pre _ k v (h k List.mem_cons_self))

/-- **Words of crossings that are pairwise two or more apart commute.** -/
theorem wordMorph_map_cross_append_comm (θ : KLRWParams S Γ) (M : KLRWObject P)
    (h : ∀ k ∈ u, ∀ l ∈ v, k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    wordMorph θ M (u.map .cross ++ v.map .cross) =
      wordMorph θ M (v.map .cross ++ u.map .cross) := by
  simpa using wordMorph_append_map_cross_append_comm θ M [] [] h

/-- A crossing and a word of crossings that are two or more apart from it lead to the same state
in both orders. -/
lemma strandGenSeqEnd_map_cross_afterCross (M : KLRWObject P) {k : Fin (P.numStrands - 1)}
    (h : ∀ l ∈ v, k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    strandGenSeqEnd (M.afterCross k) (v.map .cross) =
      (strandGenSeqEnd M (v.map .cross)).afterCross k := by
  induction v with
  | nil => rfl
  | cons l v ih =>
    rw [List.map_cons, strandGenSeqEnd_cons, ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')]
    exact KLRWObject.afterCross_comm _ (h l List.mem_cons_self)

/-- Two words of crossings that are pairwise two or more apart lead to the same state in both
orders. -/
lemma strandGenSeqEnd_map_cross_append_comm (M : KLRWObject P)
    (h : ∀ k ∈ u, ∀ l ∈ v, k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    strandGenSeqEnd M (u.map .cross ++ v.map .cross) =
      strandGenSeqEnd M (v.map .cross ++ u.map .cross) := by
  induction u with
  | nil => simp
  | cons k u ih =>
    rw [List.map_cons, List.cons_append, strandGenSeqEnd_cons,
      ih fun k' hk' => h k' (List.mem_cons_of_mem _ hk'), strandGenSeqEnd_append,
      strandGenSeqEnd_append, strandGenSeqEnd_cons]
    exact (strandGenSeqEnd_map_cross_afterCross _ (h k List.mem_cons_self)).symm

/-- A dot commutes with a word of crossings of other strands. -/
lemma wordMorph_dot_map_cross_comm (θ : KLRWParams S Γ) (M : KLRWObject P) {p : Fin P.numStrands}
    (h : ∀ l ∈ v, p ≠ adjLeft l ∧ p ≠ adjRight l) :
    wordMorph θ M (.dot p :: v.map .cross) = wordMorph θ M (v.map .cross ++ [.dot p]) := by
  induction v with
  | nil => rfl
  | cons l v ih =>
    have hl := h l List.mem_cons_self
    have hc := (wordRule_cross_dot_far_comm θ (N := strandGenSeqEnd M (v.map .cross))
      hl.1 hl.2).context []
    have h' := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    simp only [List.map_cons, List.map_nil, wordSum_singleton, one_smul, List.nil_append,
      List.cons_append] at hc ⊢
    rw [hc, wordMorph_cons, h', wordMorph_cons θ M _ (_ ++ _), strandGenSeqEnd_cons,
      strandGenSeqEnd_append_singleton]
    rfl

/-- The three crossings of a braid lead to the same state in both orders. -/
lemma strandGenSeqEnd_braid (M : KLRWObject P) (b : Fin (P.numStrands - 2)) :
    strandGenSeqEnd M [.cross (braidCrossRight b), .cross (braidCrossLeft b),
        .cross (braidCrossRight b)] =
      strandGenSeqEnd M [.cross (braidCrossLeft b), .cross (braidCrossRight b),
        .cross (braidCrossLeft b)] :=
  (M.afterCross_braid b).symm

/-- Splitting a cycle word around the two crossings of a braid. -/
lemma cycleWord_eq_append_braidCross {n a q : ℕ} (b : Fin (n - 2)) (hab : a ≤ b.val)
    (hbq : b.val + 1 < q) :
    cycleWord a q =
      cycleWord a b.val ++ braidCrossLeft b :: braidCrossRight b :: cycleWord (b.val + 2) q :=
  cycleWord_eq_append_cons_cons (k' := braidCrossLeft b) (k := braidCrossRight b) rfl hab hbq

/-- Two crossings at consecutive positions are the two crossings of a braid. -/
lemma exists_eq_braidCross {n : ℕ} {k k' : Fin (n - 1)} (hk : k'.val = k.val + 1) :
    ∃ b : Fin (n - 2), k = braidCrossLeft b ∧ k' = braidCrossRight b :=
  ⟨⟨k.val, by omega⟩, rfl, Fin.ext hk⟩

end FarWords

/-! ## Reflected words of crossings -/

section Conormal

variable (θ : KLRWParams S Γ) (Y : KLRWObject P)

/-- Without dots, the diagram `KLRW.conormalMorph` is a reversed word of crossings. -/
lemma conormalMorph_nil_eq_wordMorph (v : List (Fin (P.numStrands - 1))) :
    conormalMorph θ Y [] v = wordMorph θ Y (v.reverse.map .cross) := by
  simp [conormalMorph]

/-- The reflected crossings of `u ++ v` are a left multiple of those of `u`. -/
lemma conormalMorph_append_mem_span (u v : List (Fin (P.numStrands - 1))) :
    conormalMorph θ Y [] (u ++ v) ∈ Ideal.span {conormalMorph θ Y [] u} := by
  rw [conormalMorph_nil_eq_wordMorph θ Y (u ++ v), List.reverse_append, List.map_append,
    wordMorph_append, ← conormalMorph_nil_eq_wordMorph θ Y u]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

end Conormal

/-! ## Moving a strand to the left -/

namespace KLRWObject

variable (W : KLRWObject P)

/-- The state `W` with the strand at the position `q` moved left to the position `a ≤ q`; the
strands at the positions `a, …, q - 1` move one step to the right. (The description holds if the
strand at `q` is black. Red strands do not cross.) -/
def pullLeft (a q : ℕ) : KLRWObject P :=
  strandGenSeqEnd W ((cycleWord a q).map .cross)

/-- A strand that moves left by no step stays in place. -/
lemma pullLeft_of_le {a q : ℕ} (h : q ≤ a) : W.pullLeft a q = W := by
  rw [pullLeft, cycleWord_eq_nil_of_le h]
  rfl

@[simp] lemma pullLeft_self (a : ℕ) : W.pullLeft a a = W :=
  W.pullLeft_of_le le_rfl

/-- Moving a strand from `q` to `b` and then to `a` moves it from `q` to `a`. -/
lemma pullLeft_pullLeft {a b q : ℕ} (hab : a ≤ b) (hbq : b ≤ q) :
    (W.pullLeft b q).pullLeft a b = W.pullLeft a q := by
  rw [pullLeft, pullLeft, pullLeft, ← strandGenSeqEnd_append, ← List.map_append,
    cycleWord_append hab hbq]

/-- The last step of the strand that moves left to the position `k`. -/
lemma afterCross_pullLeft {k : Fin (P.numStrands - 1)} {q : ℕ} (h : k.val < q) :
    (W.pullLeft (k.val + 1) q).afterCross k = W.pullLeft k.val q := by
  rw [pullLeft, pullLeft, cycleWord_eq_cons h]
  rfl

/-- The first step of the strand that moves right from the position `k`. -/
lemma pullLeft_afterCross {k : Fin (P.numStrands - 1)} {q : ℕ} (h : k.val < q) :
    (W.pullLeft k.val q).afterCross k = W.pullLeft (k.val + 1) q := by
  rw [← W.afterCross_pullLeft h, afterCross_afterCross]

/-- Running the reversed crossings leads back from `W.pullLeft a q` to `W`. -/
lemma strandGenSeqEnd_pullLeft (a q : ℕ) :
    strandGenSeqEnd (W.pullLeft a q) ((cycleWord a q).reverse.map .cross) = W := by
  rw [List.map_reverse, pullLeft, strandGenSeqEnd_reverse]

/-- The first part of the path from `a` to `q` leads to the state in which the moving strand is at
the position `b`. -/
lemma strandGenSeqEnd_pullLeft_of_le {a b q : ℕ} (hab : a ≤ b) (hbq : b ≤ q) :
    strandGenSeqEnd (W.pullLeft a q) ((cycleWord a b).reverse.map .cross) = W.pullLeft b q := by
  rw [← W.pullLeft_pullLeft hab hbq, strandGenSeqEnd_pullLeft]

/-! ### The strands -/

variable {W} {a : ℕ} {q : Fin P.numStrands}

/-- A black strand can move left across all strands. -/
lemma isCrossable_cycleWord (hq : (W.strandSeq q).color = .black) (a : ℕ) :
    W.IsCrossable (cycleWord a q.val) := by
  obtain h | h := le_total q.val a
  · simp [cycleWord_eq_nil_of_le h]
  induction h using Nat.decreasingInduction with
  | self => simp
  | of_succ a ha ih =>
    have ha' : a < P.numStrands - 1 := by omega
    rw [cycleWord_eq_cons (k := ⟨a, ha'⟩) ha, isCrossable_cons]
    refine ⟨ih, fun hr => ?_⟩
    have hr' := hr.2
    rw [strandSeq_strandGenSeqEnd_map_cross ih, Function.comp_apply, wordPerm_cycleWord,
      cyclePerm_inv_apply_of_eq ha q.isLt (by simp), hq] at hr'
    exact absurd hr' (by simp)

/-- The strands of `W.pullLeft a q`, by the permutation of the crossings. -/
lemma strandSeq_pullLeft (hq : (W.strandSeq q).color = .black) (a : ℕ) :
    (W.pullLeft a q.val).strandSeq = W.strandSeq ∘ ⇑(cyclePerm a q.val)⁻¹ :=
  strandSeq_strandGenSeqEnd_map_cross (isCrossable_cycleWord hq a)

/-- The strand at the position `a` of `W.pullLeft a q` is the moving strand. -/
lemma strandSeq_pullLeft_of_eq (hq : (W.strandSeq q).color = .black) (haq : a ≤ q.val)
    {p : Fin P.numStrands} (hp : p.val = a) :
    (W.pullLeft a q.val).strandSeq p = W.strandSeq q := by
  rw [strandSeq_pullLeft hq, Function.comp_apply, cyclePerm_inv_apply_of_eq haq q.isLt hp]

/-- The strands that the moving strand crosses are one step further to the right in
`W.pullLeft a q`. -/
lemma strandSeq_pullLeft_of_mem (hq : (W.strandSeq q).color = .black) {p p' : Fin P.numStrands}
    (hap : a ≤ p.val) (hpq : p.val < q.val) (hp' : p'.val = p.val + 1) :
    (W.pullLeft a q.val).strandSeq p' = W.strandSeq p := by
  rw [strandSeq_pullLeft hq, Function.comp_apply, cyclePerm_inv_apply_of_lt q.isLt hap hpq hp']

/-- The strands away from the path are at the same positions in `W.pullLeft a q`. -/
lemma strandSeq_pullLeft_of_far (hq : (W.strandSeq q).color = .black) {p : Fin P.numStrands}
    (hp : p.val < a ∨ q.val < p.val) : (W.pullLeft a q.val).strandSeq p = W.strandSeq p := by
  have hfix : cyclePerm a q.val p = p := wordPerm_apply_of_forall fun l hl => by
    have := mem_cycleWord.mp hl
    omega
  rw [strandSeq_pullLeft hq, Function.comp_apply, Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm]

/-! ### The states after a crossing -/

variable (W) {k k' : Fin (P.numStrands - 1)} {q : ℕ}

/-- After the crossing of the positions `q` and `q + 1`, the strand at `q` is at `q + 1`. -/
lemma pullLeft_afterCross_of_eq (hak : a ≤ k.val) :
    (W.afterCross k).pullLeft a (k.val + 1) = W.pullLeft a k.val := by
  rw [← pullLeft_pullLeft _ hak (Nat.le_succ _),
    ← (W.afterCross k).afterCross_pullLeft (Nat.lt_succ_self _), pullLeft_self,
    afterCross_afterCross]

/-- A crossing away from the path from `q` to `a` commutes with it. -/
lemma pullLeft_afterCross_of_far (h : k.val + 1 < a ∨ q < k.val) :
    (W.afterCross k).pullLeft a q = (W.pullLeft a q).afterCross k :=
  strandGenSeqEnd_map_cross_afterCross W fun l hl => by
    have := mem_cycleWord.mp hl
    omega

/-- A crossing of two strands that the moving strand passes is one step further to the right
after the strand has moved to the left. -/
lemma pullLeft_afterCross_of_mem (hk : k'.val = k.val + 1) (hak : a ≤ k.val)
    (hkq : k.val + 1 < q) :
    (W.afterCross k).pullLeft a q = (W.pullLeft a q).afterCross k' := by
  obtain ⟨b, rfl, rfl⟩ := exists_eq_braidCross hk
  rw [← pullLeft_pullLeft _ hak (by omega), ← pullLeft_pullLeft W hak (by omega),
    ← pullLeft_afterCross_of_far _ (.inr (by omega))]
  congr 1
  rw [val_braidCrossLeft, pullLeft, pullLeft, cycleWord_eq_append_braidCross b le_rfl hkq,
    cycleWord_self]
  simp only [List.nil_append, List.map_cons, strandGenSeqEnd_cons, StrandGenOp.apply_cross]
  have hfar : ∀ l ∈ (cycleWord (b.val + 2) q : List (Fin (P.numStrands - 1))),
      (braidCrossLeft b).val + 1 < l.val ∨ l.val + 1 < (braidCrossLeft b).val :=
    fun l hl => .inl (mem_cycleWord.mp hl).1
  rw [strandGenSeqEnd_map_cross_afterCross W hfar, afterCross_braid]

end KLRWObject

/-! ## The strand that moves to the right -/

section PushRight

variable (θ : KLRWParams S Γ) (W : KLRWObject P)

/-- The diagram from `W.pullLeft a q` to `W` in which the strand at the position `a` moves right
to the position `q`, across the strands at the positions `a + 1, …, q`. -/
noncomputable def pushRightMorph (a q : ℕ) : KLRWAlg θ P :=
  conormalMorph θ (W.pullLeft a q) [] (cycleWord a q)

/-- The word of the diagram `KLRW.pushRightMorph`. -/
lemma pushRightMorph_eq_wordMorph (a q : ℕ) :
    pushRightMorph θ W a q =
      wordMorph θ (W.pullLeft a q) ((cycleWord a q).reverse.map .cross) :=
  conormalMorph_nil_eq_wordMorph θ _ _

/-- A strand that moves by no step gives the identity. -/
@[simp] lemma pushRightMorph_self (a : ℕ) : pushRightMorph θ W a a = idemMorph θ W := by
  rw [pushRightMorph_eq_wordMorph, cycleWord_self, KLRWObject.pullLeft_self]
  exact wordMorph_nil θ W

/-- `pushRightMorph θ W a q` is a morphism from `W.pullLeft a q` to `W`. -/
lemma pushRightMorph_mem_klrwHom (a q : ℕ) :
    pushRightMorph θ W a q ∈ klrwHom θ (W.pullLeft a q) W :=
  conormalMorph_mem_klrwHom θ rfl []

/-- A word at `W` after the diagram `KLRW.pushRightMorph`. -/
lemma wordMorph_mul_pushRightMorph (ops : List (StrandGenOp P)) (a q : ℕ) :
    wordMorph θ W ops * pushRightMorph θ W a q =
      wordMorph θ (W.pullLeft a q) (ops ++ (cycleWord a q).reverse.map .cross) := by
  rw [pushRightMorph_eq_wordMorph,
    wordMorph_mul_wordMorph θ _ _ (W.strandGenSeqEnd_pullLeft a q)]

/-- The diagram `KLRW.pushRightMorph` after a word that ends at its source. -/
lemma pushRightMorph_mul_wordMorph {M : KLRWObject P} {ops : List (StrandGenOp P)} {a q : ℕ}
    (h : strandGenSeqEnd M ops = W.pullLeft a q) :
    pushRightMorph θ W a q * wordMorph θ M ops =
      wordMorph θ M ((cycleWord a q).reverse.map .cross ++ ops) := by
  rw [pushRightMorph_eq_wordMorph, wordMorph_mul_wordMorph θ _ _ h]

/-- Moving right from `a` to `b` and then to `q` is moving right from `a` to `q`. -/
lemma pushRightMorph_mul_pushRightMorph {a b q : ℕ} (hab : a ≤ b) (hbq : b ≤ q) :
    pushRightMorph θ W b q * pushRightMorph θ (W.pullLeft b q) a b = pushRightMorph θ W a q := by
  rw [pushRightMorph_eq_wordMorph θ W b q, wordMorph_mul_pushRightMorph,
    W.pullLeft_pullLeft hab hbq, ← List.map_append, ← List.reverse_append,
    cycleWord_append hab hbq, pushRightMorph_eq_wordMorph]

end PushRight

/-! ## Crossings above the moving strand -/

section Crossings

variable (θ : KLRWParams S Γ) (W : KLRWObject P) {a : ℕ} {k k' : Fin (P.numStrands - 1)}

/-- **One more crossing.** The crossing of the moving strand with the strand to its right extends
its path by one step. The source is `W.pullLeft a k`, by
`KLRW.KLRWObject.pullLeft_afterCross_of_eq`. -/
theorem wordMorph_cross_mul_pushRightMorph_of_eq (hak : a ≤ k.val) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a k.val =
      pushRightMorph θ (W.afterCross k) a (k.val + 1) := by
  have hc : (cycleWord k.val (k.val + 1) : List (Fin (P.numStrands - 1))) = [k] := by
    rw [cycleWord_eq_cons (Nat.lt_succ_self _), cycleWord_self]
  rw [wordMorph_mul_pushRightMorph, pushRightMorph_eq_wordMorph, W.pullLeft_afterCross_of_eq hak,
    ← cycleWord_append hak (Nat.le_succ _), hc, List.reverse_append]
  rfl

/-- **A crossing at the end of the path.** The crossing of the moving strand with the strand that
it has crossed last gives a double crossing, after the path that is one step shorter. -/
theorem wordMorph_cross_mul_pushRightMorph_of_succ_eq (hak : a ≤ k.val) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a (k.val + 1) =
      wordMorph θ (W.afterCross k) [.cross k, .cross k] *
        pushRightMorph θ (W.afterCross k) a k.val := by
  have h := wordMorph_cross_mul_pushRightMorph_of_eq θ (W.afterCross k) hak
  rw [KLRWObject.afterCross_afterCross] at h
  rw [← h, ← mul_assoc, wordMorph_mul_wordMorph θ _ _ (by simp)]
  rfl

/-- **A crossing away from the path** commutes with the diagram of the moving strand. The sources
agree by `KLRW.KLRWObject.pullLeft_afterCross_of_far`. -/
theorem wordMorph_cross_mul_pushRightMorph_of_far {q : ℕ} (h : k.val + 1 < a ∨ q < k.val) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a q =
      pushRightMorph θ (W.afterCross k) a q * wordMorph θ (W.pullLeft a q) [.cross k] := by
  rw [wordMorph_mul_pushRightMorph, pushRightMorph_mul_wordMorph θ _
    (M := W.pullLeft a q) (ops := [.cross k]) (W.pullLeft_afterCross_of_far h).symm]
  refine wordMorph_map_cross_append_comm (u := [k]) θ _ fun l hl l' hl' => ?_
  have := mem_cycleWord.mp (List.mem_reverse.mp hl')
  rw [List.mem_singleton.mp hl]
  omega

/-- The word of the path from `a` to `q` contains the crossings `b` and `b + 1`. With the crossing
`b` after the path, or the crossing `b + 1` before it, they are the three crossings of a braid. -/
lemma wordMorph_braid_cross_cycleWord (M : KLRWObject P) {q : ℕ} {b : Fin (P.numStrands - 2)}
    (hab : a ≤ b.val) (hbq : b.val + 1 < q) :
    wordMorph θ M (.cross (braidCrossLeft b) :: (cycleWord a q).reverse.map .cross) =
        wordMorph θ M ((cycleWord (b.val + 2) q).reverse.map .cross ++
          [.cross (braidCrossLeft b), .cross (braidCrossRight b), .cross (braidCrossLeft b)] ++
          (cycleWord a b.val).reverse.map .cross) ∧
      wordMorph θ M ((cycleWord a q).reverse.map .cross ++ [.cross (braidCrossRight b)]) =
        wordMorph θ M ((cycleWord (b.val + 2) q).reverse.map .cross ++
          [.cross (braidCrossRight b), .cross (braidCrossLeft b), .cross (braidCrossRight b)] ++
          (cycleWord a b.val).reverse.map .cross) := by
  rw [cycleWord_eq_append_braidCross b hab hbq]
  constructor
  · simpa using wordMorph_append_map_cross_append_comm (u := [braidCrossLeft b])
      (v := (cycleWord (b.val + 2) q).reverse) θ M [] _ (by
        simp only [List.mem_singleton, List.mem_reverse, mem_cycleWord, val_braidCrossLeft,
          forall_eq]
        omega)
  · refine (congrArg _ (by simp)).trans ((wordMorph_append_map_cross_append_comm
      (u := (cycleWord a b.val).reverse) (v := [braidCrossRight b]) θ M
      ((cycleWord (b.val + 2) q).reverse.map .cross ++
        [.cross (braidCrossRight b), .cross (braidCrossLeft b)]) [] ?_).trans
      (congrArg _ (by simp)))
    simp only [List.mem_singleton, List.mem_reverse, mem_cycleWord, val_braidCrossRight,
      forall_eq]
    omega

/-- **A crossing of two strands that the moving strand has passed**, compared with the crossing at
the bottom: the difference is the difference of the two sides of the braid relation, at the state
in which the moving strand is at the position `b`. -/
lemma wordMorph_cross_mul_pushRightMorph_sub {q : ℕ} {b : Fin (P.numStrands - 2)}
    (hab : a ≤ b.val) (hbq : b.val + 1 < q) :
    wordMorph θ W [.cross (braidCrossLeft b)] * pushRightMorph θ W a q -
        pushRightMorph θ (W.afterCross (braidCrossLeft b)) a q *
          wordMorph θ (W.pullLeft a q) [.cross (braidCrossRight b)] =
      wordMorph θ (strandGenSeqEnd (W.pullLeft b.val q) [.cross (braidCrossLeft b),
          .cross (braidCrossRight b), .cross (braidCrossLeft b)])
          ((cycleWord (b.val + 2) q).reverse.map .cross) *
        (wordMorph θ (W.pullLeft b.val q) [.cross (braidCrossLeft b), .cross (braidCrossRight b),
            .cross (braidCrossLeft b)] -
          wordMorph θ (W.pullLeft b.val q) [.cross (braidCrossRight b), .cross (braidCrossLeft b),
            .cross (braidCrossRight b)]) *
        wordMorph θ (W.pullLeft a q) ((cycleWord a b.val).reverse.map .cross) := by
  obtain ⟨h₁, h₂⟩ := wordMorph_braid_cross_cycleWord θ (W.pullLeft a q) hab hbq
  rw [wordMorph_mul_pushRightMorph, pushRightMorph_mul_wordMorph θ _
    (M := W.pullLeft a q) (ops := [.cross (braidCrossRight b)])
    (W.pullLeft_afterCross_of_mem rfl hab hbq).symm,
    List.singleton_append, h₁, h₂, wordMorph_append_append, wordMorph_append_append,
    W.strandGenSeqEnd_pullLeft_of_le hab (by omega), strandGenSeqEnd_braid, mul_sub, sub_mul]

variable {W}

/-- The three strands of the braid at `b`, when the moving strand is at the position `b`. -/
lemma KLRWObject.atBraid_pullLeft {q : Fin P.numStrands} {b : Fin (P.numStrands - 2)}
    (hq : (W.strandSeq q).color = .black) (hbq : b.val + 1 < q.val) :
    (W.pullLeft b.val q.val).AtBraid b (W.strandSeq q) (W.strandSeq (braidLeft b))
      (W.strandSeq (braidMid b)) :=
  ⟨strandSeq_pullLeft_of_eq hq (by omega) rfl,
    strandSeq_pullLeft_of_mem hq le_rfl (by simp only [val_braidLeft]; omega) rfl,
    strandSeq_pullLeft_of_mem hq (Nat.le_succ _) hbq rfl⟩

/-- **A crossing of two strands that the moving strand has passed, without correction.** The
crossing `k` at the top is the crossing `k' = k + 1` at the bottom, if the braid relation of the
moving strand and the strands at `k`, `k + 1` has no correction term: if the strand at `k + 1`
has the same label `i` as the moving strand, then the strand at `k` is black with a label that is
not adjacent to `i`. The sources agree by `KLRW.KLRWObject.pullLeft_afterCross_of_mem`. -/
theorem wordMorph_cross_mul_pushRightMorph_of_mem {q : Fin P.numStrands}
    (hq : (W.strandSeq q).color = .black) (hk : k'.val = k.val + 1) (hak : a ≤ k.val)
    (hkq : k.val + 1 < q.val)
    (h : ∀ i, W.strandSeq (adjRight k) = .black i → W.strandSeq q = .black i →
      ∃ j, W.strandSeq (adjLeft k) = .black j ∧ ¬ Γ.Adj i j) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a q.val =
      pushRightMorph θ (W.afterCross k) a q.val *
        wordMorph θ (W.pullLeft a q.val) [.cross k'] := by
  obtain ⟨b, rfl, rfl⟩ := exists_eq_braidCross hk
  obtain ⟨h₁, h₂, h₃⟩ := KLRWObject.atBraid_pullLeft hq hkq
  have hno : ¬ (W.pullLeft b.val q.val).BraidHasCorrection b := by
    rintro (⟨i, j, hij, h₁', h₂', h₃'⟩ | ⟨m, i, h₁', h₂', h₃'⟩)
    · obtain ⟨j', hj', hn⟩ := h i (h₃.symm.trans h₃') (h₁.symm.trans h₁')
      exact hn (StrandData.black.inj (hj'.symm.trans (h₂.symm.trans h₂')) ▸ hij)
    · obtain ⟨j', hj', -⟩ := h i (h₃.symm.trans h₃') (h₁.symm.trans h₁')
      exact absurd (hj'.symm.trans (h₂.symm.trans h₂')) (by simp)
  rw [← sub_eq_zero, wordMorph_cross_mul_pushRightMorph_sub θ W hak hkq, wordMorph_braid θ hno,
    sub_self, mul_zero, zero_mul]

/-- **A far crossing of two strands that the moving strand has passed**: the braid relation has no
correction term. -/
theorem wordMorph_cross_mul_pushRightMorph_of_isFarCross {q : Fin P.numStrands}
    (hq : (W.strandSeq q).color = .black) (hk : k'.val = k.val + 1) (hak : a ≤ k.val)
    (hkq : k.val + 1 < q.val) (h : W.IsFarCross k) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a q.val =
      pushRightMorph θ (W.afterCross k) a q.val *
        wordMorph θ (W.pullLeft a q.val) [.cross k'] := by
  obtain ⟨j, i, ⟨hj, hi⟩, -, hadj⟩ := h
  refine wordMorph_cross_mul_pushRightMorph_of_mem θ hq hk hak hkq fun i' hi' _ => ⟨j, hj, ?_⟩
  rw [← StrandData.black.inj (hi.symm.trans hi')]
  exact fun h => hadj h.symm

end Crossings

/-! ## Dots above the moving strand -/

section Dots

variable (θ : KLRWParams S Γ) (W : KLRWObject P)

/-- **A dot away from the path** commutes with the diagram of the moving strand. -/
theorem wordMorph_dot_mul_pushRightMorph_of_far {a q : ℕ} {p : Fin P.numStrands}
    (h : p.val < a ∨ q < p.val) :
    wordMorph θ W [.dot p] * pushRightMorph θ W a q =
      pushRightMorph θ W a q * wordMorph θ (W.pullLeft a q) [.dot p] := by
  rw [wordMorph_mul_pushRightMorph, pushRightMorph_mul_wordMorph θ _
    (M := W.pullLeft a q) (ops := [.dot p]) rfl]
  refine wordMorph_dot_map_cross_comm θ _ fun l hl => ?_
  have := mem_cycleWord.mp (List.mem_reverse.mp hl)
  simp only [ne_eq, Fin.ext_iff, val_adjLeft, val_adjRight]
  omega

end Dots

end KLRW
