/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.ReducedWord

/-! # A crossing on top of a normal word, for a relation on words

A normal word on the first `m + 1` strands is `cycleWord j m ++ v` with `v` normal on the first `m`
strands. A crossing `k` that crosses two strands for the first time, on top of it, passes the cycle
word (`k + 1 < j`), extends it (`k + 1 = j`), or passes it and becomes `k - 1` (`j < k`). So by
induction `k :: w` is related to a normal word, for every relation that contains these two passages
and is preserved by a cycle word on top (`KLRW.IsNormalWord.exists_rel_cross`). In the KLRW algebra,
the relation is an equality of diagrams or a congruence modulo diagrams with fewer crossings.
-/

@[expose] public section

namespace KLRW

variable {n : ℕ} {R : List (Fin (n - 1)) → List (Fin (n - 1)) → Prop}

/-- The step of the induction: if `k` passes the cycle word and becomes `l`, and `l` on top of `v`
is related to a normal word, then so is `k` on top of `cycleWord j m ++ v`. -/
lemma exists_isNormalWord_rel_cross_cycleWord_append (htrans : ∀ {u v w}, R u v → R v w → R u w)
    (hcycle : ∀ j m {u v}, R u v → R (cycleWord j m ++ u) (cycleWord j m ++ v))
    {m j : ℕ} (hj : j ≤ m) (hm : m < n) {v : List (Fin (n - 1))} {k l : Fin (n - 1)}
    (hkl : adjSwap k * cyclePerm j m = cyclePerm j m * adjSwap l)
    (hpass : R (k :: (cycleWord j m ++ v)) (cycleWord j m ++ l :: v))
    (h : ∃ w, IsNormalWord m w ∧ wordPerm w = adjSwap l * wordPerm v ∧ R (l :: v) w) :
    ∃ w, IsNormalWord (m + 1) w ∧ wordPerm w = adjSwap k * wordPerm (cycleWord j m ++ v) ∧
      R (k :: (cycleWord j m ++ v)) w := by
  obtain ⟨w, hw, hperm, hR⟩ := h
  refine ⟨_, .succ j hj hm hw, ?_, htrans hpass (hcycle j m hR)⟩
  rw [wordPerm_append, wordPerm_append, hperm, wordPerm_cycleWord, ← mul_assoc, ← mul_assoc, hkl]

/-- **A crossing on top of a normal word.** If `k` crosses two strands that have not crossed in the
normal word `w`, then `k :: w` is related to the normal word of `s_k ∘ wordPerm w`, for every
reflexive and transitive relation that is preserved by a cycle word on top and contains the two ways
in which a crossing passes a cycle word. -/
theorem IsNormalWord.exists_rel_cross (hrefl : ∀ u, R u u)
    (htrans : ∀ {u v w}, R u v → R v w → R u w)
    (hcycle : ∀ j m {u v}, R u v → R (cycleWord j m ++ u) (cycleWord j m ++ v))
    (hfar : ∀ {j m k} v, k.val + 1 < j → R (k :: (cycleWord j m ++ v)) (cycleWord j m ++ k :: v))
    (hbraid : ∀ {j m k' k} v, k'.val + 1 = k.val → j ≤ k'.val → k.val < m →
      R (k :: (cycleWord j m ++ v)) (cycleWord j m ++ k' :: v))
    {m : ℕ} {w : List (Fin (n - 1))} (hw : IsNormalWord m w) (k : Fin (n - 1))
    (hk : k.val + 1 < m) (hasc : IsLeftAscent (wordPerm w) k) :
    ∃ w', IsNormalWord m w' ∧ wordPerm w' = adjSwap k * wordPerm w ∧ R (k :: w) w' := by
  induction hw generalizing k with
  | zero => omega
  | @succ m v j hj hm hv ih =>
    rw [wordPerm_append, wordPerm_cycleWord] at hasc
    rcases lt_or_ge (k.val + 1) j with hkj | hkj
    · exact exists_isNormalWord_rel_cross_cycleWord_append (R := R) htrans hcycle hj hm
        (adjSwap_mul_cyclePerm_of_lt hkj) (hfar v hkj)
        (ih k (by omega) ((isLeftAscent_cyclePerm_mul_iff_of_lt hkj).mp hasc))
    rcases hkj.eq_or_lt with hkj | hkj
    · have hcyc : k :: cycleWord j m = cycleWord k.val m := by
        rw [cycleWord_eq_cons (by omega : k.val < m), hkj]
      refine ⟨k :: (cycleWord j m ++ v), ?_, wordPerm_cons _ _, hrefl _⟩
      exact List.cons_append ▸ hcyc ▸ .succ k.val (by omega) hm hv
    rcases (Nat.lt_succ_iff.mp hkj).eq_or_lt with hkj | hkj
    · subst hkj
      exact absurd hasc (not_isLeftAscent_cyclePerm_mul_self
        (fun _ hp => hv.wordPerm_apply_of_le hp) hm (by omega))
    obtain ⟨k', hk'⟩ : ∃ k' : Fin (n - 1), k'.val + 1 = k.val :=
      ⟨⟨k.val - 1, by omega⟩, by dsimp only; omega⟩
    exact exists_isNormalWord_rel_cross_cycleWord_append (R := R) htrans hcycle hj hm
      (adjSwap_mul_cyclePerm_of_gt hk' (by omega) (by omega)) (hbraid v hk' (by omega) (by omega))
      (ih k' (by omega) ((isLeftAscent_cyclePerm_mul_iff_of_gt hm hk' (by omega)
        (by omega)).mp hasc))

end KLRW
