/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.LeftModule
public import KLRW.FreeStrand.LastBlock

/-! # The cube of a set of glued crossings

Let the blocks of a set `B` of glued crossings be minuscule words of a state `Y`. If `B` is not
empty, let `k₀` be its last crossing, let `k₁` be the first crossing of the block of `k₀`, and let
`Y'` be the state in which the strand to the right of `k₀` has moved to the left strand of `k₁`.
There is a short exact sequence

`0 → A e_{Y'} / J_{B - k₁}(Y') → A e_Y / J_{B - k₀}(Y) → A e_Y / J_B(Y) → 0`,

whose first map is the right multiplication by `KLRW.pullLeftMorph`
(see `KLRW/FreeStrand/GluedBlockIdeal.lean`). So a projective resolution of the last module is
the cone of a lift of this map to resolutions of the first two modules. If we unfold the recursion,
the resolution has `2 ^ B.card` summands `A e_Z`. This is the *cube* of `(Y, B)`.

The crossings `k₀ = B.max' hB` and `k₁ = lastBlockFirst B hB` are functions of `B`
(`KLRW/FreeStrand/LastBlock.lean`). This file lists the states `Z` of the cube with their degrees,
and says when a part of a complex is an iterated cone of this form.

## Main definitions

* `KLRW.KLRWObject.cubeStates Y B`: the list of the states of the cube with their degrees.
* `KLRW.IsCubeShape T rank lo k Y B`: the summands of the complex `T` with a rank from `lo` on are
  the summands of the cube, with degrees shifted by `k`.
* `KLRW.HasCubeMaps T rank lo Y B`: the lowest component of each cone of the cube is the map
  `KLRW.pullLeftMorph` of the short exact sequence.

## Main statements

* `KLRW.KLRWObject.length_cubeStates`, `KLRW.KLRWObject.countP_cubeStates`: the cube has
  `2 ^ B.card` states, and `B.card.choose i` of them have degree `i`.
* `KLRW.IsCubeShape.erase_max'`, `KLRW.IsCubeShape.pullLeft_erase_lastBlockFirst`: the two halves of
  a cube are the two smaller cubes.
* `KLRW.HasCubeMaps.of_comap`: `HasCubeMaps` depends only on the components of the cube.

## Implementation notes

The two halves of the cube are consecutive: the ranks of the cube of `(Y, B - k₀)` start at `lo`,
and those of the cube of `(Y', B - k₁)` start at `lo + 2 ^ (B.card - 1)`. So every smaller cube of
the recursion is an interval of ranks.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {P : KLRWStructure Γ numRed}

namespace KLRWObject

variable {Y : KLRWObject P} {B : Finset (Fin (P.numStrands - 1))}

/-! ## The states of the cube -/

/-- The states of the cube of `(Y, B)` with their degrees, in the order of the iterated cone: first
the cube of `Y` with the last glued crossing cut, then, one degree higher, the cube of the state in
which the last strand of the last block has moved to the left of its red strand. -/
def cubeStates (Y : KLRWObject P) (B : Finset (Fin (P.numStrands - 1))) :
    List (KLRWObject P × ℕ) :=
  if hB : B.Nonempty then
    Y.cubeStates (B.erase (B.max' hB)) ++
      ((Y.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB))).cubeStates
        (B.erase (lastBlockFirst B hB))).map (Prod.map id (· + 1))
  else [(Y, 0)]
termination_by B.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem (B.max'_mem hB)
  · exact Finset.card_erase_lt_of_mem (lastBlockFirst_mem hB)

/-- Without glued crossings, the cube has the single state `Y`, in degree `0`. -/
@[simp] lemma cubeStates_empty (Y : KLRWObject P) : Y.cubeStates ∅ = [(Y, 0)] := by
  rw [cubeStates, dite_eq_right Finset.not_nonempty_empty]

/-- The cube of a nonempty set of glued crossings consists of two smaller cubes. -/
lemma cubeStates_of_nonempty (Y : KLRWObject P) (hB : B.Nonempty) :
    Y.cubeStates B = Y.cubeStates (B.erase (B.max' hB)) ++
      ((Y.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB))).cubeStates
        (B.erase (lastBlockFirst B hB))).map (Prod.map id (· + 1)) := by
  rw [cubeStates, dite_eq_left hB]

end KLRWObject

/-- For a nonempty finite set `B`, the power `2 ^ B.card` is the sum of two copies of
`2 ^ (B.card - 1)`. Stated for sets of elements of `Fin (n - 1)`, the case used here. -/
lemma _root_.Finset.two_pow_card_eq {n : ℕ} {B : Finset (Fin (n - 1))} (hB : B.Nonempty) :
    2 ^ B.card = 2 ^ (B.card - 1) + 2 ^ (B.card - 1) :=
  (Nat.two_pow_pred_add_two_pow_pred hB.card_pos).symm

@[deprecated (since := "2026-12-28")]
alias two_pow_card_eq := Finset.two_pow_card_eq

namespace KLRWObject

variable {Y : KLRWObject P} {B : Finset (Fin (P.numStrands - 1))}

/-- The cube of `(Y, B)` has `2 ^ B.card` states. -/
@[simp] theorem length_cubeStates (Y : KLRWObject P) (B : Finset (Fin (P.numStrands - 1))) :
    (Y.cubeStates B).length = 2 ^ B.card := by
  induction Y, B using cubeStates.induct with
  | case1 Y B hB ih₀ ih₁ =>
    rw [cubeStates_of_nonempty Y hB, List.length_append, List.length_map, ih₀, ih₁,
      Finset.card_erase_max', card_erase_lastBlockFirst, Finset.two_pow_card_eq hB]
  | case2 Y B hB =>
    obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hB
    simp

/-- The first half of the cube is the cube of `Y` with the last glued crossing cut. -/
lemma getElem_cubeStates_of_lt (hB : B.Nonempty) {j : ℕ} (hj : j < (Y.cubeStates B).length)
    (hj' : j < (Y.cubeStates (B.erase (B.max' hB))).length) :
    (Y.cubeStates B)[j] = (Y.cubeStates (B.erase (B.max' hB)))[j] := by
  simp only [cubeStates_of_nonempty Y hB, List.getElem_append_left hj']

/-- The second half of the cube is the cube of the state in which the last strand of the last block
has moved to the left, one degree higher. -/
lemma getElem_cubeStates_add (hB : B.Nonempty) {j : ℕ}
    (hj : 2 ^ (B.card - 1) + j < (Y.cubeStates B).length)
    (hj' : j < ((Y.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB))).cubeStates
      (B.erase (lastBlockFirst B hB))).length) :
    (Y.cubeStates B)[2 ^ (B.card - 1) + j] = Prod.map id (· + 1)
      ((Y.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB))).cubeStates
        (B.erase (lastBlockFirst B hB)))[j] := by
  have hl : (Y.cubeStates (B.erase (B.max' hB))).length = 2 ^ (B.card - 1) := by
    rw [length_cubeStates, Finset.card_erase_max']
  simp only [cubeStates_of_nonempty Y hB, ← hl, List.getElem_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem_map]

/-- The first state of the cube is `Y`, in degree `0`. -/
@[simp] theorem getElem_cubeStates_zero (Y : KLRWObject P) (B : Finset (Fin (P.numStrands - 1)))
    (h : 0 < (Y.cubeStates B).length) : (Y.cubeStates B)[0] = (Y, 0) := by
  induction Y, B using cubeStates.induct with
  | case1 Y B hB ih₀ _ =>
    rw [getElem_cubeStates_of_lt hB h (by simp)]
    exact ih₀ _
  | case2 Y B hB =>
    obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hB
    simp

/-- Only the first state of the cube has degree `0`. -/
theorem getElem_cubeStates_snd_eq_zero_iff {j : ℕ} (hj : j < (Y.cubeStates B).length) :
    (Y.cubeStates B)[j].2 = 0 ↔ j = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  induction Y, B using cubeStates.induct with
  | case1 Y B hB ih₀ _ =>
    have hl := length_cubeStates Y B
    rcases lt_or_ge j (2 ^ (B.card - 1)) with hlt | hge
    · have hj' : j < (Y.cubeStates (B.erase (B.max' hB))).length := by
        rwa [length_cubeStates, Finset.card_erase_max']
      exact ih₀ hj' (by rwa [getElem_cubeStates_of_lt hB hj hj'] at h)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
      have := Finset.two_pow_card_eq hB
      rw [getElem_cubeStates_add hB hj (by
        rw [length_cubeStates, card_erase_lastBlockFirst]; omega)] at h
      exact absurd h (Nat.succ_ne_zero _)
  | case2 Y B hB =>
    obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hB
    simpa using hj

/-- The degrees of the states of the cube are at most the number of glued crossings. -/
theorem snd_le_card_of_mem_cubeStates {e : KLRWObject P × ℕ} (he : e ∈ Y.cubeStates B) :
    e.2 ≤ B.card := by
  induction Y, B using cubeStates.induct generalizing e with
  | case1 Y B hB ih₀ ih₁ =>
    rw [cubeStates_of_nonempty Y hB, List.mem_append, List.mem_map] at he
    have := hB.card_pos
    rcases he with he | ⟨e, he, rfl⟩
    · exact (ih₀ he).trans (by rw [Finset.card_erase_max']; omega)
    · have := ih₁ he
      rw [card_erase_lastBlockFirst] at this
      exact Nat.add_le_of_le_sub hB.card_pos this
  | case2 Y B hB =>
    obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hB
    simp_all

/-- The cube has as many states of degree `i` as `B` has subsets with `i` elements. -/
theorem countP_cubeStates (Y : KLRWObject P) (B : Finset (Fin (P.numStrands - 1))) (i : ℕ) :
    (Y.cubeStates B).countP (fun e => e.2 = i) = B.card.choose i := by
  induction Y, B using cubeStates.induct generalizing i with
  | case1 Y B hB ih₀ ih₁ =>
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hB.card_pos.ne'
    rw [cubeStates_of_nonempty Y hB, List.countP_append, List.countP_map, ih₀,
      Finset.card_erase_max', hn]
    cases i with
    | zero => simp [Function.comp_def]
    | succ i =>
      have := ih₁ i
      rw [card_erase_lastBlockFirst, hn, Nat.succ_sub_one] at this
      rw [Nat.succ_sub_one, Nat.choose_succ_succ, ← this, add_comm]
      simp [Function.comp_def]
  | case2 Y B hB =>
    obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hB
    cases i <;> simp

end KLRWObject

/-! ## Complexes with the shape of the cube -/

variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}
variable {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ} {lo k : ℕ}
variable {Y : KLRWObject P} {B : Finset (Fin (P.numStrands - 1))}

/-- **The shape of the cube.** The summands of `T` whose rank is in the interval
`[lo, lo + 2 ^ B.card)` are the summands `A e_Z` of the cube of `(Y, B)`: every rank of the interval
belongs to exactly one summand, and the summand of rank `lo + j` has the object of the entry `j` of
`Y.cubeStates B`, its degree raised by `k`, and the identity as its idempotent. -/
structure IsCubeShape (T : IdempotentSumComplex (KLRWCat θ P)) (rank : T.ι → ℕ) (lo k : ℕ)
    (Y : KLRWObject P) (B : Finset (Fin (P.numStrands - 1))) : Prop where
  /-- A summand of the interval is determined by its rank. -/
  injOn : ∀ a a', lo ≤ rank a → rank a < lo + 2 ^ B.card → rank a' = rank a → a' = a
  /-- Every number of the interval is a rank. -/
  exists_rank : ∀ j < 2 ^ B.card, ∃ a, rank a = lo + j
  /-- The objects are the states of the cube. -/
  obj_eq : ∀ a j (hj : j < (Y.cubeStates B).length), rank a = lo + j →
    (T.obj a).toKLRWObject = (Y.cubeStates B)[j].1
  /-- The degrees are those of the cube, raised by `k`. -/
  deg_eq : ∀ a j (hj : j < (Y.cubeStates B).length), rank a = lo + j →
    T.deg a = k + (Y.cubeStates B)[j].2
  /-- The summands of the interval are objects, not proper direct summands of objects. -/
  idem_eq : ∀ a, lo ≤ rank a → rank a < lo + 2 ^ B.card → T.idem a = 𝟙 _

namespace IsCubeShape

variable {a : T.ι}

/-- **The first half of a cube** is the cube of `Y` with the last glued crossing cut. -/
theorem erase_max' (h : IsCubeShape T rank lo k Y B) (hB : B.Nonempty) :
    IsCubeShape T rank lo k Y (B.erase (B.max' hB)) := by
  have h2 := Finset.two_pow_card_eq hB
  have hl := Y.length_cubeStates B
  constructor <;> simp only [KLRWObject.length_cubeStates, Finset.card_erase_max' hB]
  · exact fun a a' h₁ h₂ => h.injOn a a' h₁ (by omega)
  · exact fun j hj => h.exists_rank j (by omega)
  · intro a j hj ha
    rw [h.obj_eq a j (by omega) ha, KLRWObject.getElem_cubeStates_of_lt hB]
  · intro a j hj ha
    rw [h.deg_eq a j (by omega) ha, KLRWObject.getElem_cubeStates_of_lt hB]
  · exact fun a h₁ h₂ => h.idem_eq a h₁ (by omega)

/-- **The second half of a cube** is the cube of the state in which the last strand of the last
block has moved to the left, one degree higher. -/
theorem pullLeft_erase_lastBlockFirst (h : IsCubeShape T rank lo k Y B) (hB : B.Nonempty) :
    IsCubeShape T rank (lo + 2 ^ (B.card - 1)) (k + 1)
      (Y.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB)))
      (B.erase (lastBlockFirst B hB)) := by
  have h2 := Finset.two_pow_card_eq hB
  have hl := Y.length_cubeStates B
  constructor <;> simp only [KLRWObject.length_cubeStates, card_erase_lastBlockFirst hB, add_assoc]
  · exact fun a a' h₁ h₂ => h.injOn a a' (by omega) (by omega)
  · exact fun j hj => h.exists_rank _ (by omega)
  · intro a j hj ha
    rw [h.obj_eq a _ (by omega) ha, KLRWObject.getElem_cubeStates_add hB]
    rfl
  · intro a j hj ha
    rw [h.deg_eq a _ (by omega) ha, KLRWObject.getElem_cubeStates_add hB, add_comm 1]
    rfl
  · exact fun a h₁ h₂ => h.idem_eq a (by omega) (by omega)

/-- The first summand of a cube has the object `Y`. -/
lemma obj_of_rank_eq (h : IsCubeShape T rank lo k Y B) (ha : rank a = lo) :
    (T.obj a).toKLRWObject = Y := by
  rw [h.obj_eq a 0 (by simp) ha, KLRWObject.getElem_cubeStates_zero]

/-- The first summand of a cube has the degree `k`. -/
lemma deg_of_rank_eq (h : IsCubeShape T rank lo k Y B) (ha : rank a = lo) : T.deg a = k := by
  rw [h.deg_eq a 0 (by simp) ha, KLRWObject.getElem_cubeStates_zero, add_zero]

/-- Exactly one summand of `T` has the rank `lo`, the first one of the cube. -/
lemma existsUnique_rank_eq (h : IsCubeShape T rank lo k Y B) : ∃! a, rank a = lo := by
  obtain ⟨a, ha⟩ := h.exists_rank 0 (by positivity)
  have hlt : lo < lo + 2 ^ B.card := Nat.lt_add_of_pos_right (by positivity)
  exact ⟨a, ha, fun a' ha' => h.injOn a a' ha.ge (ha.trans_lt hlt) (ha'.trans ha.symm)⟩

/-- All degrees of a cube are at least `k`. -/
lemma le_deg (h : IsCubeShape T rank lo k Y B) (h₁ : lo ≤ rank a)
    (h₂ : rank a < lo + 2 ^ B.card) : k ≤ T.deg a := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h₁
  rw [h.deg_eq a j (by rw [KLRWObject.length_cubeStates]; omega) hj]
  exact Nat.le_add_right _ _

/-- All degrees of a cube are at most `k + B.card`. -/
lemma deg_le (h : IsCubeShape T rank lo k Y B) (h₁ : lo ≤ rank a)
    (h₂ : rank a < lo + 2 ^ B.card) : T.deg a ≤ k + B.card := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h₁
  rw [h.deg_eq a j (by rw [KLRWObject.length_cubeStates]; omega) hj]
  exact Nat.add_le_add_left (KLRWObject.snd_le_card_of_mem_cubeStates (List.getElem_mem _)) k

/-- Only the first summand of a cube has the degree `k`. -/
theorem deg_eq_iff (h : IsCubeShape T rank lo k Y B) (h₁ : lo ≤ rank a)
    (h₂ : rank a < lo + 2 ^ B.card) : T.deg a = k ↔ rank a = lo := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h₁
  have hj' : j < (Y.cubeStates B).length := by rw [KLRWObject.length_cubeStates]; omega
  rw [h.deg_eq a j hj' hj, hj, Nat.add_eq_left, Nat.add_eq_left,
    KLRWObject.getElem_cubeStates_snd_eq_zero_iff]

/-- The projective left module of a summand of a cube with the object `Z` is `A e_Z`. -/
lemma leftIdem_eq (h : IsCubeShape T rank lo k Y B) (h₁ : lo ≤ rank a)
    (h₂ : rank a < lo + 2 ^ B.card) : leftIdem T a = idemMorph θ (T.obj a).toKLRWObject :=
  leftIdem_eq_idemMorph (h.idem_eq a h₁ h₂)

/-- The projective left module of the first summand of a cube is `A e_Y`. -/
lemma leftIdem_of_rank_eq (h : IsCubeShape T rank lo k Y B) (ha : rank a = lo) :
    leftIdem T a = idemMorph θ Y := by
  rw [h.leftIdem_eq ha.ge (ha.trans_lt (Nat.lt_add_of_pos_right (by positivity))),
    h.obj_of_rank_eq ha]

end IsCubeShape

/-! ## The leading maps of the cube -/

/-- **The leading maps of the cube.** Let the summands of `T` with ranks from `lo` on have the shape
of the cube of `(Y, B)`. The cube is an iterated cone. This says that in each of these cones the
component from the first summand of the second half to the first summand of the first half is
`pullLeftMorph`, the map of the short exact sequence of the last block. -/
inductive HasCubeMaps (T : IdempotentSumComplex (KLRWCat θ P)) (rank : T.ι → ℕ) :
    ℕ → KLRWObject P → Finset (Fin (P.numStrands - 1)) → Prop
  /-- Without glued crossings, there is no cone and no condition. -/
  | nil (lo : ℕ) (Y : KLRWObject P) : HasCubeMaps T rank lo Y ∅
  /-- Both halves have the leading maps of their cubes, and the lowest component between them is
  the map of the short exact sequence. -/
  | cone (lo : ℕ) (Y : KLRWObject P) (B : Finset (Fin (P.numStrands - 1))) (hB : B.Nonempty) :
      HasCubeMaps T rank lo Y (B.erase (B.max' hB)) →
      HasCubeMaps T rank (lo + 2 ^ (B.card - 1))
        (Y.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB)))
        (B.erase (lastBlockFirst B hB)) →
      (∀ v w, rank v = lo → rank w = lo + 2 ^ (B.card - 1) → leftComponent T w v =
        pullLeftMorph θ Y (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB))) →
      HasCubeMaps T rank lo Y B

namespace HasCubeMaps

/-- For a nonempty set of glued crossings, the leading maps are those of the two halves and the map
between them. -/
theorem iff_of_nonempty (hB : B.Nonempty) : HasCubeMaps T rank lo Y B ↔
    HasCubeMaps T rank lo Y (B.erase (B.max' hB)) ∧
    HasCubeMaps T rank (lo + 2 ^ (B.card - 1))
      (Y.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB)))
      (B.erase (lastBlockFirst B hB)) ∧
    ∀ v w, rank v = lo → rank w = lo + 2 ^ (B.card - 1) → leftComponent T w v =
      pullLeftMorph θ Y (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB)) := by
  refine ⟨fun h => ?_, fun h => .cone lo Y B hB h.1 h.2.1 h.2.2⟩
  cases h with
  | nil => exact absurd hB Finset.not_nonempty_empty
  | cone _ _ _ _ h₀ h₁ h₂ => exact ⟨h₀, h₁, h₂⟩

/-- **The leading maps depend only on the components of the cube.** Let `f` map the summands of
`T'` to summands of `T` of the same rank, such that the components of `T'` between summands of the
interval of the cube are those of `T`. If `T` has the leading maps of the cube, then so has `T'`.
If `T` and `T'` have the same summands, this applies to `f = id`. -/
theorem of_comap {T' : IdempotentSumComplex (KLRWCat θ P)} {rank' : T'.ι → ℕ} (f : T'.ι → T.ι)
    (h : HasCubeMaps T rank lo Y B) (hf : ∀ a, rank (f a) = rank' a)
    (hT : ∀ a b, rank' a ∈ Set.Ico lo (lo + 2 ^ B.card) →
      rank' b ∈ Set.Ico lo (lo + 2 ^ B.card) →
        leftComponent T' a b = leftComponent T (f a) (f b)) :
    HasCubeMaps T' rank' lo Y B := by
  induction h with
  | nil lo Y => exact .nil lo Y
  | cone lo Y B hB _ _ hc ih₀ ih₁ =>
    have h2 := Finset.two_pow_card_eq hB
    have hpos : 0 < 2 ^ (B.card - 1) := by positivity
    rw [Finset.card_erase_max'] at ih₀
    rw [card_erase_lastBlockFirst, add_assoc, ← h2] at ih₁
    simp only [Set.mem_Ico] at hT ih₀ ih₁
    refine .cone lo Y B hB (ih₀ fun a b ha hb => hT a b (by omega) (by omega))
      (ih₁ fun a b ha hb => hT a b (by omega) (by omega)) fun v w hv hw => ?_
    rw [hT w v (by omega) (by omega)]
    exact hc _ _ ((hf v).trans hv) ((hf w).trans hw)

end HasCubeMaps

end KLRW
