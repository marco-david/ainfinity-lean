/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.LeftModule
public import KLRW.FreeStrand.GluedBlock

/-! # The cube of a set of glued crossings

Let the blocks of a set `B` of glued crossings be minuscule words of a state `Y`. If `B` is not
empty, let `k₀` be its last crossing, let `k₁` be the first crossing of the block of `k₀`, and let
`Y'` be the state in which the strand to the right of `k₀` has moved to the left strand of `k₁`.
There is a short exact sequence

`0 → A e_{Y'} / J_{B - k₁}(Y') → A e_Y / J_{B - k₀}(Y) → A e_Y / J_B(Y) → 0`,

whose first map is the right multiplication by `KLRW.pullLeftMorph`
(see `KLRW/FreeStrand/ProjectiveDimension.lean`). So a projective resolution of the last module is
the cone of a lift of this map to resolutions of the first two modules. If we unfold the recursion,
the resolution has `2 ^ B.card` summands `A e_Z`. This is the *cube* of `(Y, B)`.

This file makes `k₀` and `k₁` functions of `B`, lists the states `Z` of the cube with their degrees,
and says when a part of a complex is an iterated cone of this form.

## Main definitions

* `KLRW.lastBlockFirst B hB`: the first crossing `k₁` of the last block. The last crossing `k₀` is
  `B.max' hB`.
* `KLRW.KLRWObject.cubeStates Y B`: the list of the states of the cube with their degrees.
* `KLRW.IsCubeShape T rank lo k Y B`: the summands of the complex `T` with a rank from `lo` on are
  the summands of the cube, with degrees shifted by `k`.
* `KLRW.HasCubeMaps T rank lo Y B`: the lowest component of each cone of the cube is the map
  `KLRW.pullLeftMorph` of the short exact sequence.

## Main statements

* `KLRW.KLRWObject.IsGluedMinuscule.lastBlock`: the data of a step of the induction, for the
  crossings `lastBlockFirst B hB` and `B.max' hB`.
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

/-! ## The first crossing of the last block -/

section LastBlockFirst

variable {n : ℕ} {B : Finset (Fin (n - 1))}

/-- The first crossing of the last block of a nonempty set `B` of glued crossings: the least
crossing `k` such that all crossings from `k` to the last crossing of `B` are glued. -/
def lastBlockFirst (B : Finset (Fin (n - 1))) (hB : B.Nonempty) : Fin (n - 1) :=
  (Finset.univ.filter fun k => ∀ l, k ≤ l → l ≤ B.max' hB → l ∈ B).min'
    ⟨B.max' hB, Finset.mem_filter.2
      ⟨Finset.mem_univ _, fun _ h h' => h'.antisymm h ▸ B.max'_mem hB⟩⟩

/-- All crossings of the last block are glued. -/
lemma mem_of_lastBlockFirst_le (hB : B.Nonempty) {l : Fin (n - 1)} (h : lastBlockFirst B hB ≤ l)
    (h' : l ≤ B.max' hB) : l ∈ B := by
  have hmem := Finset.min'_mem (Finset.univ.filter fun k => ∀ l, k ≤ l → l ≤ B.max' hB → l ∈ B)
  exact (Finset.mem_filter.1 (hmem _)).2 l h h'

/-- The first crossing of the last block is the least one from which on all crossings are glued. -/
lemma lastBlockFirst_le (hB : B.Nonempty) {k : Fin (n - 1)}
    (h : ∀ l, k ≤ l → l ≤ B.max' hB → l ∈ B) : lastBlockFirst B hB ≤ k :=
  Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

/-- The first crossing of the last block is not after its last crossing. -/
lemma lastBlockFirst_le_max' (hB : B.Nonempty) : lastBlockFirst B hB ≤ B.max' hB :=
  lastBlockFirst_le hB fun _ h h' => h'.antisymm h ▸ B.max'_mem hB

/-- The first crossing of the last block is glued. -/
lemma lastBlockFirst_mem (hB : B.Nonempty) : lastBlockFirst B hB ∈ B :=
  mem_of_lastBlockFirst_le hB le_rfl (lastBlockFirst_le_max' hB)

/-- From the first crossing of the last block on, the glued crossings are those up to the last
one. -/
lemma mem_iff_le_max' (hB : B.Nonempty) {k : Fin (n - 1)} (h : lastBlockFirst B hB ≤ k) :
    k ∈ B ↔ k ≤ B.max' hB :=
  ⟨B.le_max' k, mem_of_lastBlockFirst_le hB h⟩

/-- A crossing `k` of the last block is its first crossing if the crossing before `k` is not
glued. -/
lemma lastBlockFirst_eq (hB : B.Nonempty) {k : Fin (n - 1)}
    (h : ∀ l, k ≤ l → l ≤ B.max' hB → l ∈ B) (hle : k ≤ B.max' hB)
    (hk : ∀ l ∈ B, adjRight l ≠ adjLeft k) : lastBlockFirst B hB = k := by
  refine (lastBlockFirst_le hB h).antisymm (le_of_not_gt fun hlt => ?_)
  rw [Fin.lt_def] at hlt
  rw [Fin.le_def] at hle
  refine hk ⟨k.val - 1, by omega⟩ (mem_of_lastBlockFirst_le hB (Fin.le_def.2 ?_)
    (Fin.le_def.2 ?_)) (Fin.ext ?_)
  · exact Nat.le_sub_one_of_lt hlt
  · exact (Nat.sub_le _ _).trans hle
  · simp only [val_adjRight, val_adjLeft]
    omega

end LastBlockFirst

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {P : KLRWStructure Γ numRed}

namespace KLRWObject

variable {Y : KLRWObject P} {B : Finset (Fin (P.numStrands - 1))}

namespace IsGluedMinuscule

variable [DecidableRel Γ.Adj]

/-- The last block starts with a red strand. -/
lemma color_adjLeft_lastBlockFirst (h : Y.IsGluedMinuscule B) (hB : B.Nonempty) :
    (Y.strandSeq (adjLeft (lastBlockFirst B hB))).color = .red := by
  obtain ⟨k₁, -, hle, hred, hl⟩ := h.exists_first (B.max'_mem hB)
  rwa [lastBlockFirst_eq hB hl hle (h.adjRight_ne_of_color_eq_red hred)]

/-- Cutting the last glued crossing keeps the blocks minuscule words. -/
theorem erase_max' (h : Y.IsGluedMinuscule B) (hB : B.Nonempty) :
    Y.IsGluedMinuscule (B.erase (B.max' hB)) :=
  h.erase_last (lastBlockFirst_le_max' hB) fun _ => mem_iff_le_max' hB

/-- If the last strand of the last block moves to the first position of this block, and this
position is split off, the blocks stay minuscule words. -/
theorem pullLeft_erase_lastBlockFirst (h : Y.IsGluedMinuscule B) (hB : B.Nonempty) :
    (Y.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB))).IsGluedMinuscule
      (B.erase (lastBlockFirst B hB)) :=
  h.pullLeft_erase_first (lastBlockFirst_le_max' hB) (fun _ => mem_iff_le_max' hB)
    (h.color_adjLeft_lastBlockFirst hB)

/-- **The data of a step of the induction, for explicit crossings.** This is
`KLRW.KLRWObject.IsGluedMinuscule.exists_lastBlock` with `k₁ = lastBlockFirst B hB` and
`k₀ = B.max' hB`. The last block goes from the left strand `ρ` of `k₁` to the right strand `q` of
`k₀`. The other conclusions are `lastBlockFirst_mem`, `Finset.max'_mem`, `erase_max'` and
`pullLeft_erase_lastBlockFirst`. -/
theorem lastBlock (h : Y.IsGluedMinuscule B) (hB : B.Nonempty) {ρ q : Fin P.numStrands}
    (hρ : ρ = adjLeft (lastBlockFirst B hB)) (hq : q = adjRight (B.max' hB)) : ρ < q ∧
      (∀ p, gluedBlock B p = gluedBlock B q ↔ ρ ≤ p ∧ p ≤ q) ∧
      (∀ p p', gluedBlock (B.erase (B.max' hB)) p = gluedBlock (B.erase (B.max' hB)) p' ↔
        gluedBlock B p = gluedBlock B p' ∧ (p = q ↔ p' = q)) ∧
      (∀ p p', gluedBlock (B.erase (lastBlockFirst B hB)) p =
          gluedBlock (B.erase (lastBlockFirst B hB)) p' ↔
        gluedBlock B p = gluedBlock B p' ∧ (p = ρ ↔ p' = ρ)) ∧
      (Y.strandSeq ρ).color = .red ∧
      (∀ p, ρ < p → p ≤ q → (Y.strandSeq p).color = .black) ∧
      Y.IsMinusculeBetween ρ q := by
  subst hρ hq
  have hk := lastBlockFirst_le_max' hB
  have hB' := fun k => mem_iff_le_max' hB (k := k)
  have hred := h.color_adjLeft_lastBlockFirst hB
  have h₁ := h.adjRight_ne_of_color_eq_red hred
  have hblack {p} := h.exists_black_of_mem_last (p := p) hB'
  refine ⟨Nat.lt_succ_of_le hk, gluedBlock_eq_adjRight_iff hk hB' h₁,
    gluedBlock_erase_last_eq_iff hk hB' h₁, gluedBlock_erase_first_eq_iff hk hB' h₁, hred,
    fun p hp hp' => ?_, hred, fun p hp hp' => hblack hp hp'.le⟩
  obtain ⟨i, hi, -⟩ := hblack hp hp'
  rw [hi]
  rfl

end IsGluedMinuscule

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

/-- Without the last glued crossing, there is one glued crossing less. -/
lemma card_erase_max' {n : ℕ} {B : Finset (Fin (n - 1))} (hB : B.Nonempty) :
    (B.erase (B.max' hB)).card = B.card - 1 :=
  Finset.card_erase_of_mem (B.max'_mem hB)

/-- Without the first crossing of the last block, there is one glued crossing less. -/
lemma card_erase_lastBlockFirst {n : ℕ} {B : Finset (Fin (n - 1))} (hB : B.Nonempty) :
    (B.erase (lastBlockFirst B hB)).card = B.card - 1 :=
  Finset.card_erase_of_mem (lastBlockFirst_mem hB)

/-- The number `2 ^ B.card` of states of a cube is the sum of the numbers of states of its two
halves. -/
lemma two_pow_card_eq {n : ℕ} {B : Finset (Fin (n - 1))} (hB : B.Nonempty) :
    2 ^ B.card = 2 ^ (B.card - 1) + 2 ^ (B.card - 1) := by
  rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hB.card_pos]

namespace KLRWObject

variable {Y : KLRWObject P} {B : Finset (Fin (P.numStrands - 1))}

/-- The cube of `(Y, B)` has `2 ^ B.card` states. -/
@[simp] theorem length_cubeStates (Y : KLRWObject P) (B : Finset (Fin (P.numStrands - 1))) :
    (Y.cubeStates B).length = 2 ^ B.card := by
  induction Y, B using cubeStates.induct with
  | case1 Y B hB ih₀ ih₁ =>
    rw [cubeStates_of_nonempty Y hB, List.length_append, List.length_map, ih₀, ih₁,
      card_erase_max', card_erase_lastBlockFirst, two_pow_card_eq hB]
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
    rw [length_cubeStates, card_erase_max']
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
        rwa [length_cubeStates, card_erase_max']
      exact ih₀ hj' (by rwa [getElem_cubeStates_of_lt hB hj hj'] at h)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
      have := two_pow_card_eq hB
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
    · exact (ih₀ he).trans (by rw [card_erase_max']; omega)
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
    rw [cubeStates_of_nonempty Y hB, List.countP_append, List.countP_map, ih₀, card_erase_max', hn]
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
  have h2 := two_pow_card_eq hB
  have hl := Y.length_cubeStates B
  constructor <;> simp only [KLRWObject.length_cubeStates, card_erase_max' hB]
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
  have h2 := two_pow_card_eq hB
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
    (h₂ : rank a < lo + 2 ^ B.card) : leftIdem T a = idemMorph θ (T.obj a).toKLRWObject := by
  rw [leftIdem, h.idem_eq a h₁ h₂, KLRWCat.id_val, KLRWAlg.flip_idemMorph, MulOpposite.unop_op]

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
    have h2 := two_pow_card_eq hB
    have hpos : 0 < 2 ^ (B.card - 1) := by positivity
    rw [card_erase_max'] at ih₀
    rw [card_erase_lastBlockFirst, add_assoc, ← h2] at ih₁
    simp only [Set.mem_Ico] at hT ih₀ ih₁
    refine .cone lo Y B hB (ih₀ fun a b ha hb => hT a b (by omega) (by omega))
      (ih₁ fun a b ha hb => hT a b (by omega) (by omega)) fun v w hv hw => ?_
    rw [hT w v (by omega) (by omega)]
    exact hc _ _ ((hf v).trans hv) ((hf w).trans hw)

end HasCubeMaps

end KLRW
