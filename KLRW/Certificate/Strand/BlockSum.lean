/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Strand.RawChainMap

/-! # Raw certificates with blocks

A complex with blocks is given by the raw certificates of its diagonal blocks and by raw matrices
between different blocks. Every one of these matrices uses the numbers of the summands inside of its
two blocks. This file puts the parts together to one raw certificate: the summands of the blocks
follow each other, and all numbers are raised by the number of summands of the earlier blocks.

## Main definitions

* `RawCertificate.blockStart Cs k`: the number of summands before the block `k`.
* `RawCertificate.blockSum Cs maps`: the raw certificate with the diagonal blocks `Cs` and the
  matrices `maps` between the blocks.
* `mapsBetween maps k l`: the matrix from the block `k` to the block `l`.

## Main statements

* `RawCertificate.getElem?_summands_blockSum`, `RawCertificate.isNumbering_blockStart`: the
  summands.
* `RawCertificate.leftEntry_flatMap_zipIdx`, `RawCertificate.leftEntry_flatMap_maps`: the entries of
  the differential.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {S V : Type*} {n : ℕ}

/-- The matrix from the block `k` to the block `l` in a list of matrices between blocks. -/
def mapsBetween (maps : List (ℕ × ℕ × RawMatrix S V n)) (k l : ℕ) : RawMatrix S V n :=
  (maps.filter fun m => m.1 = k ∧ m.2.1 = l).flatMap (·.2.2)

/-- The matrix with the numbers of the sources raised by `M` and those of the targets by `N`. -/
def RawMatrix.shift (M N : ℕ) (x : RawMatrix S V n) : RawMatrix S V n :=
  x.map fun u => ⟨M + u.src, N + u.tgt, u.elt⟩

namespace RawCertificate

/-- The number of summands before the block `k`. -/
def blockStart (Cs : List (RawCertificate S V n)) (k : ℕ) : ℕ :=
  ((Cs.take k).map (·.summands.length)).sum

/-- **The raw certificate with given blocks.** The matrix from the block `k` to the block `l` is the
sum of the matrices `x` for all `(k, l, x)` in `maps`. -/
def blockSum (Cs : List (RawCertificate S V n)) (maps : List (ℕ × ℕ × RawMatrix S V n)) :
    RawCertificate S V n where
  summands := Cs.flatMap (·.summands)
  components := (Cs.zipIdx.flatMap fun C =>
      RawMatrix.shift (blockStart Cs C.2) (blockStart Cs C.2) C.1.components) ++
    maps.flatMap fun m => m.2.2.shift (blockStart Cs m.1) (blockStart Cs m.2.1)

/-! ## The summands -/

section Summands

variable {Cs : List (RawCertificate S V n)} {maps : List (ℕ × ℕ × RawMatrix S V n)}

@[simp] lemma blockStart_zero : blockStart Cs 0 = 0 := rfl

lemma blockStart_cons_succ (C : RawCertificate S V n) (k : ℕ) :
    blockStart (C :: Cs) (k + 1) = C.summands.length + blockStart Cs k := by
  simp [blockStart]

/-- The next block starts after the summands of the block. -/
lemma blockStart_succ {k : ℕ} (hk : k < Cs.length) :
    blockStart Cs (k + 1) = blockStart Cs k + Cs[k].summands.length := by
  simp only [blockStart, List.map_take]
  rw [List.sum_take_succ _ _ (by simpa using hk), List.getElem_map]

lemma blockStart_mono : Monotone (blockStart Cs) := fun _ _ hkl =>
  List.Sublist.sum_le_sum ((List.take_sublist_take_left hkl).map _) fun _ _ => Nat.zero_le _

/-- **The summands of the block `k`.** -/
lemma getElem?_summands_blockSum {k i : ℕ} (hk : k < Cs.length)
    (hi : i < Cs[k].summands.length) :
    (blockSum Cs maps).summands[blockStart Cs k + i]? = some Cs[k].summands[i] := by
  induction Cs generalizing k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons C Cs ih =>
    change (C.summands ++ Cs.flatMap (·.summands))[_]? = _
    cases k with
    | zero =>
      rw [blockStart_zero, Nat.zero_add]
      exact (List.getElem?_append_left hi).trans (List.getElem?_eq_getElem hi)
    | succ k =>
      rw [blockStart_cons_succ, Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact ih (Nat.lt_of_succ_lt_succ hk) hi

/-- Two summands of blocks have the same number only if they are in the same block. -/
lemma blockStart_add_inj {k l i j : ℕ} (hk : k < Cs.length) (hl : l < Cs.length)
    (hi : i < Cs[k].summands.length) (hj : j < Cs[l].summands.length) :
    blockStart Cs k + i = blockStart Cs l + j ↔ k = l ∧ i = j := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  rcases lt_trichotomy k l with hkl | rfl | hkl
  · have := (blockStart_succ hk).symm.trans_le (blockStart_mono hkl)
    omega
  · exact ⟨rfl, Nat.add_left_cancel h⟩
  · have := (blockStart_succ hl).symm.trans_le (blockStart_mono hkl)
    omega

/-- Every number of a summand is of this form. -/
lemma exists_blockStart_add_eq {a : ℕ} (ha : a < (blockSum Cs maps).summands.length) :
    ∃ (k : ℕ) (hk : k < Cs.length), ∃ i < Cs[k].summands.length, blockStart Cs k + i = a := by
  induction Cs generalizing a with
  | nil => exact absurd ha (Nat.not_lt_zero _)
  | cons C Cs ih =>
    change a < (C.summands ++ Cs.flatMap (·.summands)).length at ha
    rw [List.length_append] at ha
    by_cases h : a < C.summands.length
    · exact ⟨0, Nat.zero_lt_succ _, a, h, Nat.zero_add _⟩
    · obtain ⟨k, hk, i, hi, hik⟩ := ih (a := a - C.summands.length)
        (Nat.sub_lt_left_of_lt_add (not_lt.1 h) ha)
      exact ⟨k + 1, Nat.succ_lt_succ hk, i, hi, by rw [blockStart_cons_succ]; omega⟩

/-- **The numbering of the summands**, from a numbering of the summands of every block. -/
lemma isNumbering_blockStart {N : ℕ} (hN : Cs.length = N) {ι : Fin N → Type*}
    {e : ∀ k, ι k → ℕ} (he : ∀ k : Fin N, IsNumbering (e k) Cs[k.1].summands.length) :
    IsNumbering (fun p : Σ k, ι k => blockStart Cs p.1 + e p.1 p.2)
      (blockSum Cs maps).summands.length where
  injective := by
    rintro ⟨k, i⟩ ⟨l, j⟩ h
    obtain ⟨hkl, hij⟩ := (blockStart_add_inj _ _ ((he k).lt i) ((he l).lt j)).1 h
    obtain rfl := Fin.ext hkl
    exact congrArg (Sigma.mk k) ((he k).injective hij)
  lt p := (List.getElem?_eq_some_iff.1
    (getElem?_summands_blockSum (maps := maps) (hN ▸ p.1.2) ((he p.1).lt p.2))).1
  exists_eq a ha := by
    obtain ⟨k, hk, i, hi, hik⟩ := exists_blockStart_add_eq ha
    obtain ⟨j, rfl⟩ := (he ⟨k, hN ▸ hk⟩).exists_eq i hi
    exact ⟨⟨⟨k, hN ▸ hk⟩, j⟩, hik⟩

end Summands

/-! ## The components -/

section Components

variable [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {P : KLRWStructure Γ n} [CommRing S]
variable {θ : KLRWParams S Γ} {Cs : List (RawCertificate S V n)}
variable {maps : List (ℕ × ℕ × RawMatrix S V n)}

/-- The entries of the concatenation of a list of matrices. -/
lemma _root_.KLRW.Certificate.RawMatrix.leftEntry_flatMap {α : Type*} (l : List α)
    (f : α → RawMatrix S V n) (a b : ℕ) :
    RawMatrix.leftEntry θ P (l.flatMap f) a b = (l.map fun x => (f x).leftEntry θ P a b).sum := by
  induction l with
  | nil => exact RawMatrix.leftEntry_nil θ a b
  | cons x l ih => rw [List.flatMap_cons, RawMatrix.leftEntry_append, ih, List.map_cons,
      List.sum_cons]

/-- The entries of a matrix with shifted numbers, between the summands of two blocks. -/
lemma leftEntry_shift {x : RawMatrix S V n} {k l k' l' i j : ℕ} (hk : k < Cs.length)
    (hl : l < Cs.length) (hk' : k' < Cs.length) (hl' : l' < Cs.length)
    (hi : i < Cs[k].summands.length) (hj : j < Cs[l].summands.length)
    (hx : ∀ u ∈ x, u.src < Cs[k'].summands.length ∧ u.tgt < Cs[l'].summands.length) :
    (x.shift (blockStart Cs k') (blockStart Cs l')).leftEntry θ P (blockStart Cs k + i)
      (blockStart Cs l + j) = if k' = k ∧ l' = l then x.leftEntry θ P i j else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp only [RawMatrix.leftEntry_eq_sum, RawMatrix.shift, List.map_map, Function.comp_def,
      Nat.add_left_cancel_iff]
  · refine RawMatrix.leftEntry_eq_zero θ fun u hu hs ht => h ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    exact ⟨((blockStart_add_inj hk' hk (hx v hv).1 hi).1 hs).1,
      ((blockStart_add_inj hl' hl (hx v hv).2 hj).1 ht).1⟩

/-- The entries of the diagonal blocks. -/
lemma leftEntry_flatMap_zipIdx (hCs : ∀ C ∈ Cs, ∀ u ∈ C.components,
      u.src < C.summands.length ∧ u.tgt < C.summands.length) {k l i j : ℕ}
    (hk : k < Cs.length) (hl : l < Cs.length) (hi : i < Cs[k].summands.length)
    (hj : j < Cs[l].summands.length) :
    RawMatrix.leftEntry θ P (Cs.zipIdx.flatMap fun C =>
      RawMatrix.shift (blockStart Cs C.2) (blockStart Cs C.2) C.1.components)
        (blockStart Cs k + i) (blockStart Cs l + j) =
      if k = l then RawMatrix.leftEntry θ P Cs[k].components i j else 0 := by
  have h (C) (hC : C ∈ Cs.zipIdx) : RawMatrix.leftEntry θ P
      (RawMatrix.shift (blockStart Cs C.2) (blockStart Cs C.2) C.1.components)
        (blockStart Cs k + i) (blockStart Cs l + j) = if C.2 = k then
          if k = l then RawMatrix.leftEntry θ P C.1.components i j else 0 else 0 := by
    obtain ⟨hlt, h⟩ := List.mem_zipIdx' hC
    rw [leftEntry_shift hk hl hlt hlt hi hj (h ▸ hCs _ (h ▸ List.getElem_mem hlt))]
    split_ifs <;> simp_all
  rw [RawMatrix.leftEntry_flatMap, List.map_congr_left h, sum_map_zipIdx_ite Cs
    (fun C => if k = l then RawMatrix.leftEntry θ P C.components i j else 0),
    List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]

/-- The entries of the matrices between the blocks. -/
lemma leftEntry_flatMap_maps (hmaps : ∀ m ∈ maps, ∃ (hk : m.1 < Cs.length)
      (hl : m.2.1 < Cs.length), ∀ u ∈ m.2.2,
        u.src < Cs[m.1].summands.length ∧ u.tgt < Cs[m.2.1].summands.length) {k l i j : ℕ}
    (hk : k < Cs.length) (hl : l < Cs.length) (hi : i < Cs[k].summands.length)
    (hj : j < Cs[l].summands.length) :
    RawMatrix.leftEntry θ P (maps.flatMap fun m =>
      m.2.2.shift (blockStart Cs m.1) (blockStart Cs m.2.1))
        (blockStart Cs k + i) (blockStart Cs l + j) =
      (mapsBetween maps k l).leftEntry θ P i j := by
  induction maps with
  | nil => simp [mapsBetween]
  | cons m maps ih =>
    obtain ⟨hk', hl', hm⟩ := hmaps m List.mem_cons_self
    rw [List.flatMap_cons, RawMatrix.leftEntry_append,
      ih fun m' hm' => hmaps m' (List.mem_cons_of_mem _ hm'),
      leftEntry_shift hk hl hk' hl' hi hj hm, mapsBetween, mapsBetween, List.filter_cons]
    split_ifs <;> simp_all [RawMatrix.leftEntry_append]

end Components

end RawCertificate

end KLRW.Certificate
