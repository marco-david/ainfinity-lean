/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.BindStrandExact
public import KLRW.FreeStrand.CubeExistence
public import KLRW.FreeStrand.StandardCone
public import KLRW.Minuscule.FarUnique

/-! # The explicit projective resolution of the cup modules

Let `P` have two red strands and weight zero, and let the parameters be units. This file assembles
the cubes that resolve the standard modules (`KLRW/FreeStrand/CubeExistence.lean`) into one
projective resolution of the cup modules (`KLRW/FreeStrand/StandardCone.lean`).

The summands of the resolution are explicit. For every class `i : BlockRep P` of states whose blocks
are minuscule words, they are the modules `A e_Z` in the degree `d + n`, where `n` is the number of
black strands of the last block of `i`, and `(Z, d)` is an entry of the cube of `i`
(`KLRW.KLRWObject.cubeStates`). The leading components of the differential are explicit as well:
inside a cube they are the maps `KLRW.pullLeftMorph`, and between the first summands of two cubes
they are the elements `KLRW.moveElt` of the differential of the complex of standard modules. The
other components exist, by lifting arguments, and are not computed.

## Main definitions

* `KLRW.blockRepList P`: the classes, in the order of increasing degree.
* `KLRW.cupStates P`: the list of the summands of the resolution, with their degrees.
* `KLRW.cupStart i`, `KLRW.cupFirst i`: the position of the first entry of the cube of `i` in this
  list, as a number and as a summand.
* `KLRW.IsStandardCone.projectiveResolutionOfUnique`: the resolution of one cup module, if there is
  only one class of degree zero.
* `KLRW.KLRWObject.IsFarReachable.cupModuleEquiv`: the isomorphism of the cup modules of two states
  of a far class, right multiplication by a far morphism.

## Main statements

* `KLRW.isStandardDecomposition_cupStates`: the cubes are the blocks of a decomposition.
* `KLRW.IsStandardDecomposition.isStandardCone_of_hasCubeMaps`: a complex with the shape and the
  leading components described above is a resolution of the cup modules.
* `KLRW.exists_isStandardCone_cupStates`, `KLRW.exists_projectiveResolution_cupModules`: such a
  differential exists on the summands of `KLRW.cupStates P`.
* `KLRW.card_deg_blankComplex_cupStates`: the number of summands of each degree.
* `KLRW.BlockRep.eq_of_lastBlockLength_eq_zero`: if there is a minuscule state, its class is the
  only class of degree zero.
* `KLRW.KLRWObject.IsMinuscule.exists_projectiveResolution_cupModule`: the same complex is a
  projective resolution of the cup module of every minuscule state.
-/

@[expose] public section

universe u v

namespace KLRW

open CategoryTheory KLRWObject

/-! ## Filling in several cubes -/

section Family

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ}
variable {κ : Type*} {lo k : κ → ℕ} {Y : κ → KLRWObject P}
variable {B : κ → Finset (Fin (P.numStrands - 1))}
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

include hr ht hu

/-- The components of the cubes of a finite part `s` of a family of disjoint cubes can be filled in,
one cube after the other. -/
lemma exists_forall_mem_hasCubeMaps (h : ∀ i, (Y i).IsGluedMinuscule (B i))
    (hs : ∀ i, IsCubeShape T rank (lo i) (k i) (Y i) (B i))
    (hdisj : ∀ i j, i ≠ j → lo i + 2 ^ (B i).card ≤ lo j ∨ lo j + 2 ^ (B j).card ≤ lo i)
    (h0 : ∀ a b, leftComponent T a b = 0) (s : Finset κ) :
    ∃ (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c),
      IsTriangular (withLeftComponents T c hc) rank ∧
      (∀ i ∈ s, HasCubeMaps (withLeftComponents T c hc) rank (lo i) (Y i) (B i)) ∧
      ∀ a b, (∀ i ∈ s, ¬((lo i ≤ rank a ∧ rank a < lo i + 2 ^ (B i).card) ∧
        (lo i ≤ rank b ∧ rank b < lo i + 2 ^ (B i).card))) → c a b = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hc := isLeftDifferential_leftComponent T
    exact ⟨_, hc, fun a b _ => (leftComponent_withLeftComponents hc a b).trans (h0 a b), by simp,
      fun a b _ => h0 a b⟩
  | insert i s hi ih =>
    obtain ⟨c, hc, hT, hm, hz⟩ := ih
    have hij (j) (hj : j ∈ s) := hdisj i j fun h => hi (h ▸ hj)
    obtain ⟨c', hc', hcT', hT', hm'⟩ := exists_hasCubeMaps hr ht hu (h i) hT
      ((hs i).withLeftComponents hc) fun a b hab => (leftComponent_withLeftComponents hc a b).trans
        (hz a b fun j hj => by have := hij j hj; omega)
    simp only [leftComponent_withLeftComponents] at hcT'
    refine ⟨c', .of_withLeftComponents hc hc', hT', fun j hj => ?_, fun a b hab => ?_⟩
    · obtain rfl | hj := Finset.mem_insert.1 hj
      · exact hm'
      · refine (hm j hj).withLeftComponents hc' fun a b ha hb =>
          (hcT' a b ?_).trans (leftComponent_withLeftComponents hc a b).symm
        have := hij j hj
        omega
    · exact (hcT' a b (hab i (Finset.mem_insert_self i s))).trans
        (hz a b fun j hj => hab j (Finset.mem_insert_of_mem hj))

/-- **The components of several cubes can be filled in.** Let the summands of `T` in the disjoint
intervals of a finite family have the shapes of cubes, and let all components of `T` be zero. Then
there is a triangular differential on the summands of `T` that has the leading maps of all cubes,
and no components between different cubes. -/
theorem exists_forall_hasCubeMaps [Finite κ] (h : ∀ i, (Y i).IsGluedMinuscule (B i))
    (hs : ∀ i, IsCubeShape T rank (lo i) (k i) (Y i) (B i))
    (hdisj : ∀ i j, i ≠ j → lo i + 2 ^ (B i).card ≤ lo j ∨ lo j + 2 ^ (B j).card ≤ lo i)
    (h0 : ∀ a b, leftComponent T a b = 0) :
    ∃ (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c),
      IsTriangular (withLeftComponents T c hc) rank ∧
      (∀ i, HasCubeMaps (withLeftComponents T c hc) rank (lo i) (Y i) (B i)) ∧
      ∀ i j, i ≠ j → ∀ a b, lo i ≤ rank a → rank a < lo i + 2 ^ (B i).card →
        lo j ≤ rank b → rank b < lo j + 2 ^ (B j).card → c a b = 0 := by
  have := Fintype.ofFinite κ
  obtain ⟨c, hc, hT, hm, hz⟩ := exists_forall_mem_hasCubeMaps hr ht hu h hs hdisj h0 Finset.univ
  refine ⟨c, hc, hT, fun i => hm i (Finset.mem_univ i), fun i j hij a b h₁ h₂ h₃ h₄ =>
    hz a b fun l _ hl => hij ?_⟩
  have hli : l = i := by_contra fun h => by have := hdisj l i h; omega
  have hlj : l = j := by_contra fun h => by have := hdisj l j h; omega
  exact hli.symm.trans hlj

end Family

/-! ## The list of the summands -/

section List

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-- The states of the cube of the class `i`, with their degrees raised by the degree of `i`. The
cube is the one of all crossings with a black right strand. -/
def BlockRep.cubeStates (i : BlockRep P) : List (KLRWObject P × ℕ) :=
  (i.1.cubeStates i.1.blackCrossings).map fun e => (e.1, e.2 + i.1.lastBlockLength)

@[simp] lemma BlockRep.length_cubeStates (i : BlockRep P) :
    i.cubeStates.length = 2 ^ i.1.blackCrossings.card := by
  rw [BlockRep.cubeStates, List.length_map, KLRWObject.length_cubeStates]

variable (P) in
/-- The classes of the states whose blocks are minuscule words, in the order of increasing
degree. -/
noncomputable def blockRepList : List (BlockRep P) :=
  Finset.univ.toList.mergeSort fun i j => i.1.lastBlockLength ≤ j.1.lastBlockLength

lemma blockRepList_perm : (blockRepList P).Perm Finset.univ.toList :=
  List.mergeSort_perm _ _

@[simp] lemma mem_blockRepList (i : BlockRep P) : i ∈ blockRepList P :=
  blockRepList_perm.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ i))

lemma nodup_blockRepList : (blockRepList P).Nodup :=
  blockRepList_perm.nodup_iff.2 (Finset.nodup_toList _)

lemma pairwise_blockRepList :
    (blockRepList P).Pairwise fun i j => i.1.lastBlockLength ≤ j.1.lastBlockLength := by
  refine (List.pairwise_mergeSort (fun i j l h h' => ?_) (fun i j => ?_) _).imp of_decide_eq_true
  · exact decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true h'))
  · simpa using le_total _ _

variable (P) in
/-- **The summands of the resolution of the cup modules**, with their degrees: the cubes of the
classes, in the order of increasing degree of the classes. -/
noncomputable def cupStates : List (KLRWObject P × ℕ) :=
  (blockRepList P).flatMap BlockRep.cubeStates

open Classical in
/-- The position of the class `i` in the list of all classes. -/
noncomputable def BlockRep.index (i : BlockRep P) : ℕ :=
  (blockRepList P).idxOf i

/-- The number of entries of `cupStates P` before the cube of the class `i`. -/
noncomputable def cupStart (i : BlockRep P) : ℕ :=
  (((blockRepList P).take i.index).flatMap BlockRep.cubeStates).length

lemma BlockRep.index_lt (i : BlockRep P) : i.index < (blockRepList P).length := by
  classical
  exact List.idxOf_lt_length_iff.2 (mem_blockRepList i)

lemma BlockRep.getElem_index (i : BlockRep P) : (blockRepList P)[i.index]'i.index_lt = i := by
  classical
  exact List.getElem_idxOf _

lemma BlockRep.index_getElem {m : ℕ} (hm : m < (blockRepList P).length) :
    ((blockRepList P)[m]).index = m := by
  classical
  exact nodup_blockRepList.idxOf_getElem m hm

lemma BlockRep.index_injective : Function.Injective (BlockRep.index (P := P)) := fun i j h => by
  rw [← i.getElem_index, ← j.getElem_index]
  simp only [h]

/-- The first `i.index + 1` classes are the classes before `i` and `i`. -/
lemma BlockRep.take_index_add_one (i : BlockRep P) :
    (blockRepList P).take (i.index + 1) = (blockRepList P).take i.index ++ [i] := by
  rw [← List.take_concat_get' _ _ i.index_lt, i.getElem_index]

/-- The cube of `i` ends where the entries of the first `i.index + 1` classes end. -/
lemma length_flatMap_take_index_add_one (i : BlockRep P) :
    (((blockRepList P).take (i.index + 1)).flatMap BlockRep.cubeStates).length =
      cupStart i + 2 ^ i.1.blackCrossings.card := by
  rw [i.take_index_add_one, List.flatMap_append, List.length_append, List.flatMap_singleton,
    i.length_cubeStates, cupStart]

/-- The cube of `i` is a part of the list of the summands. -/
lemma cupStates_eq (i : BlockRep P) :
    cupStates P = ((blockRepList P).take i.index).flatMap BlockRep.cubeStates ++
      (i.1.cubeStates i.1.blackCrossings).map (fun e => (e.1, e.2 + i.1.lastBlockLength)) ++
        ((blockRepList P).drop (i.index + 1)).flatMap BlockRep.cubeStates := by
  rw [cupStates]
  conv_lhs => rw [← List.take_append_drop (i.index + 1) (blockRepList P)]
  rw [i.take_index_add_one, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
    BlockRep.cubeStates]

lemma length_flatMap_take_mono : Monotone fun m =>
    (((blockRepList P).take m).flatMap BlockRep.cubeStates).length := fun _ _ h =>
  ((List.take_sublist_take_left h).flatMap BlockRep.cubeStates).length_le

/-- The cube of an earlier class ends before the cube of a later class starts. -/
lemma cupStart_add_le {i j : BlockRep P} (h : i.index < j.index) :
    cupStart i + 2 ^ i.1.blackCrossings.card ≤ cupStart j :=
  (length_flatMap_take_index_add_one i).ge.trans (length_flatMap_take_mono h)

lemma cupStart_add_le_length (i : BlockRep P) :
    cupStart i + 2 ^ i.1.blackCrossings.card ≤ (cupStates P).length := by
  have h := congrArg List.length (cupStates_eq i)
  rw [List.length_append, List.length_append, List.length_map,
    KLRWObject.length_cubeStates] at h
  rw [cupStart]
  omega

/-- A class of smaller degree has a smaller index. -/
lemma BlockRep.index_lt_index {i j : BlockRep P}
    (h : i.1.lastBlockLength < j.1.lastBlockLength) : i.index < j.index := by
  by_contra! hle
  obtain heq | hlt := hle.eq_or_lt
  · exact h.ne (congrArg (fun i => i.1.lastBlockLength) (index_injective heq)).symm
  · have := List.pairwise_iff_getElem.1 pairwise_blockRepList _ _ j.index_lt i.index_lt hlt
    rw [i.getElem_index, j.getElem_index] at this
    exact this.not_gt h

/-- Every position in the list of the summands lies in the cube of a class. -/
lemma exists_cupStart_le {m : ℕ} (hm : m < (cupStates P).length) :
    ∃ i : BlockRep P, cupStart i ≤ m ∧ m < cupStart i + 2 ^ i.1.blackCrossings.card := by
  classical
  have hex : ∃ n, m < (((blockRepList P).take n).flatMap BlockRep.cubeStates).length :=
    ⟨(blockRepList P).length, by rwa [List.take_length]⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero fun h : Nat.find hex = 0 =>
    Nat.not_lt_zero m (h ▸ Nat.find_spec hex :)
  have h₁ := not_lt.1 (Nat.find_min hex (hn ▸ n.lt_succ_self))
  have h₂ := hn ▸ Nat.find_spec hex
  have hlt : n < (blockRepList P).length := by
    by_contra! hle
    rw [List.take_of_length_le hle] at h₁
    exact (h₁.trans_lt hm).false
  have hi := BlockRep.index_getElem hlt
  refine ⟨(blockRepList P)[n], by rwa [cupStart, hi], ?_⟩
  rwa [← length_flatMap_take_index_add_one, hi]

/-- The first entry of the cube of the class `i` in the list of the summands. -/
noncomputable def cupFirst (i : BlockRep P) : Fin (cupStates P).length :=
  ⟨cupStart i, (Nat.lt_add_of_pos_right (by positivity)).trans_le (cupStart_add_le_length i)⟩

/-- The number of entries of degree `d` of the cube of the class `i`. -/
lemma BlockRep.countP_cubeStates (i : BlockRep P) (d : ℕ) :
    i.cubeStates.countP (fun e => e.2 = d) =
      if i.1.lastBlockLength ≤ d then
        i.1.blackCrossings.card.choose (d - i.1.lastBlockLength) else 0 := by
  rw [BlockRep.cubeStates, List.countP_map]
  split_ifs with h
  · rw [← KLRWObject.countP_cubeStates]
    refine List.countP_congr fun e _ => ?_
    simp only [Function.comp_apply, decide_eq_true_eq]
    omega
  · refine List.countP_eq_zero.2 fun e _ => ?_
    simp only [Function.comp_apply, decide_eq_true_eq]
    omega

/-- The number of entries of degree `d` of the list of the summands. -/
theorem countP_cupStates (d : ℕ) :
    (cupStates P).countP (fun e => e.2 = d) =
      ∑ i : BlockRep P with i.1.lastBlockLength ≤ d,
        i.1.blackCrossings.card.choose (d - i.1.lastBlockLength) := by
  rw [cupStates, List.countP_flatMap, (blockRepList_perm.map _).sum_eq, Finset.sum_map_toList,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => i.countP_cubeStates d

end List

/-! ## The decomposition into cubes -/

section Decomposition

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type v} [CommRing S] {numRed : ℕ}

section Blank

variable {P : KLRWStructure Γ numRed} (θ : KLRWParams S Γ)

/-- The number of summands of degree `d`: every class `i` of degree at most `d` contributes the
number of subsets with `d - i.1.lastBlockLength` elements of its set of crossings with a black right
strand. -/
theorem card_deg_blankComplex_cupStates (d : ℕ) :
    (Finset.univ.filter fun a => (blankComplex θ (cupStates P)).deg a = d).card =
      ∑ i : BlockRep P with i.1.lastBlockLength ≤ d,
        i.1.blackCrossings.card.choose (d - i.1.lastBlockLength) :=
  (card_deg_blankComplex θ _ d).trans (countP_cupStates d)

/-- The part of the class `i` in the list of the summands has the shape of the cube of `i`. -/
lemma isCubeShape_cupStates (i : BlockRep P) :
    IsCubeShape (blankComplex θ (cupStates P)) Fin.val (cupStart i) i.1.lastBlockLength i.1
      i.1.blackCrossings :=
  isCubeShape_blankComplex θ (cupStates_eq i)

/-- The intervals of the cubes of different classes are disjoint. -/
lemma cupStart_add_le_or {i j : BlockRep P} (h : i ≠ j) :
    cupStart i + 2 ^ i.1.blackCrossings.card ≤ cupStart j ∨
      cupStart j + 2 ^ j.1.blackCrossings.card ≤ cupStart i :=
  (lt_or_gt_of_ne (BlockRep.index_injective.ne h)).imp cupStart_add_le cupStart_add_le

/-- **The cubes are the blocks of a decomposition** of the summands of `cupStates P`. -/
theorem isStandardDecomposition_cupStates :
    IsStandardDecomposition (blankComplex θ (cupStates P)) Fin.val cupStart
      (fun i => cupStart i + 2 ^ i.1.blackCrossings.card) cupFirst where
  rank_eq _ := rfl
  lo_lt_hi _ := Nat.lt_add_of_pos_right (by positivity)
  obj_eq i := (isCubeShape_cupStates θ i).obj_of_rank_eq rfl
  idem_eq _ := rfl
  deg_eq i := (isCubeShape_cupStates θ i).deg_of_rank_eq rfl
  eq_of_deg_eq i _ h₁ h₂ h := Fin.ext (((isCubeShape_cupStates θ i).deg_eq_iff h₁ h₂).1 h)
  exists_mem a := exists_cupStart_le a.isLt
  disjoint _ _ h := cupStart_add_le_or h
  hi_le_lo _ _ h := cupStart_add_le (BlockRep.index_lt_index h)

end Blank

/-! ## The resolution of the cup modules -/

variable {P : KLRWStructure Γ 2} {θ : KLRWParams S Γ}
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

section Cone

variable {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ} {lo : BlockRep P → ℕ}

include hr ht hu in
/-- If the blocks of `Y` are minuscule words, the cube of `Y` and all crossings with a black right
strand is a resolution of the standard module of `Y`. -/
lemma KLRWObject.IsBlockMinuscule.isResolutionOn_standardIdeal {Y : KLRWObject P}
    (hY : Y.IsBlockMinuscule) (hT : IsTriangular T rank) {lo k : ℕ} {v : T.ι}
    (hs : IsCubeShape T rank lo k Y Y.blackCrossings)
    (hc : HasCubeMaps T rank lo Y Y.blackCrossings) (hv : rank v = lo) :
    IsResolutionOn T rank lo (lo + 2 ^ Y.blackCrossings.card) k
      (Submodule.comap (LinearMap.proj v) (standardIdeal θ Y)) :=
  cyclotomicIdeal_gluedBlock_blackCrossings hr ht hu hY ▸
    hc.isResolutionOn hr ht hu hT hY.isGluedMinuscule hs hv

include hr ht hu in
/-- The cube of a class `i` is a resolution of the standard module of `i`. -/
lemma BlockRep.isResolutionOn_standardIdeal (i : BlockRep P) (hT : IsTriangular T rank)
    {lo k : ℕ} {v : T.ι} (hs : IsCubeShape T rank lo k i.1 i.1.blackCrossings)
    (hc : HasCubeMaps T rank lo i.1 i.1.blackCrossings) (hv : rank v = lo) :
    IsResolutionOn T rank lo (lo + 2 ^ i.1.blackCrossings.card) k
      (Submodule.comap (LinearMap.proj v) (standardIdeal θ i.1)) :=
  i.2.2.isResolutionOn_standardIdeal hr ht hu hT hs hc hv

variable [LinearOrder V]

include hr ht hu in
/-- **Soundness.** Let the summands of `T` be divided into blocks, one for every class
`i : BlockRep P`, that have the shapes and the leading maps of the cubes of the classes. Suppose
that the differential is triangular, that there are no components between the cubes of different
classes of the same degree, and that the components between the first summands of the cubes are the
elements `moveElt θ i j`. Then `T` is an iterated cone of resolutions of the standard modules, so it
is a projective resolution of the cup modules
(`KLRW.IsStandardCone.projectiveResolution`). -/
theorem IsStandardDecomposition.isStandardCone_of_hasCubeMaps {v : BlockRep P → T.ι}
    (hD : IsStandardDecomposition T rank lo (fun i => lo i + 2 ^ i.1.blackCrossings.card) v)
    (hT : IsTriangular T rank)
    (hs : ∀ i : BlockRep P,
      IsCubeShape T rank (lo i) i.1.lastBlockLength i.1 i.1.blackCrossings)
    (hc : ∀ i : BlockRep P, HasCubeMaps T rank (lo i) i.1 i.1.blackCrossings)
    (h0 : ∀ i j, i ≠ j → i.1.lastBlockLength = j.1.lastBlockLength → ∀ a b, lo i ≤ rank a →
      rank a < lo i + 2 ^ i.1.blackCrossings.card → lo j ≤ rank b →
        rank b < lo j + 2 ^ j.1.blackCrossings.card → leftComponent T a b = 0)
    (hmove : ∀ i j, i.1.lastBlockLength = j.1.lastBlockLength + 1 →
      leftComponent T (v i) (v j) = moveElt θ i.1 j.1) :
    IsStandardCone T rank lo (fun i => lo i + 2 ^ i.1.blackCrossings.card) v :=
  ⟨hD, hT, fun i => i.isResolutionOn_standardIdeal hr ht hu hT (hs i) (hc i) (hD.rank_eq i),
    h0, hmove⟩

end Cone

variable [LinearOrder V] (hw : P.weight = 0)

include hw hr ht hu

/-- **The differential exists.** On the summands of `cupStates P` there is a differential with the
leading maps of all cubes, for which the complex is an iterated cone of the cubes along the complex
of standard modules. -/
theorem exists_isStandardCone_cupStates :
    ∃ (c : _) (hc : IsLeftDifferential (blankComplex θ (cupStates P)) c),
      IsStandardCone (withLeftComponents _ c hc) Fin.val cupStart
        (fun i => cupStart i + 2 ^ i.1.blackCrossings.card) cupFirst ∧
      ∀ i : BlockRep P,
        HasCubeMaps (withLeftComponents _ c hc) Fin.val (cupStart i) i.1 i.1.blackCrossings := by
  obtain ⟨c, hc, hT, hm, h0⟩ := exists_forall_hasCubeMaps hr ht hu
    (fun i : BlockRep P => i.2.2.isGluedMinuscule) (isCubeShape_cupStates θ)
    (fun _ _ => cupStart_add_le_or) (leftComponent_blankComplex θ)
  obtain ⟨c', hc', hcT, hC⟩ :=
    ((isStandardDecomposition_cupStates θ).withLeftComponents hc).exists_isStandardCone hw hr ht hu
      hT (fun i => i.isResolutionOn_standardIdeal hr ht hu hT
        ((isCubeShape_cupStates θ i).withLeftComponents hc) (hm i) rfl)
      fun i j hij a b h₁ h₂ h₃ h₄ =>
        (leftComponent_withLeftComponents hc a b).trans (h0 i j hij a b h₁ h₂ h₃ h₄)
  exact ⟨c', .of_withLeftComponents hc hc', hC, fun i =>
    (hm i).withLeftComponents hc' fun a b ha hb => hcT i a b ha.1 ha.2 hb.1 hb.2⟩

/-- **The explicit projective resolution of the cup modules.** Let `P` have two red strands and
weight zero, and let the parameters be units. The product of the cup modules, the submodules of
`A / A f A` generated by the classes of the idempotents `e_i` for the classes `i : BlockRep P`, has
a projective resolution with the summands `A e_Z` in the degree `d`, for the entries `(Z, d)` of
`cupStates P`. Its differential is triangular, has the leading maps of the cube of every class, and
has the components `moveElt θ i j` between the first summands of the cubes. Here `f` is the violated
idempotent. -/
theorem exists_projectiveResolution_cupModules :
    ∃ (c : _) (hc : IsLeftDifferential (blankComplex θ (cupStates P)) c)
      (R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ P)
        ((i : BlockRep P) → Submodule.span (KLRWAlg θ P)
          {(Submodule.Quotient.mk (idemMorph θ i.1) :
            KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)}))),
      IsStandardCone (withLeftComponents _ c hc) Fin.val cupStart
        (fun i => cupStart i + 2 ^ i.1.blackCrossings.card) cupFirst ∧
      (∀ i : BlockRep P,
        HasCubeMaps (withLeftComponents _ c hc) Fin.val (cupStart i) i.1 i.1.blackCrossings) ∧
      R.complex = leftChainComplex (withLeftComponents _ c hc) :=
  have ⟨c, hc, hC, hm⟩ := exists_isStandardCone_cupStates hr ht hu hw
  ⟨c, hc, hC.projectiveResolution hw hr ht hu, hC, hm, rfl⟩

end Decomposition

/-! ## One cup module -/

section Unique

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type v} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ 2}
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
variable {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ} {lo hi : BlockRep P → ℕ}
variable {v : BlockRep P → T.ι} {i₀ : BlockRep P}

/-- If `i₀` is the only class of degree zero, the augmentation is determined by its component at
`i₀`, because the cup modules of the classes of positive degree are zero. -/
lemma ker_proj_comp_cupAugmentation (h₀ : ∀ j : BlockRep P, j.1.lastBlockLength = 0 → j = i₀) :
    LinearMap.ker (LinearMap.proj i₀ ∘ₗ cupAugmentation T v hr ht hu) =
      LinearMap.ker (cupAugmentation T v hr ht hu) := by
  refine le_antisymm (fun x hx => funext fun j => ?_) (LinearMap.ker_le_ker_comp _ _)
  obtain hj | hj := Nat.eq_zero_or_pos j.1.lastBlockLength
  · obtain rfl := h₀ j hj
    exact hx
  · exact totalAugmentation_apply_eq_zero hr ht hu hj

variable [LinearOrder V] (hT : IsStandardCone T rank lo hi v) (hw : P.weight = 0)
  (h₀ : ∀ j : BlockRep P, j.1.lastBlockLength = 0 → j = i₀)

include hT hw h₀

/-- **The projective resolution of one cup module.** Suppose that `i₀` is the only class of degree
zero, that is, the only class of states whose blocks are minuscule words and whose last strand is
red. Then the complex of projective left modules of an iterated cone of resolutions of the standard
modules is a projective resolution of the cup module of `i₀`, the submodule of `A / A f A` generated
by the class of the idempotent of `i₀`. Here `f` is the violated idempotent. -/
noncomputable def IsStandardCone.projectiveResolutionOfUnique :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ i₀.1) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)})) :=
  leftProjectiveResolutionOfSurjective T (LinearMap.proj i₀ ∘ₗ cupAugmentation T v hr ht hu)
    (hT.exists_leftD_eq hw hr ht hu)
    ((Function.surjective_eval i₀).comp
      (hT.toIsStandardDecomposition.cupAugmentation_surjective hr ht hu))
    ((ker_proj_comp_cupAugmentation hr ht hu h₀).trans (hT.ker_cupAugmentation hw hr ht hu))

/-- The complex of `projectiveResolutionOfUnique` is the complex of projective left modules of
`T`. -/
@[simp] lemma IsStandardCone.projectiveResolutionOfUnique_complex :
    (hT.projectiveResolutionOfUnique hr ht hu hw h₀).complex = leftChainComplex T := rfl

end Unique

/-! ## The cup module of a minuscule state -/

section CupModule

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}
variable {X Y : KLRWObject P}

/-- Right multiplication by `farMorph θ X Y`, as a map from the cup module of `X` to the cup module
of `Y`, and back again is the identity. -/
lemma idemQuotientMap_farMorph_farMorph (h : X.IsFarReachable Y)
    (hI : ∀ x ∈ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal,
      x * farMorph θ X Y ∈ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)
    (hJ : ∀ x ∈ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal,
      x * farMorph θ Y X ∈ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal) (v) :
    idemQuotientMap (farMorph_mem_klrwHom θ Y X) hJ
      (idemQuotientMap (farMorph_mem_klrwHom θ X Y) hI v) = v := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨x, hx, rfl⟩ := (mem_span_mk_idemMorph_iff _).1 hv
  rw [idemQuotientMap_mk _ _ hx, idemQuotientMap_mk _ _
    (by rw [mul_assoc, mul_idemMorph_of_mem _ (farMorph_mem_klrwHom θ X Y)])]
  simp only [mul_assoc, farMorph_mul_farMorph_symm θ h, hx]

/-- **The cup modules of a far class are isomorphic**: for two states `X` and `Y` of one far class,
right multiplication by `farMorph θ X Y` is an isomorphism from the cup module of `X` to the cup
module of `Y`. -/
noncomputable def KLRWObject.IsFarReachable.cupModuleEquiv (h : X.IsFarReachable Y) :
    Submodule.span (KLRWAlg θ P) {(Submodule.Quotient.mk (idemMorph θ X) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)} ≃ₗ[KLRWAlg θ P]
      Submodule.span (KLRWAlg θ P) {(Submodule.Quotient.mk (idemMorph θ Y) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)} :=
  have hI (z : KLRWAlg θ P) : ∀ x ∈ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal,
      x * z ∈ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal := fun _ hx =>
    TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mem_asIdeal.1 hx))
  { idemQuotientMap (farMorph_mem_klrwHom θ X Y) (hI _) with
    invFun := idemQuotientMap (farMorph_mem_klrwHom θ Y X) (hI _)
    left_inv := idemQuotientMap_farMorph_farMorph θ h (hI _) (hI _)
    right_inv := idemQuotientMap_farMorph_farMorph θ h.symm (hI _) (hI _) }

end CupModule

section Minuscule

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type v} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ 2}
variable {X : KLRWObject P}

/-- **There is only one class of degree zero**, the class of the minuscule states: if `i` is the
class of a minuscule state `X`, every class of degree zero is `i`. So all factors of the product of
the cup modules other than the cup module of `X` are zero. -/
theorem BlockRep.eq_of_lastBlockLength_eq_zero (hX : X.IsMinuscule) {i j : BlockRep P}
    (hi : i.1.IsFarReachable X) (hj : j.1.lastBlockLength = 0) : j = i := by
  obtain ⟨ℓ, hℓ⟩ := j.1.exists_val_add_one_eq two_pos
  have hred : (j.1.strandSeq ℓ).color = .red := (StrandColor.eq_black_or_eq_red _).resolve_left
    fun hb => ((lastBlockLength_pos_iff hℓ).2 hb).ne' hj
  have hmin := j.2.2.isMinuscule_of_color_last_eq_red le_rfl hℓ hred
  exact (BlockRep.eq_of_isFarReachable (hi.trans (hX.isFarReachable hmin))).symm

variable [LinearOrder V]

/-- **The explicit projective resolution of the cup module of a minuscule state.** Let `P` have two
red strands and weight zero, let the parameters be units, and let `X` be a minuscule state. The cup
module of `X`, the submodule of `A / A f A` generated by the class of the idempotent `e_X`, has a
projective resolution with the summands `A e_Z` in the degree `d`, for the entries `(Z, d)` of
`cupStates P`. Its differential is as in `KLRW.exists_projectiveResolution_cupModules`. Here `f` is
the violated idempotent. -/
theorem KLRWObject.IsMinuscule.exists_projectiveResolution_cupModule (hX : X.IsMinuscule)
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (hw : P.weight = 0) :
    ∃ (c : _) (hc : IsLeftDifferential (blankComplex θ (cupStates P)) c)
      (R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
        {(Submodule.Quotient.mk (idemMorph θ X) :
          KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)}))),
      IsStandardCone (withLeftComponents _ c hc) Fin.val cupStart
        (fun i => cupStart i + 2 ^ i.1.blackCrossings.card) cupFirst ∧
      (∀ i : BlockRep P,
        HasCubeMaps (withLeftComponents _ c hc) Fin.val (cupStart i) i.1 i.1.blackCrossings) ∧
      R.complex = leftChainComplex (withLeftComponents _ c hc) :=
  have ⟨_, hi, _⟩ := hX.isBlockMinuscule.existsUnique_blockRep
  have ⟨c, hc, hC, hm⟩ := exists_isStandardCone_cupStates hr ht hu hw
  ⟨c, hc, (hC.projectiveResolutionOfUnique hr ht hu hw fun _ =>
    BlockRep.eq_of_lastBlockLength_eq_zero hX hi).ofIso (hi.cupModuleEquiv θ).toModuleIso,
    hC, hm, rfl⟩

end Minuscule

end KLRW
