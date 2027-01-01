/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Grading.LeastDegree
public import KLRW.MultiplicityFree.StrandOrder
public import KLRW.ZeroParams.Relations

/-! # Morphisms of degree zero if no label is repeated

If every label occurs on at most one black strand, all crossings have degrees `≥ 0`. The crossings
of degree `0` are those of orthogonal strands (`KLRW.StrandData.IsOrthogonal`), and they are
isomorphisms. So a nonzero morphism of degree `≤ 0` between two objects has degree `0`, and the
objects are isomorphic (`KLRW.KLRWAlg.nonempty_iso_of_mem_grading_of_nonpos`). In other words: there
are no nonzero morphisms of degree `≤ 0` between objects that are not isomorphic. This holds over
every commutative ring and for all parameters.

If a label is repeated this is false for the objects: the crossing of two strands with the same
label has degree `-2`.

## Main statements

* `KLRW.nonempty_iso_of_forall_isOrthogonal`: a diagram in which only orthogonal strands cross
  connects isomorphic objects.
* `KLRW.KLRWAlg.nonempty_iso_of_mem_grading_of_nonpos`: **morphisms of degree `≤ 0`**, if no label
  is repeated.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
  {P : KLRWStructure Γ numRed} {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {X Y : KLRWObject P}

/-! ## Crossings of orthogonal strands -/

omit [DecidableEq V] [Fintype V] in
/-- Orthogonal strands are not both red. -/
lemma StrandData.IsOrthogonal.not_red {a b : StrandData V numRed} (h : a.IsOrthogonal P b) :
    ¬ (a.color = .red ∧ b.color = .red) :=
  fun hr => StrandData.not_isOrthogonal_of_red hr.1 hr.2 h

/-- Orthogonal strands that cross are orthogonal after the crossing. -/
lemma isOrthogonal_afterCross {k : Fin (P.numStrands - 1)}
    (h : (X.strandSeq (adjLeft k)).IsOrthogonal P (X.strandSeq (adjRight k))) :
    ((X.afterCross k).strandSeq (adjLeft k)).IsOrthogonal P
      ((X.afterCross k).strandSeq (adjRight k)) := by
  rw [X.afterCross_strandSeq h.not_red]
  simpa using StrandData.isOrthogonal_comm.1 h

/-- Crossing two orthogonal strands twice is the identity, as a product of two crossings. -/
lemma wordMorph_cross_mul_cross_of_isOrthogonal {k : Fin (P.numStrands - 1)}
    (h : (X.strandSeq (adjLeft k)).IsOrthogonal P (X.strandSeq (adjRight k))) :
    wordMorph θ (X.afterCross k) [.cross k] * wordMorph θ X [.cross k] = idemMorph θ X := by
  have hX : strandGenSeqEnd X [.cross k] = X.afterCross k := rfl
  rw [wordMorph_mul_wordMorph θ X _ hX, List.singleton_append, wordMorph_bigon_of_isOrthogonal θ h,
    wordMorph_nil]

variable (θ X) in
/-- The crossing of two orthogonal strands is an isomorphism, for all parameters. -/
noncomputable def crossIso (k : Fin (P.numStrands - 1))
    (h : (X.strandSeq (adjLeft k)).IsOrthogonal P (X.strandSeq (adjRight k))) :
    KLRWCat.of θ X ≅ KLRWCat.of θ (X.afterCross k) where
  hom := KLRWCat.homOfOps [.cross k] rfl
  inv := KLRWCat.homOfOps [.cross k] (X.afterCross_afterCross k)
  hom_inv_id := by
    refine KLRWCat.hom_ext ?_
    exact wordMorph_cross_mul_cross_of_isOrthogonal h
  inv_hom_id := by
    refine KLRWCat.hom_ext ?_
    have h' := wordMorph_cross_mul_cross_of_isOrthogonal (θ := θ) (isOrthogonal_afterCross h)
    rwa [X.afterCross_afterCross] at h'

variable (θ) in
/-- If the inversions of a reduced word are pairs of orthogonal strands of `X`, the word starts and
ends at isomorphic objects. -/
theorem nonempty_iso_of_forall_isOrthogonal {w : List (Fin (P.numStrands - 1))}
    (hw : IsReducedWord w) (h : ∀ x ∈ inversions (wordPerm w),
      (X.strandSeq x.1).IsOrthogonal P (X.strandSeq x.2)) :
    Nonempty (KLRWCat.of θ X ≅ KLRWCat.of θ (strandGenSeqEnd X (w.map .cross))) := by
  induction w with
  | nil => exact ⟨Iso.refl _⟩
  | cons k w ih =>
    rw [wordPerm_cons, inversions_adjSwap_mul hw.2, Finset.forall_mem_insert] at h
    obtain ⟨e⟩ := ih hw.1 h.2
    have hc : X.IsCrossable w := (isCrossable_iff_of_isReducedWord hw.1).2 fun x hx =>
      (h.2 x hx).not_red
    refine ⟨e ≪≫ crossIso θ _ k ?_⟩
    rw [strandSeq_strandGenSeqEnd_map_cross hc]
    exact h.1

/-! ## Morphisms of degree zero -/

variable [DecidableRel Γ.Adj]

omit [Fintype V] in
/-- The crossing of two strands that are not black with the same label has degree `≥ 0`. -/
lemma crossDegree_nonneg {a b : StrandData V numRed}
    (hab : ∀ i, ¬ (a = .black i ∧ b = .black i)) : 0 ≤ crossDegree P a b := by
  rcases a with i | m <;> rcases b with j | m'
  · have hij : i ≠ j := fun h => hab j ⟨congrArg _ h, rfl⟩
    by_cases h : Γ.Adj i j <;> simp [crossDegree, hij, h]
  all_goals simp

omit [Fintype V] in
/-- If the crossing of two strands that are neither black with the same label nor both red has
degree `0`, the strands are orthogonal. -/
lemma StrandData.isOrthogonal_of_crossDegree_eq_zero {a b : StrandData V numRed}
    (hr : ¬ (a.color = .red ∧ b.color = .red)) (hab : ∀ i, ¬ (a = .black i ∧ b = .black i))
    (h : crossDegree P a b = 0) : a.IsOrthogonal P b := by
  rcases a with i | m <;> rcases b with j | m'
  · refine ⟨fun h => hab j ⟨congrArg _ h, rfl⟩, fun hadj => ?_⟩
    simp [crossDegree_black_black_of_adj, hadj] at h
  · simpa [StrandData.IsOrthogonal] using h
  · simpa [StrandData.IsOrthogonal] using h
  · exact (hr ⟨rfl, rfl⟩).elim

/-- If no label is repeated and the diagram of a permutation from `X` to `Y` has degree `≤ 0`, its
degree is `0`, and `X` and `Y` are isomorphic. -/
theorem nonempty_iso_of_permDegree_nonpos (hP : ∀ i, P.blackStrands i ≤ 1)
    {π : Equiv.Perm (Fin P.numStrands)} (hπ : Y.strandSeq ∘ π = X.strandSeq)
    (h : X.permDegree π ≤ 0) :
    X.permDegree π = 0 ∧ Nonempty (KLRWCat.of θ X ≅ KLRWCat.of θ Y) := by
  have hne x (hx : x ∈ inversions π) i : ¬ (X.strandSeq x.1 = .black i ∧ _ = _) := fun h =>
    (mem_inversions.1 hx).1.ne (X.strandSeq_injective hP (h.1.trans h.2.symm))
  have h0 x (hx : x ∈ inversions π) := crossDegree_nonneg (P := P) (hne x hx)
  have hd : X.permDegree π = 0 := h.antisymm (Finset.sum_nonneg h0)
  refine ⟨hd, ?_⟩
  have := nonempty_iso_of_forall_isOrthogonal θ (X := X) (isReducedWord_normalWord π) fun x hx => by
    rw [wordPerm_normalWord] at hx
    exact StrandData.isOrthogonal_of_crossDegree_eq_zero (KLRWObject.keepsRed_of_comp_eq hπ x hx)
      (hne x hx) ((Finset.sum_eq_zero_iff_of_nonneg h0).1 hd x hx)
  rwa [show strandGenSeqEnd X ((normalWord π).map .cross) = Y from permEnd_eq_of_comp_eq hπ] at this

/-- **Morphisms of degree `≤ 0`, if no label is repeated.** A nonzero homogeneous morphism of degree
`d ≤ 0` from `X` to `Y` has degree `0`, and the objects `X` and `Y` are isomorphic. -/
theorem KLRWAlg.nonempty_iso_of_mem_grading_of_nonpos (hP : ∀ i, P.blackStrands i ≤ 1) {d : ℤ}
    (hd0 : d ≤ 0) {x : KLRWAlg θ P} (hx : x ∈ klrwHom θ X Y) (hd : x ∈ grading θ P d)
    (h0 : x ≠ 0) : d = 0 ∧ Nonempty (KLRWCat.of θ X ≅ KLRWCat.of θ Y) := by
  obtain ⟨π, hπ, hle⟩ := exists_permDegree_le_of_ne_zero hx hd h0
  obtain ⟨hπ0, hiso⟩ := nonempty_iso_of_permDegree_nonpos (θ := θ) hP hπ (hle.trans hd0)
  exact ⟨hd0.antisymm (hπ0 ▸ hle), hiso⟩

/-- **There are no nonzero morphisms of degree `≤ 0` between objects that are not isomorphic**, if
no label is repeated. -/
theorem KLRWAlg.eq_zero_of_mem_grading_of_nonpos (hP : ∀ i, P.blackStrands i ≤ 1) {d : ℤ}
    (hd0 : d ≤ 0) (hXY : IsEmpty (KLRWCat.of θ X ≅ KLRWCat.of θ Y)) {x : KLRWAlg θ P}
    (hx : x ∈ klrwHom θ X Y) (hd : x ∈ grading θ P d) : x = 0 :=
  not_not.1 fun h0 =>
    not_isEmpty_iff.2 (nonempty_iso_of_mem_grading_of_nonpos hP hd0 hx hd h0).2 hXY

end KLRW
