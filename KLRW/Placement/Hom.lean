/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.WordSpan
public import KLRW.ForMathlib.NonUnitalAlgHom
public import KLRW.Placement.Basic

/-! # The placing map of KLRW algebras

Let `κ` be a placement of the strands of `P` in a window of the strands of `P'`
(`KLRW/Placement/Basic.lean`). Putting a diagram of `P` into the window, next to the fixed strands,
is a homomorphism of algebras `κ.hom θ` from the KLRW algebra of `P` to the one of `P'`. It maps the
diagram of a word at a state `X` to the diagram of the placed word at the state `κ.obj X`. It does
not preserve the unit: `1` is mapped to the sum of the idempotents of the states `κ.obj X`.

The graph, the ring and the parameters are arbitrary. In particular no parameter has to be a unit.

## Main definitions

* `KLRW.Placement.hom`: the placing map, a homomorphism of `S`-algebras without unit.

## Main statements

* `KLRW.Placement.hom_wordMorph`: the image of the diagram of a word.
* `KLRW.Placement.existsUnique_hom`: this property characterizes the placing map.
* `KLRW.Placement.hom_one`: the image of `1`.
* `KLRW.Placement.hom_mem_klrwHom`: morphisms from `X` to `Y` are mapped to morphisms from `κ.obj X`
  to `κ.obj Y`.
* `KLRW.Placement.comp_hom`: the placing map of a window inside a window.
* `KLRW.KLRWAlg.linearMap_ext`, `KLRW.KLRWAlg.nonUnitalAlgHom_ext`: maps are equal if they agree on
  the diagrams of words.

## Implementation notes

The generators of `P` are mapped to the placed generators by a unital homomorphism `F` from the free
algebra (`Placement.freeHom`). It respects all defining relations but one: each relation is an
equation of words at a state `M` (`KLRW/Straightening/WordRelations.lean`), and its image is the
same relation at the state `κ.obj M`. The exception is the relation that the idempotents add up to
`1`. So `F` is multiplied by the idempotent `c = ∑ X, e_{κ.obj X}` (`AlgHom.mulIdempotent`), which
commutes with the image of `F`.
-/

@[expose] public section

namespace KLRW

open FreeAlgebra (ι)

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {n n' n'' : ℕ}
variable {P : KLRWStructure Γ n} {P' : KLRWStructure Γ n'} {P'' : KLRWStructure Γ n''}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}

/-! ## Maps that agree on words -/

/-- To prove a property of all elements of the KLRW algebra that is compatible with linear
combinations, it suffices to prove it for the diagrams of words. -/
@[elab_as_elim]
lemma KLRWAlg.induction_wordMorph {p : KLRWAlg θ P → Prop} (word : ∀ X ops, p (wordMorph θ X ops))
    (zero : p 0) (add : ∀ x y, p x → p y → p (x + y)) (smul : ∀ (c : S) x, p x → p (c • x))
    (a : KLRWAlg θ P) : p a := by
  have ha := (span_wordMorph_eq_top θ).ge (Submodule.mem_top (x := a))
  refine Submodule.span_induction ?_ zero (fun x y _ _ => add x y) (fun c x _ => smul c x) ha
  rintro _ ⟨X, ops, rfl⟩
  exact word X ops

/-- Two linear maps on the KLRW algebra are equal if they agree on the diagrams of words. -/
lemma KLRWAlg.linearMap_ext {M : Type*} [AddCommMonoid M] [Module S M] {f g : KLRWAlg θ P →ₗ[S] M}
    (h : ∀ X ops, f (wordMorph θ X ops) = g (wordMorph θ X ops)) : f = g := by
  refine LinearMap.ext_on (span_wordMorph_eq_top θ) ?_
  rintro _ ⟨X, ops, rfl⟩
  exact h X ops

/-- Two homomorphisms on the KLRW algebra, which need not preserve the unit, are equal if they agree
on the diagrams of words. -/
lemma KLRWAlg.nonUnitalAlgHom_ext {A : Type*} [NonUnitalSemiring A] [Module S A]
    {f g : KLRWAlg θ P →ₙₐ[S] A}
    (h : ∀ X ops, f (wordMorph θ X ops) = g (wordMorph θ X ops)) : f = g :=
  DFunLike.ext _ _ (LinearMap.congr_fun
    (KLRWAlg.linearMap_ext (f := (f : KLRWAlg θ P →ₗ[S] A)) (g := (g : KLRWAlg θ P →ₗ[S] A)) h))

namespace Placement

variable (κ : Placement P P') (θ)

/-! ## The homomorphism on the free algebra -/

/-- The homomorphism from the free algebra of `P` to the KLRW algebra of `P'` that maps a generator
to the placed generator. It preserves the unit, so it does not respect the relation that the
idempotents add up to `1`; see `KLRW.Placement.hom`. -/
noncomputable def freeHom : KLRWFreeAlg S P →ₐ[S] KLRWAlg θ P' :=
  FreeAlgebra.lift S fun g => wordMorph θ (κ.obj g.domain) [κ.op g.op]

@[simp] lemma freeHom_ι (g : StrandGenerator P) :
    κ.freeHom θ (ι S g) = wordMorph θ (κ.obj g.domain) [κ.op g.op] :=
  FreeAlgebra.lift_ι_apply _ _

/-- The word `ops` from `M` is mapped to the placed word. -/
@[simp] lemma freeHom_strandGenSeq (M : KLRWObject P) (ops : List (StrandGenOp P)) :
    κ.freeHom θ (strandGenSeq S M ops) = wordMorph θ (κ.obj M) (ops.map κ.op) := by
  induction ops with
  | nil => exact (freeHom_ι θ κ _).trans (wordMorph_idem _)
  | cons a ops ih =>
    rw [strandGenSeq_cons, map_mul, ih, freeHom_ι, List.map_cons,
      wordMorph_cons θ _ (κ.op a) (ops.map κ.op), obj_strandGenSeqEnd]

/-- The sum of the idempotents of the placed states, the image of `1` under the placing map. -/
noncomputable def idem : KLRWAlg θ P' := ∑ X, idemMorph θ (κ.obj X)

lemma isIdempotentElem_idem : IsIdempotentElem (κ.idem θ) :=
  (completeOrthogonalIdempotents_idemMorph.toOrthogonalIdempotents.embedding
    ⟨κ.obj, κ.obj_injective⟩).isIdempotentElem_sum

/-- The sum of the idempotents of the placed states absorbs morphisms to a placed state. -/
lemma idem_mul_of_mem {X : KLRWObject P} {Y : KLRWObject P'} {a : KLRWAlg θ P'}
    (ha : a ∈ klrwHom θ Y (κ.obj X)) : κ.idem θ * a = a := by
  rw [idem, Finset.sum_mul, Fintype.sum_eq_single X, idemMorph_mul_of_mem a ha]
  exact fun X' h => mul_eq_zero_of_mem_klrwHom_of_ne idemMorph_mem_klrwHom ha
    (κ.obj_injective.ne h)

/-- The sum of the idempotents of the placed states absorbs morphisms from a placed state. -/
lemma mul_idem_of_mem {X : KLRWObject P} {Y : KLRWObject P'} {a : KLRWAlg θ P'}
    (ha : a ∈ klrwHom θ (κ.obj X) Y) : a * κ.idem θ = a := by
  rw [idem, Finset.mul_sum, Fintype.sum_eq_single X, mul_idemMorph_of_mem a ha]
  exact fun X' h => mul_eq_zero_of_mem_klrwHom_of_ne ha idemMorph_mem_klrwHom
    (κ.obj_injective.ne h).symm

/-- A placed word is a morphism between placed states. -/
lemma wordMorph_map_op_mem_klrwHom (X : KLRWObject P) (ops : List (StrandGenOp P)) :
    wordMorph θ (κ.obj X) (ops.map κ.op) ∈
      klrwHom θ (κ.obj X) (κ.obj (strandGenSeqEnd X ops)) := by
  rw [obj_strandGenSeqEnd]
  exact wordMorph_mem_klrwHom θ _ _

lemma commute_idem_freeHom (x : KLRWFreeAlg S P) : Commute (κ.idem θ) (κ.freeHom θ x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Algebra.commute_algebraMap_right r _
  | grade1 g =>
    have hg := κ.wordMorph_map_op_mem_klrwHom θ g.domain [g.op]
    rw [freeHom_ι]
    exact (κ.idem_mul_of_mem θ hg).trans (κ.mul_idem_of_mem θ hg).symm
  | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy
  | add x y hx hy => rw [map_add]; exact hx.add_right hy

/-! ## The relations -/

variable {x y : KLRWFreeAlg S P}

/-- The placed generators of a composition with mismatched states have mismatched states. -/
lemma freeHom_bad_comp {f g : StrandGenerator P} (h : f.codomain ≠ g.domain) :
    κ.freeHom θ (ι S g * ι S f) = 0 := by
  rw [map_mul, freeHom_ι, freeHom_ι]
  refine wordMorph_mul_wordMorph_of_ne θ _ _ ?_
  exact (κ.obj_apply f.domain f.op).symm.trans_ne (κ.obj_injective.ne h)

lemma freeHom_idem_left {M : KLRWObject P} {f : StrandGenerator P} (h : f.codomain = M) :
    κ.freeHom θ (ι S (StrandGenerator.mk M .idem) * ι S f) = κ.freeHom θ (ι S f) := by
  rw [map_mul, freeHom_ι, freeHom_ι, ← h]
  exact (congrArg (· * _) (wordMorph_idem _)).trans
    (idemMorph_mul_of_mem _ (κ.wordMorph_map_op_mem_klrwHom θ f.domain [f.op]))

lemma freeHom_idem_right {M : KLRWObject P} {f : StrandGenerator P} (h : f.domain = M) :
    κ.freeHom θ (ι S f * ι S (StrandGenerator.mk M .idem)) = κ.freeHom θ (ι S f) := by
  rw [map_mul, freeHom_ι, freeHom_ι, ← h]
  exact (congrArg (_ * ·) (wordMorph_idem _)).trans (wordMorph_mul_idemMorph θ _ _)

/-- The idempotents are mapped to the idempotents of the placed states, which add up to an
idempotent, but not to `1`. -/
lemma freeHom_sum_idem :
    κ.freeHom θ (∑ M : KLRWObject P, ι S (StrandGenerator.mk M .idem)) = κ.idem θ := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun M _ => (freeHom_ι θ κ _).trans (wordMorph_idem _)

/-- A relation between two words is respected if it holds for the placed words. -/
lemma idem_mul_freeHom_eq {M : KLRWObject P} {ops ops' : List (StrandGenOp P)}
    (h : wordMorph θ (κ.obj M) (ops.map κ.op) = wordMorph θ (κ.obj M) (ops'.map κ.op)) :
    κ.idem θ * κ.freeHom θ (strandGenSeq S M ops) =
      κ.idem θ * κ.freeHom θ (strandGenSeq S M ops') := by
  rw [freeHom_strandGenSeq, h, freeHom_strandGenSeq]

/-- A relation between a word and zero is respected if it holds for the placed word. -/
lemma idem_mul_freeHom_eq_zero {M : KLRWObject P} {ops : List (StrandGenOp P)}
    (h : wordMorph θ (κ.obj M) (ops.map κ.op) = 0) :
    κ.idem θ * κ.freeHom θ (strandGenSeq S M ops) = κ.idem θ * κ.freeHom θ 0 := by
  rw [freeHom_strandGenSeq, h, map_zero]

/-- The relations without parameters are respected, after multiplication by the idempotent of the
placed states. This factor is needed for the sum of the idempotents only. -/
theorem idem_mul_freeHom_eq_of_implicitConRel (h : KLRWImplicitConRel x y) :
    κ.idem θ * κ.freeHom θ x = κ.idem θ * κ.freeHom θ y := by
  cases h with
  | id_sum => rw [freeHom_sum_idem, map_one, mul_one, (κ.isIdempotentElem_idem θ).eq]
  | bad_comp f g h => rw [κ.freeHom_bad_comp θ h, map_zero]
  | idem_left M f h => rw [κ.freeHom_idem_left θ h]
  | idem_right M f h => rw [κ.freeHom_idem_right θ h]
  | dot_on_red M p h =>
    exact κ.idem_mul_freeHom_eq_zero θ
      (wordMorph_dot_on_red θ (by rwa [strandSeq_obj_pos, StrandData.color_mapRed]))
  | cross_two_red M k h =>
    exact κ.idem_mul_freeHom_eq_zero θ (wordMorph_cross_two_red θ (bothRed_crossing_iff.2 h))
  | cross_cross_comm M k l h =>
    exact κ.idem_mul_freeHom_eq θ (wordMorph_cross_cross_comm θ (by simpa [add_assoc] using h))
  | dot_dot_comm M p q =>
    exact κ.idem_mul_freeHom_eq θ (wordMorph_dot_dot_comm θ _ _ _)
  | cross_dot_far_comm M k p h₁ h₂ =>
    exact κ.idem_mul_freeHom_eq θ
      (wordMorph_cross_dot_far_comm θ (κ.pos_injective.ne h₁) (κ.pos_injective.ne h₂))
  | dot_slide_left M k h =>
    exact κ.idem_mul_freeHom_eq θ
      (wordMorph_dot_slide_left θ fun i hi => h i (sameBlack_crossing_iff.1 hi))
  | dot_slide_right M k h =>
    exact κ.idem_mul_freeHom_eq θ
      (wordMorph_dot_slide_right θ fun i hi => h i (sameBlack_crossing_iff.1 hi))
  | bigon_far M k i j h hij hadj =>
    exact κ.idem_mul_freeHom_eq θ (wordMorph_bigon_far θ (atCross_crossing h) hij hadj)
  | braid M k h =>
    exact κ.idem_mul_freeHom_eq θ (wordMorph_braid θ (mt braidHasCorrection_braid_iff.1 h)).symm

/-- The relations with parameters are respected. The labels of the red strands enter their
coefficients, so here it matters that the window has the labels of `P`. -/
theorem freeHom_eq_of_explicitConRel (h : KLRWExplicitConRel θ x y) :
    κ.freeHom θ x = κ.freeHom θ y := by
  cases h with
  | bigon_same M k i h =>
    rw [freeHom_strandGenSeq, map_zero]
    exact wordMorph_bigon_same θ (sameBlack_crossing_iff.2 h)
  | bigon_adjacent M k i j hij h =>
    simp only [map_add, map_smul, freeHom_strandGenSeq]
    exact wordMorph_bigon_adjacent θ hij (atCross_crossing h)
  | bigon_red_left M k m i h =>
    simp only [map_smul, dotPow, freeHom_strandGenSeq, List.map_replicate, ← κ.redStrands_redMap]
    exact wordMorph_bigon_red_left θ (atCross_crossing h)
  | bigon_red_right M k m i h =>
    simp only [map_smul, dotPow, freeHom_strandGenSeq, List.map_replicate, ← κ.redStrands_redMap]
    exact wordMorph_bigon_red_right θ (atCross_crossing h)
  | braid_adjacent M k i j h =>
    simp only [map_sub, map_smul, freeHom_strandGenSeq]
    exact sub_eq_iff_eq_add'.2 (wordMorph_braid_adjacent' θ ⟨h.1, atBraid_braid h.2⟩)
  | braid_red M k m i h =>
    simp only [map_sub, map_smul, map_sum, dotMonomial, freeHom_strandGenSeq, List.map_append,
      List.map_replicate, ← κ.redStrands_redMap]
    exact sub_eq_iff_eq_add'.2 (wordMorph_braid_red' θ (atBraid_braid h))
  | dot_cross_left M k i h =>
    simp only [map_sub, map_smul, freeHom_strandGenSeq]
    exact sub_eq_iff_eq_add'.2 (wordMorph_dot_cross_left θ (sameBlack_crossing_iff.2 h))
  | dot_cross_right M k i h =>
    simp only [map_sub, map_smul, freeHom_strandGenSeq]
    exact sub_eq_iff_eq_add'.2 (sub_eq_iff_eq_add.1
      (wordMorph_dot_cross_right θ (sameBlack_crossing_iff.2 h)).symm)

/-- The KLRW relations are respected, after multiplication by the idempotent of the placed
states. -/
theorem idem_mul_freeHom_eq_of_klrwRel (h : klrwRel θ P x y) :
    κ.idem θ * κ.freeHom θ x = κ.idem θ * κ.freeHom θ y := by
  let F := (κ.freeHom θ).mulIdempotent (κ.idem θ) (κ.isIdempotentElem_idem θ)
    (κ.commute_idem_freeHom θ)
  have hF : klrwRel θ P ≤ RingCon.comap ⊥ F := RingCon.ringConGen_le.2 fun _ _ h =>
    h.elim (κ.idem_mul_freeHom_eq_of_implicitConRel θ)
      fun h => congrArg (κ.idem θ * ·) (κ.freeHom_eq_of_explicitConRel θ h)
  exact hF h

/-! ## The placing map -/

/-- **The placing map**: the homomorphism of algebras that puts a diagram of `P` into the window,
next to the fixed strands. It does not preserve the unit (`KLRW.Placement.hom_one`). -/
noncomputable def hom : KLRWAlg θ P →ₙₐ[S] KLRWAlg θ P' :=
  (klrwRel θ P).liftNonUnital ((κ.freeHom θ).mulIdempotent (κ.idem θ) (κ.isIdempotentElem_idem θ)
    (κ.commute_idem_freeHom θ)) fun _ _ => κ.idem_mul_freeHom_eq_of_klrwRel θ

lemma hom_mk' (x : KLRWFreeAlg S P) :
    κ.hom θ ((klrwRel θ P).mk' x) = κ.idem θ * κ.freeHom θ x := rfl

/-- **The placing map maps the diagram of a word at `X` to the diagram of the placed word at the
placed state.** -/
@[simp] theorem hom_wordMorph (X : KLRWObject P) (ops : List (StrandGenOp P)) :
    κ.hom θ (wordMorph θ X ops) = wordMorph θ (κ.obj X) (ops.map κ.op) := by
  rw [wordMorph, hom_mk', freeHom_strandGenSeq]
  exact κ.idem_mul_of_mem θ (κ.wordMorph_map_op_mem_klrwHom θ X ops)

/-- **The placing map is characterized by its values on the diagrams of words.** -/
theorem existsUnique_hom : ∃! φ : KLRWAlg θ P →ₙₐ[S] KLRWAlg θ P',
    ∀ X ops, φ (wordMorph θ X ops) = wordMorph θ (κ.obj X) (ops.map κ.op) :=
  ⟨κ.hom θ, κ.hom_wordMorph θ, fun _ h =>
    KLRWAlg.nonUnitalAlgHom_ext fun X ops => (h X ops).trans (κ.hom_wordMorph θ X ops).symm⟩

@[simp] lemma hom_idemMorph (X : KLRWObject P) :
    κ.hom θ (idemMorph θ X) = idemMorph θ (κ.obj X) := κ.hom_wordMorph θ X []

/-- The unit is mapped to the sum of the idempotents of the placed states. -/
@[simp] lemma hom_one : κ.hom θ 1 = κ.idem θ := by
  rw [← completeOrthogonalIdempotents_idemMorph.complete, map_sum]
  exact Finset.sum_congr rfl fun X _ => κ.hom_idemMorph θ X

variable {θ} in
/-- A morphism from `X` to `Y` is mapped to a morphism from `κ.obj X` to `κ.obj Y`. -/
lemma hom_mem_klrwHom {X Y : KLRWObject P} {a : KLRWAlg θ P} (ha : a ∈ klrwHom θ X Y) :
    κ.hom θ a ∈ klrwHom θ (κ.obj X) (κ.obj Y) := by
  rw [mem_klrwHom_iff] at ha ⊢
  rw [← hom_idemMorph, ← hom_idemMorph, ← map_mul, ← map_mul, ha]

/-- The placing map of a window inside a window is the composition of the placing maps. -/
lemma comp_hom (κ' : Placement P' P'') (a : KLRWAlg θ P) :
    (κ'.comp κ).hom θ a = κ'.hom θ (κ.hom θ a) := by
  refine DFunLike.congr_fun (g := (κ'.hom θ).comp (κ.hom θ)) ?_ a
  refine KLRWAlg.nonUnitalAlgHom_ext fun X ops => ?_
  rw [NonUnitalAlgHom.comp_apply, hom_wordMorph, hom_wordMorph, hom_wordMorph, map_comp_op,
    comp_obj]

end Placement

end KLRW
