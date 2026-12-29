/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.BaseChange
public import KLRW.Basis.WordSpan
public import KLRW.Exactness.BlockRetract

/-! # Base change of the matrices that act on left modules

Let `f : S →+* S'` be a ring homomorphism, and let `T` be an `IdempotentSumComplex` in the KLRW
category over `S`. The idempotents and the components of the complex of projective left modules
of the base change of `T` are the images of those of `T`. So every condition on `T` that is a
system of equations between them survives a base change: triangularity, and the equations of a
retract. (Exactness is not of this form.)

## Main statements

* `KLRW.KLRWAlg.unop_flip_baseChange`: base change commutes with the reflection of diagrams.
* `KLRW.leftIdem_map_baseChange`, `KLRW.leftComponent_map_baseChange`: the matrices of the base
  change.
* `KLRW.IsTriangular.map_baseChange`, `KLRW.IsBlockRetract.map_baseChange`: base change of the two
  conditions.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S S' : Type*} [CommRing S] [CommRing S'] (φ : S →+* S') {θ : KLRWParams S Γ}
variable {P : KLRWStructure Γ numRed}

/-- Base change commutes with the reflection of diagrams in a horizontal line. -/
lemma KLRWAlg.unop_flip_baseChange (a : KLRWAlg θ P) :
    (KLRWAlg.flip (θ.map φ) (KLRWAlg.baseChange φ θ a)).unop =
      KLRWAlg.baseChange φ θ (KLRWAlg.flip θ a).unop := by
  have ha := (span_wordMorph_eq_top θ (P := P)).ge (Submodule.mem_top (x := a))
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨M, ops, rfl⟩ := hx
    simp only [KLRWAlg.baseChange_wordMorph, KLRWAlg.flip_wordMorph, MulOpposite.unop_op]
  | zero => simp only [map_zero, MulOpposite.unop_zero]
  | add x y _ _ hx hy => simp only [map_add, MulOpposite.unop_add, hx, hy]
  | smul c x _ hx =>
    simp only [KLRWAlg.baseChange_smul, map_smul, MulOpposite.unop_smul, hx]

variable (T : IdempotentSumComplex (KLRWCat θ P))

/-- The idempotents of the base change are the images of the idempotents. -/
lemma leftIdem_map_baseChange (a : T.ι) :
    leftIdem (T.map (KLRWCat.baseChange φ θ)) a = KLRWAlg.baseChange φ θ (leftIdem T a) :=
  KLRWAlg.unop_flip_baseChange φ _

/-- The components of the base change are the images of the components. -/
lemma leftComponent_map_baseChange (a b : T.ι) :
    leftComponent (T.map (KLRWCat.baseChange φ θ)) a b =
      KLRWAlg.baseChange φ θ (leftComponent T a b) :=
  KLRWAlg.unop_flip_baseChange φ _

variable {T} {rank : T.ι → ℕ}

/-- **Base change of a triangular differential.** -/
lemma IsTriangular.map_baseChange (h : IsTriangular T rank) :
    IsTriangular (T.map (KLRWCat.baseChange φ θ)) rank := fun a b hab =>
  (leftComponent_map_baseChange φ T a b).trans (by rw [h a b hab, map_zero])

/-- **Base change of a retract.** If a block of `M` is a retract of `T`, then the same block of the
base change of `M` is a retract of the base change of `T`. -/
theorem IsBlockRetract.map_baseChange {M : IdempotentSumComplex (KLRWCat θ P)} {rank : M.ι → ℕ}
    {lo hi k : ℕ} {f : M.ι → T.ι → KLRWAlg θ P} {g : T.ι → M.ι → KLRWAlg θ P}
    (h : IsBlockRetract M T rank lo hi k f g) :
    IsBlockRetract (M.map (KLRWCat.baseChange φ θ)) (T.map (KLRWCat.baseChange φ θ)) rank lo hi k
      (fun a b => KLRWAlg.baseChange φ θ (f a b)) fun b a => KLRWAlg.baseChange φ θ (g b a) := by
  constructor <;>
    simp only [leftIdem_map_baseChange, leftComponent_map_baseChange, ← map_mul, ← map_sum]
  · exact h.le_deg
  · exact fun a b => congrArg _ (h.inclusion_mul_leftIdem a b)
  · exact fun b a => congrArg _ (h.retraction_mul_leftIdem b a)
  · exact fun a b hab => (congrArg _ (h.inclusion_eq_zero a b hab)).trans (map_zero _)
  · exact fun b a hab => (congrArg _ (h.retraction_eq_zero b a hab)).trans (map_zero _)
  · exact fun a ha ha' c => congrArg _ (h.inclusion_comm a ha ha' c)
  · exact fun b c hc hc' => congrArg _ (h.retraction_comm b c hc hc')
  · exact fun a ha ha' => congrArg _ (h.sum_mul_self a ha ha')
  · exact fun a c ha ha' hac => (congrArg _ (h.sum_mul_of_ne a c ha ha' hac)).trans (map_zero _)

end KLRW
