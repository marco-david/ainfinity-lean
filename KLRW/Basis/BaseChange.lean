/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.BaseChange
public import KLRW.Basis.Spanning

/-! # Linear independence of the normal diagrams under base change

Let `f : T →+* S` be a homomorphism of commutative rings and `θ : KLRWParams T Γ`. If the
normal diagrams $y^a ψ_v e_X$ (`normalMorph`) of the morphisms from `X` to `Y` are linearly
independent over `T` with parameters `θ`, then they are linearly independent over `S` with the
specialized parameters `θ.map f`. Together with `exists_map_univParams`, which writes every
choice of parameters as a specialization of the universal parameters over `ℤ`, this reduces the
independence half of the basis theorem to the universal KLRW algebra.

## Main definitions

* `KLRWFreeAlg.toTensor θ`: the `S`-algebra homomorphism `KLRWFreeAlg S P →ₐ[S] S ⊗[T] A` that
  sends each generator `g` to `1 ⊗ₜ g`, where `A = KLRWAlg θ P`.
* `KLRWAlg.toTensor θ`: the induced homomorphism from `KLRWAlg (θ.map (algebraMap T S)) P` to
  `S ⊗[T] A`. It sends a word `w` to `1 ⊗ₜ w`.
* `homProj θ X Y`: the projection `x ↦ e_Y x e_X` onto the morphisms from `X` to `Y`.
* `normalCoord h`: given the linear independence `h` of the normal diagrams over `T`, the
  `T`-linear map sending `a` to the coordinates of `e_Y a e_X` in the normal diagrams.

## Main statements

* `linearIndependent_normalMorph_map`: linear independence of the normal diagrams is preserved
  by specialization of the coefficients.
* `exists_map_univParams`: every choice of parameters is a specialization of `univParams ℤ Γ`.
* `exists_linearMap_wordMorph_map`: a linear functional on the KLRW algebra specializes along a
  homomorphism of the rings of coefficients, with the same values on words.

## Implementation notes

The specialization is proved with coordinate functionals: the coordinates over `T` are
base changed to `S` and composed with `KLRWAlg.toTensor θ`. This needs no basis of the whole
algebra and no flatness. The ring homomorphism `f` is turned into an algebra `Algebra T S` only
inside the proofs of the statements about `f`.
-/

@[expose] public section

namespace KLRW

open FreeAlgebra (ι)
open TensorProduct

variable {V : Type*} {Γ : SimpleGraph V}

/-! ## Universal parameters -/

/-- The evaluation of the variables of the universal coefficient ring at the parameters `θ`. -/
def ParamIndex.eval {S : Type*} (θ : KLRWParams S Γ) : ParamIndex Γ → S
  | .r i => θ.r i
  | .t d => θ.t d
  | .u i => θ.u i

/-- Every choice of parameters is a specialization of the universal parameters over `ℤ`. -/
theorem exists_map_univParams {S : Type*} [CommRing S] (θ : KLRWParams S Γ) :
    ∃ f : MvPolynomial (ParamIndex Γ) ℤ →+* S, (univParams ℤ Γ).map f = θ :=
  ⟨MvPolynomial.eval₂Hom (Int.castRingHom S) (ParamIndex.eval θ), by
    ext <;> simp [univParams, ParamIndex.eval]⟩

/-- The universal parameters vanish at the origin of the space of parameters. -/
@[simp] lemma univParams_map_constantCoeff (R : Type*) [CommRing R] :
    (univParams R Γ).map MvPolynomial.constantCoeff = KLRWParams.zero R Γ := by
  ext <;> simp [univParams]

variable [DecidableEq V] [Fintype V] {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-! ## Lifting the relations along a specialization -/

section Lift

variable {T S : Type*} [CommRing T] [CommRing S] (f : T →+* S) {x y : KLRWFreeAlg S P}

/-- Every relation without parameters over `S` is the base change of one over `T`. -/
lemma KLRWImplicitConRel.exists_map_eq (h : KLRWImplicitConRel x y) :
    ∃ x' y' : KLRWFreeAlg T P, KLRWImplicitConRel x' y' ∧
      FreeAlgebra.map f x' = x ∧ FreeAlgebra.map f y' = y := by
  cases h with
  | dot_on_red M p hp => exact ⟨_, _, .dot_on_red M p hp, by simp, by simp⟩
  | cross_two_red M k hk => exact ⟨_, _, .cross_two_red M k hk, by simp, by simp⟩
  | bad_comp g g' hg => exact ⟨_, _, .bad_comp g g' hg, by simp, by simp⟩
  | idem_left M g hg => exact ⟨_, _, .idem_left M g hg, by simp, by simp⟩
  | idem_right M g hg => exact ⟨_, _, .idem_right M g hg, by simp, by simp⟩
  | id_sum => exact ⟨_, _, .id_sum, by simp, by simp⟩
  | cross_cross_comm M k l hkl => exact ⟨_, _, .cross_cross_comm M k l hkl, by simp, by simp⟩
  | dot_dot_comm M p q => exact ⟨_, _, .dot_dot_comm M p q, by simp, by simp⟩
  | cross_dot_far_comm M k p h₁ h₂ =>
    exact ⟨_, _, .cross_dot_far_comm M k p h₁ h₂, by simp, by simp⟩
  | dot_slide_left M k hk => exact ⟨_, _, .dot_slide_left M k hk, by simp, by simp⟩
  | dot_slide_right M k hk => exact ⟨_, _, .dot_slide_right M k hk, by simp, by simp⟩
  | bigon_far M k i j hk hij hadj => exact ⟨_, _, .bigon_far M k i j hk hij hadj, by simp, by simp⟩
  | braid M k hk => exact ⟨_, _, .braid M k hk, by simp, by simp⟩

/-- Every relation with the specialized parameters `θ.map f` over `S` is the base change of a
relation with parameters `θ` over `T`. -/
lemma KLRWExplicitConRel.exists_map_eq {θ : KLRWParams T Γ}
    (h : KLRWExplicitConRel (θ.map f) x y) :
    ∃ x' y' : KLRWFreeAlg T P, KLRWExplicitConRel θ x' y' ∧
      FreeAlgebra.map f x' = x ∧ FreeAlgebra.map f y' = y := by
  cases h with
  | bigon_same M k i hk => exact ⟨_, _, .bigon_same M k i hk, by simp, by simp⟩
  | bigon_adjacent M k i j hij hk => exact ⟨_, _, .bigon_adjacent M k i j hij hk, by simp, by simp⟩
  | bigon_red_left M k m i hk => exact ⟨_, _, .bigon_red_left M k m i hk, by simp, by simp⟩
  | bigon_red_right M k m i hk => exact ⟨_, _, .bigon_red_right M k m i hk, by simp, by simp⟩
  | braid_adjacent M k i j hk => exact ⟨_, _, .braid_adjacent M k i j hk, by simp, by simp⟩
  | braid_red M k m i hk => exact ⟨_, _, .braid_red M k m i hk, by simp, by simp⟩
  | dot_cross_left M k i hk => exact ⟨_, _, .dot_cross_left M k i hk, by simp, by simp⟩
  | dot_cross_right M k i hk => exact ⟨_, _, .dot_cross_right M k i hk, by simp, by simp⟩

/-- Every generating relation of the KLRW congruence with parameters `θ.map f` is the base
change of a pair related by the KLRW congruence with parameters `θ`. -/
lemma exists_klrwRel_map_eq {θ : KLRWParams T Γ}
    (h : KLRWImplicitConRel x y ∨ KLRWExplicitConRel (θ.map f) x y) :
    ∃ x' y' : KLRWFreeAlg T P, klrwRel θ P x' y' ∧
      FreeAlgebra.map f x' = x ∧ FreeAlgebra.map f y' = y := by
  rcases h with h | h
  · obtain ⟨x', y', h, hx, hy⟩ := h.exists_map_eq f
    exact ⟨x', y', klrwRel_of_implicit h, hx, hy⟩
  · obtain ⟨x', y', h, hx, hy⟩ := h.exists_map_eq f
    exact ⟨x', y', klrwRel_of_explicit h, hx, hy⟩

end Lift

/-! ## The comparison map to the tensor product -/

section Tensor

variable {T S : Type*} [CommRing T] [CommRing S] [Algebra T S] (θ : KLRWParams T Γ)

open FreeAlgebra (map)
open KLRWFreeAlg (map_strandGenSeq)

/-- The `S`-algebra homomorphism from the free algebra over `S` to `S ⊗[T] KLRWAlg θ P` that
sends each strand generator `g` to `1 ⊗ₜ g`. -/
def KLRWFreeAlg.toTensor : KLRWFreeAlg S P →ₐ[S] S ⊗[T] KLRWAlg θ P :=
  FreeAlgebra.lift S fun g => 1 ⊗ₜ (klrwRel θ P).mk' (ι T g)

/-- Over `T`, `KLRWFreeAlg.toTensor` is the quotient map followed by `a ↦ 1 ⊗ₜ a`. -/
lemma KLRWFreeAlg.toTensor_comp_map :
    (toTensor (S := S) θ).toRingHom.comp (map (algebraMap T S)) =
      Algebra.TensorProduct.includeRight.toRingHom.comp (klrwRel θ P).mk' := by
  refine FreeAlgebra.ringHom_ext (fun c => ?_) (fun g => ?_)
  · simp [IsScalarTower.algebraMap_apply T S (S ⊗[T] KLRWAlg θ P)]
  · simp [toTensor]

lemma KLRWFreeAlg.toTensor_map (x : KLRWFreeAlg T P) :
    toTensor (S := S) θ (map (algebraMap T S) x) = 1 ⊗ₜ (klrwRel θ P).mk' x :=
  congr($(toTensor_comp_map θ) x)

/-- The map `x ↦ 1 ⊗ₜ x` respects the KLRW relations with parameters `θ.map (algebraMap T S)`. -/
lemma KLRWFreeAlg.klrwRel_le_ker_toTensor :
    klrwRel (θ.map (algebraMap T S)) P ≤ RingCon.ker (toTensor (S := S) θ).toRingHom :=
  RingCon.ringConGen_le.2 fun _ _ h => by
    obtain ⟨x', y', h', rfl, rfl⟩ := exists_klrwRel_map_eq (algebraMap T S) h
    change toTensor θ _ = toTensor θ _
    rw [toTensor_map, toTensor_map, mk'_eq_of_klrwRel h']

/-- The comparison map `KLRWAlg (θ.map (algebraMap T S)) P →ₐ[S] S ⊗[T] KLRWAlg θ P` from the
KLRW algebra with specialized parameters to the base change of the KLRW algebra: it sends each
word `w` to `1 ⊗ₜ w`. -/
def KLRWAlg.toTensor : KLRWAlg (θ.map (algebraMap T S)) P →ₐ[S] S ⊗[T] KLRWAlg θ P :=
  (klrwRel _ P).liftₐ (KLRWFreeAlg.toTensor θ) (KLRWFreeAlg.klrwRel_le_ker_toTensor θ)

lemma KLRWAlg.toTensor_wordMorph (M : KLRWObject P) (ops : List (StrandGenOp P)) :
    toTensor θ (wordMorph (θ.map (algebraMap T S)) M ops) = 1 ⊗ₜ wordMorph θ M ops := by
  rw [wordMorph, ← map_strandGenSeq (algebraMap T S)]
  exact KLRWFreeAlg.toTensor_map θ _

lemma KLRWAlg.toTensor_normalMorph (M : KLRWObject P) (a : Fin P.numStrands → ℕ)
    (v : List (Fin (P.numStrands - 1))) :
    toTensor θ (normalMorph (θ.map (algebraMap T S)) M a v) = 1 ⊗ₜ normalMorph θ M a v :=
  toTensor_wordMorph θ M _

end Tensor

/-! ## Base change of diagrams and of combinations -/

namespace KLRWAlg

variable {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (θ : KLRWParams S Γ)

/-- Base change carries normal diagrams to normal diagrams. -/
@[simp] lemma baseChange_normalMorph (X : KLRWObject P) (a : Fin P.numStrands → ℕ)
    (v : List (Fin (P.numStrands - 1))) :
    baseChange f θ (normalMorph θ X a v) = normalMorph (θ.map f) X a v :=
  baseChange_wordMorph f θ X _

variable {f θ} in
/-- To bound the base change of a combination, it suffices to bound the base changes of its
terms. -/
lemma baseChange_mem_of_mem_span {s : Set (KLRWAlg θ P)} {N : Submodule T (KLRWAlg (θ.map f) P)}
    (h : ∀ y ∈ s, baseChange f θ y ∈ N) {x : KLRWAlg θ P} (hx : x ∈ Submodule.span S s) :
    baseChange f θ x ∈ N := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [baseChange_smul]; exact Submodule.smul_mem _ _ hx

end KLRWAlg

/-! ## Coordinates in the normal diagrams -/

section Coordinates

variable {T : Type*} [CommRing T] {θ : KLRWParams T Γ} {X Y : KLRWObject P}

variable (θ X Y) in
/-- The projection `x ↦ e_Y * x * e_X` of the KLRW algebra onto the morphisms from `X` to `Y`. -/
def homProj : KLRWAlg θ P →ₗ[T] klrwHom θ X Y :=
  (LinearMap.mulLeft T (idemMorph θ Y) ∘ₗ LinearMap.mulRight T (idemMorph θ X)).rangeRestrict

/-- The projection onto the morphisms from `X` to `Y` fixes them. -/
lemma homProj_of_mem {y : KLRWAlg θ P} (hy : y ∈ klrwHom θ X Y) :
    homProj θ X Y y = ⟨y, hy⟩ :=
  Subtype.ext ((mul_assoc _ _ _).symm.trans ((mem_klrwHom_iff y).1 hy))

/-- The projection onto the morphisms from `X` to `Y` only depends on the part that ends at
`Y`. -/
@[simp]
lemma homProj_idemMorph_mul (y : KLRWAlg θ P) :
    homProj θ X Y (idemMorph θ Y * y) = homProj θ X Y y := by
  refine Subtype.ext ?_
  change idemMorph θ Y * (idemMorph θ Y * y * idemMorph θ X) = idemMorph θ Y * (y * idemMorph θ X)
  rw [mul_assoc, ← mul_assoc, (isIdempotentElem_idemMorph Y).eq]

/-- Two linear maps on the morphisms from `X` to `Y` that agree on a set of morphisms agree on the
morphisms in its span. -/
lemma linearMap_apply_eq_of_mem_span {M : Type*} [AddCommGroup M] [Module T M]
    {F G : klrwHom θ X Y →ₗ[T] M} {s : Set (KLRWAlg θ P)}
    (h : ∀ a ∈ s, ∃ ha : a ∈ klrwHom θ X Y, F ⟨a, ha⟩ = G ⟨a, ha⟩) (u : klrwHom θ X Y)
    (hu : (u : KLRWAlg θ P) ∈ Submodule.span T s) : F u = G u := by
  suffices Set.EqOn (F ∘ₗ homProj θ X Y) (G ∘ₗ homProj θ X Y) s by
    simpa only [LinearMap.comp_apply, homProj_of_mem u.2] using LinearMap.eqOn_span this hu
  intro a ha
  obtain ⟨ha', he⟩ := h a ha
  simpa only [LinearMap.comp_apply, homProj_of_mem ha'] using he

variable (θ X Y) in
/-- The `T`-linear projection `a ↦ e_Y a e_X` onto the span of the normal diagrams. -/
def projNormalSpan : KLRWAlg θ P →ₗ[T]
    Submodule.span T (Set.range fun i : normalIndexSet X Y => normalMorph θ X i.1.1 i.1.2) :=
  (LinearEquiv.ofEq _ _ (span_range_normalMorph θ X Y).symm).toLinearMap ∘ₗ homProj θ X Y

/-- Given that the normal diagrams are linearly independent, the coordinates of `e_Y a e_X` in
the normal diagrams, as a `T`-linear map in `a`. -/
noncomputable def normalCoord
    (h : LinearIndependent T fun i : normalIndexSet X Y => normalMorph θ X i.1.1 i.1.2) :
    KLRWAlg θ P →ₗ[T] normalIndexSet X Y →₀ T :=
  h.repr ∘ₗ projNormalSpan θ X Y

/-- The coordinates of the normal diagram with index `j` are the unit vector at `j`. -/
lemma normalCoord_normalMorph
    (h : LinearIndependent T fun i : normalIndexSet X Y => normalMorph θ X i.1.1 i.1.2)
    (j : normalIndexSet X Y) :
    normalCoord h (normalMorph θ X j.1.1 j.1.2) = Finsupp.single j 1 :=
  h.repr_eq_single j _ <| by
    simp [projNormalSpan, homProj_of_mem (normalMorph_mem_klrwHom θ j.2)]

end Coordinates

/-! ## Specialization of linear independence -/

section Specialization

variable {T S : Type*} [CommRing T] [CommRing S] [Algebra T S] {θ : KLRWParams T Γ}
  {X Y : KLRWObject P}

/-- The `S`-linear coordinates of the KLRW algebra with specialized parameters in the normal
diagrams: the coordinates over `T` (`normalCoord h`), base changed to `S`. -/
noncomputable def normalCoordMap
    (h : LinearIndependent T fun i : normalIndexSet X Y => normalMorph θ X i.1.1 i.1.2) :
    KLRWAlg (θ.map (algebraMap T S)) P →ₗ[S] normalIndexSet X Y →₀ S :=
  (finsuppScalarRight T S S _).toLinearMap ∘ₗ (normalCoord h).baseChange S ∘ₗ
    (KLRWAlg.toTensor θ).toLinearMap

lemma normalCoordMap_normalMorph
    (h : LinearIndependent T fun i : normalIndexSet X Y => normalMorph θ X i.1.1 i.1.2)
    (j : normalIndexSet X Y) :
    normalCoordMap (S := S) h (normalMorph (θ.map (algebraMap T S)) X j.1.1 j.1.2) =
      Finsupp.single j 1 := by
  ext i
  simp [normalCoordMap, KLRWAlg.toTensor_normalMorph, normalCoord_normalMorph,
    Finsupp.single_apply, ite_smul]

/-- Linear independence of the normal diagrams is preserved by base change along an
algebra `T → S`. -/
theorem linearIndependent_normalMorph_algebraMap
    (h : LinearIndependent T fun i : normalIndexSet X Y => normalMorph θ X i.1.1 i.1.2) :
    LinearIndependent S fun i : normalIndexSet X Y =>
      normalMorph (θ.map (algebraMap T S)) X i.1.1 i.1.2 :=
  .of_comp (normalCoordMap h) <| by
    simpa only [Function.comp_def, normalCoordMap_normalMorph] using
      Finsupp.linearIndependent_single_one S (normalIndexSet X Y)

end Specialization

/-- Linear independence of the normal diagrams is preserved by specialization of the
coefficients. -/
theorem linearIndependent_normalMorph_map {T S : Type*} [CommRing T] [CommRing S] (f : T →+* S)
    (θ : KLRWParams T Γ) (X Y : KLRWObject P)
    (h : LinearIndependent T (fun i : normalIndexSet X Y => normalMorph θ X i.1.1 i.1.2)) :
    LinearIndependent S (fun i : normalIndexSet X Y => normalMorph (θ.map f) X i.1.1 i.1.2) :=
  letI := f.toAlgebra
  linearIndependent_normalMorph_algebraMap h

/-- **Specialization of a functional.** For a homomorphism `f` of the rings of coefficients, a
linear functional `φ` on the KLRW algebra with parameters `θ` gives a linear functional on the KLRW
algebra with parameters `θ.map f` whose value on every word is the image under `f` of the value of
`φ` on the same word. -/
theorem exists_linearMap_wordMorph_map {T S : Type*} [CommRing T] [CommRing S] (f : T →+* S)
    {θ : KLRWParams T Γ} (φ : KLRWAlg θ P →ₗ[T] T) :
    ∃ ψ : KLRWAlg (θ.map f) P →ₗ[S] S, ∀ (M : KLRWObject P) (ops : List (StrandGenOp P)),
      ψ (wordMorph (θ.map f) M ops) = f (φ (wordMorph θ M ops)) := by
  let := f.toAlgebra
  refine ⟨(AlgebraTensorModule.rid T S S).toLinearMap ∘ₗ φ.baseChange S ∘ₗ
    (KLRWAlg.toTensor θ).toLinearMap, fun M ops => ?_⟩
  have h := KLRWAlg.toTensor_wordMorph (S := S) θ M ops
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  refine (congrArg _ (congrArg _ h)).trans ?_
  simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]

end KLRW
