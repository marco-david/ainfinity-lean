/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.AugmentedConeLemma
public import KLRW.Exactness.LeftModuleBaseChange
public import KLRW.FreeStrand.GluedBlockIdeal

/-! # Complexes with an augmentation to the module of a state

Let `Y` be a state and `B` a set of crossings of `Y`. The module of `Y` with the crossings in `B`
glued is `A e_Y / J`, where `A = KLRWAlg θ P` and `J` is the cyclotomic ideal of the blocks that `B`
forms (`KLRW/FreeStrand/CyclotomicIdeal.lean`). If the blocks of `Y` are minuscule words, `B` is the
set of all crossings with a black right strand and the parameters are units, this is the standard
module of `Y`.

An `AugmentedBlock` is a complex of projective left modules with an augmentation to `A e_Y / J`: the
right multiplication by a column of elements of `A e_Y`. It also contains a tuple of degree zero,
the *lift*, which is meant to be mapped to the class of `e_Y`. The block is a *resolution*
(`AugmentedBlock.IsResolution`) if it is exact in positive degrees, its boundaries of degree zero
are the kernel of the augmentation, and the lift is mapped to the class of `e_Y`. The last condition
says that the augmentation is surjective. It is the one that a retract does not inherit for free.

The entries of the augmentation only have to absorb `e_Y` on the right, and those of the lift only
the idempotents of the complex on the right. The conditions on the other side are not needed here.

## Main definitions

* `KLRW.AugmentedBlock`, `KLRW.AugmentedBlock.ideal`: a complex with an augmentation, and the ideal
  `J` of its state.
* `KLRW.AugmentedBlock.IsResolution`: the complex is a resolution of `A e_Y / J`.
* `KLRW.AugmentedBlock.normalize`: the same augmentation, by elements that absorb the idempotents.
* `KLRW.AugmentedBlock.baseChange`: the base change along a ring homomorphism.

## Main statements

* `KLRW.AugmentedBlock.IsResolution.of_retract`: a retract of a resolution is a resolution.
* `KLRW.AugmentedBlock.IsResolution.exists_row_eq_iff`: a tuple of degree zero has the class of `c`
  if and only if it is `c` times the lift, up to a boundary.
* `KLRW.AugmentedBlock.ideal_eq_standardIdeal`: the case of the standard module.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

/-! ## The definition -/

/-- A complex `complex` of projective left modules with an augmentation to the module of a state
`Y = state`, whose blocks are formed by the crossings in `glued`. The augmentation sends a tuple `x`
to the class of `∑ a, x a * augmentation a`. The tuple `lift` of degree zero is meant to be mapped
to the class of `e_Y`; this is part of `KLRW.AugmentedBlock.IsResolution`. -/
structure AugmentedBlock (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) where
  /-- The complex. -/
  complex : IdempotentSumComplex (KLRWCat θ P)
  /-- The state `Y`. -/
  state : KLRWObject P
  /-- The glued crossings of the state. -/
  glued : Finset (Fin (P.numStrands - 1))
  /-- The augmentation: on the summand `a` it is the right multiplication by `augmentation a`. -/
  augmentation : complex.ι → KLRWAlg θ P
  /-- The lift of the class of `e_Y`. -/
  lift : complex.ι → KLRWAlg θ P
  /-- The augmentation has values in `A e_Y`. -/
  augmentation_mul_idemMorph : ∀ a, augmentation a * idemMorph θ state = augmentation a
  /-- The augmentation only sees the summands of degree zero. -/
  augmentation_eq_zero : ∀ a, complex.deg a ≠ 0 → augmentation a = 0
  /-- The lift is a tuple of degree zero. -/
  lift_mem : lift ∈ leftModule complex 0

namespace AugmentedBlock

/-- The left ideal `J` of the module `A e_Y / J` that an augmented block is meant to resolve: the
cyclotomic ideal of its state for the blocks that the glued crossings form. -/
noncomputable def ideal (D : AugmentedBlock θ P) : Ideal (KLRWAlg θ P) :=
  cyclotomicIdeal θ (gluedBlock D.glued) D.state

/-- **The augmented block is a resolution of `A e_Y / J`**: it is exact in positive degrees, a tuple
of degree zero is a boundary if and only if its augmentation is in `J`, and the augmentation of the
lift is `e_Y` modulo `J`. -/
structure IsResolution (D : AugmentedBlock θ P) : Prop where
  /-- Every cycle of positive degree is a boundary. -/
  exists_leftD_eq : ∀ n, ∀ x ∈ leftModule D.complex (n + 1), leftD D.complex x = 0 →
    ∃ w ∈ leftModule D.complex (n + 2), leftD D.complex w = x
  /-- The boundaries of degree zero are the kernel of the augmentation. -/
  exists_leftD_eq_iff : ∀ x ∈ leftModule D.complex 0,
    (∃ w ∈ leftModule D.complex 1, leftD D.complex w = x) ↔ ∑ a, x a * D.augmentation a ∈ D.ideal
  /-- The augmentation maps the lift to the class of `e_Y`. -/
  sum_sub_mem : ∑ a, D.lift a * D.augmentation a - idemMorph θ D.state ∈ D.ideal

variable {C D : AugmentedBlock θ P}

/-- For a state whose blocks are minuscule words, with all blocks glued, the module of an augmented
block is the standard module, if the parameters are units. -/
theorem ideal_eq_standardIdeal [DecidableRel Γ.Adj] (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (hY : D.state.IsBlockMinuscule)
    (hB : D.glued = D.state.blackCrossings) : D.ideal = standardIdeal θ D.state := by
  rw [ideal, hB, cyclotomicIdeal_gluedBlock_blackCrossings hr ht hu hY]

/-! ## Resolutions as resolutions on an interval -/

section

variable {rank : D.complex.ι → ℕ} {hi : ℕ} (hall : ∀ a, rank a < hi)
include hall

/-- An augmented block that is a resolution is a resolution on every interval of ranks that contains
all summands. -/
theorem IsResolution.isResolutionOn (hD : D.IsResolution) :
    IsResolutionOn D.complex rank 0 hi 0
      (Submodule.comap (Fintype.linearCombination (KLRWAlg θ P) D.augmentation) D.ideal) where
  le_deg _ _ _ := Nat.zero_le _
  exact n hn x := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
    simpa only [leftModuleOn_eq_leftModule hall, leftDOn_eq_leftD hall] using
      hD.exists_leftD_eq n x
  boundary x := by
    rw [leftModuleOn_eq_leftModule hall, leftModuleOn_eq_leftModule hall, leftDOn_eq_leftD hall]
    exact hD.exists_leftD_eq_iff x

/-- An augmented block is a resolution, if it is one on an interval of ranks that contains all
summands, and the augmentation maps the lift to the class of `e_Y`. -/
theorem isResolution_of_isResolutionOn (h : IsResolutionOn D.complex rank 0 hi 0
      (Submodule.comap (Fintype.linearCombination (KLRWAlg θ P) D.augmentation) D.ideal))
    (hD : ∑ a, D.lift a * D.augmentation a - idemMorph θ D.state ∈ D.ideal) : D.IsResolution :=
  ⟨h.exists_leftD_eq hall, h.exists_leftD_eq_iff hall, hD⟩

end

/-! ## Boundaries and tuples of degree zero -/

/-- The augmentation of a boundary is in the ideal. The tuple `x` is arbitrary, since the
augmentation only sees the differentials of its components of degree one. -/
lemma IsResolution.sum_leftD_mul_mem (hD : D.IsResolution) (x : D.complex.ι → KLRWAlg θ P) :
    ∑ b, leftD D.complex x b * D.augmentation b ∈ D.ideal := by
  classical
  simp only [leftD_apply, sum_sum_mul_mul]
  refine sum_mem fun a _ => Ideal.mul_mem_left _ _ ?_
  by_cases ha : D.complex.deg a = 1
  · have hm := ha ▸ single_leftIdem_mem_leftModule (T := D.complex) a
    rw [← leftD_single_leftIdem]
    exact (hD.exists_leftD_eq_iff _ (leftD_mem_leftModule (n := 0) hm)).1 ⟨_, hm, rfl⟩
  · rw [Finset.sum_eq_zero fun b _ => ?_]
    · exact zero_mem _
    by_cases hb : D.complex.deg b = 0
    · rw [leftComponent_eq_zero _ (by omega), zero_mul]
    · rw [D.augmentation_eq_zero b hb, mul_zero]

/-- If a tuple is `c` times the lift in degree zero, up to a boundary, then its class is that
of `c`. -/
lemma IsResolution.sum_mul_sub_mem (hD : D.IsResolution) {x w : D.complex.ι → KLRWAlg θ P}
    {c : KLRWAlg θ P} (hc : c * idemMorph θ D.state = c)
    (h : ∀ j, D.complex.deg j = 0 →
      x j = c * D.lift j + ∑ i, w i * leftComponent D.complex i j) :
    ∑ j, x j * D.augmentation j - c ∈ D.ideal := by
  have hsum : ∑ j, x j * D.augmentation j = c * ∑ j, D.lift j * D.augmentation j +
      ∑ j, leftD D.complex w j * D.augmentation j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : D.complex.deg j = 0
    · rw [h j hj, add_mul, mul_assoc, leftD_apply]
    · simp only [D.augmentation_eq_zero j hj, mul_zero, add_zero]
  rw [hsum, add_sub_right_comm]
  nth_rw 2 [← hc]
  rw [← mul_sub]
  exact add_mem (Ideal.mul_mem_left _ _ hD.sum_sub_mem) (hD.sum_leftD_mul_mem w)

/-- **The tuples of degree zero with a given class.** Let `c ∈ A e_Y`. A tuple of degree zero is `c`
times the lift, up to a boundary, if and only if its augmentation is `c` modulo the ideal. The left
side is an equation of rows with a witness `w`; for the row of leading components of a cone it says
that they induce the right map between the resolved modules. -/
theorem IsResolution.exists_row_eq_iff (hD : D.IsResolution) {x : D.complex.ι → KLRWAlg θ P}
    (hx : x ∈ leftModule D.complex 0) {c : KLRWAlg θ P} (hc : c * idemMorph θ D.state = c) :
    (∃ w : D.complex.ι → KLRWAlg θ P, ∀ j, D.complex.deg j = 0 →
      x j = c * D.lift j + ∑ i, w i * leftComponent D.complex i j) ↔
        ∑ j, x j * D.augmentation j - c ∈ D.ideal := by
  refine ⟨fun ⟨w, h⟩ => hD.sum_mul_sub_mem hc h, fun h => ?_⟩
  obtain ⟨w, -, hw⟩ := (hD.exists_leftD_eq_iff _
    (sub_mem hx (Submodule.smul_mem _ c D.lift_mem))).2 <| by
      have h' := sub_mem h (Ideal.mul_mem_left _ c hD.sum_sub_mem)
      rw [mul_sub, hc, sub_sub_sub_cancel_right, Finset.mul_sum, ← Finset.sum_sub_distrib] at h'
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc] using h'
  exact ⟨w, fun j _ => sub_eq_iff_eq_add'.1 (congrFun hw j).symm⟩

/-! ## Normalized augmentations -/

/-- The augmented block whose elements `augmentation a` are multiplied on the left by the
idempotents of the summands. The augmentation is the same map on the tuples of degree zero
(`KLRW.AugmentedBlock.sum_mul_normalize`), and its elements absorb these idempotents. -/
noncomputable def normalize (D : AugmentedBlock θ P) : AugmentedBlock θ P where
  __ := D
  augmentation a := leftIdem D.complex a * D.augmentation a
  augmentation_mul_idemMorph a := by rw [mul_assoc, D.augmentation_mul_idemMorph]
  augmentation_eq_zero a ha := by rw [D.augmentation_eq_zero a ha, mul_zero]

lemma normalize_augmentation (D : AugmentedBlock θ P) (a : D.complex.ι) :
    D.normalize.augmentation a = leftIdem D.complex a * D.augmentation a := rfl

lemma leftIdem_mul_normalize (D : AugmentedBlock θ P) (a : D.complex.ι) :
    leftIdem D.complex a * D.normalize.augmentation a = D.normalize.augmentation a := by
  rw [normalize_augmentation, ← mul_assoc, leftIdem_mul_leftIdem]

lemma sum_mul_normalize (D : AugmentedBlock θ P) {x : D.complex.ι → KLRWAlg θ P}
    (hx : x ∈ leftModule D.complex 0) :
    ∑ a, x a * D.normalize.augmentation a = ∑ a, x a * D.augmentation a :=
  Finset.sum_congr rfl fun a _ => by rw [normalize_augmentation, ← mul_assoc, hx.1 a]

/-- The normalized augmented block is a resolution, if the augmented block is. -/
lemma IsResolution.normalize (hD : D.IsResolution) : D.normalize.IsResolution where
  exists_leftD_eq := hD.exists_leftD_eq
  exists_leftD_eq_iff x hx := (hD.exists_leftD_eq_iff x hx).trans <| by
    rw [← D.sum_mul_normalize hx]; rfl
  sum_sub_mem := (D.sum_mul_normalize D.lift_mem).symm ▸ hD.sum_sub_mem

/-! ## Retracts -/

/-- Let the complex of `D` be a retract of that of a resolution `C` with the same state and glued
crossings, and let the augmentation of `D` be the inclusion times that of `C`. If the augmentation
of `D` maps its lift to the class of `e_Y`, then `D` is a resolution. -/
theorem IsResolution.of_isBlockRetract (hC : C.IsResolution) (hstate : D.state = C.state)
    (hglued : D.glued = C.glued) {f : D.complex.ι → C.complex.ι → KLRWAlg θ P}
    {g : C.complex.ι → D.complex.ι → KLRWAlg θ P} {rank : D.complex.ι → ℕ} {hi : ℕ}
    (hall : ∀ a, rank a < hi) (hfg : IsBlockRetract D.complex C.complex rank 0 hi 0 f g)
    (hu : ∀ a, D.augmentation a = ∑ b, f a b * C.augmentation b)
    (hD : ∑ a, D.lift a * D.augmentation a - idemMorph θ D.state ∈ D.ideal) : D.IsResolution := by
  have hI : D.ideal = C.ideal := by rw [ideal, ideal, hstate, hglued]
  refine isResolution_of_isResolutionOn hall ((hfg.isResolutionOn (hiT := 1)
    (hC.isResolutionOn fun _ => one_pos) fun _ => one_pos).congr fun x _ => ?_) hD
  simp only [Submodule.mem_comap, Fintype.linearCombination_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, sum_sum_mul_mul, hu, hI]

/-- **A retract of a resolution is a resolution.** Let `C` be a resolution, and let the complex of
`D` be a retract of that of `C` by the matrices `f` and `g`. Let both have the same state and glued
crossings, and let the augmentation of `D` be `f` times that of `C`. If the lift of `D` is mapped by
`f` to the lift of `C`, up to the boundary of a tuple `h`, then `D` is a resolution. The usual
choice for the lift of `D` is the lift of `C` times `g`.

The condition on the lifts is one equation of rows. It does not follow from the retract alone, since
the zero complex is a retract of `C`. -/
theorem IsResolution.of_retract (hC : C.IsResolution) (hstate : D.state = C.state)
    (hglued : D.glued = C.glued) {f : D.complex.ι → C.complex.ι → KLRWAlg θ P}
    {g : C.complex.ι → D.complex.ι → KLRWAlg θ P} {rank : D.complex.ι → ℕ} {hi : ℕ}
    (hall : ∀ a, rank a < hi) (hfg : IsBlockRetract D.complex C.complex rank 0 hi 0 f g)
    (hu : ∀ a, D.augmentation a = ∑ b, f a b * C.augmentation b) {h : C.complex.ι → KLRWAlg θ P}
    (hv : ∀ b, C.complex.deg b = 0 →
      ∑ a, D.lift a * f a b + ∑ c, h c * leftComponent C.complex c b = C.lift b) :
    D.IsResolution := by
  refine hC.of_isBlockRetract hstate hglued hall hfg hu ?_
  have hsum : ∑ a, D.lift a * D.augmentation a + ∑ b, leftD C.complex h b * C.augmentation b =
      ∑ b, C.lift b * C.augmentation b := by
    simp only [hu, ← sum_sum_mul_mul, ← Finset.sum_add_distrib, ← add_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : C.complex.deg b = 0
    · rw [← hv b hb, leftD_apply]
    · rw [C.augmentation_eq_zero b hb, mul_zero, mul_zero]
  rw [ideal, hstate, hglued, eq_sub_of_add_eq hsum, sub_right_comm]
  exact sub_mem hC.sum_sub_mem (hC.sum_leftD_mul_mem h)

/-! ## Base change -/

section BaseChange

variable {S' : Type*} [CommRing S'] (φ : S →+* S')

/-- The base change of an augmented block along a ring homomorphism. -/
@[reducible, simps]
noncomputable def baseChange (D : AugmentedBlock θ P) : AugmentedBlock (θ.map φ) P where
  complex := D.complex.map (KLRWCat.baseChange φ θ)
  state := D.state
  glued := D.glued
  augmentation a := KLRWAlg.baseChange φ θ (D.augmentation a)
  lift a := KLRWAlg.baseChange φ θ (D.lift a)
  augmentation_mul_idemMorph a := by
    rw [← KLRWAlg.baseChange_idemMorph φ, ← map_mul, D.augmentation_mul_idemMorph]
  augmentation_eq_zero a ha := by rw [D.augmentation_eq_zero a ha, map_zero]
  lift_mem := ⟨fun a => by rw [leftIdem_map_baseChange, ← map_mul, D.lift_mem.1],
    fun a ha => (congrArg _ (D.lift_mem.2 a ha)).trans (map_zero _)⟩

end BaseChange

end AugmentedBlock

end KLRW
