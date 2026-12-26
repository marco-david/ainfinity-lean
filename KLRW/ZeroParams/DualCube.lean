/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ZeroParams.CubeRigid
public import KLRW.Grading.Flip

/-! # The reflected cube of a state

The reflection of diagrams at a horizontal line (`KLRW.KLRWAlg.flip`) reverses the arrows of a
complex. On matrices over the KLRW algebra `A` it is the reflection of the entries of the transposed
matrix (`KLRW.flipMatrix`), which reverses products, the homological degree and the grading shifts.
Both a matrix and its reflection describe maps of right modules `⊕ₐ e_{X a} A`
(`KLRW/Deformation/GradedEnd.lean`), so this is not the passage to left modules, which keeps the
arrows. A matrix is rigid if and only if its reflection is (`KLRW.isRigid_flipMatrix_iff`).

The reflection of the cube of a state `Y` (`KLRW/ZeroParams/Cube.lean`) starts at `Y`, in the
highest homological degree. Each edge moves one strand to the left of the strands of its block that
were to its left in `Y`, and in degree `0` all black strands have moved. It is rigid at parameters
zero (`KLRW.isRigid_flipMatrix_cubeMatrix`), and its corrections are unique up to gauge equivalence
(`KLRW.exists_gauge_of_map_eq_flipMatrix_cubeMatrix`).

The envelope certificates of `KLRW/Certificate/` for `sl₂ ω₁`, `sl₃ ω₁`, `sl₄ ω₂` and `sl₅ ω₁` agree
with reflected cubes up to signs and the choice of reduced words (computed outside Lean, not
proved).
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {ι : Type*}

/-! ## The reflection of matrices -/

/-- The reflection of a matrix over the KLRW algebra: the reflections of the entries of the
transposed matrix. -/
noncomputable def flipMatrix (x : Matrix ι ι (KLRWAlg θ P)) : Matrix ι ι (KLRWAlg θ P) :=
  .of fun b a => (KLRWAlg.flip θ (x a b)).unop

@[simp] lemma flipMatrix_apply (x : Matrix ι ι (KLRWAlg θ P)) (b a : ι) :
    flipMatrix x b a = (KLRWAlg.flip θ (x a b)).unop :=
  rfl

@[simp] lemma flipMatrix_flipMatrix (x : Matrix ι ι (KLRWAlg θ P)) :
    flipMatrix (flipMatrix x) = x := by
  ext b a
  exact KLRWAlg.unop_flip_unop_flip θ (x b a)

@[simp] lemma flipMatrix_zero : flipMatrix (0 : Matrix ι ι (KLRWAlg θ P)) = 0 := by
  ext b a
  simp

lemma flipMatrix_add (x y : Matrix ι ι (KLRWAlg θ P)) :
    flipMatrix (x + y) = flipMatrix x + flipMatrix y := by
  ext b a
  simp

lemma flipMatrix_sub (x y : Matrix ι ι (KLRWAlg θ P)) :
    flipMatrix (x - y) = flipMatrix x - flipMatrix y := by
  ext b a
  simp

/-- The reflection of matrices reverses products. -/
lemma flipMatrix_mul [Fintype ι] (x y : Matrix ι ι (KLRWAlg θ P)) :
    flipMatrix (x * y) = flipMatrix y * flipMatrix x := by
  ext b a
  simp [Matrix.mul_apply]

variable [DecidableRel Γ.Adj] {X : ι → KLRWObject P} {deg deg' : ι → ℕ} {s : ι → ℤ} {n k : ℕ}

/-- The reflection of a graded endomorphism is one for the opposite homological degrees and
grading shifts. -/
lemma flipMatrix_mem_gradedEnd (hdeg : ∀ a, deg a + deg' a = n) {x : Matrix ι ι (KLRWAlg θ P)}
    (hx : x ∈ gradedEnd (KLRWAlg.grading θ P) (fun a => idemMorph θ (X a)) deg s k) :
    flipMatrix x ∈ gradedEnd (KLRWAlg.grading θ P) (fun a => idemMorph θ (X a)) deg' (-s) k := by
  intro b a
  obtain ⟨h0, hl, hr, hs⟩ := hx a b
  have hmem := KLRWAlg.unop_flip_mem_klrwHom θ ((mem_klrwHom_iff _).2 (by rw [hl, hr]))
  refine ⟨fun h => ?_, idemMorph_mul_of_mem _ hmem, mul_idemMorph_of_mem _ hmem, ?_⟩
  · rw [flipMatrix_apply, h0 (by have := hdeg a; have := hdeg b; omega)]
    simp
  · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]
    exact KLRWAlg.unop_flip_mem_grading hs

/-- **The reflection preserves rigidity.** -/
theorem IsRigid.flipMatrix [Fintype ι] (hdeg : ∀ a, deg a + deg' a = n)
    {D : Matrix ι ι (KLRWAlg θ P)}
    (h : IsRigid (KLRWAlg.grading θ P) (fun a => idemMorph θ (X a)) deg s D) :
    IsRigid (KLRWAlg.grading θ P) (fun a => idemMorph θ (X a)) deg' (-s) (flipMatrix D) := by
  intro x hx hDx
  have hy := flipMatrix_mem_gradedEnd (fun a => (add_comm _ _).trans (hdeg a)) hx
  rw [neg_neg] at hy
  obtain ⟨c, hc, hxc⟩ := h _ hy (by
    simpa [flipMatrix_add, flipMatrix_mul, add_comm] using congrArg KLRW.flipMatrix hDx)
  refine ⟨-KLRW.flipMatrix c, neg_mem (flipMatrix_mem_gradedEnd hdeg hc), ?_⟩
  rw [← flipMatrix_flipMatrix x, hxc, flipMatrix_sub, flipMatrix_mul, flipMatrix_mul,
    Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, neg_add_eq_sub]

/-- A matrix is rigid if and only if its reflection is. -/
theorem isRigid_flipMatrix_iff [Fintype ι] (hdeg : ∀ a, deg a + deg' a = n)
    {D : Matrix ι ι (KLRWAlg θ P)} :
    IsRigid (KLRWAlg.grading θ P) (fun a => idemMorph θ (X a)) deg' (-s) (flipMatrix D) ↔
      IsRigid (KLRWAlg.grading θ P) (fun a => idemMorph θ (X a)) deg s D :=
  ⟨fun h => by simpa using h.flipMatrix fun a => (add_comm _ _).trans (hdeg a),
    fun h => h.flipMatrix hdeg⟩

/-! ## The reflected cube -/

variable {Y : KLRWObject P}

/-- **The reflected cube of a state is rigid at parameters zero.** -/
theorem isRigid_flipMatrix_cubeMatrix (hθ : θ.IsZero) : IsRigid (KLRWAlg.grading θ P)
    (fun T => idemMorph θ (Y.cubeObj T)) (fun T => Tᶜ.card) (-Y.cubeShift)
    (flipMatrix (cubeMatrix θ Y)) :=
  (isRigid_cubeMatrix hθ).flipMatrix fun T => T.card_add_card_compl

open MvPolynomial in
/-- **The corrections of the reflected cube are unique up to gauge equivalence**:
the statement of `KLRW.exists_gauge_of_map_eq_cubeMatrix` for the reflected cube. -/
theorem exists_gauge_of_map_eq_flipMatrix_cubeMatrix {k σ : Type*} [CommRing k]
    {θ : KLRWParams (MvPolynomial σ k) Γ} (hθ : (θ.map constantCoeff).IsZero)
    {D D' : Matrix (Finset Y.BlackPos) (Finset Y.BlackPos) (KLRWAlg θ P)}
    (hD : D ∈ gradedEnd (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T))
      (fun T => Tᶜ.card) (-Y.cubeShift) 1)
    (hD' : D' ∈ gradedEnd (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T))
      (fun T => Tᶜ.card) (-Y.cubeShift) 1)
    (hDD : D * D = 0) (hDD' : D' * D' = 0)
    (h0 : D.map (KLRWAlg.baseChange constantCoeff θ) = flipMatrix (cubeMatrix _ Y))
    (h0' : D'.map (KLRWAlg.baseChange constantCoeff θ) = flipMatrix (cubeMatrix _ Y)) (N : ℕ) :
    ∃ H ∈ gradedEnd (KLRWAlg.grading θ P) (fun T => idemMorph θ (Y.cubeObj T))
        (fun T => Tᶜ.card) (-Y.cubeShift) 0,
      H.map (KLRWAlg.baseChange constantCoeff θ) = 0 ∧
      ∀ T U, (D' * (1 + H) - (1 + H) * D) T U ∈
        (idealOfVars σ k ^ N) • (⊤ : Submodule (MvPolynomial σ k) (KLRWAlg θ P)) :=
  exists_gauge_of_isRigid (fun _ => isIdempotentElem_idemMorph _)
    (fun _ => KLRWAlg.idemMorph_mem_grading θ _) hD hD' hDD hDD' (h0'.trans h0.symm)
    (by simpa [h0] using isRigid_flipMatrix_cubeMatrix hθ) N

end KLRW
