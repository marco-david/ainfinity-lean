/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.WordRelations

/-! # Base change of the KLRW algebra

For a ring homomorphism `f : S →+* T` and parameters `θ : KLRWParams S Γ`, this file constructs
the base change of the KLRW algebra and of the KLRW category along `f`, with the parameters
pushed forward along `f` (`KLRWParams.map f θ`).

## Main definitions

* `KLRWFreeAlg.map f`: the ring homomorphism `KLRWFreeAlg S P →+* KLRWFreeAlg T P` that applies
  `f` to the coefficients and fixes the generators.
* `KLRWAlg.baseChange f θ : KLRWAlg θ P →+* KLRWAlg (θ.map f) P`: the induced map of KLRW
  algebras. It is `f`-semilinear (`KLRWAlg.baseChange_smul`).
* `KLRWCat.baseChange f θ : KLRWCat θ P ⥤ KLRWCat (θ.map f) P`: the induced additive functor,
  the identity on objects.

## Main statements

* `KLRWImplicitConRel.map`, `KLRWExplicitConRel.map`, `klrwRel_map`: `KLRWFreeAlg.map f` sends
  the KLRW relations with parameters `θ` to those with parameters `θ.map f`.
* `KLRWAlg.baseChange_idemMorph`, `KLRWAlg.baseChange_wordMorph`, `KLRWAlg.baseChange_wordSum`:
  base change fixes idempotents and words, and maps the coefficients of a combination of words
  by `f`.
* `KLRWAlg.baseChange_mem_klrwHom`: base change preserves the hom-spaces `klrwHom θ X Y`.
* `KLRWAlg.baseChange_id`, `KLRWAlg.baseChange_comp`: functoriality in the ring homomorphism.

A typical use is to check an identity in the KLRW algebra over `ℤ` with all parameters `1`, and
transfer it to any commutative ring along `Int.castRingHom`. The specialization of the universal
KLRW algebra `KLRWAlgUniv R P` to parameters `θ : KLRWParams R Γ` is the base change along the
evaluation `MvPolynomial.eval₂Hom`, once `θ` is written as `(univParams R Γ).map _`.
-/

@[expose] public section

namespace KLRW

open CategoryTheory
open FreeAlgebra (ι)

variable {V : Type*} {Γ : SimpleGraph V}
variable {S T U : Type*}

/-! ## Parameters -/

namespace KLRWParams

@[ext]
lemma ext {θ θ' : KLRWParams S Γ} (hr : θ.r = θ'.r) (ht : θ.t = θ'.t) (hu : θ.u = θ'.u) :
    θ = θ' := by
  cases θ
  cases θ'
  congr

/-- The parameters that are all equal to `1`. -/
def one (S : Type*) [One S] (Γ : SimpleGraph V) : KLRWParams S Γ where
  r _ := 1
  t _ := 1
  u _ := 1

@[simp] lemma one_r [One S] (i : V) : (one S Γ).r i = 1 := rfl

@[simp] lemma one_t [One S] (d : Γ.Dart) : (one S Γ).t d = 1 := rfl

@[simp] lemma one_u [One S] (i : V) : (one S Γ).u i = 1 := rfl

variable [CommRing S] [CommRing T] [CommRing U] (f : S →+* T) (θ : KLRWParams S Γ)

/-- Specializing the parameters `1` gives the parameters `1`. -/
@[simp] lemma one_map : (one S Γ).map f = one T Γ := by
  ext <;> simp [map]

@[simp] lemma map_r (i : V) : (θ.map f).r i = f (θ.r i) := rfl

@[simp] lemma map_t (d : Γ.Dart) : (θ.map f).t d = f (θ.t d) := rfl

@[simp] lemma map_u (i : V) : (θ.map f).u i = f (θ.u i) := rfl

/-- Specializing along the identity does not change the parameters. -/
@[simp] lemma map_id : θ.map (RingHom.id S) = θ := rfl

/-- Specializing along a composite is specializing twice. -/
lemma map_comp (g : T →+* U) : θ.map (g.comp f) = (θ.map f).map g := rfl

end KLRWParams

variable [CommRing S] [CommRing T] [CommRing U]
variable [DecidableEq V] [Fintype V] {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-! ## Base change of the free algebra -/

namespace KLRWFreeAlg

variable (f : S →+* T)

/-- The base change of the free algebra on the strand generators along `f : S →+* T`: it applies
`f` to the coefficients and fixes the generators. It is the lift of the generators to
`KLRWFreeAlg T P`, regarded as an `S`-algebra through `f`. -/
def map : KLRWFreeAlg S P →+* KLRWFreeAlg T P :=
  letI : Algebra S (KLRWFreeAlg T P) := Algebra.compHom _ f
  (FreeAlgebra.lift S (ι T)).toRingHom

@[simp] lemma map_ι (g : StrandGenerator P) : map f (ι S g) = ι T g :=
  letI : Algebra S (KLRWFreeAlg T P) := Algebra.compHom _ f
  FreeAlgebra.lift_ι_apply (ι T) g

@[simp] lemma map_algebraMap (c : S) :
    map f (algebraMap S (KLRWFreeAlg S P) c) = algebraMap T (KLRWFreeAlg T P) (f c) :=
  letI : Algebra S (KLRWFreeAlg T P) := Algebra.compHom _ f
  (FreeAlgebra.lift S (ι T)).commutes c

/-- Base change is `f`-semilinear. -/
@[simp] lemma map_smul (c : S) (x : KLRWFreeAlg S P) : map f (c • x) = f c • map f x := by
  rw [Algebra.smul_def, map_mul, map_algebraMap, ← Algebra.smul_def]

@[simp] lemma map_strandGenSeq (M : KLRWObject P) (ops : List (StrandGenOp P)) :
    map f (strandGenSeq S M ops) = strandGenSeq T M ops := by
  induction ops with
  | nil => exact map_ι f _
  | cons op ops ih => rw [strandGenSeq_cons, map_mul, map_ι, ih, strandGenSeq_cons]

@[simp] lemma map_dotPow (M : KLRWObject P) (p : Fin P.numStrands) (n : ℕ) :
    map f (dotPow S M p n) = dotPow T M p n :=
  map_strandGenSeq f M _

@[simp] lemma map_dotMonomial (M : KLRWObject P) (p : Fin P.numStrands) (a : ℕ)
    (q : Fin P.numStrands) (b : ℕ) :
    map f (dotMonomial S M p a q b) = dotMonomial T M p a q b :=
  map_strandGenSeq f M _

/-- Two ring homomorphisms out of the free algebra agree if they agree on scalars and on the
generators. -/
lemma ringHom_ext {A : Type*} [Semiring A] {F G : KLRWFreeAlg S P →+* A}
    (h₀ : ∀ c, F (algebraMap S _ c) = G (algebraMap S _ c)) (h₁ : ∀ g, F (ι S g) = G (ι S g)) :
    F = G := by
  ext x
  induction x using FreeAlgebra.induction with
  | grade0 c => exact h₀ c
  | grade1 g => exact h₁ g
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

@[simp] lemma map_id : map (P := P) (RingHom.id S) = RingHom.id _ :=
  ringHom_ext (fun c => by simp) (fun g => by simp)

lemma map_comp (g : T →+* U) : map (P := P) (g.comp f) = (map g).comp (map f) :=
  ringHom_ext (fun c => by simp) (fun g => by simp)

end KLRWFreeAlg

open KLRWFreeAlg (map map_strandGenSeq)

/-! ## The relations under base change -/

section Relations

variable (f : S →+* T) {x y : KLRWFreeAlg S P}

/-- Base change sends the KLRW relations without parameters to themselves. -/
lemma KLRWImplicitConRel.map (h : KLRWImplicitConRel x y) :
    KLRWImplicitConRel (map f x) (map f y) := by
  cases h with
  | dot_on_red M p hp =>
    rw [map_strandGenSeq, map_zero]
    exact .dot_on_red M p hp
  | cross_two_red M k hk =>
    rw [map_strandGenSeq, map_zero]
    exact .cross_two_red M k hk
  | bad_comp g g' hg =>
    rw [map_mul, KLRWFreeAlg.map_ι, KLRWFreeAlg.map_ι, map_zero]
    exact .bad_comp g g' hg
  | idem_left M g hg =>
    rw [map_mul, KLRWFreeAlg.map_ι, KLRWFreeAlg.map_ι]
    exact .idem_left M g hg
  | idem_right M g hg =>
    rw [map_mul, KLRWFreeAlg.map_ι, KLRWFreeAlg.map_ι]
    exact .idem_right M g hg
  | id_sum =>
    simp only [map_sum, KLRWFreeAlg.map_ι, map_one]
    exact .id_sum
  | cross_cross_comm M k l hkl =>
    rw [map_strandGenSeq, map_strandGenSeq]
    exact .cross_cross_comm M k l hkl
  | dot_dot_comm M p q =>
    rw [map_strandGenSeq, map_strandGenSeq]
    exact .dot_dot_comm M p q
  | cross_dot_far_comm M k p h₁ h₂ =>
    rw [map_strandGenSeq, map_strandGenSeq]
    exact .cross_dot_far_comm M k p h₁ h₂
  | dot_slide_left M k hk =>
    rw [map_strandGenSeq, map_strandGenSeq]
    exact .dot_slide_left M k hk
  | dot_slide_right M k hk =>
    rw [map_strandGenSeq, map_strandGenSeq]
    exact .dot_slide_right M k hk
  | bigon_far M k i j hk hij hadj =>
    rw [map_strandGenSeq, map_strandGenSeq]
    exact .bigon_far M k i j hk hij hadj
  | braid M k hk =>
    rw [map_strandGenSeq, map_strandGenSeq]
    exact .braid M k hk

/-- Base change sends the KLRW relations with parameters `θ` to those with parameters
`θ.map f`. -/
lemma KLRWExplicitConRel.map {θ : KLRWParams S Γ} (h : KLRWExplicitConRel θ x y) :
    KLRWExplicitConRel (θ.map f) (map f x) (map f y) := by
  cases h with
  | bigon_same M k i hk =>
    rw [map_strandGenSeq, map_zero]
    exact .bigon_same M k i hk
  | bigon_adjacent M k i j hij hk =>
    simp only [map_strandGenSeq, map_add, KLRWFreeAlg.map_smul]
    exact .bigon_adjacent M k i j hij hk
  | bigon_red_left M k m i hk =>
    simp only [map_strandGenSeq, KLRWFreeAlg.map_smul, map_pow, KLRWFreeAlg.map_dotPow]
    exact .bigon_red_left M k m i hk
  | bigon_red_right M k m i hk =>
    simp only [map_strandGenSeq, KLRWFreeAlg.map_smul, map_pow, KLRWFreeAlg.map_dotPow]
    exact .bigon_red_right M k m i hk
  | braid_adjacent M k i j hk =>
    simp only [map_strandGenSeq, map_sub, KLRWFreeAlg.map_smul, map_mul]
    exact .braid_adjacent M k i j hk
  | braid_red M k m i hk =>
    simp only [map_strandGenSeq, map_sub, KLRWFreeAlg.map_smul, map_mul, map_pow, map_sum,
      KLRWFreeAlg.map_dotMonomial]
    exact .braid_red M k m i hk
  | dot_cross_left M k i hk =>
    simp only [map_strandGenSeq, map_sub, KLRWFreeAlg.map_smul]
    exact .dot_cross_left M k i hk
  | dot_cross_right M k i hk =>
    simp only [map_strandGenSeq, map_sub, KLRWFreeAlg.map_smul]
    exact .dot_cross_right M k i hk

/-- Base change sends the KLRW congruence with parameters `θ` into the one with parameters
`θ.map f`. -/
lemma klrwRel_le_comap_map (θ : KLRWParams S Γ) :
    klrwRel θ P ≤ (klrwRel (θ.map f) P).comap (map f) :=
  RingCon.ringConGen_le.2 fun _ _ h => RingConGen.Rel.of _ _ <|
    h.imp (KLRWImplicitConRel.map f) (KLRWExplicitConRel.map f)

/-- Base change preserves the KLRW congruence. -/
lemma klrwRel_map {θ : KLRWParams S Γ} (h : klrwRel θ P x y) :
    klrwRel (θ.map f) P (map f x) (map f y) :=
  klrwRel_le_comap_map f θ h

end Relations

/-! ## Base change of the KLRW algebra -/

namespace KLRWAlg

variable (f : S →+* T) (θ : KLRWParams S Γ)

/-- The base change of the KLRW algebra along `f : S →+* T`: the ring homomorphism
`KLRWAlg θ P →+* KLRWAlg (θ.map f) P` induced by applying `f` to the coefficients. It fixes the
generators and is `f`-semilinear. -/
def baseChange : KLRWAlg θ P →+* KLRWAlg (θ.map f) P :=
  (klrwRel θ P).lift ((klrwRel (θ.map f) P).mk'.comp (map f)) fun _ _ h =>
    (klrwRel (θ.map f) P).eq.mpr (klrwRel_map f h)

@[simp] lemma baseChange_mk' (x : KLRWFreeAlg S P) :
    baseChange f θ ((klrwRel θ P).mk' x) = (klrwRel (θ.map f) P).mk' (map f x) :=
  rfl

/-- Base change is `f`-semilinear. -/
@[simp] lemma baseChange_smul (c : S) (a : KLRWAlg θ P) :
    baseChange f θ (c • a) = f c • baseChange f θ a := by
  obtain ⟨x, rfl⟩ := (klrwRel θ P).mk'_surjective a
  rw [← klrwRel_mk'_smul, baseChange_mk', baseChange_mk', KLRWFreeAlg.map_smul,
    klrwRel_mk'_smul]

@[simp] lemma baseChange_idemMorph (X : KLRWObject P) :
    baseChange f θ (idemMorph θ X) = idemMorph (θ.map f) X :=
  congrArg _ (KLRWFreeAlg.map_ι f _)

@[simp] lemma baseChange_wordMorph (M : KLRWObject P) (ops : List (StrandGenOp P)) :
    baseChange f θ (wordMorph θ M ops) = wordMorph (θ.map f) M ops :=
  congrArg _ (map_strandGenSeq f M ops)

/-- Base change of a combination of words maps its coefficients by `f`. -/
@[simp] lemma baseChange_wordSum (M : KLRWObject P) (x : List (S × List (StrandGenOp P))) :
    baseChange f θ (wordSum θ M x) = wordSum (θ.map f) M (x.map fun t => (f t.1, t.2)) := by
  induction x with
  | nil => simp
  | cons t x ih => simp [ih]

/-- Base change maps the morphisms from `X` to `Y` to morphisms from `X` to `Y`. -/
lemma baseChange_mem_klrwHom {X Y : KLRWObject P} {a : KLRWAlg θ P} (ha : a ∈ klrwHom θ X Y) :
    baseChange f θ a ∈ klrwHom (θ.map f) X Y := by
  rw [mem_klrwHom_iff] at ha ⊢
  rw [← baseChange_idemMorph, ← baseChange_idemMorph, ← map_mul, ← map_mul, ha]

/-- Base change along the identity is the identity. (The parameters `θ.map (RingHom.id S)` and
`θ` are equal by definition.) -/
@[simp] lemma baseChange_id (a : KLRWAlg θ P) : baseChange (RingHom.id S) θ a = a := by
  obtain ⟨x, rfl⟩ := (klrwRel θ P).mk'_surjective a
  rw [baseChange_mk', KLRWFreeAlg.map_id, RingHom.id_apply]
  rfl

/-- Base change along a composite is the composite of the base changes. (The parameters
`θ.map (g.comp f)` and `(θ.map f).map g` are equal by definition.) -/
lemma baseChange_comp (g : T →+* U) (a : KLRWAlg θ P) :
    baseChange (g.comp f) θ a = baseChange g (θ.map f) (baseChange f θ a) := by
  obtain ⟨x, rfl⟩ := (klrwRel θ P).mk'_surjective a
  rw [baseChange_mk', baseChange_mk', baseChange_mk', KLRWFreeAlg.map_comp, RingHom.comp_apply]
  rfl

end KLRWAlg

/-! ## Base change of the KLRW category -/

namespace KLRWCat

variable (f : S →+* T) (θ : KLRWParams S Γ)

/-- The base change functor `KLRWCat θ P ⥤ KLRWCat (θ.map f) P` along `f : S →+* T`: the identity
on objects, and `KLRWAlg.baseChange f θ` on morphisms. -/
def baseChange : KLRWCat θ P ⥤ KLRWCat (θ.map f) P where
  obj X := ⟨X.toKLRWObject⟩
  map g := ⟨KLRWAlg.baseChange f θ g.val, KLRWAlg.baseChange_mem_klrwHom f θ g.property⟩
  map_id X := hom_ext (KLRWAlg.baseChange_idemMorph f θ X.toKLRWObject)
  map_comp g h := hom_ext (map_mul _ h.val g.val)

@[simp] lemma baseChange_obj_toKLRWObject (X : KLRWCat θ P) :
    ((baseChange f θ).obj X).toKLRWObject = X.toKLRWObject :=
  rfl

@[simp] lemma baseChange_map_val {X Y : KLRWCat θ P} (g : X ⟶ Y) :
    ((baseChange f θ).map g).val = KLRWAlg.baseChange f θ g.val :=
  rfl

/-- The base change functor is additive, since `KLRWAlg.baseChange` is additive. -/
instance : (baseChange (P := P) f θ).Additive where
  map_add {_ _ g h} := hom_ext (map_add _ g.val h.val)

end KLRWCat

end KLRW
