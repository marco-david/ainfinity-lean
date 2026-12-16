/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.HomFrom
public import KLRW.Flip
public import Mathlib.Algebra.Module.Projective

/-!
# The complex of projective left modules of a complex of formal direct summands

Let `T` be an `IdempotentSumComplex` in the KLRW category `KLRWCat θ P`, with KLRW algebra
`A = KLRWAlg θ P`. Write `X_a` for the object of the summand `a`, `g_a ∈ e_{X_a} A e_{X_a}` for
its idempotent and `d_ab ∈ e_{X_b} A e_{X_a}` for the components. Reflecting them with the
anti-involution `KLRWAlg.flip` gives the idempotents `ĝ_a` (`leftIdem`) and the elements
`d̂_ab ∈ e_{X_a} A e_{X_b}` (`leftComponent`). The complex of projective left `A`-modules of `T`
has in degree `n` the module `P_n = ⊕_{deg a = n} A ĝ_a` (`leftModule`), realized inside the
free module `T.ι → A`, and the differential `(∂ x) b = ∑ a, x a * d̂_ab` (`leftD`).

For an object `Y`, the families `x ∈ P_n` with `e_Y x = x` correspond, by reflecting each
component, to the families of morphisms from `Y` into the summands of `T` in the image of the
idempotent (`toHomFrom`, `ofHomFrom`), and `∂` corresponds to `homD`. Since the `e_Y` add up to
`1`, the complex of left modules is exact in degree `n` as soon as the complexes of morphisms
from every object `Y` are (`exists_leftD_eq_of_forall_homFrom`).

## Main definitions

* `KLRW.leftIdem`, `KLRW.leftComponent`: the reflected idempotents and components.
* `KLRW.leftD`: the differential on `T.ι → A`.
* `KLRW.leftModule`: the projective left module `P_n` of degree `n`.
* `KLRW.leftProj`: the projection of `T.ι → A` onto `P_n`.
* `KLRW.toHomFrom`, `KLRW.ofHomFrom`: the dictionary with families of morphisms from an object.

## Main statements

* `KLRW.leftD_leftD`: `∂ ∘ ∂ = 0`.
* `KLRW.leftD_mem_leftModule`: `∂` maps `P_{n+1}` to `P_n`.
* `KLRW.exists_leftD_eq_of_forall_homFrom`: exactness of the complex of left modules from
  exactness of the complexes of morphisms from the objects.
* `KLRW.exists_leftD_eq_of_homFrom_zero`, `KLRW.exists_leftD_eq_of_forall_homFrom_zero`: the
  same in degree `0`, where there is no cycle condition.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

/-- The element `e_Y * x * e_X` is a morphism from `X` to `Y`. -/
lemma idemMorph_mul_mul_idemMorph_mem_klrwHom (X Y : KLRWObject P) (x : KLRWAlg θ P) :
    idemMorph θ Y * x * idemMorph θ X ∈ klrwHom θ X Y :=
  ⟨x, by simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    mul_assoc]⟩

/-- The reflection reverses products. -/
lemma unop_flip_mul (x y : KLRWAlg θ P) :
    (KLRWAlg.flip θ (x * y)).unop = (KLRWAlg.flip θ y).unop * (KLRWAlg.flip θ x).unop := by
  rw [map_mul, MulOpposite.unop_mul]

variable (T : IdempotentSumComplex (KLRWCat θ P))

/-! ### The reflected idempotents and components -/

/-- The reflection `ĝ_a` of the idempotent of the summand `a`: the left module `A ĝ_a` is the
projective left module of the summand `a`. -/
noncomputable def leftIdem (a : T.ι) : KLRWAlg θ P :=
  (KLRWAlg.flip θ (T.idem a).val).unop

/-- The reflection `d̂_ab ∈ e_{X_a} A e_{X_b}` of the component from the summand `a` to the
summand `b`: right multiplication by it maps `A ĝ_a` to `A ĝ_b`. -/
noncomputable def leftComponent (a b : T.ι) : KLRWAlg θ P :=
  (KLRWAlg.flip θ (T.d a b).val).unop

lemma leftIdem_mem_klrwHom (a : T.ι) :
    leftIdem T a ∈ klrwHom θ (T.obj a).toKLRWObject (T.obj a).toKLRWObject :=
  KLRWAlg.unop_flip_mem_klrwHom θ (T.idem a).property

lemma leftComponent_mem_klrwHom (a b : T.ι) :
    leftComponent T a b ∈ klrwHom θ (T.obj b).toKLRWObject (T.obj a).toKLRWObject :=
  KLRWAlg.unop_flip_mem_klrwHom θ (T.d a b).property

@[simp]
lemma leftIdem_mul_leftIdem (a : T.ι) : leftIdem T a * leftIdem T a = leftIdem T a := by
  rw [leftIdem, ← unop_flip_mul, ← KLRWCat.comp_val, T.idem_idem]

@[simp]
lemma leftIdem_mul_leftComponent (a b : T.ι) :
    leftIdem T a * leftComponent T a b = leftComponent T a b := by
  rw [leftIdem, leftComponent, ← unop_flip_mul, ← KLRWCat.comp_val, T.idem_comp_d]

@[simp]
lemma leftComponent_mul_leftIdem (a b : T.ι) :
    leftComponent T a b * leftIdem T b = leftComponent T a b := by
  rw [leftIdem, leftComponent, ← unop_flip_mul, ← KLRWCat.comp_val, T.d_comp_idem]

lemma leftComponent_eq_zero {a b : T.ι} (h : T.deg a ≠ T.deg b + 1) :
    leftComponent T a b = 0 := by
  rw [leftComponent, T.d_eq_zero a b h]
  exact congrArg MulOpposite.unop (map_zero (KLRWAlg.flip θ))

/-- The algebra element of a finite sum of morphisms is the sum of their algebra elements. -/
lemma KLRWCat.sum_val {ι : Type*} {X Y : KLRWCat θ P} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  Submodule.coe_sum _ _ _

/-- The algebra element of the zero morphism is zero. -/
@[simp]
lemma KLRWCat.zero_val {X Y : KLRWCat θ P} : (0 : X ⟶ Y).val = 0 :=
  rfl

lemma sum_leftComponent_mul_leftComponent (a c : T.ι) :
    ∑ b, leftComponent T a b * leftComponent T b c = 0 := by
  have h := congrArg (fun f => (KLRWAlg.flip θ f.val).unop) (T.sum_d_comp_d a c)
  simpa only [leftComponent, KLRWCat.sum_val, map_sum, Finset.unop_sum, KLRWCat.comp_val,
    unop_flip_mul, KLRWCat.zero_val, map_zero, MulOpposite.unop_zero] using h

/-! ### The differential -/

/-- The differential of the complex of projective left modules: `(∂ x) b = ∑ a, x a * d̂_ab`.
It is linear for the left module structure of `T.ι → A`. -/
noncomputable def leftD : (T.ι → KLRWAlg θ P) →ₗ[KLRWAlg θ P] (T.ι → KLRWAlg θ P) where
  toFun x b := ∑ a, x a * leftComponent T a b
  map_add' x y := by
    ext b
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    ext b
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

lemma leftD_apply (x : T.ι → KLRWAlg θ P) (b : T.ι) :
    leftD T x b = ∑ a, x a * leftComponent T a b := rfl

@[simp]
theorem leftD_leftD (x : T.ι → KLRWAlg θ P) : leftD T (leftD T x) = 0 := by
  ext c
  simp only [leftD_apply, Finset.sum_mul, mul_assoc, Pi.zero_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_leftComponent_mul_leftComponent, mul_zero,
    Finset.sum_const_zero]

/-! ### The projective modules -/

/-- The projective left module `P_n = ⊕_{deg a = n} A ĝ_a` of degree `n`: the families `x` in
the free module `T.ι → A` with `x a * ĝ_a = x a` for all `a` and `x a = 0` unless
`deg a = n`. -/
def leftModule (n : ℕ) : Submodule (KLRWAlg θ P) (T.ι → KLRWAlg θ P) where
  carrier := {x | (∀ a, x a * leftIdem T a = x a) ∧ ∀ a, T.deg a ≠ n → x a = 0}
  add_mem' hx hy := ⟨fun a => by simp only [Pi.add_apply, add_mul, hx.1 a, hy.1 a],
    fun a ha => by simp only [Pi.add_apply, hx.2 a ha, hy.2 a ha, add_zero]⟩
  zero_mem' := ⟨fun a => zero_mul _, fun _ _ => rfl⟩
  smul_mem' c x hx := ⟨fun a => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, hx.1 a],
    fun a ha => by simp only [Pi.smul_apply, hx.2 a ha, smul_zero]⟩

variable {T}

lemma mem_leftModule_iff {n : ℕ} {x : T.ι → KLRWAlg θ P} :
    x ∈ leftModule T n ↔ (∀ a, x a * leftIdem T a = x a) ∧ ∀ a, T.deg a ≠ n → x a = 0 :=
  Iff.rfl

lemma mul_leftIdem_of_mem_leftModule {n : ℕ} {x : T.ι → KLRWAlg θ P}
    (hx : x ∈ leftModule T n) (a : T.ι) : x a * leftIdem T a = x a :=
  hx.1 a

lemma eq_zero_of_mem_leftModule {n : ℕ} {x : T.ι → KLRWAlg θ P} (hx : x ∈ leftModule T n)
    {a : T.ι} (ha : T.deg a ≠ n) : x a = 0 :=
  hx.2 a ha

lemma mul_idemMorph_of_mul_leftIdem {a : T.ι} {y : KLRWAlg θ P} (h : y * leftIdem T a = y) :
    y * idemMorph θ (T.obj a).toKLRWObject = y := by
  rw [← h, mul_assoc, mul_idemMorph_of_mem _ (leftIdem_mem_klrwHom T a)]

lemma leftD_apply_mul_leftIdem (x : T.ι → KLRWAlg θ P) (b : T.ι) :
    leftD T x b * leftIdem T b = leftD T x b := by
  simp only [leftD_apply, Finset.sum_mul, mul_assoc, leftComponent_mul_leftIdem]

lemma mul_leftComponent_eq_zero {n : ℕ} {x : T.ι → KLRWAlg θ P} (hx : x ∈ leftModule T n)
    {a b : T.ι} (hab : T.deg a ≠ T.deg b + 1 ∨ T.deg a ≠ n) : x a * leftComponent T a b = 0 := by
  rcases hab with hab | hab
  · rw [leftComponent_eq_zero T hab, mul_zero]
  · rw [eq_zero_of_mem_leftModule hx hab, zero_mul]

theorem leftD_mem_leftModule {n : ℕ} {x : T.ι → KLRWAlg θ P} (hx : x ∈ leftModule T (n + 1)) :
    leftD T x ∈ leftModule T n :=
  ⟨leftD_apply_mul_leftIdem x, fun b hb => Finset.sum_eq_zero fun a _ =>
    mul_leftComponent_eq_zero hx (by omega)⟩

theorem leftD_eq_zero_of_mem_leftModule_zero {x : T.ι → KLRWAlg θ P}
    (hx : x ∈ leftModule T 0) : leftD T x = 0 :=
  funext fun b => Finset.sum_eq_zero fun a _ => mul_leftComponent_eq_zero hx (by omega)

variable (T) in
/-- The projection of the free module `T.ι → A` onto its direct summand `P_n`: the component at
a summand `a` of degree `n` is multiplied by `ĝ_a` on the right, the others are replaced by
zero. -/
noncomputable def leftProj (n : ℕ) : (T.ι → KLRWAlg θ P) →ₗ[KLRWAlg θ P] (T.ι → KLRWAlg θ P) where
  toFun x a := if T.deg a = n then x a * leftIdem T a else 0
  map_add' x y := by
    ext a
    by_cases h : T.deg a = n <;> simp [h, add_mul]
  map_smul' c x := by
    ext a
    by_cases h : T.deg a = n <;> simp [h, mul_assoc]

lemma leftProj_apply (n : ℕ) (x : T.ι → KLRWAlg θ P) (a : T.ι) :
    leftProj T n x a = if T.deg a = n then x a * leftIdem T a else 0 := rfl

lemma leftProj_mem_leftModule (n : ℕ) (x : T.ι → KLRWAlg θ P) : leftProj T n x ∈ leftModule T n :=
  ⟨fun a => by by_cases h : T.deg a = n <;> simp [leftProj_apply, h, mul_assoc],
    fun a ha => by simp [leftProj_apply, ha]⟩

lemma leftProj_eq_self {n : ℕ} {x : T.ι → KLRWAlg θ P} (hx : x ∈ leftModule T n) :
    leftProj T n x = x := by
  ext a
  by_cases h : T.deg a = n
  · simp [leftProj_apply, h, mul_leftIdem_of_mem_leftModule hx a]
  · simp [leftProj_apply, h, eq_zero_of_mem_leftModule hx h]

/-- The module `P_n` is projective: it is a direct summand of the free module `T.ι → A`, cut
out by the projection `leftProj`. -/
instance instProjectiveLeftModule (n : ℕ) : Module.Projective (KLRWAlg θ P) (leftModule T n) :=
  Module.Projective.of_split (leftModule T n).subtype
    ((leftProj T n).codRestrict (leftModule T n) (leftProj_mem_leftModule n))
    (LinearMap.ext fun x => Subtype.ext (leftProj_eq_self x.property))

/-! ### The dictionary with families of morphisms from an object -/

variable (T) in
/-- The family of morphisms from the object `Y` into the summands of `T` given by a family `x`
of elements of `A`: the component at `a` is the reflection of `e_Y * x a * e_{X_a}`. On the
families `x ∈ P_n` with `e_Y x = x` it is inverse to `ofHomFrom`. -/
noncomputable def toHomFrom (Y : KLRWObject P) (x : T.ι → KLRWAlg θ P) :
    T.HomFrom (KLRWCat.of θ Y) := fun a =>
  ⟨(KLRWAlg.flip θ (idemMorph θ Y * x a * idemMorph θ (T.obj a).toKLRWObject)).unop,
    KLRWAlg.unop_flip_mem_klrwHom θ (idemMorph_mul_mul_idemMorph_mem_klrwHom _ _ _)⟩

variable (T) in
/-- The family of elements of `A` given by a family of morphisms from the object `Y` into the
summands of `T`: the component at `a` is the reflection of the morphism `z a`. -/
noncomputable def ofHomFrom (Y : KLRWObject P) (z : T.HomFrom (KLRWCat.of θ Y)) :
    T.ι → KLRWAlg θ P :=
  fun a => (KLRWAlg.flip θ (z a).val).unop

variable {Y : KLRWObject P}

lemma ofHomFrom_apply (z : T.HomFrom (KLRWCat.of θ Y)) (a : T.ι) :
    ofHomFrom T Y z a = (KLRWAlg.flip θ (z a).val).unop := rfl

lemma ofHomFrom_injective : Function.Injective (ofHomFrom T Y) := fun z w h =>
  funext fun a => KLRWCat.hom_ext <| by
    simpa only [ofHomFrom_apply, KLRWAlg.unop_flip_unop_flip] using
      congrArg (fun y => (KLRWAlg.flip θ y).unop) (congrFun h a)

lemma ofHomFrom_toHomFrom (x : T.ι → KLRWAlg θ P) (a : T.ι) :
    ofHomFrom T Y (toHomFrom T Y x) a =
      idemMorph θ Y * x a * idemMorph θ (T.obj a).toKLRWObject :=
  KLRWAlg.unop_flip_unop_flip θ _

lemma ofHomFrom_toHomFrom_of_mem {n : ℕ} {x : T.ι → KLRWAlg θ P} (hx : x ∈ leftModule T n) :
    ofHomFrom T Y (toHomFrom T Y x) = idemMorph θ Y • x := by
  ext a
  rw [ofHomFrom_toHomFrom, mul_assoc, mul_idemMorph_of_mul_leftIdem (hx.1 a)]
  rfl

lemma ofHomFrom_homD (z : T.HomFrom (KLRWCat.of θ Y)) :
    ofHomFrom T Y (T.homD S _ z) = leftD T (ofHomFrom T Y z) := by
  ext b
  simp only [ofHomFrom_apply, IdempotentSumComplex.homD_apply, KLRWCat.sum_val,
    KLRWCat.comp_val, map_sum, Finset.unop_sum, unop_flip_mul, leftD_apply, leftComponent]

lemma ofHomFrom_homIdem (z : T.HomFrom (KLRWCat.of θ Y)) (a : T.ι) :
    ofHomFrom T Y (T.homIdem S _ z) a = ofHomFrom T Y z a * leftIdem T a := by
  simp only [ofHomFrom_apply, IdempotentSumComplex.homIdem_apply, KLRWCat.comp_val,
    unop_flip_mul, leftIdem]

lemma ofHomFrom_mem_leftModule {n : ℕ} {z : T.HomFrom (KLRWCat.of θ Y)}
    (hn : ∀ a, T.deg a ≠ n → z a = 0) (hz : T.homIdem S _ z = z) :
    ofHomFrom T Y z ∈ leftModule T n :=
  ⟨fun a => by rw [← ofHomFrom_homIdem (S := S), hz], fun a ha => by
    rw [ofHomFrom_apply, hn a ha]
    exact congrArg MulOpposite.unop (map_zero (KLRWAlg.flip θ))⟩

lemma toHomFrom_leftD (x : T.ι → KLRWAlg θ P) :
    toHomFrom T Y (leftD T x) = T.homD S _ (toHomFrom T Y x) := by
  refine ofHomFrom_injective (funext fun b => ?_)
  rw [ofHomFrom_homD, ofHomFrom_toHomFrom]
  simp only [leftD_apply, ofHomFrom_toHomFrom, Finset.mul_sum, Finset.sum_mul, mul_assoc,
    idemMorph_mul_of_mem _ (leftComponent_mem_klrwHom T _ _),
    mul_idemMorph_of_mem _ (leftComponent_mem_klrwHom T _ _)]

lemma homIdem_toHomFrom {x : T.ι → KLRWAlg θ P} (hx : ∀ a, x a * leftIdem T a = x a) :
    T.homIdem S _ (toHomFrom T Y x) = toHomFrom T Y x := by
  refine ofHomFrom_injective (funext fun a => ?_)
  rw [ofHomFrom_homIdem, ofHomFrom_toHomFrom, mul_assoc, mul_assoc,
    idemMorph_mul_of_mem _ (leftIdem_mem_klrwHom T a), hx, mul_assoc (idemMorph θ Y),
    mul_idemMorph_of_mul_leftIdem (hx a)]

lemma toHomFrom_apply_eq_zero {x : T.ι → KLRWAlg θ P} {a : T.ι} (ha : x a = 0) :
    toHomFrom T Y x a = 0 :=
  KLRWCat.hom_ext <| by
    simp only [toHomFrom, ha, mul_zero, zero_mul, map_zero]
    rfl

/-! ### Exactness -/

/-- **Exactness object by object.** If, for every object `Y`, the part `e_Y x` of `x` is the
boundary of an element of `P_{n+1}`, then so is `x`, because the `e_Y` add up to `1`. -/
theorem exists_leftD_eq_of_forall_idemMorph_smul {n : ℕ} {x : T.ι → KLRWAlg θ P}
    (h : ∀ Y : KLRWObject P, ∃ w ∈ leftModule T (n + 1), leftD T w = idemMorph θ Y • x) :
    ∃ w ∈ leftModule T (n + 1), leftD T w = x := by
  choose w hw hwx using h
  refine ⟨∑ Y, w Y, Submodule.sum_mem _ fun Y _ => hw Y, ?_⟩
  rw [map_sum, Finset.sum_congr rfl fun Y _ => hwx Y, ← Finset.sum_smul,
    completeOrthogonalIdempotents_idemMorph.complete, one_smul]

/-- **Transfer at one object.** Let `x ∈ P_n`. If the family of morphisms from `Y` given by `x`
is `homD` of a family of degree `n + 1` in the image of `homIdem`, then `e_Y x` is the boundary
of an element of `P_{n+1}`. -/
theorem exists_leftD_eq_idemMorph_smul {n : ℕ} {x : T.ι → KLRWAlg θ P} (hx : x ∈ leftModule T n)
    {w : T.HomFrom (KLRWCat.of θ Y)} (hn : ∀ a, T.deg a ≠ n + 1 → w a = 0)
    (hw : T.homIdem S _ w = w) (hwx : T.homD S _ w = toHomFrom T Y x) :
    ∃ w ∈ leftModule T (n + 1), leftD T w = idemMorph θ Y • x :=
  ⟨ofHomFrom T Y w, ofHomFrom_mem_leftModule hn hw, by
    rw [← ofHomFrom_homD, hwx, ofHomFrom_toHomFrom_of_mem hx]⟩

/-- **Exactness of the complex of left modules.** If, for every object `Y`, every cycle of
degree `n` in the image of `homIdem` in the complex of morphisms from `Y` is the boundary of an
element of degree `n + 1` of the image, then every cycle in `P_n` is the boundary of an element
of `P_{n+1}`. -/
theorem exists_leftD_eq_of_forall_homFrom {n : ℕ}
    (h : ∀ (Y : KLRWObject P) (z : T.HomFrom (KLRWCat.of θ Y)), (∀ a, T.deg a ≠ n → z a = 0) →
      T.homIdem S _ z = z → T.homD S _ z = 0 →
      ∃ w : T.HomFrom (KLRWCat.of θ Y), (∀ a, T.deg a ≠ n + 1 → w a = 0) ∧
        T.homIdem S _ w = w ∧ T.homD S _ w = z)
    {x : T.ι → KLRWAlg θ P} (hx : x ∈ leftModule T n) (hd : leftD T x = 0) :
    ∃ w ∈ leftModule T (n + 1), leftD T w = x := by
  refine exists_leftD_eq_of_forall_idemMorph_smul fun Y => ?_
  obtain ⟨w, hn, hw, hwx⟩ := h Y (toHomFrom T Y x)
    (fun a ha => toHomFrom_apply_eq_zero (hx.2 a ha)) (homIdem_toHomFrom hx.1)
    (by rw [← toHomFrom_leftD, hd]; exact funext fun a => toHomFrom_apply_eq_zero rfl)
  exact exists_leftD_eq_idemMorph_smul hx hn hw hwx

/-- **Degree `0` at one object.** If every family `z` of degree `0` in the image of `homIdem`
in the complex of morphisms from `Y` is `homD` of a family of degree `1` in the image, then
every `x ∈ P_0` with `e_Y x = x` is the boundary of an element of `P_1`. -/
theorem exists_leftD_eq_of_homFrom_zero
    (h : ∀ z : T.HomFrom (KLRWCat.of θ Y), (∀ a, T.deg a ≠ 0 → z a = 0) →
      T.homIdem S _ z = z →
      ∃ w : T.HomFrom (KLRWCat.of θ Y), (∀ a, T.deg a ≠ 1 → w a = 0) ∧
        T.homIdem S _ w = w ∧ T.homD S _ w = z)
    {x : T.ι → KLRWAlg θ P} (hx : x ∈ leftModule T 0) (hY : idemMorph θ Y • x = x) :
    ∃ w ∈ leftModule T 1, leftD T w = x := by
  obtain ⟨w, hn, hw, hwx⟩ := h (toHomFrom T Y x)
    (fun a ha => toHomFrom_apply_eq_zero (hx.2 a ha)) (homIdem_toHomFrom hx.1)
  rw [← hY]
  exact exists_leftD_eq_idemMorph_smul hx hn hw hwx

/-- **Degree `0`.** If, for every object `Y`, every family `z` of degree `0` in the image of
`homIdem` is `homD` of a family of degree `1` in the image, then the differential from `P_1` to
`P_0` is onto. -/
theorem exists_leftD_eq_of_forall_homFrom_zero
    (h : ∀ (Y : KLRWObject P) (z : T.HomFrom (KLRWCat.of θ Y)), (∀ a, T.deg a ≠ 0 → z a = 0) →
      T.homIdem S _ z = z →
      ∃ w : T.HomFrom (KLRWCat.of θ Y), (∀ a, T.deg a ≠ 1 → w a = 0) ∧
        T.homIdem S _ w = w ∧ T.homD S _ w = z)
    {x : T.ι → KLRWAlg θ P} (hx : x ∈ leftModule T 0) :
    ∃ w ∈ leftModule T 1, leftD T w = x :=
  exists_leftD_eq_of_forall_homFrom (fun Y z hn hz _ => h Y z hn hz) hx
    (leftD_eq_zero_of_mem_leftModule_zero hx)

end KLRW
