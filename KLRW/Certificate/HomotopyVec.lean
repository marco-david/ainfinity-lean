/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Homotopy
public import KLRW.Certificate.Soundness
public import KLRW.Exactness.HomFrom
public import KLRW.Exactness.LeftModule

/-! # Raw families as families of morphisms

A raw family (`KLRW.Certificate.RawVec`, `KLRW/Certificate/Homotopy.lean`) describes a family of
morphisms from an object `Y` into the summands of the complex of a raw certificate. This file
interprets raw families, and shows that the operations of the homotopy checks on them are the
operations of the complex of morphisms from `Y`.

## Main definitions

* `KLRW.Certificate.RawVec.toHomFrom`: the family of morphisms of a raw family.

## Main statements

* `KLRW.Certificate.RawVec.toHomFrom_applyD`, `toHomFrom_applyIdem`, `toHomFrom_precomp_of_val`,
  `toHomFrom_eq_zero_of_isZero`: the operations and the zero test on raw families, interpreted.
* `KLRW.Certificate.straightAt_straightTable`: the table of the check holds the straightened
  basis elements. `RawVec.toHomFrom_termsVec` and `RawVec.toHomFrom_straightAt` deduce that using
  it does not change a family.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory IdempotentSumComplex KLRW.Straightening

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
  [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {cert : RawCertificate S V numRed}

/-! ## The table of straightened basis elements -/

section Table

omit [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
/-- Dots in front of a basis element give a basis element. -/
lemma comp_dots_conormalWord (st : List (StrandData V numRed)) (c c' : S) (ds ds' w : List ℕ) :
    RawElt.comp [(c, ⟨st, ds.map .dot⟩)] [(c', conormalWord st ds' w)] =
      [(c * c', conormalWord st (ds' ++ ds) w)] := by
  simp [RawElt.comp, conormalWord, endState_map_dot]

omit [Fintype V] in
/-- Every value of a table built like `straightTable` from a table whose values are the
straightened basis elements of their words is the straightened basis element of its word. -/
lemma eq_normalize_of_getElem?_foldl {st : List (StrandData V numRed)} {ws : List (List ℕ)}
    {m : Std.HashMap (List ℕ) (RawElt S V numRed)}
    (hm : ∀ v x, m[v]? = some x → x = normalize θ P [(1, conormalWord st [] v)])
    {v : List ℕ} {x : RawElt S V numRed}
    (h : (ws.foldl (fun m v => if m.contains v then m
      else m.insert v (normalize θ P [(1, conormalWord st [] v)])) m)[v]? = some x) :
    x = normalize θ P [(1, conormalWord st [] v)] := by
  induction ws generalizing m with
  | nil => exact hm v x h
  | cons w ws ih =>
    refine ih (fun u y hu => ?_) h
    dsimp only at hu
    split_ifs at hu
    · exact hm u y hu
    · rw [Std.HashMap.getElem?_insert] at hu
      split_ifs at hu with hwu
      · obtain rfl := beq_iff_eq.1 hwu
        exact (Option.some_inj.1 hu).symm
      · exact hm u y hu

omit [Fintype V] in
/-- **The table of the check.** Looking up a word in a table made by `straightTable` gives the
straightened basis element of the word. -/
lemma straightAt_straightTable (st : List (StrandData V numRed)) (ws : List (List ℕ))
    (v : List ℕ) : straightAt θ P (straightTable θ P st ws) st v =
      normalize θ P [(1, conormalWord st [] v)] := by
  unfold straightAt
  split
  · next x hx => exact eq_normalize_of_getElem?_foldl (by simp) hx
  · rfl

/-- Dots in front of a straightened basis element of the table give the basis element with these
dots. -/
lemma interp_comp_straightAt (st : List (StrandData V numRed)) (ws : List (List ℕ)) (c : S)
    (ds w : List ℕ) :
    RawElt.interp θ P (RawElt.comp [(c, ⟨st, ds.map .dot⟩)]
        (straightAt θ P (straightTable θ P st ws) st w)) =
      RawElt.interp θ P [(c, conormalWord st ds w)] := by
  rw [RawElt.interp_comp, straightAt_straightTable, interp_normalize, ← RawElt.interp_comp,
    comp_dots_conormalWord, mul_one, List.nil_append]

end Table

/-! ## Interpretation of raw families -/

section Interp

/-- The summands of the complex of a checked certificate have decidable equality: they are the
indices of the summands of the certificate. -/
instance (hcert : cert.check θ P = true) :
    DecidableEq (cert.toIdempotentSumComplexOfCheck θ P hcert).ι :=
  inferInstanceAs (DecidableEq (Fin cert.summands.length))

variable (hcert : cert.check θ P = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

/-- The family of morphisms from `Y` into the summands of the complex of a checked certificate
given by a raw family `x`: its component at the summand `a` is the interpretation of the
component of `x` at `a`, cut down to a morphism from `Y` to the object of `a` by the idempotents
of the two objects. For a raw family whose elements go from `Y` to the states of their summands,
this changes nothing. -/
noncomputable def RawVec.toHomFrom (x : RawVec S V numRed) : (𝕋).HomFrom (KLRWCat.of θ Y) :=
  fun a => ⟨idemMorph θ ((𝕋).obj a).toKLRWObject *
    RawElt.interp θ P (x.component (Fin.val (n := cert.summands.length) a)) * idemMorph θ Y,
    idemMorph_mul_mul_idemMorph_mem_klrwHom Y _ _⟩

variable {hcert Y}

lemma RawVec.toHomFrom_apply_val (x : RawVec S V numRed) (a : (𝕋).ι) :
    (x.toHomFrom hcert Y a).val = idemMorph θ ((𝕋).obj a).toKLRWObject *
      RawElt.interp θ P (x.component (Fin.val (n := cert.summands.length) a)) * idemMorph θ Y := rfl

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- A morphism from `M` to `N` moves the idempotent of `N` to the idempotent of `M`. -/
lemma idemMorph_mul_mul_of_mem {M N : KLRWObject P} {D : KLRWAlg θ P} (hD : D ∈ klrwHom θ M N)
    (f : KLRWAlg θ P) : idemMorph θ N * (D * f) = D * (idemMorph θ M * f) := by
  rw [← mul_assoc, idemMorph_mul_of_mem _ hD, ← mul_assoc, mul_idemMorph_of_mem _ hD]

lemma RawVec.homFrom_ext {z w : (𝕋).HomFrom (KLRWCat.of θ Y)}
    (h : ∀ a : (𝕋).ι, (z a).val = (w a).val) : z = w :=
  funext fun a => KLRWCat.hom_ext (h a)

/-- Raw families whose components have the same interpretations have the same family of
morphisms. -/
lemma RawVec.toHomFrom_congr {x y : RawVec S V numRed}
    (h : ∀ c, RawElt.interp θ P (x.component c) = RawElt.interp θ P (y.component c)) :
    RawVec.toHomFrom hcert Y x = RawVec.toHomFrom hcert Y y :=
  RawVec.homFrom_ext fun a => by rw [RawVec.toHomFrom_apply_val, RawVec.toHomFrom_apply_val, h]

omit [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawVec.interp_component_cons (t : ℕ × RawElt S V numRed) (x : RawVec S V numRed) (c : ℕ) :
    RawElt.interp θ P (RawVec.component (t :: x) c) =
      (if t.1 = c then RawElt.interp θ P t.2 else 0) + RawElt.interp θ P (x.component c) := by
  rw [RawVec.component_cons, RawElt.interp_append, apply_ite (RawElt.interp θ P),
    RawElt.interp_nil]

omit [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawVec.interp_component_singleton (c : ℕ) (w : RawElt S V numRed) (a : ℕ) :
    RawElt.interp θ P (RawVec.component [(c, w)] a) =
      if c = a then RawElt.interp θ P w else 0 := by
  rw [RawVec.interp_component_cons, RawVec.component_nil, RawElt.interp_nil, add_zero]

@[simp]
lemma RawVec.toHomFrom_nil : RawVec.toHomFrom hcert Y [] = 0 :=
  RawVec.homFrom_ext fun a => by
    rw [RawVec.toHomFrom_apply_val, RawVec.component_nil, RawElt.interp_nil, mul_zero, zero_mul]
    rfl

lemma RawVec.toHomFrom_singleton_apply_val (c : ℕ) (w : RawElt S V numRed)
    (a : (𝕋).ι) :
    (RawVec.toHomFrom hcert Y [(c, w)] a).val = if c = a.1 then
      idemMorph θ ((𝕋).obj a).toKLRWObject * RawElt.interp θ P w * idemMorph θ Y else 0 := by
  rw [RawVec.toHomFrom_apply_val, RawVec.interp_component_singleton]
  split_ifs <;> simp

lemma RawVec.toHomFrom_cons (t : ℕ × RawElt S V numRed) (x : RawVec S V numRed) :
    RawVec.toHomFrom hcert Y (t :: x) =
      RawVec.toHomFrom hcert Y [t] + RawVec.toHomFrom hcert Y x :=
  RawVec.homFrom_ext fun a => by
    change _ = (RawVec.toHomFrom hcert Y [t] a).val + (RawVec.toHomFrom hcert Y x a).val
    rw [RawVec.toHomFrom_apply_val, RawVec.toHomFrom_apply_val, RawVec.toHomFrom_apply_val,
      RawVec.interp_component_cons t x, RawVec.interp_component_cons t [], RawVec.component_nil,
      RawElt.interp_nil, add_zero, mul_add, add_mul]

lemma RawVec.toHomFrom_append (x y : RawVec S V numRed) :
    RawVec.toHomFrom hcert Y (x ++ y) =
      RawVec.toHomFrom hcert Y x + RawVec.toHomFrom hcert Y y := by
  induction x with
  | nil => rw [List.nil_append, RawVec.toHomFrom_nil, zero_add]
  | cons t x ih =>
    rw [List.cons_append, RawVec.toHomFrom_cons, ih, RawVec.toHomFrom_cons t x, add_assoc]

lemma RawVec.toHomFrom_flatMap {α : Type*} (g : α → RawVec S V numRed) (l : List α) :
    RawVec.toHomFrom hcert Y (l.flatMap g) =
      (l.map fun t => RawVec.toHomFrom hcert Y (g t)).sum := by
  induction l with
  | nil => exact RawVec.toHomFrom_nil
  | cons t l ih => rw [List.flatMap_cons, RawVec.toHomFrom_append, ih, List.map_cons, List.sum_cons]

lemma RawVec.toHomFrom_map_smul (c : S) (x : RawVec S V numRed) :
    RawVec.toHomFrom hcert Y (x.map fun t => (t.1, RawElt.smul c t.2)) =
      c • RawVec.toHomFrom hcert Y x := by
  induction x with
  | nil => rw [List.map_nil, RawVec.toHomFrom_nil, smul_zero]
  | cons t x ih =>
    rw [List.map_cons, RawVec.toHomFrom_cons, ih, RawVec.toHomFrom_cons t x, smul_add]
    congr 1
    refine RawVec.homFrom_ext fun a => ?_
    rw [Pi.smul_apply, Submodule.coe_smul, RawVec.toHomFrom_singleton_apply_val,
      RawVec.toHomFrom_singleton_apply_val, RawElt.interp_smul]
    split_ifs <;> simp

/-- A raw family with one component is the sum of its terms. -/
lemma RawVec.toHomFrom_singleton_cons (c : ℕ) (t : S × RawWord V numRed) (x : RawElt S V numRed) :
    RawVec.toHomFrom hcert Y [(c, t :: x)] =
      RawVec.toHomFrom hcert Y [(c, [t])] + RawVec.toHomFrom hcert Y [(c, x)] := by
  rw [← RawVec.toHomFrom_append]
  refine RawVec.toHomFrom_congr fun b => ?_
  simp only [List.singleton_append, RawVec.interp_component_cons, RawVec.component_nil,
    RawElt.interp_nil, add_zero, RawElt.interp_cons]
  split_ifs <;> simp

/-- A raw family all of whose terms are in a submodule is in it. -/
lemma RawVec.toHomFrom_mem_of_forall {p : Submodule S ((𝕋).HomFrom (KLRWCat.of θ Y))}
    {x : RawVec S V numRed} (h : ∀ t ∈ x, RawVec.toHomFrom hcert Y [t] ∈ p) :
    RawVec.toHomFrom hcert Y x ∈ p := by
  induction x with
  | nil => rw [RawVec.toHomFrom_nil]; exact zero_mem _
  | cons t x ih =>
    rw [RawVec.toHomFrom_cons]
    exact add_mem (h t List.mem_cons_self) (ih fun u hu => h u (List.mem_cons_of_mem t hu))

/-- A raw family with one component whose interpretation is zero gives the zero family. -/
lemma RawVec.toHomFrom_singleton_eq_zero (c : ℕ) {x : RawElt S V numRed}
    (hx : RawElt.interp θ P x = 0) : RawVec.toHomFrom hcert Y [(c, x)] = 0 :=
  (RawVec.toHomFrom_congr fun b => by
    simp [RawVec.interp_component_singleton, hx]).trans RawVec.toHomFrom_nil

/-- A raw family with one element, which is a morphism into the summand `a`, is a family with one
nonzero entry. -/
lemma RawVec.toHomFrom_singleton_eq_single {Z : KLRWObject P} (a : (𝕋).ι)
    {r : RawElt S V numRed} {m : KLRWAlg θ P} (hm : m ∈ klrwHom θ Z ((𝕋).obj a).toKLRWObject)
    (hr : RawElt.interp θ P r = m) :
    RawVec.toHomFrom hcert Z [(Fin.val (n := cert.summands.length) a, r)] =
      Pi.single (M := fun b => KLRWCat.of θ Z ⟶ (𝕋).obj b) a ⟨m, hm⟩ := by
  refine RawVec.homFrom_ext fun b => ?_
  rw [RawVec.toHomFrom_singleton_apply_val]
  by_cases h : a = b
  · subst h
    rw [ite_eq_left rfl, Pi.single_eq_same, hr, idemMorph_mul_of_mem _ hm,
      mul_idemMorph_of_mem _ hm]
  · rw [ite_eq_right fun e => h (Fin.ext e), Pi.single_eq_of_ne (Ne.symm h)]
    rfl

/-- The difference of raw families is the difference of their families of morphisms. -/
lemma RawVec.toHomFrom_sub (x y : RawVec S V numRed) :
    RawVec.toHomFrom hcert Y (x.sub y) =
      RawVec.toHomFrom hcert Y x - RawVec.toHomFrom hcert Y y := by
  rw [RawVec.sub, RawVec.toHomFrom_append, RawVec.toHomFrom_map_smul, neg_one_smul,
    sub_eq_add_neg]

omit [Fintype V] in
/-- **The table of the zero test.** The zero test of a raw family, which straightens with a
table, tests whether every component straightens to zero one generator at a time. -/
lemma RawVec.isZero_eq_all (x : RawVec S V numRed) :
    RawVec.isZero θ P x =
      (x.map (·.1)).dedup.all fun c => (normalizeStepwise θ P (x.component c)).isZero := by
  rw [RawVec.isZero_eq_all_components, RawVec.components, List.all_map]
  rfl

/-- Every component of a raw family that passes the zero test is zero in the algebra. -/
lemma RawVec.interp_component_eq_zero_of_isZero {x : RawVec S V numRed}
    (h : RawVec.isZero θ P x = true) (c : ℕ) : RawElt.interp θ P (x.component c) = 0 := by
  rw [RawVec.isZero_eq_all] at h
  by_cases hc : c ∈ (x.map (·.1)).dedup
  · exact interp_eq_zero_of_isZero_normalizeStepwise θ (List.all_eq_true.1 h c hc)
  · rw [RawVec.component_eq_nil (mt List.mem_dedup.2 hc), RawElt.interp_nil]

/-- A raw family that straightens to zero gives the zero family. -/
lemma RawVec.toHomFrom_eq_zero_of_isZero {x : RawVec S V numRed}
    (h : RawVec.isZero θ P x = true) : RawVec.toHomFrom hcert Y x = 0 :=
  RawVec.homFrom_ext fun a => by
    rw [RawVec.toHomFrom_apply_val, RawVec.interp_component_eq_zero_of_isZero h, mul_zero,
      zero_mul]
    rfl

/-- Composing a raw family after a raw element `u` from `Z` to `Z'` is precomposition with the
morphism given by `u`. -/
lemma RawVec.toHomFrom_precomp_of_val {Z Z' : KLRWObject P} {u : RawElt S V numRed}
    {U : KLRWCat.of θ Z ⟶ KLRWCat.of θ Z'} (hU : U.val = RawElt.interp θ P u)
    (x : RawVec S V numRed) :
    RawVec.toHomFrom hcert Z (RawVec.precomp u x) =
      homPrecomp S U (RawVec.toHomFrom hcert Z' x) := by
  induction x with
  | nil => rw [RawVec.precomp, List.map_nil, RawVec.toHomFrom_nil, RawVec.toHomFrom_nil, map_zero]
  | cons t x ih =>
    rw [RawVec.precomp, List.map_cons, RawVec.toHomFrom_cons, ← RawVec.precomp, ih,
      RawVec.toHomFrom_cons t x, map_add]
    congr 1
    refine RawVec.homFrom_ext fun a => ?_
    rw [homPrecomp_apply, KLRWCat.comp_val, RawVec.toHomFrom_singleton_apply_val,
      RawVec.toHomFrom_singleton_apply_val, RawElt.interp_comp, ← hU]
    split_ifs
    · rw [mul_assoc _ (idemMorph θ Z'), idemMorph_mul_of_mem _ U.2, mul_assoc, mul_assoc,
        mul_assoc, mul_idemMorph_of_mem _ U.2]
    · rw [zero_mul]

/-- Composing a raw family after a raw element `u` from `Y` to `Y` is precomposition with the
endomorphism of `Y` given by `u`. -/
lemma RawVec.toHomFrom_precomp {u : RawElt S V numRed}
    {U : KLRWCat.of θ Y ⟶ KLRWCat.of θ Y} (hU : U.val = RawElt.interp θ P u)
    (x : RawVec S V numRed) :
    RawVec.toHomFrom hcert Y (RawVec.precomp u x) =
      homPrecomp S U (RawVec.toHomFrom hcert Y x) :=
  RawVec.toHomFrom_precomp_of_val hU x

omit [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawVec.interp_component_map {α : Type*} (l : List α) (g : α → ℕ)
    (f : α → RawElt S V numRed) (b : ℕ) :
    RawElt.interp θ P (RawVec.component (l.map fun y => (g y, f y)) b) =
      ((l.filter fun y => g y = b).map fun y => RawElt.interp θ P (f y)).sum := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons, RawVec.interp_component_cons, ih, List.filter_cons]
    by_cases h : g y = b <;> simp [h]

/-- A raw family is the family of its components, each replaced by a raw element with the same
interpretation. -/
lemma RawVec.toHomFrom_eq_map_dedup (x : RawVec S V numRed) (f : ℕ → RawElt S V numRed)
    (hf : ∀ c, RawElt.interp θ P (f c) = RawElt.interp θ P (x.component c)) :
    RawVec.toHomFrom hcert Y x =
      RawVec.toHomFrom hcert Y ((x.map (·.1)).dedup.map fun c => (c, f c)) :=
  RawVec.toHomFrom_congr fun b => by
    rw [RawVec.interp_component_map (g := fun c => c), List.filter_eq, List.map_replicate,
      List.sum_replicate, (List.nodup_dedup _).count]
    split_ifs with h
    · rw [one_smul, hf]
    · rw [zero_smul, RawVec.component_eq_nil (mt List.mem_dedup.2 h), RawElt.interp_nil]

omit [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawVec.interp_component_applyD_singleton (c : ℕ) (w : RawElt S V numRed) (b : ℕ) :
    RawElt.interp θ P (RawVec.component (RawVec.applyD cert [(c, w)]) b) =
      RawElt.interp θ P (cert.dElt c b) * RawElt.interp θ P w := by
  simp only [RawVec.applyD, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    RawVec.interp_component_map, RawElt.interp_comp, List.sum_map_mul_right,
    RawCertificate.interp_dElt]

/-- A raw family at an index out of range gives the zero family. -/
lemma RawVec.toHomFrom_singleton_of_le {c : ℕ} (hc : cert.summands.length ≤ c)
    (w : RawElt S V numRed) : RawVec.toHomFrom hcert Y [(c, w)] = 0 :=
  RawVec.homFrom_ext fun a => by
    rw [RawVec.toHomFrom_singleton_apply_val, ite_eq_right (by have := a.2; omega)]
    rfl

lemma RawVec.toHomFrom_applyD_singleton (c : ℕ) (w : RawElt S V numRed) :
    RawVec.toHomFrom hcert Y (RawVec.applyD cert [(c, w)]) =
      (𝕋).homD S _ (RawVec.toHomFrom hcert Y [(c, w)]) := by
  by_cases hc : c < cert.summands.length
  · obtain ⟨a₀, rfl⟩ : ∃ a₀ : (𝕋).ι, Fin.val (n := cert.summands.length) a₀ = c :=
      ⟨⟨c, hc⟩, rfl⟩
    refine RawVec.homFrom_ext fun b => ?_
    rw [homD_apply, Submodule.coe_sum, Finset.sum_eq_single a₀]
    · rw [KLRWCat.comp_val, RawVec.toHomFrom_apply_val, RawVec.toHomFrom_singleton_apply_val,
        ite_eq_left rfl, RawVec.interp_component_applyD_singleton]
      simp only [mul_assoc]
      exact idemMorph_mul_mul_of_mem ((𝕋).d a₀ b).2 _
    · intro a _ ha
      rw [KLRWCat.comp_val, RawVec.toHomFrom_singleton_apply_val,
        ite_eq_right fun h => ha (Fin.ext h.symm), mul_zero]
    · simp
  · rw [RawVec.toHomFrom_singleton_of_le (not_lt.1 hc), map_zero, RawVec.applyD,
      List.flatMap_singleton, outgoing_eq_nil_of_check hcert (not_lt.1 hc), List.map_nil,
      RawVec.toHomFrom_nil]

/-- The differential of raw families is the differential of their families of morphisms. -/
lemma RawVec.toHomFrom_applyD (x : RawVec S V numRed) :
    RawVec.toHomFrom hcert Y (RawVec.applyD cert x) =
      (𝕋).homD S _ (RawVec.toHomFrom hcert Y x) := by
  induction x with
  | nil => rw [RawVec.applyD, List.flatMap_nil, RawVec.toHomFrom_nil, map_zero]
  | cons t x ih =>
    rw [← List.singleton_append, RawVec.applyD_append, RawVec.toHomFrom_append,
      RawVec.toHomFrom_append, map_add, ih, ← Prod.mk.eta (p := t),
      RawVec.toHomFrom_applyD_singleton]

lemma RawVec.toHomFrom_applyIdem_singleton (c : ℕ) (w : RawElt S V numRed) :
    RawVec.toHomFrom hcert Y (RawVec.applyIdem cert [(c, w)]) =
      (𝕋).homIdem S _ (RawVec.toHomFrom hcert Y [(c, w)]) := by
  by_cases hc : c < cert.summands.length
  · have he : RawVec.applyIdem cert [(c, w)] = [(c, w.comp cert.summands[c].idem)] := by
      simp [RawVec.applyIdem, List.getElem?_eq_getElem hc]
    refine RawVec.homFrom_ext fun a => ?_
    rw [he, homIdem_apply, KLRWCat.comp_val, RawVec.toHomFrom_singleton_apply_val,
      RawVec.toHomFrom_singleton_apply_val]
    split_ifs with h
    · subst h
      rw [RawElt.interp_comp]
      simp only [mul_assoc]
      exact idemMorph_mul_mul_of_mem ((𝕋).idem a).2 _
    · rw [mul_zero]
  · rw [RawVec.toHomFrom_singleton_of_le (not_lt.1 hc), map_zero]
    simp [RawVec.applyIdem, List.getElem?_eq_none (not_lt.1 hc)]

/-- Composing raw families with the idempotents is the idempotent on their families of
morphisms. -/
lemma RawVec.toHomFrom_applyIdem (x : RawVec S V numRed) :
    RawVec.toHomFrom hcert Y (RawVec.applyIdem cert x) =
      (𝕋).homIdem S _ (RawVec.toHomFrom hcert Y x) := by
  induction x with
  | nil => rw [RawVec.applyIdem, List.filterMap_nil, RawVec.toHomFrom_nil, map_zero]
  | cons t x ih =>
    rw [← List.singleton_append, RawVec.applyIdem_append, RawVec.toHomFrom_append,
      RawVec.toHomFrom_append, map_add, ih, ← Prod.mk.eta (p := t),
      RawVec.toHomFrom_applyIdem_singleton]

/-- The family built from the straightened basis elements of the table is the family of the
expansion. -/
lemma RawVec.toHomFrom_termsVec (st : List (StrandData V numRed)) (ws : List (List ℕ))
    (bd : List (RawBoundaryTerm S)) :
    RawVec.toHomFrom hcert Y (termsVec θ P (straightTable θ P st ws) st bd) =
      RawVec.toHomFrom hcert Y (boundaryVec st bd) :=
  RawVec.toHomFrom_congr fun c => by
    simp only [termsVec, boundaryVec, RawVec.interp_component_map, interp_comp_straightAt]

/-- A straightened basis element of the table has the family of the basis element. -/
lemma RawVec.toHomFrom_straightAt (st : List (StrandData V numRed)) (ws : List (List ℕ)) (c : ℕ)
    (v : List ℕ) :
    RawVec.toHomFrom hcert Y [(c, straightAt θ P (straightTable θ P st ws) st v)] =
      RawVec.toHomFrom hcert Y [(c, [(1, conormalWord st [] v)])] :=
  RawVec.toHomFrom_congr fun b => by
    rw [RawVec.interp_component_singleton, RawVec.interp_component_singleton,
      straightAt_straightTable, interp_normalize]

end Interp

end KLRW.Certificate
