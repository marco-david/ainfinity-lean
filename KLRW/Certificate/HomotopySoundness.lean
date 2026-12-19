/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Conormal
public import KLRW.Basis.DotPolynomial
public import KLRW.Basis.Enumeration
public import KLRW.Certificate.Homotopy
public import KLRW.Certificate.Soundness
public import KLRW.Exactness.HomFrom
public import KLRW.Exactness.LeftModule

/-! # Soundness of the homotopy check

`KLRW/Certificate/Homotopy.lean` defines the data of a homotopy at a state `Y` on the morphisms
from `Y` into the complex of a raw certificate (`KLRW.Certificate.RawStateHomotopy`) and the
finite check `KLRW.Certificate.checkStateHomotopy`. This file proves that a homotopy that passes
the check gives a contracting homotopy (with defects, in general) of the complex of morphisms
from `Y` into the complex `T` of the certificate.

## Main definitions

* `CategoryTheory.IdempotentSumComplex.homPrecomp`: precomposition with an endomorphism of `Y`,
  on the families of morphisms from `Y` into the summands of `T`.
* `KLRW.Certificate.RawVec.toHomFrom`: the family of morphisms of a raw family.
* `KLRW.Certificate.dotsHom`: the endomorphism $y^{ds}$ of `Y` given by dots.
* `KLRW.Certificate.homBasis`: the basis of the families of morphisms from `Y` into the summands
  of `T`, made of the bases `KLRW.conormalBasis` of the summands.
* `KLRW.Certificate.dotlessIndex`: the index of the basis element without dots under a basis
  element; `homBasis_eq_homPrecomp_dotlessIndex` writes a basis element as this one, composed
  with dots.
* `KLRW.Certificate.dotsExtension`: the linear map given on the basis elements without dots by
  raw families, extended to the other basis elements by composing with the dots.

## Main statements

* `KLRW.Certificate.RawVec.toHomFrom_applyD`, `toHomFrom_applyIdem`, `toHomFrom_precomp`,
  `toHomFrom_sub`, `toHomFrom_eq_zero_of_isZero`: the operations on raw families are the
  operations on families of morphisms.
* `KLRW.Certificate.straightAt_straightTable`: the table of straightened basis elements of the
  check holds the straightened basis elements; so `KLRW.Certificate.termsVec` and
  `KLRW.Certificate.boundaryVec` give the same family (`RawVec.toHomFrom_termsVec`), and
  collecting the terms of an expansion does not change its family
  (`RawVec.toHomFrom_collectTerms`).
* `KLRW.Certificate.homD_eq_dotsExtension`: for a checked homotopy, the differential is given on
  the basis by the boundaries of the entries, extended by the dots.
* `KLRW.Certificate.dotsExtension_homPrecomp`: `dotsExtension` commutes with the dots at `Y`.
* `KLRW.Certificate.exists_homotopy_add_defect_of_checkStateHomotopy`: a checked homotopy gives
  `S`-linear maps `h` and `r` with `D h + h D + r = G`, given on the basis by the images and the
  defects of the homotopy.
* `KLRW.Certificate.hasContractingHomotopy_of_checkStateHomotopy`: if all defects are empty,
  `h` is a contracting homotopy, `D h + h D = G`.

## Proof

The identity `D h + h D + r = G` is linear, so it suffices to check it on the basis elements
$ψ_{\bar v}\, y^e$. All maps involved commute with the dots $y^e$ at `Y`: `D` and `G` by
associativity, `h` and `r` by construction. So it suffices to check it on the basis elements
$ψ_{\bar v}$ without dots. There the check of the entry of `(a, v)` gives, after interpretation,
that `D ψ_{\bar v}` is the combination of basis elements of the boundary, and that
`D (image) + h (boundary) + defect = G ψ_{\bar v}`.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory IdempotentSumComplex KLRW.Straightening

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
  [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {cert : RawCertificate S V numRed}

/-! ## Components of raw families -/

section Component

omit [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]

@[simp]
lemma RawVec.component_nil (c : ℕ) : RawVec.component ([] : RawVec S V numRed) c = [] := rfl

lemma RawVec.component_cons (t : ℕ × RawElt S V numRed) (x : RawVec S V numRed) (c : ℕ) :
    RawVec.component (t :: x) c = (if t.1 = c then t.2 else []) ++ RawVec.component x c :=
  List.flatMap_cons

lemma RawVec.component_append (x y : RawVec S V numRed) (c : ℕ) :
    RawVec.component (x ++ y) c = RawVec.component x c ++ RawVec.component y c :=
  List.flatMap_append

/-- The component of a raw family at an index that does not occur in it is empty. -/
lemma RawVec.component_eq_nil {x : RawVec S V numRed} {c : ℕ} (h : c ∉ x.map (·.1)) :
    RawVec.component x c = [] := by
  refine List.flatMap_eq_nil_iff.2 fun t ht => ite_eq_right fun e => h ?_
  exact List.mem_map.2 ⟨t, ht, e⟩

end Component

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

/-- The difference of raw families is the difference of their families of morphisms. -/
lemma RawVec.toHomFrom_sub (x y : RawVec S V numRed) :
    RawVec.toHomFrom hcert Y (x.sub y) =
      RawVec.toHomFrom hcert Y x - RawVec.toHomFrom hcert Y y := by
  rw [RawVec.sub, RawVec.toHomFrom_append, RawVec.toHomFrom_map_smul, neg_one_smul,
    sub_eq_add_neg]

/-- Folding `&&` over the values of a test is the conjunction of the test over the list. -/
lemma _root_.List.foldl_and_eq_and_all {α : Type*} (g : α → Bool) (l : List α) (b : Bool) :
    l.foldl (fun b a => b && g a) b = (b && l.all g) := by
  induction l generalizing b <;> simp [*, Bool.and_assoc]

omit [Fintype V] in
/-- **The table of the zero test.** The zero test of a raw family, which straightens with a
table, tests whether every component straightens to zero one generator at a time. -/
lemma RawVec.isZero_eq_all (x : RawVec S V numRed) :
    RawVec.isZero θ P x =
      (x.map (·.1)).dedup.all fun c => (normalizeStepwise θ P (x.component c)).isZero := by
  rw [← Bool.true_and (List.all _ _), ← List.foldl_and_eq_and_all, RawVec.isZero]
  refine (List.foldl_hom Prod.fst fun r c => ?_).symm
  obtain ⟨_ | _, T⟩ := r
  · rfl
  · dsimp only
    rw [← normalizeStepwiseWith_fst (x.component c) T]
    generalize normalizeStepwiseWith (x.component c) T = p
    rfl

/-- A raw family that straightens to zero gives the zero family. -/
lemma RawVec.toHomFrom_eq_zero_of_isZero {x : RawVec S V numRed}
    (h : RawVec.isZero θ P x = true) : RawVec.toHomFrom hcert Y x = 0 :=
  RawVec.homFrom_ext fun a => by
    rw [RawVec.isZero_eq_all] at h
    have h0 : RawElt.interp θ P (x.component (Fin.val (n := cert.summands.length) a)) = 0 := by
      by_cases ha : Fin.val (n := cert.summands.length) a ∈ (x.map (·.1)).dedup
      · exact interp_eq_zero_of_isZero_normalizeStepwise θ (List.all_eq_true.1 h _ ha)
      · rw [RawVec.component_eq_nil (mt List.mem_dedup.2 ha), RawElt.interp_nil]
    rw [RawVec.toHomFrom_apply_val, h0, mul_zero, zero_mul]
    rfl

/-- Composing a raw family after a raw element `u` from `Y` to `Y` is precomposition with the
endomorphism of `Y` given by `u`. -/
lemma RawVec.toHomFrom_precomp {u : RawElt S V numRed}
    {U : KLRWCat.of θ Y ⟶ KLRWCat.of θ Y} (hU : U.val = RawElt.interp θ P u)
    (x : RawVec S V numRed) :
    RawVec.toHomFrom hcert Y (RawVec.precomp u x) =
      homPrecomp S U (RawVec.toHomFrom hcert Y x) := by
  induction x with
  | nil => rw [RawVec.precomp, List.map_nil, RawVec.toHomFrom_nil, map_zero]
  | cons t x ih =>
    rw [RawVec.precomp, List.map_cons, RawVec.toHomFrom_cons, ← RawVec.precomp, ih,
      RawVec.toHomFrom_cons t x, map_add]
    congr 1
    refine RawVec.homFrom_ext fun a => ?_
    rw [homPrecomp_apply, KLRWCat.comp_val, RawVec.toHomFrom_singleton_apply_val,
      RawVec.toHomFrom_singleton_apply_val, RawElt.interp_comp, ← hU]
    split_ifs
    · rw [mul_assoc _ (idemMorph θ Y), idemMorph_mul_of_mem _ U.2, mul_assoc, mul_assoc,
        mul_assoc, mul_idemMorph_of_mem _ U.2]
    · rw [zero_mul]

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

omit [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawVec.interp_component_applyD_singleton (c : ℕ) (w : RawElt S V numRed) (b : ℕ) :
    RawElt.interp θ P (RawVec.component (RawVec.applyD cert [(c, w)]) b) =
      RawElt.interp θ P (cert.dElt c b) * RawElt.interp θ P w := by
  simp only [RawVec.applyD, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    RawVec.interp_component_map, RawElt.interp_comp, List.sum_map_mul_right,
    RawCertificate.interp_dElt]

/-- A checked certificate has no components with source `c` out of range. -/
lemma outgoing_eq_nil_of_check (hcert : cert.check θ P = true) {c : ℕ}
    (hc : cert.summands.length ≤ c) : cert.outgoing c = [] :=
  List.filter_eq_nil_iff.2 fun x hx hxc => by
    have := src_lt_of_checkComponent
      (checkComponent_of_mem (RawCertificate.check_eq_true_iff.1 hcert).2.1 hx)
    simp only [decide_eq_true_eq] at hxc
    omega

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
    obtain ⟨c, w⟩ := t
    have he : RawVec.applyD cert ((c, w) :: x) =
        RawVec.applyD cert [(c, w)] ++ RawVec.applyD cert x := by
      simp [RawVec.applyD]
    rw [he, RawVec.toHomFrom_append, ih, RawVec.toHomFrom_cons (c, w) x, map_add,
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
      change _ = ((𝕋).idem a).val * _
      rw [RawElt.interp_comp]
      change _ * (((𝕋).idem a).val * _) * _ = _
      rw [← mul_assoc, idemMorph_mul_of_mem _ ((𝕋).idem a).2, ← mul_assoc,
        ← mul_assoc _ (idemMorph θ _), mul_idemMorph_of_mem _ ((𝕋).idem a).2, mul_assoc]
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
    obtain ⟨c, w⟩ := t
    have he : RawVec.applyIdem cert ((c, w) :: x) =
        RawVec.applyIdem cert [(c, w)] ++ RawVec.applyIdem cert x := by
      simp only [RawVec.applyIdem, List.filterMap_cons, List.filterMap_nil]
      cases cert.summands[c]? <;> rfl
    rw [he, RawVec.toHomFrom_append, ih, RawVec.toHomFrom_cons (c, w) x, map_add,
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


/-! ## Dots and the basis -/

section Basis

omit [DecidableRel Γ.Adj] [DecidableEq S]

variable (θ) in
/-- The endomorphism $y^{ds}$ of the object `Y` of the KLRW category: dots at the positions
`ds`. -/
noncomputable def dotsHom (Y : KLRWObject P) (ds : List (Fin P.numStrands)) :
    KLRWCat.of θ Y ⟶ KLRWCat.of θ Y :=
  KLRWCat.homOfOps (ds.map .dot) (by simpa using strandGenSeqEnd_map_dot_append Y ds [])

variable (Y : KLRWObject P)

lemma dotsHom_val (ds : List (Fin P.numStrands)) :
    (dotsHom θ Y ds).val = wordMorph θ Y (ds.map .dot) := rfl

@[simp]
lemma dotsHom_nil : dotsHom θ Y [] = 𝟙 _ :=
  KLRWCat.hom_ext rfl

/-- Composing dots is concatenating them. -/
lemma dotsHom_comp_dotsHom (ds ds' : List (Fin P.numStrands)) :
    dotsHom θ Y ds ≫ dotsHom θ Y ds' = dotsHom θ Y (ds' ++ ds) :=
  KLRWCat.hom_ext (by
    rw [KLRWCat.comp_val, dotsHom_val, dotsHom_val, dotsHom_val, List.map_append,
      wordMorph_mul_wordMorph θ Y Y (by simpa using strandGenSeqEnd_map_dot_append Y ds [])])

/-- The dots only depend on their number at each position. -/
lemma dotsHom_eq_of_count_eq {ds ds' : List (Fin P.numStrands)}
    (h : ∀ p, ds.count p = ds'.count p) : dotsHom θ Y ds = dotsHom θ Y ds' :=
  KLRWCat.hom_ext (by
    simpa [dotsHom_val] using wordMorph_map_dot_append_of_perm (θ := θ) Y
      (List.perm_iff_count.2 h) [])

/-- Composing a basis element with dots at black positions of its source gives a basis
element. -/
lemma dotsHom_comp_conormalBasis {X : KLRWObject P} (i : normalIndexSet X Y)
    {ds : List (Fin P.numStrands)} (hds : ∀ p ∈ ds, (Y.strandSeq p).color ≠ .red) :
    ∃ j : normalIndexSet X Y, j.1 = (fun p => i.1.1 p + ds.count p, i.1.2) ∧
      dotsHom θ Y ds ≫ (conormalBasis θ Y X i : KLRWCat.of θ Y ⟶ KLRWCat.of θ X) =
        conormalBasis θ Y X j := by
  refine ⟨⟨(fun p => i.1.1 p + ds.count p, i.1.2), i.2.1, i.2.2.1, i.2.2.2.1, fun p hp => ?_⟩,
    rfl, KLRWCat.hom_ext ?_⟩
  · change i.1.1 p + ds.count p = 0
    rw [i.2.2.2.2 p hp, List.count_eq_zero_of_not_mem fun h => hds p h hp]
  · have hL := count_flatMap_finRange_replicate i.1.1
    rw [KLRWCat.comp_val, dotsHom_val, coe_conormalBasis i hL,
      conormalMorph_mul_wordMorph_map_dot, coe_conormalBasis _ (fun p => ?_)]
    rw [List.count_append, hL]

/-- The basis of the families of morphisms from `Y` into the summands of `T`: the basis
elements $ψ_{\bar v}\, y^e$ (`KLRW.conormalBasis`) at each summand. -/
noncomputable def homBasis (T : IdempotentSumComplex (KLRWCat θ P)) :
    Module.Basis (Σ a : T.ι, normalIndexSet (T.obj a).toKLRWObject Y) S
      (T.HomFrom (KLRWCat.of θ Y)) :=
  Pi.basis fun a => conormalBasis θ Y (T.obj a).toKLRWObject

lemma homBasis_apply (T : IdempotentSumComplex (KLRWCat θ P)) [DecidableEq T.ι]
    (β : Σ a : T.ι, normalIndexSet (T.obj a).toKLRWObject Y) :
    homBasis Y T β =
      Pi.single (M := fun a => KLRWCat.of θ Y ⟶ T.obj a) β.1 (conormalBasis θ Y _ β.2) :=
  Pi.basis_apply _ _

/-- Precomposing a basis element with dots at black positions gives a basis element. -/
lemma homPrecomp_dotsHom_homBasis (T : IdempotentSumComplex (KLRWCat θ P)) (a : T.ι)
    (i : normalIndexSet (T.obj a).toKLRWObject Y) {ds : List (Fin P.numStrands)}
    (hds : ∀ p ∈ ds, (Y.strandSeq p).color ≠ .red) :
    ∃ j : normalIndexSet (T.obj a).toKLRWObject Y, j.1 = (fun p => i.1.1 p + ds.count p, i.1.2) ∧
      homPrecomp S (dotsHom θ Y ds) (homBasis Y T ⟨a, i⟩) = homBasis Y T ⟨a, j⟩ := by
  classical
  obtain ⟨j, hj, he⟩ := dotsHom_comp_conormalBasis Y i hds
  refine ⟨j, hj, ?_⟩
  rw [homBasis_apply, homBasis_apply, homPrecomp_single]
  exact congrArg _ he

/-- The positions of the list with `e p` entries `p` are black, if `e` vanishes at the red
positions. -/
lemma color_ne_red_of_mem_flatMap {e : Fin P.numStrands → ℕ}
    (he : ∀ p, (Y.strandSeq p).color = .red → e p = 0) :
    ∀ p ∈ (List.finRange P.numStrands).flatMap (fun q => List.replicate (e q) q),
      (Y.strandSeq p).color ≠ .red := fun p hp hr => by
  have := List.count_pos_iff.2 hp
  rw [count_flatMap_finRange_replicate, he p hr] at this
  exact Nat.lt_irrefl 0 this

variable {Y} in
/-- The index of the basis element $ψ_{\bar v}$ without dots under the basis element
$ψ_{\bar v}\, y^e$ with index `i`: the index `i` with all exponents `0`. -/
def dotlessIndex {X : KLRWObject P} (i : normalIndexSet X Y) : normalIndexSet X Y :=
  ⟨(0, i.1.2), i.2.1, i.2.2.1, i.2.2.2.1, fun _ _ => rfl⟩

/-- A basis element $ψ_{\bar v}\, y^e$ is the basis element $ψ_{\bar v}$ without dots,
precomposed with the dots $y^e$. -/
lemma homBasis_eq_homPrecomp_dotlessIndex (T : IdempotentSumComplex (KLRWCat θ P)) (a : T.ι)
    (i : normalIndexSet (T.obj a).toKLRWObject Y) :
    homBasis Y T ⟨a, i⟩ = homPrecomp S
      (dotsHom θ Y ((List.finRange P.numStrands).flatMap fun p => List.replicate (i.1.1 p) p))
      (homBasis Y T ⟨a, dotlessIndex i⟩) := by
  obtain ⟨j, hj, he⟩ := homPrecomp_dotsHom_homBasis Y T a (dotlessIndex i)
    (color_ne_red_of_mem_flatMap Y i.2.2.2.2)
  obtain rfl : j = i := Subtype.ext (hj.trans (Prod.ext (funext fun p => by
    simp [dotlessIndex, count_flatMap_finRange_replicate]) rfl))
  exact he.symm

omit [DecidableEq V] in
lemma toOps?_map_dot (ds : List (Fin P.numStrands)) :
    toOps? P ((ds.map (·.val)).map RawGen.dot) = some (ds.map .dot) := by
  induction ds with
  | nil => rfl
  | cons p ds ih =>
    simp only [List.map_cons, toOps?_cons, RawGen.toOp?_dot_val, ih]
    rfl

/-- The raw word of dots at `Y` is the word of dots. -/
lemma interp_mk_map_dot (ds : List (Fin P.numStrands)) :
    RawWord.interp θ P ⟨Y.toList, (ds.map (·.val)).map RawGen.dot⟩ =
      wordMorph θ Y (ds.map .dot) := by
  rw [RawWord.interp_mk_toList, interpGens_of_toOps?_eq_some θ (toOps?_map_dot ds)]

/-- The raw word `conormalWord` is the reflected normal diagram `KLRW.conormalMorph`. -/
lemma interp_conormalWord (ds : List (Fin P.numStrands)) (v : List (Fin (P.numStrands - 1))) :
    RawWord.interp θ P (conormalWord Y.toList (ds.map (·.val)) (v.map (·.val))) =
      conormalMorph θ Y ds v := by
  have hv : (v.map (·.val)).reverse.map RawGen.cross = (v.reverse.map (·.val)).map RawGen.cross :=
    by simp only [List.map_reverse]
  rw [conormalWord, RawWord.interp_mk_toList, hv, interpGens_of_toOps?_eq_some θ
    (toOps?_append_of_eq (toOps?_map_cross v.reverse) (toOps?_map_dot ds)), conormalMorph,
    List.map_reverse]

end Basis


/-! ## Linear maps given by their values on the basis without dots -/

section Extension

variable (hcert : cert.check θ P = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

variable {hcert Y}

/-- The basis element $c\, ψ_{\bar v}\, y^{ds}$ at the summand `a`, as a raw family. -/
lemma RawVec.toHomFrom_conormalWord (a : (𝕋).ι) (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y)
    {ds : List (Fin P.numStrands)} (hds : ∀ p, ds.count p = i.1.1 p) (c : S) :
    RawVec.toHomFrom hcert Y [(Fin.val (n := cert.summands.length) a,
        [(c, conormalWord Y.toList (ds.map (·.val)) (i.1.2.map (·.val)))])] =
      c • homBasis Y (𝕋) ⟨a, i⟩ := by
  classical
  have hm : conormalMorph θ Y ds i.1.2 ∈ klrwHom θ Y ((𝕋).obj a).toKLRWObject :=
    coe_conormalBasis (θ := θ) i hds ▸ (conormalBasis θ Y _ i).2
  refine RawVec.homFrom_ext fun b => ?_
  rw [RawVec.toHomFrom_singleton_apply_val, homBasis_apply]
  by_cases h : a = b
  · subst h
    rw [ite_eq_left rfl, Pi.smul_apply, Pi.single_eq_same]
    change _ = c • (conormalBasis θ Y _ i : KLRWAlg θ P)
    rw [coe_conormalBasis i hds, RawElt.interp_singleton, interp_conormalWord, mul_smul_comm,
      smul_mul_assoc, idemMorph_mul_of_mem _ hm, mul_idemMorph_of_mem _ hm]
  · rw [ite_eq_right fun e => h (Fin.ext e), Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm h),
      smul_zero]
    rfl

variable (hcert Y) in
/-- The `S`-linear map on the families of morphisms from `Y` that takes the basis element
$ψ_{\bar v}\, y^e$ at the summand `a` to the family of the raw family `f a v`, composed with the
dots $y^e$. It commutes with the dots at `Y` (`dotsExtension_homPrecomp`). -/
noncomputable def dotsExtension (f : ℕ → List ℕ → RawVec S V numRed) :
    (𝕋).HomFrom (KLRWCat.of θ Y) →ₗ[S] (𝕋).HomFrom (KLRWCat.of θ Y) :=
  (homBasis Y (𝕋)).constr S fun β => homPrecomp S
    (dotsHom θ Y ((List.finRange P.numStrands).flatMap fun p => List.replicate (β.2.1.1 p) p))
    (RawVec.toHomFrom hcert Y (f (Fin.val (n := cert.summands.length) β.1) (β.2.1.2.map (·.val))))

/-- The value of `dotsExtension f` on a basis element, for any list of dots with the right
number of dots at each position. -/
lemma dotsExtension_homBasis (f : ℕ → List ℕ → RawVec S V numRed) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) {ds : List (Fin P.numStrands)}
    (hds : ∀ p, ds.count p = i.1.1 p) :
    dotsExtension hcert Y f (homBasis Y (𝕋) ⟨a, i⟩) = homPrecomp S (dotsHom θ Y ds)
      (RawVec.toHomFrom hcert Y
        (f (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)))) := by
  rw [dotsExtension, Module.Basis.constr_basis, dotsHom_eq_of_count_eq (ds' := ds) Y fun p => by
    rw [count_flatMap_finRange_replicate, hds]]

/-- The value of `dotsExtension f` on a basis element, as a raw family. -/
lemma dotsExtension_homBasis_eq_toHomFrom (f : ℕ → List ℕ → RawVec S V numRed) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) {ds : List (Fin P.numStrands)}
    (hds : ∀ p, ds.count p = i.1.1 p) :
    dotsExtension hcert Y f (homBasis Y (𝕋) ⟨a, i⟩) = RawVec.toHomFrom hcert Y
      (RawVec.precomp [(1, ⟨Y.toList, (ds.map (·.val)).map RawGen.dot⟩)]
        (f (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)))) := by
  rw [dotsExtension_homBasis f a i hds, RawVec.toHomFrom_precomp]
  rw [RawElt.interp_singleton, one_smul, interp_mk_map_dot, dotsHom_val]

/-- `dotsExtension f` commutes with the dots at black positions of `Y`. -/
lemma dotsExtension_homPrecomp (f : ℕ → List ℕ → RawVec S V numRed)
    {ds : List (Fin P.numStrands)} (hds : ∀ p ∈ ds, (Y.strandSeq p).color ≠ .red)
    (z : (𝕋).HomFrom (KLRWCat.of θ Y)) :
    dotsExtension hcert Y f (homPrecomp S (dotsHom θ Y ds) z) =
      homPrecomp S (dotsHom θ Y ds) (dotsExtension hcert Y f z) := by
  suffices key : (dotsExtension hcert Y f).comp (homPrecomp S (T := 𝕋) (dotsHom θ Y ds)) =
      (homPrecomp S (T := 𝕋) (dotsHom θ Y ds)).comp (dotsExtension hcert Y f) from
    LinearMap.congr_fun key z
  refine (homBasis Y (𝕋)).ext fun β => ?_
  obtain ⟨a, i⟩ := β
  obtain ⟨j, hj, he⟩ := homPrecomp_dotsHom_homBasis Y (𝕋) a i hds
  have hL := count_flatMap_finRange_replicate i.1.1
  simp only [LinearMap.comp_apply]
  rw [he, dotsExtension_homBasis f a i hL, homPrecomp_homPrecomp, dotsHom_comp_dotsHom,
    dotsExtension_homBasis f a j (ds := _ ++ ds) fun p => by rw [hj, List.count_append, hL], hj]

end Extension

/-! ## Reading off the check -/

section Check

omit [CommRing S] [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawStateHomotopy.entry?_spec {hom : RawStateHomotopy S V numRed} {a : ℕ} {v : List ℕ}
    {en : RawHomotopyEntry S V numRed} (h : hom.entry? a v = some en) :
    en ∈ hom.entries ∧ en.src = a ∧ en.word = v := by
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨List.mem_of_find?_eq_some h, hp⟩

omit [CommRing S] [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawStateHomotopy.image_eq_of_entry? {hom : RawStateHomotopy S V numRed} {a : ℕ}
    {v : List ℕ} {en : RawHomotopyEntry S V numRed} (h : hom.entry? a v = some en) :
    hom.image a v = boundaryVec hom.state en.image := by
  rw [RawStateHomotopy.image, RawStateHomotopy.imageTerms, h]
  rfl

omit [CommRing S] [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawStateHomotopy.boundaryTerms_eq_of_entry? {hom : RawStateHomotopy S V numRed} {a : ℕ}
    {v : List ℕ} {en : RawHomotopyEntry S V numRed} (h : hom.entry? a v = some en) :
    hom.boundaryTerms a v = en.boundary := by
  rw [RawStateHomotopy.boundaryTerms, h]
  rfl

omit [CommRing S] [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawStateHomotopy.defect_eq_of_entry? {hom : RawStateHomotopy S V numRed} {a : ℕ}
    {v : List ℕ} {en : RawHomotopyEntry S V numRed} (h : hom.entry? a v = some en) :
    hom.defect a v = en.defect := by
  rw [RawStateHomotopy.defect, h]
  rfl

omit [Fintype V] [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] in
/-- A term passes `checkBoundaryTerm` if and only if its target is a summand, its word is a basis
word from the state of the summand, and its dots are at black positions. -/
lemma checkBoundaryTerm_eq_true_iff {st : List (StrandData V numRed)} {t : RawBoundaryTerm S} :
    checkBoundaryTerm cert st t = true ↔ ∃ s, cert.summands[t.tgt]? = some s ∧
      isBasisWord s.state st t.word = true ∧
        ∀ p ∈ t.dots, p < st.length ∧ isRedAt st p = false := by
  unfold checkBoundaryTerm
  cases cert.summands[t.tgt]? <;> simp

variable (hcert : cert.check θ P = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

variable {hcert Y} {hom : RawStateHomotopy S V numRed}

/-- The crossing word of an index of the basis of the morphisms from `Y` to a summand is a
basis word from the state of the summand to the state `Y`. -/
lemma map_val_mem_basisWords {st : List (StrandData V numRed)} (hY : Y.toList = st) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    i.1.2.map (·.val) ∈
      basisWords cert.summands[Fin.val (n := cert.summands.length) a].state st := by
  rw [← cert.toIdempotentSumComplexOfCheck_obj_toList θ P hcert, ← hY]
  exact (mem_basisWords_toList_iff _ _ _).2 ⟨i.1.2, rfl, i.2.1, i.2.2.1, i.2.2.2.1⟩

/-- The loop of `checkEntries` and `checkKoszulComparison`: if every basis word from the state
of a summand to the state of `hom` has an entry that passes the test `test`, then every basis
element without dots has an entry that passes `test`. -/
lemma exists_entry_of_all_basisWords (hY : Y.toList = hom.state)
    {test : RawSummand S V numRed → RawHomotopyEntry S V numRed → Bool}
    (h : ((List.range cert.summands.length).all fun a =>
      match cert.summands[a]? with
      | some s => (basisWords s.state hom.state).all fun v =>
          match hom.entry? a v with
          | some e => test s e
          | none => false
      | none => false) = true) (a : (𝕋).ι) (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    ∃ e, hom.entry? (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)) = some e ∧
      test cert.summands[Fin.val (n := cert.summands.length) a] e = true := by
  have h1 := List.all_eq_true.1 h _ (List.mem_range.2 a.2)
  rw [List.getElem?_eq_getElem a.2, List.all_eq_true] at h1
  have h2 := h1 _ (map_val_mem_basisWords hY a i)
  cases he : hom.entry? (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)) with
  | none => simp [he] at h2
  | some en => exact ⟨en, rfl, by simpa [he] using h2⟩

/-- A checked homotopy has a checked entry for every basis element without dots. -/
lemma exists_checkEntry (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopy θ P cert hom = true) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    ∃ en, hom.entry? (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)) = some en ∧
      checkEntry θ P cert hom
        (straightTable θ P hom.state (hom.entries.map (·.word))) en = true := by
  simp only [checkStateHomotopy, checkEntries, allAsync_eq_all, Bool.and_eq_true] at hhom
  exact exists_entry_of_all_basisWords (test := fun _ e => checkEntry θ P cert hom _ e) hY
    hhom.2 a i

/-- A checked term of a boundary is a multiple of a basis element. -/
lemma exists_homBasis_of_checkBoundaryTerm (hY : Y.toList = hom.state) {t : RawBoundaryTerm S}
    (ht : checkBoundaryTerm cert hom.state t = true) :
    ∃ (a : (𝕋).ι) (j : normalIndexSet ((𝕋).obj a).toKLRWObject Y) (ds : List (Fin P.numStrands)),
      Fin.val (n := cert.summands.length) a = t.tgt ∧ j.1.2.map (·.val) = t.word ∧
        ds.map (·.val) = t.dots ∧ ∀ p, ds.count p = j.1.1 p := by
  obtain ⟨tgt, coeff, dots, word⟩ := t
  obtain ⟨s, hs, hw, hd⟩ := checkBoundaryTerm_eq_true_iff.1 ht
  dsimp only at hs hw hd ⊢
  obtain ⟨htgt, rfl⟩ := List.getElem?_eq_some_iff.1 hs
  obtain ⟨a, rfl⟩ : ∃ a : (𝕋).ι, Fin.val (n := cert.summands.length) a = tgt :=
    ⟨⟨tgt, htgt⟩, rfl⟩
  rw [isBasisWord_iff_mem, ← cert.toIdempotentSumComplexOfCheck_obj_toList θ P hcert, ← hY,
    mem_basisWords_toList_iff] at hw
  obtain ⟨w, hw, hn, hc, he⟩ := hw
  lift dots to List (Fin P.numStrands) using fun p hp =>
    (KLRWObject.length_toList Y) ▸ hY ▸ (hd p hp).1 with ds
  refine ⟨a, ⟨(fun p => ds.count p, w), hn, hc, he, fun p hp => ?_⟩, ds, rfl, hw, rfl,
    fun p => rfl⟩
  refine List.count_eq_zero_of_not_mem fun hm => ?_
  have hr := (hd p.val (List.mem_map_of_mem hm)).2
  rw [← hY, isRedAt_toList Y p p.2, hp] at hr
  simp at hr

end Check

/-! ## Collecting the terms of an expansion -/

section Collect

omit [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] in
lemma boundaryVec_cons (st : List (StrandData V numRed)) (t : RawBoundaryTerm S)
    (bd : List (RawBoundaryTerm S)) :
    boundaryVec st (t :: bd) =
      (t.tgt, [(t.coeff, conormalWord st t.dots t.word)]) :: boundaryVec st bd :=
  rfl

omit [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] in
lemma boundaryVec_append (st : List (StrandData V numRed)) (bd bd' : List (RawBoundaryTerm S)) :
    boundaryVec st (bd ++ bd') = boundaryVec st bd ++ boundaryVec st bd' :=
  List.map_append

omit [DecidableEq V] [DecidableRel Γ.Adj] in
lemma toOps?_map_dot_eq_none {ds : List ℕ} {p : ℕ} (hp : p ∈ ds) (hn : P.numStrands ≤ p) :
    toOps? P (ds.map .dot) = none := by
  induction ds with
  | nil => simp at hp
  | cons q ds ih =>
    rw [List.map_cons, toOps?_cons]
    rcases List.mem_cons.1 hp with rfl | hp
    · simp [RawGen.toOp?, not_lt.2 hn]
    · rw [ih hp]
      cases (RawGen.dot q).toOp? P <;> rfl

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- A raw word of dots only depends on the number of dots at each position. -/
lemma interp_map_dot_of_perm (st : List (StrandData V numRed)) {ds ds' : List ℕ}
    (h : ds.Perm ds') :
    RawWord.interp θ P ⟨st, ds.map .dot⟩ = RawWord.interp θ P ⟨st, ds'.map .dot⟩ := by
  by_cases hex : ∃ M : KLRWObject P, M.toList = st
  · obtain ⟨M, rfl⟩ := hex
    by_cases hr : ∀ p ∈ ds, p < P.numStrands
    · lift ds' to List (Fin P.numStrands) using fun p hp => hr p (h.symm.subset hp) with l'
      lift ds to List (Fin P.numStrands) using hr with l
      rw [interp_mk_map_dot, interp_mk_map_dot, ← dotsHom_val, ← dotsHom_val,
        dotsHom_eq_of_count_eq M fun p => ?_]
      rw [← List.count_map_of_injective l _ Fin.val_injective p, h.count_eq,
        List.count_map_of_injective l' _ Fin.val_injective p]
    · obtain ⟨p, hp, hn⟩ : ∃ p ∈ ds, P.numStrands ≤ p := by simpa using hr
      rw [RawWord.interp_of_toOps?_eq_none θ (w := ⟨_, ds.map .dot⟩) (toOps?_map_dot_eq_none hp hn),
        RawWord.interp_of_toOps?_eq_none θ (w := ⟨_, ds'.map .dot⟩)
          (toOps?_map_dot_eq_none (h.subset hp) hn)]
  · rw [RawWord.interp_of_forall_ne θ fun M hM => hex ⟨M, hM⟩,
      RawWord.interp_of_forall_ne θ fun M hM => hex ⟨M, hM⟩]

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- The raw word of a basis element is its crossings after its dots. -/
lemma interp_conormalWord_eq_mul (st : List (StrandData V numRed)) (ds w : List ℕ) :
    RawWord.interp θ P (conormalWord st ds w) =
      RawWord.interp θ P ⟨st, w.reverse.map .cross⟩ * RawWord.interp θ P ⟨st, ds.map .dot⟩ := by
  simp only [RawWord.interp_mul_interp, endState_map_dot, ↓reduceIte]
  rfl

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- The raw word of a basis element only depends on the number of dots at each position. -/
lemma interp_conormalWord_of_perm (st : List (StrandData V numRed)) {ds ds' : List ℕ}
    (h : ds.Perm ds') (w : List ℕ) :
    RawWord.interp θ P (conormalWord st ds w) = RawWord.interp θ P (conormalWord st ds' w) := by
  rw [interp_conormalWord_eq_mul, interp_conormalWord_eq_mul, interp_map_dot_of_perm st h]

omit [DecidableRel Γ.Adj] [DecidableEq S] in
lemma interp_component_boundaryVec (st : List (StrandData V numRed))
    (bd : List (RawBoundaryTerm S)) (c : ℕ) :
    RawElt.interp θ P ((boundaryVec st bd).component c) =
      (bd.map fun t => if t.tgt = c then
        t.coeff • RawWord.interp θ P (conormalWord st t.dots t.word) else 0).sum := by
  induction bd with
  | nil => rfl
  | cons t bd ih =>
    simp only [boundaryVec_cons, RawVec.interp_component_cons, ih, RawElt.interp_singleton,
      List.map_cons, List.sum_cons]

omit [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
/-- Merging neighbouring terms does not change a sum over the terms that is additive in the
coefficients of the terms of the same basis element. -/
lemma sum_map_mergeTerms {M : Type*} [AddCommMonoid M] (G : RawBoundaryTerm S → M)
    (hG : ∀ t u : RawBoundaryTerm S, t.tgt = u.tgt → t.dots = u.dots → t.word = u.word →
      G ⟨t.tgt, t.coeff + u.coeff, t.dots, t.word⟩ = G t + G u)
    (l : List (RawBoundaryTerm S)) : ((mergeTerms l).map G).sum = (l.map G).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, ← ih, mergeTerms]
    split
    · next h => simp [h]
    · next u m h =>
      rw [h]
      split_ifs with hk
      · rw [List.map_cons, List.sum_cons, hG t u hk.1 hk.2.1 hk.2.2, List.map_cons, List.sum_cons,
          add_assoc]
      · simp

omit [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [CommRing S] in
lemma sum_map_filter_coeff_ne_zero {M : Type*} [AddCommMonoid M] [Zero S]
    (G : RawBoundaryTerm S → M) (hG : ∀ t : RawBoundaryTerm S, t.coeff = 0 → G t = 0)
    (l : List (RawBoundaryTerm S)) :
    ((l.filter fun t => t.coeff ≠ 0).map G).sum = (l.map G).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    by_cases h : t.coeff = 0
    · rw [List.filter_cons_of_neg (by simp [h]), ih, List.map_cons, List.sum_cons, hG t h,
        zero_add]
    · rw [List.filter_cons_of_pos (by simp [h]), List.map_cons, List.sum_cons, ih, List.map_cons,
        List.sum_cons]

omit [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] in
/-- Collecting terms does not change a sum over the terms that is additive in the coefficients of
the terms of the same basis element, vanishes on coefficient `0`, and only depends on the number
of dots at each position. -/
lemma sum_map_collectTerms {M : Type*} [AddCommMonoid M] (G : RawBoundaryTerm S → M)
    (hadd : ∀ t u : RawBoundaryTerm S, t.tgt = u.tgt → t.dots = u.dots → t.word = u.word →
      G ⟨t.tgt, t.coeff + u.coeff, t.dots, t.word⟩ = G t + G u)
    (hzero : ∀ t : RawBoundaryTerm S, t.coeff = 0 → G t = 0)
    (hperm : ∀ (t : RawBoundaryTerm S) (ds : List ℕ), ds.Perm t.dots →
      G ⟨t.tgt, t.coeff, ds, t.word⟩ = G t)
    (bd : List (RawBoundaryTerm S)) : ((collectTerms bd).map G).sum = (bd.map G).sum := by
  rw [collectTerms, sum_map_filter_coeff_ne_zero G hzero, sum_map_mergeTerms G hadd, List.map_map,
    ((List.mergeSort_perm _ _).map _).sum_eq, List.map_map, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun t _ => hperm t _ (List.mergeSort_perm _ _))

end Collect

/-! ## The homotopy -/

section Homotopy

variable (hcert : cert.check θ P = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

variable {hcert Y} {hom : RawStateHomotopy S V numRed}

/-- The basis element of an entry, straightened through the table, has the family of the basis
element. -/
lemma toHomFrom_straightAt_eq_homBasis (hY : Y.toList = hom.state) {a : (𝕋).ι}
    {i : normalIndexSet ((𝕋).obj a).toKLRWObject Y} (hi : i.1.1 = 0)
    {en : RawHomotopyEntry S V numRed} {ws : List (List ℕ)}
    (hen : hom.entry? (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)) = some en) :
    RawVec.toHomFrom hcert Y
        [(en.src, straightAt θ P (straightTable θ P hom.state ws) hom.state en.word)] =
      homBasis Y (𝕋) ⟨a, i⟩ := by
  obtain ⟨-, hsrc, hword⟩ := RawStateHomotopy.entry?_spec hen
  have h0 : ∀ p, ([] : List (Fin P.numStrands)).count p = i.1.1 p := fun p => by simp [hi]
  rw [RawVec.toHomFrom_straightAt, hsrc, hword, ← hY,
    ← List.map_nil (f := fun p : Fin P.numStrands => p.val), RawVec.toHomFrom_conormalWord a i h0,
    one_smul]

/-- The first test of `checkEntry`: the differential of a basis element without dots is the
family of the boundary of its entry. -/
lemma homD_homBasis_eq_toHomFrom_boundaryVec (hY : Y.toList = hom.state) {a : (𝕋).ι}
    {i : normalIndexSet ((𝕋).obj a).toKLRWObject Y} (hi : i.1.1 = 0)
    {en : RawHomotopyEntry S V numRed} {ws : List (List ℕ)}
    (hen : hom.entry? (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)) = some en)
    (hchk : checkEntry θ P cert hom (straightTable θ P hom.state ws) en = true) :
    (𝕋).homD S _ (homBasis Y (𝕋) ⟨a, i⟩) =
      RawVec.toHomFrom hcert Y (boundaryVec hom.state en.boundary) := by
  simp only [checkEntry, Bool.and_eq_true] at hchk
  have e1 := RawVec.toHomFrom_eq_zero_of_isZero (hcert := hcert) (Y := Y) hchk.1.2
  rwa [RawVec.toHomFrom_sub, RawVec.toHomFrom_applyD, toHomFrom_straightAt_eq_homBasis hY hi hen,
    RawVec.toHomFrom_termsVec, sub_eq_zero] at e1

/-- Collecting the terms of an expansion does not change its family. -/
lemma RawVec.toHomFrom_collectTerms (st : List (StrandData V numRed))
    (bd : List (RawBoundaryTerm S)) :
    RawVec.toHomFrom hcert Y (boundaryVec st (collectTerms bd)) =
      RawVec.toHomFrom hcert Y (boundaryVec st bd) :=
  RawVec.toHomFrom_congr fun c => by
    rw [interp_component_boundaryVec, interp_component_boundaryVec]
    refine sum_map_collectTerms _ (fun t u h1 h2 h3 => ?_) (fun t h => by simp [h])
      (fun t ds h => ?_) bd
    · rw [← h1, ← h2, ← h3]
      split_ifs <;> simp [add_smul]
    · dsimp only
      rw [interp_conormalWord_of_perm st h]

omit [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
/-- Dots in front of the basis elements of an expansion are added to the dots of its terms. -/
lemma RawVec.precomp_boundaryVec (st : List (StrandData V numRed)) (c : S) (ds : List ℕ)
    (us : List (RawBoundaryTerm S)) :
    RawVec.precomp [(c, ⟨st, ds.map .dot⟩)] (boundaryVec st us) =
      boundaryVec st (us.map fun u => ⟨u.tgt, c * u.coeff, u.dots ++ ds, u.word⟩) := by
  simp [RawVec.precomp, boundaryVec, comp_dots_conormalWord]

/-- The map that commutes with the dots and is given on the basis elements without dots by
expansions `f`, on a checked term: the family of its terms in `dotsExtendTerms`. -/
lemma dotsExtension_toHomFrom_boundaryTerm (hY : Y.toList = hom.state)
    (f : ℕ → List ℕ → List (RawBoundaryTerm S)) {t : RawBoundaryTerm S}
    (ht : checkBoundaryTerm cert hom.state t = true) :
    dotsExtension hcert Y (fun a v => boundaryVec hom.state (f a v))
        (RawVec.toHomFrom hcert Y [(t.tgt, [(t.coeff, conormalWord hom.state t.dots t.word)])]) =
      RawVec.toHomFrom hcert Y (boundaryVec hom.state ((f t.tgt t.word).map
        fun u => ⟨u.tgt, t.coeff * u.coeff, u.dots ++ t.dots, u.word⟩)) := by
  rw [← RawVec.precomp_boundaryVec]
  obtain ⟨a, j, ds, ha, hj, hds, hc⟩ := exists_homBasis_of_checkBoundaryTerm hY ht
  rw [← ha, ← hj, ← hds, ← hY, RawVec.toHomFrom_conormalWord a j hc, map_smul,
    dotsExtension_homBasis _ a j hc, ← homPrecomp_smul, RawVec.toHomFrom_precomp]
  rw [RawElt.interp_singleton, interp_mk_map_dot]
  rfl

/-- The map that commutes with the dots and is given on the basis elements without dots by
expansions `f`, on a checked expansion: the family of `dotsExtendTerms f`. -/
lemma dotsExtension_toHomFrom_boundaryVec (hY : Y.toList = hom.state)
    (f : ℕ → List ℕ → List (RawBoundaryTerm S)) {bd : List (RawBoundaryTerm S)}
    (hbd : ∀ t ∈ bd, checkBoundaryTerm cert hom.state t = true) :
    dotsExtension hcert Y (fun a v => boundaryVec hom.state (f a v))
        (RawVec.toHomFrom hcert Y (boundaryVec hom.state bd)) =
      RawVec.toHomFrom hcert Y (boundaryVec hom.state (dotsExtendTerms f bd)) := by
  induction bd with
  | nil =>
    rw [boundaryVec, List.map_nil, RawVec.toHomFrom_nil, map_zero, dotsExtendTerms,
      List.flatMap_nil, boundaryVec, List.map_nil, RawVec.toHomFrom_nil]
  | cons t bd ih =>
    have hab : dotsExtendTerms f (t :: bd) = (f t.tgt t.word).map (fun u =>
        ⟨u.tgt, t.coeff * u.coeff, u.dots ++ t.dots, u.word⟩) ++ dotsExtendTerms f bd :=
      List.flatMap_cons
    rw [hab, boundaryVec_append, RawVec.toHomFrom_append, boundaryVec_cons,
      RawVec.toHomFrom_cons, map_add, ih fun s hs => hbd s (List.mem_cons_of_mem t hs),
      dotsExtension_toHomFrom_boundaryTerm hY f (hbd t List.mem_cons_self)]

/-- **The differential from the boundaries.** For a checked homotopy, the differential is the
map that commutes with the dots and is given on the basis elements without dots by the
boundaries of the entries. -/
lemma homD_eq_dotsExtension (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopy θ P cert hom = true) :
    (𝕋).homD S _ =
      dotsExtension hcert Y fun a v => boundaryVec hom.state (hom.boundaryTerms a v) := by
  refine (homBasis Y (𝕋)).ext fun ⟨a, i⟩ => ?_
  obtain ⟨en, hen, hchk⟩ := exists_checkEntry hY hhom a i
  rw [dotsExtension_homBasis _ a i (count_flatMap_finRange_replicate i.1.1),
    RawStateHomotopy.boundaryTerms_eq_of_entry? hen, homBasis_eq_homPrecomp_dotlessIndex Y (𝕋) a i,
    homD_homPrecomp, homD_homBasis_eq_toHomFrom_boundaryVec hY (i := dotlessIndex i) rfl hen hchk]

/-- The identity `D h + h D + r = G` on a basis element without dots, from the check of its
entry. -/
lemma homotopy_homBasis_of_eq_zero (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopy θ P cert hom = true) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) (hi : i.1.1 = 0) :
    (𝕋).homD S _ (dotsExtension hcert Y hom.image (homBasis Y (𝕋) ⟨a, i⟩)) +
        dotsExtension hcert Y hom.image ((𝕋).homD S _ (homBasis Y (𝕋) ⟨a, i⟩)) +
        dotsExtension hcert Y hom.defect (homBasis Y (𝕋) ⟨a, i⟩) =
      (𝕋).homIdem S _ (homBasis Y (𝕋) ⟨a, i⟩) := by
  obtain ⟨en, hen, hchk⟩ := exists_checkEntry hY hhom a i
  have hD := homD_homBasis_eq_toHomFrom_boundaryVec hY hi hen hchk
  simp only [checkEntry, Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨him, -⟩, hbd⟩, -⟩, h2⟩ := hchk
  have h0 : ∀ p, ([] : List (Fin P.numStrands)).count p = i.1.1 p := fun p => by simp [hi]
  have e2 := RawVec.toHomFrom_eq_zero_of_isZero (hcert := hcert) (Y := Y) h2
  rw [RawVec.toHomFrom_sub, RawVec.toHomFrom_append, RawVec.toHomFrom_applyIdem,
    toHomFrom_straightAt_eq_homBasis hY hi hen, RawVec.toHomFrom_termsVec,
    RawVec.toHomFrom_collectTerms, boundaryVec_append,
    RawVec.toHomFrom_append, sub_eq_zero] at e2
  rw [dotsExtension_homBasis _ a i h0, dotsExtension_homBasis _ a i h0, dotsHom_nil,
    homPrecomp_id, homPrecomp_id, RawStateHomotopy.image_eq_of_entry? hen,
    RawStateHomotopy.defect_eq_of_entry? hen, hD, homD_eq_dotsExtension hY hhom,
    dotsExtension_toHomFrom_boundaryVec hY _ him,
    show hom.image = fun a v => boundaryVec hom.state (hom.imageTerms a v) from rfl,
    dotsExtension_toHomFrom_boundaryVec hY _ hbd]
  exact e2

/-- **The homotopy identity.** The maps `h` and `r` given on the basis by the images and the
defects of a checked homotopy satisfy `D h + h D + r = G`. -/
theorem homotopy_dotsExtension (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopy θ P cert hom = true) (z : (𝕋).HomFrom (KLRWCat.of θ Y)) :
    (𝕋).homD S _ (dotsExtension hcert Y hom.image z) +
        dotsExtension hcert Y hom.image ((𝕋).homD S _ z) + dotsExtension hcert Y hom.defect z =
      (𝕋).homIdem S _ z := by
  suffices key : (𝕋).homD S _ ∘ₗ dotsExtension hcert Y hom.image +
      dotsExtension hcert Y hom.image ∘ₗ (𝕋).homD S _ + dotsExtension hcert Y hom.defect =
      (𝕋).homIdem S _ from LinearMap.congr_fun key z
  refine (homBasis Y (𝕋)).ext fun ⟨a, i⟩ => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  rw [homBasis_eq_homPrecomp_dotlessIndex Y (𝕋) a i]
  simp only [dotsExtension_homPrecomp _ (color_ne_red_of_mem_flatMap Y i.2.2.2.2), homD_homPrecomp,
    homIdem_homPrecomp, ← map_add]
  rw [homotopy_homBasis_of_eq_zero hY hhom a _ rfl]

end Homotopy

/-! ## Soundness -/

section Soundness

omit [CommRing S] [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawStateHomotopy.defect_eq_nil {hom : RawStateHomotopy S V numRed}
    (hdef : ∀ e ∈ hom.entries, e.defect = []) (a : ℕ) (v : List ℕ) : hom.defect a v = [] := by
  cases h : hom.entry? a v with
  | none => rw [RawStateHomotopy.defect, h]; rfl
  | some en =>
    rw [RawStateHomotopy.defect_eq_of_entry? h, hdef en (RawStateHomotopy.entry?_spec h).1]

/-- If all defects of a homotopy are empty, the map `r` of its defects is zero. -/
lemma dotsExtension_defect_eq_zero {hcert : cert.check θ P = true} {Y : KLRWObject P}
    {hom : RawStateHomotopy S V numRed} (hdef : ∀ e ∈ hom.entries, e.defect = []) :
    dotsExtension hcert Y hom.defect = 0 :=
  (homBasis Y _).ext fun ⟨a, i⟩ => by
    rw [dotsExtension_homBasis _ a i (count_flatMap_finRange_replicate i.1.1),
      RawStateHomotopy.defect_eq_nil hdef, RawVec.toHomFrom_nil, map_zero, LinearMap.zero_apply]

/-- **Soundness of the homotopy check, with defects.** If a homotopy at the state `Y` passes
`checkStateHomotopy`, there are `S`-linear maps `h` and `r` on the families of morphisms from
`Y` into the complex of the certificate with `D h + h D + r = G`. On the basis element
$ψ_{\bar v}\, y^e$ at the summand `a` (`homBasis`), `h` and `r` are the families of the image
and of the defect of the entry of `(a, v)`, composed with dots `ds` with `e p` dots at each
position `p`. -/
theorem exists_homotopy_add_defect_of_checkStateHomotopy (hcert : cert.check θ P = true)
    {hom : RawStateHomotopy S V numRed} {Y : KLRWObject P} (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopy θ P cert hom = true) :
    ∃ h r : (cert.toIdempotentSumComplexOfCheck θ P hcert).HomFrom (KLRWCat.of θ Y) →ₗ[S]
        (cert.toIdempotentSumComplexOfCheck θ P hcert).HomFrom (KLRWCat.of θ Y),
      (∀ z, (cert.toIdempotentSumComplexOfCheck θ P hcert).homD S _ (h z) +
          h ((cert.toIdempotentSumComplexOfCheck θ P hcert).homD S _ z) + r z =
        (cert.toIdempotentSumComplexOfCheck θ P hcert).homIdem S _ z) ∧
      ∀ (a : (cert.toIdempotentSumComplexOfCheck θ P hcert).ι)
        (i : normalIndexSet ((cert.toIdempotentSumComplexOfCheck θ P hcert).obj a).toKLRWObject
          Y) (ds : List (Fin P.numStrands)), (∀ p, ds.count p = i.1.1 p) →
        h (homBasis Y _ ⟨a, i⟩) = RawVec.toHomFrom hcert Y
          (RawVec.precomp [(1, ⟨hom.state, (ds.map (·.val)).map RawGen.dot⟩)]
            (hom.image (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)))) ∧
        r (homBasis Y _ ⟨a, i⟩) = RawVec.toHomFrom hcert Y
          (RawVec.precomp [(1, ⟨hom.state, (ds.map (·.val)).map RawGen.dot⟩)]
            (hom.defect (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)))) :=
  ⟨dotsExtension hcert Y hom.image, dotsExtension hcert Y hom.defect,
    homotopy_dotsExtension hY hhom, fun a i _ hds =>
      ⟨by rw [dotsExtension_homBasis_eq_toHomFrom _ a i hds, hY],
        by rw [dotsExtension_homBasis_eq_toHomFrom _ a i hds, hY]⟩⟩

/-- **Soundness of the homotopy check.** If a homotopy at the state `Y` with empty defects
passes `checkStateHomotopy`, then the complex of the morphisms from `Y` into the complex of the
certificate has a contracting homotopy: an `S`-linear `h` with `D h + h D = G`. Hence it is exact
(`CategoryTheory.IdempotentSumComplex.HasContractingHomotopy.isExactInDegree`). -/
theorem hasContractingHomotopy_of_checkStateHomotopy (hcert : cert.check θ P = true)
    {hom : RawStateHomotopy S V numRed} {Y : KLRWObject P} (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopy θ P cert hom = true)
    (hdef : ∀ e ∈ hom.entries, e.defect = []) :
    (cert.toIdempotentSumComplexOfCheck θ P hcert).HasContractingHomotopy S
      (KLRWCat.of θ Y) :=
  ⟨dotsExtension hcert Y hom.image, fun z => by
    simpa [dotsExtension_defect_eq_zero hdef] using homotopy_dotsExtension hY hhom z⟩

end Soundness

end KLRW.Certificate
