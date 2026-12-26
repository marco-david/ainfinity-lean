/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Grading
public import KLRW.Certificate.HomotopyModDots
public import KLRW.Certificate.HomotopyTerms
public import KLRW.Grading.Hom

/-! # The weight of a family of morphisms into the complex of a certificate

The families of morphisms from an object `Y` into the summands of the complex of a checked
certificate are graded by the *weight*: the `q`-degree plus the grading shift and the homological
degree of the summand. The differential and the idempotent preserve the weight, and each dot at
`Y` raises it by `2`.

## Main definitions

* `KLRW.Certificate.weightSpan`: the families of weight `n`; `basisWeight` is the weight of a
  basis element, and `dotlessWeight` its weight without dots.
* `KLRW.Certificate.weightProj`: the part of weight `n` of a family.

## Main statements

* `KLRW.Certificate.homD_mem_weightSpan`, `homIdem_mem_weightSpan`: the differential and the
  idempotent preserve the weight.
* `KLRW.Certificate.homBasis_mem_weightSpan`: a basis element has its weight.
* `KLRW.Certificate.finite_range_dotlessWeight`: the basis elements have finitely many weights
  without dots.
* `KLRW.Certificate.mem_span_inter_of_mem_weightSpan`: a family of weight `n` in the span of a set
  of basis elements is in the span of those of weight `n`.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory IdempotentSumComplex KLRW.Straightening KLRWAlg

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
  [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {cert : RawCertificate S V numRed}

/-! ## Weights -/

section Weight

omit [CommRing S] [DecidableEq S] in
/-- `n` dots have degree `2 n`. -/
lemma strandGenSeqDegree_map_dot (M : KLRWObject P) (ds : List (Fin P.numStrands)) :
    strandGenSeqDegree M (ds.map .dot) = 2 * ds.length := by
  induction ds with
  | nil => rfl
  | cons p ds ih =>
    rw [List.map_cons, strandGenSeqDegree_cons, ih, StrandGenOp.degree_dot, List.length_cons]
    push_cast
    ring

omit [DecidableEq S] in
/-- Idempotents on both sides do not change the degree. -/
lemma idemMorph_mul_mul_idemMorph_mem_grading (X Y : KLRWObject P) {x : KLRWAlg θ P} {d : ℤ}
    (hx : x ∈ grading θ P d) : idemMorph θ X * x * idemMorph θ Y ∈ grading θ P d := by
  simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded (idemMorph_mem_grading θ X) hx)
    (idemMorph_mem_grading θ Y)

variable (hcert : cert.check θ P = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

/-- The families of weight `n` of morphisms from `Y` into the summands of the complex of a checked
certificate: the component at each summand `a` is homogeneous of degree `n - weightShift a`
(`RawCertificate.weightShift`: the grading shift plus the homological degree of `a`). The
differential and the idempotent preserve the weight. -/
noncomputable def weightSpan (n : ℤ) : Submodule S ((𝕋).HomFrom (KLRWCat.of θ Y)) where
  carrier := {z | ∀ a : (𝕋).ι,
    (z a).val ∈ grading θ P (n - cert.weightShift (Fin.val (n := cert.summands.length) a))}
  zero_mem' _ := zero_mem _
  add_mem' hz hw a := add_mem (hz a) (hw a)
  smul_mem' c _ hz a := Submodule.smul_mem _ c (hz a)

variable {hcert Y}

lemma mem_weightSpan_iff {n : ℤ} {z : (𝕋).HomFrom (KLRWCat.of θ Y)} :
    z ∈ weightSpan hcert Y n ↔ ∀ a : (𝕋).ι,
      (z a).val ∈ grading θ P (n - cert.weightShift (Fin.val (n := cert.summands.length) a)) :=
  Iff.rfl

/-- The component of the differential from `a` to `b` has degree
`weightShift a - weightShift b`. -/
lemma d_val_mem_grading_weightShift (a b : (𝕋).ι) : ((𝕋).d a b).val ∈
    grading θ P (cert.weightShift (Fin.val (n := cert.summands.length) a) -
      cert.weightShift (Fin.val (n := cert.summands.length) b)) := by
  by_cases hab : (𝕋).deg a = (𝕋).deg b + 1
  · have hdeg : cert.summands[Fin.val (n := cert.summands.length) a].hdeg =
        cert.summands[Fin.val (n := cert.summands.length) b].hdeg + 1 := hab
    convert cert.toIdempotentSumComplexOfCheck_d_mem_grading θ P hcert a b using 2
    rw [RawCertificate.weightShift_of_lt a.2, RawCertificate.weightShift_of_lt b.2]
    omega
  · rw [(𝕋).d_eq_zero a b hab]
    exact zero_mem _

/-- The component of the differential from `a` to `b`, after a morphism of degree
`n - weightShift a`, has degree `n - weightShift b`. -/
lemma d_val_mul_mem_grading {n : ℤ} (a b : (𝕋).ι) {x : KLRWAlg θ P}
    (hx : x ∈ grading θ P (n - cert.weightShift (Fin.val (n := cert.summands.length) a))) :
    ((𝕋).d a b).val * x ∈
      grading θ P (n - cert.weightShift (Fin.val (n := cert.summands.length) b)) := by
  convert SetLike.mul_mem_graded (d_val_mem_grading_weightShift a b) hx using 2
  ring

/-- The differential preserves the weight. -/
lemma homD_mem_weightSpan {n : ℤ} {z : (𝕋).HomFrom (KLRWCat.of θ Y)}
    (hz : z ∈ weightSpan hcert Y n) : (𝕋).homD S _ z ∈ weightSpan hcert Y n := fun b => by
  rw [homD_apply, Submodule.coe_sum]
  exact Submodule.sum_mem _ fun a _ => d_val_mul_mem_grading a b (hz a)

/-- The idempotent preserves the weight. -/
lemma homIdem_mem_weightSpan {n : ℤ} {z : (𝕋).HomFrom (KLRWCat.of θ Y)}
    (hz : z ∈ weightSpan hcert Y n) : (𝕋).homIdem S _ z ∈ weightSpan hcert Y n := fun a => by
  have h := SetLike.mul_mem_graded
    (cert.toIdempotentSumComplexOfCheck_idem_mem_grading θ P hcert a) (hz a)
  rw [zero_add] at h
  exact h

/-- Dots in front raise the weight by `2` each. -/
lemma homPrecomp_dotsHom_mem_weightSpan {n : ℤ} {z : (𝕋).HomFrom (KLRWCat.of θ Y)}
    (hz : z ∈ weightSpan hcert Y n) (ds : List (Fin P.numStrands)) :
    homPrecomp S (dotsHom θ Y ds) z ∈ weightSpan hcert Y (n + 2 * ds.length) := fun a => by
  have h := SetLike.mul_mem_graded (hz a) (wordMorph_mem_grading θ Y (ds.map .dot))
  rw [strandGenSeqDegree_map_dot] at h
  rw [homPrecomp_apply, KLRWCat.comp_val, dotsHom_val]
  convert h using 2
  ring

/-- A raw family with one term, whose word has degree `n - weightShift c` at its summand `c`,
has weight `n`. -/
lemma RawVec.toHomFrom_singleton_mem_weightSpan {n : ℤ} (c : ℕ) (coeff : S) {w : RawWord V numRed}
    (hw : w.degree P + cert.weightShift c = n) :
    RawVec.toHomFrom hcert Y [(c, [(coeff, w)])] ∈ weightSpan hcert Y n := fun a => by
  rw [RawVec.toHomFrom_singleton_apply_val]
  split_ifs with h
  · subst h
    rw [← hw, add_sub_cancel_right]
    exact idemMorph_mul_mul_idemMorph_mem_grading _ _ (by
      rw [RawElt.interp_singleton]
      exact Submodule.smul_mem _ _ (RawWord.interp_mem_grading θ w))
  · exact zero_mem _

/-- An expansion all of whose terms have the weight `n` has weight `n`. -/
lemma RawVec.toHomFrom_boundaryVec_mem_weightSpan {n : ℤ} {bd : List (RawBoundaryTerm S)}
    (h : ∀ t ∈ bd, termWeight P cert Y.toList t = n) :
    RawVec.toHomFrom hcert Y (boundaryVec Y.toList bd) ∈ weightSpan hcert Y n := by
  induction bd with
  | nil => rw [boundaryVec, List.map_nil, RawVec.toHomFrom_nil]; exact zero_mem _
  | cons t bd ih =>
    rw [boundaryVec_cons, RawVec.toHomFrom_cons]
    exact add_mem (RawVec.toHomFrom_singleton_mem_weightSpan _ _ (h t List.mem_cons_self))
      (ih fun u hu => h u (List.mem_cons_of_mem t hu))

variable (hcert Y) in
/-- The weight of the basis element $ψ_{\bar v}$ without dots under the basis element with index
`β`: the degree of $ψ_{\bar v}$ plus the weight shift of its summand. It only depends on the
summand and the word. -/
noncomputable def dotlessWeight (β : Σ a : (𝕋).ι, normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    ℤ :=
  (conormalWord Y.toList [] (β.2.1.2.map (·.val))).degree P +
    cert.weightShift (Fin.val (n := cert.summands.length) β.1)

variable (hcert Y) in
/-- The weight of the basis element $ψ_{\bar v}\, y^e$ with index `β`: the weight of
$ψ_{\bar v}$ plus `2` for each dot. -/
noncomputable def basisWeight (β : Σ a : (𝕋).ι, normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    ℤ :=
  dotlessWeight hcert Y β + 2 *
    ((List.finRange P.numStrands).flatMap fun p => List.replicate (β.2.1.1 p) p).length

/-- A basis element without dots has the weight of its word. -/
lemma homBasis_dotlessIndex_mem_weightSpan (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    homBasis Y (𝕋) ⟨a, dotlessIndex i⟩ ∈ weightSpan hcert Y (dotlessWeight hcert Y ⟨a, i⟩) := by
  rw [← one_smul S (homBasis Y (𝕋) _), ← RawVec.toHomFrom_conormalWord_nil a _ rfl]
  exact RawVec.toHomFrom_singleton_mem_weightSpan _ _ rfl

/-- **A basis element has its weight.** -/
lemma homBasis_mem_weightSpan (β : Σ a : (𝕋).ι, normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    homBasis Y (𝕋) β ∈ weightSpan hcert Y (basisWeight hcert Y β) := by
  obtain ⟨a, i⟩ := β
  rw [homBasis_eq_homPrecomp_dotlessIndex]
  exact homPrecomp_dotsHom_mem_weightSpan (homBasis_dotlessIndex_mem_weightSpan a i) _

/-- A basis element with a dot has a larger weight than its weight without dots. -/
lemma dotlessWeight_lt_basisWeight
    {β : Σ a : (𝕋).ι, normalIndexSet ((𝕋).obj a).toKLRWObject Y} (hβ : β.2.1.1 ≠ 0) :
    dotlessWeight hcert Y β < basisWeight hcert Y β := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hβ
  have h := count_flatMap_finRange_replicate β.2.1.1 p
  have hl := List.count_le_length (a := p)
    (l := (List.finRange P.numStrands).flatMap fun p => List.replicate (β.2.1.1 p) p)
  simp only [Pi.zero_apply] at hp
  rw [basisWeight]
  omega

/-- The weight without dots only depends on the summand and the word. -/
lemma dotlessWeight_congr {a : (𝕋).ι} {i j : normalIndexSet ((𝕋).obj a).toKLRWObject Y}
    (h : j.1.2 = i.1.2) : dotlessWeight hcert Y ⟨a, j⟩ = dotlessWeight hcert Y ⟨a, i⟩ := by
  simp only [dotlessWeight, h]

/-- Dots in front preserve the span of the basis elements of weight without dots less than
`m`. -/
lemma homPrecomp_dotsHom_mem_span_lt {ds : List (Fin P.numStrands)}
    (hds : ∀ p ∈ ds, (Y.strandSeq p).color ≠ .red) {m : ℤ} {z : (𝕋).HomFrom (KLRWCat.of θ Y)}
    (hz : z ∈ Submodule.span S (homBasis Y (𝕋) '' {γ | dotlessWeight hcert Y γ < m})) :
    homPrecomp S (dotsHom θ Y ds) z ∈
      Submodule.span S (homBasis Y (𝕋) '' {γ | dotlessWeight hcert Y γ < m}) := by
  refine LinearMap.apply_mem_of_mem_span_image (fun ⟨c, k⟩ hγ => ?_) hz
  obtain ⟨j, hj, he⟩ := homPrecomp_dotsHom_homBasis Y (𝕋) c k hds
  rw [he]
  refine Submodule.subset_span ⟨⟨c, j⟩, ?_, rfl⟩
  rw [Set.mem_ofPred_eq, dotlessWeight_congr (i := k) (by rw [hj])]
  exact hγ

/-- The basis elements have finitely many weights without dots: there are finitely many basis
elements without dots. -/
lemma finite_range_dotlessWeight : (Set.range (dotlessWeight hcert Y)).Finite := by
  refine (Set.finite_iUnion fun a : Fin cert.summands.length => List.finite_toSet
    ((basisWords cert.summands[a.val].state Y.toList).map fun v =>
      (conormalWord Y.toList [] v).degree P + cert.weightShift a.val)).subset ?_
  rintro _ ⟨β, rfl⟩
  exact Set.mem_iUnion.2 ⟨β.1, List.mem_map.2 ⟨_, map_val_mem_basisWords rfl β.1 β.2, rfl⟩⟩

end Weight

/-! ## The part of a given weight -/

section Projection

variable (hcert : cert.check θ P = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

/-- The part of weight `n` of a family of morphisms from `Y` into the summands of the complex of
a checked certificate: at each summand `a`, the homogeneous component of degree
`n - weightShift a`. It is a morphism because the morphism spaces are homogeneous
(`KLRW.KLRWAlg.decompose_mem_klrwHom`). -/
noncomputable def weightProj (n : ℤ) :
    (𝕋).HomFrom (KLRWCat.of θ Y) →ₗ[S] (𝕋).HomFrom (KLRWCat.of θ Y) where
  toFun z a := ⟨DirectSum.decompose (grading θ P) (z a).val
      (n - cert.weightShift (Fin.val (n := cert.summands.length) a)),
    decompose_mem_klrwHom (z a).2 _⟩
  map_add' z w := funext fun a => KLRWCat.hom_ext (by
    change (DirectSum.decompose (grading θ P) ((z a).val + (w a).val) _ : KLRWAlg θ P) = _
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
    rfl)
  map_smul' c z := funext fun a => KLRWCat.hom_ext (by
    change (DirectSum.decompose (grading θ P) (c • (z a).val) _ : KLRWAlg θ P) = _
    rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
    rfl)

variable {hcert Y}

lemma weightProj_apply_val (n : ℤ) (z : (𝕋).HomFrom (KLRWCat.of θ Y)) (a : (𝕋).ι) :
    (weightProj hcert Y n z a).val = DirectSum.decompose (grading θ P) (z a).val
      (n - cert.weightShift (Fin.val (n := cert.summands.length) a)) :=
  rfl

/-- The part of weight `n` of a family of weight `n` is the family. -/
lemma weightProj_of_mem {n : ℤ} {z : (𝕋).HomFrom (KLRWCat.of θ Y)}
    (hz : z ∈ weightSpan hcert Y n) : weightProj hcert Y n z = z :=
  funext fun a => KLRWCat.hom_ext (by
    rw [weightProj_apply_val, DirectSum.decompose_of_mem_same _ (hz a)])

/-- The part of weight `n` of a family of another weight is zero. -/
lemma weightProj_of_mem_of_ne {m n : ℤ} {z : (𝕋).HomFrom (KLRWCat.of θ Y)}
    (hz : z ∈ weightSpan hcert Y m) (hmn : m ≠ n) : weightProj hcert Y n z = 0 :=
  funext fun a => KLRWCat.hom_ext (by
    rw [weightProj_apply_val, DirectSum.decompose_of_mem_ne _ (hz a) (by omega)]
    rfl)

/-- **Families of a weight in the basis.** A family of weight `n` in the span of a set of basis
elements is in the span of those of weight `n`. -/
lemma mem_span_inter_of_mem_weightSpan {n : ℤ}
    {s : Set (Σ a : (𝕋).ι, normalIndexSet ((𝕋).obj a).toKLRWObject Y)}
    {z : (𝕋).HomFrom (KLRWCat.of θ Y)} (hs : z ∈ Submodule.span S (homBasis Y (𝕋) '' s))
    (hz : z ∈ weightSpan hcert Y n) :
    z ∈ Submodule.span S (homBasis Y (𝕋) '' (s ∩ {β | basisWeight hcert Y β = n})) := by
  rw [← weightProj_of_mem hz]
  refine LinearMap.apply_mem_of_mem_span_image (fun β hβ => ?_) hs
  by_cases h : basisWeight hcert Y β = n
  · rw [weightProj_of_mem (h ▸ homBasis_mem_weightSpan β)]
    exact Submodule.subset_span ⟨β, ⟨hβ, h⟩, rfl⟩
  · rw [weightProj_of_mem_of_ne (homBasis_mem_weightSpan β) h]
    exact zero_mem _

/-- An endomorphism that maps every basis element to a family of its weight preserves the
weight. -/
lemma apply_mem_weightSpan_of_homBasis {f : Module.End S ((𝕋).HomFrom (KLRWCat.of θ Y))}
    (hf : ∀ β, f (homBasis Y (𝕋) β) ∈ weightSpan hcert Y (basisWeight hcert Y β)) {n : ℤ}
    {z : (𝕋).HomFrom (KLRWCat.of θ Y)} (hz : z ∈ weightSpan hcert Y n) :
    f z ∈ weightSpan hcert Y n :=
  LinearMap.apply_mem_of_mem_span_image (fun β hβ => hβ.2 ▸ hf β) (mem_span_inter_of_mem_weightSpan
    (s := Set.univ) (by rw [Set.image_univ]; exact (homBasis Y (𝕋)).mem_span z) hz)

end Projection

end KLRW.Certificate
