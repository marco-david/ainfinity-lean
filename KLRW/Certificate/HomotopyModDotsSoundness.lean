/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Grading
public import KLRW.Certificate.HomotopyModDots
public import KLRW.Certificate.HomotopySoundness
public import KLRW.Exactness.NilpotentLift
public import KLRW.Grading.Hom

/-! # Soundness of the check of a homotopy modulo the dots

`KLRW/Certificate/HomotopyModDots.lean` defines the check `checkStateHomotopyModDots` of a
contracting homotopy modulo the dots at a state `Y`. This file proves that a homotopy that passes
the check gives a contracting homotopy of the complex `M` of morphisms from `Y` into the complex
of the certificate.

## Main definitions

* `KLRW.Certificate.dotsSpan`: the span `𝔪M` of the basis elements $ψ_{\bar v}\, y^e$ with at
  least one dot. It contains every family with a dot at `Y` in front
  (`homPrecomp_dotsHom_mem_dotsSpan`).
* `KLRW.Certificate.CommutesWithDots`: an endomorphism of `M` that commutes with the dots at `Y`.
  It preserves `𝔪M`, and maps `M` into `𝔪M` if it maps the basis elements without dots there.
* `KLRW.Certificate.weightSpan`: the families of weight `n`, whose component at each summand `a`
  is homogeneous of degree `n - weightShift a`. The differential, the idempotent and the
  homotopy of a checked entry preserve the weight; a basis element has the weight
  `basisWeight`, its weight without dots (`dotlessWeight`) plus twice its number of dots.
* `KLRW.Certificate.weightProj`: the part of weight `n` of a family. It shows that a family of
  weight `n` is a combination of basis elements of weight `n` (`mem_span_inter_of_mem_weightSpan`).

## Main statements

* `KLRW.Certificate.RawVec.toHomFrom_mem_dotsSpan_of_isZeroModDots`: the test
  `RawVec.isZeroModDots` is sound: the family lies in `𝔪M`.
* `KLRW.Certificate.isNilpotent_error`: the error `ε = G (G - D h̃ - h̃ D) G` of the map `h̃` given
  by the images of the entries is nilpotent.
* `KLRW.Certificate.hasContractingHomotopy_of_checkStateHomotopyModDots`: **soundness**. A
  homotopy modulo the dots that passes the check gives a contracting homotopy of `M`.
  `hasContractingHomotopy_of_checkStateHomotopyModDotsAuto` is the same for the check with
  boundaries computed by Lean.

## Proof

Let `h̃` be the map that commutes with the dots and is given on the basis elements without dots by
the images of the entries (`dotsExtension`), and `E = G - (D h̃ + h̃ D)`. The two tests modulo the
dots (tests 3 and 4 of `checkEntryModDots`) say that `E` maps the basis elements without dots into
`𝔪M`; since `E` commutes with the dots, `E` maps `M` into `𝔪M`, and so does `ε = G E G`. The test of
the weights (test 2) says that `h̃` preserves the weight, so `ε` does. A family of weight `n` in
`𝔪M` is a combination of basis elements of weight `n` with at least one dot, whose weight without
dots is smaller than `n`. So `ε` lowers the weight without dots of the basis elements, which is
bounded because there are finitely many basis elements without dots: `ε` is nilpotent. Then
`exists_mul_add_mul_eq_of_isNilpotent` (`KLRW/Exactness/NilpotentLift.lean`) gives the contracting
homotopy `G h̃ G (1 + ε + ε² + ⋯)`.
-/

@[expose] public section

/-- A linear map that maps every element of a family into a submodule maps the span of the
family into it. -/
lemma LinearMap.apply_mem_of_mem_span_image {R M N ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] {f : M →ₗ[R] N} {p : Submodule R N} {b : ι → M}
    {s : Set ι} (h : ∀ i ∈ s, f (b i) ∈ p) {z : M} (hz : z ∈ Submodule.span R (b '' s)) :
    f z ∈ p :=
  (Submodule.map_span_le f _ p).2 (by rintro _ ⟨i, hi, rfl⟩; exact h i hi) ⟨z, hz, rfl⟩

namespace KLRW.Certificate

open CategoryTheory IdempotentSumComplex KLRW.Straightening KLRWAlg

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
  [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed} {fuel : ℕ}
variable {cert : RawCertificate S V numRed}

/-! ## The span of the basis elements with dots -/

section DotsSpan

omit [DecidableRel Γ.Adj] [DecidableEq S]

variable (Y : KLRWObject P) (T : IdempotentSumComplex (KLRWCat θ P))

/-- The span `𝔪M` of the basis elements $ψ_{\bar v}\, y^e$ with at least one dot, in the
families of morphisms from `Y` into the summands of `T`. It contains every family with a dot
at `Y` in front (`homPrecomp_dotsHom_mem_dotsSpan`). -/
noncomputable def dotsSpan : Submodule S (T.HomFrom (KLRWCat.of θ Y)) :=
  Submodule.span S (homBasis Y T '' {β | β.2.1.1 ≠ 0})

/-- An endomorphism of the families of morphisms from `Y` into the summands of `T` commutes with
the dots at `Y`: with precomposition by the dots $y^{ds}$ at black positions. -/
def CommutesWithDots (f : Module.End S (T.HomFrom (KLRWCat.of θ Y))) : Prop :=
  ∀ ds : List (Fin P.numStrands), (∀ p ∈ ds, (Y.strandSeq p).color ≠ .red) →
    Commute f (homPrecomp S (T := T) (dotsHom θ Y ds))

variable {Y T}

/-- A linear map that maps every basis element into a submodule maps everything into it. -/
lemma apply_mem_of_forall_homBasis {N : Type*} [AddCommMonoid N] [Module S N]
    {f : T.HomFrom (KLRWCat.of θ Y) →ₗ[S] N} {p : Submodule S N}
    (h : ∀ β, f (homBasis Y T β) ∈ p) (z : T.HomFrom (KLRWCat.of θ Y)) : f z ∈ p :=
  LinearMap.apply_mem_of_mem_span_image (s := Set.univ) (fun β _ => h β)
    (by rw [Set.image_univ, (homBasis Y T).span_eq]; trivial)

/-- The dots `ds` at black positions, with `ds` not empty, in front of a basis element give a
basis element with a dot. -/
lemma homPrecomp_dotsHom_homBasis_mem_dotsSpan {ds : List (Fin P.numStrands)} (hne : ds ≠ [])
    (hds : ∀ p ∈ ds, (Y.strandSeq p).color ≠ .red) (β : Σ a : T.ι,
      normalIndexSet (T.obj a).toKLRWObject Y) :
    homPrecomp S (dotsHom θ Y ds) (homBasis Y T β) ∈ dotsSpan Y T := by
  obtain ⟨j, hj, he⟩ := homPrecomp_dotsHom_homBasis Y T β.1 β.2 hds
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ds hne
  refine he ▸ Submodule.subset_span ⟨⟨β.1, j⟩, fun h0 => ?_, rfl⟩
  have h1 := congrFun (congrArg Prod.fst hj) p
  rw [h0] at h1
  simp only [Pi.zero_apply] at h1
  exact absurd (List.count_pos_iff.2 hp) (by omega)

/-- **Families with dots in front are in `𝔪M`.** -/
lemma homPrecomp_dotsHom_mem_dotsSpan {ds : List (Fin P.numStrands)} (hne : ds ≠ [])
    (hds : ∀ p ∈ ds, (Y.strandSeq p).color ≠ .red) (z : T.HomFrom (KLRWCat.of θ Y)) :
    homPrecomp S (dotsHom θ Y ds) z ∈ dotsSpan Y T :=
  apply_mem_of_forall_homBasis (homPrecomp_dotsHom_homBasis_mem_dotsSpan hne hds) z

/-- Dots in front preserve `𝔪M`. -/
lemma homPrecomp_dotsHom_mem_dotsSpan_of_mem {ds : List (Fin P.numStrands)}
    (hds : ∀ p ∈ ds, (Y.strandSeq p).color ≠ .red) {z : T.HomFrom (KLRWCat.of θ Y)}
    (hz : z ∈ dotsSpan Y T) : homPrecomp S (dotsHom θ Y ds) z ∈ dotsSpan Y T := by
  rcases eq_or_ne ds [] with rfl | hne
  · rwa [dotsHom_nil, homPrecomp_id]
  · exact homPrecomp_dotsHom_mem_dotsSpan hne hds z

/-- An endomorphism that commutes with the dots, on a basis element: the dots of the basis
element in front of its value on the basis element without dots. -/
lemma CommutesWithDots.apply_homBasis {f : Module.End S (T.HomFrom (KLRWCat.of θ Y))}
    (hf : CommutesWithDots Y T f) (a : T.ι) (i : normalIndexSet (T.obj a).toKLRWObject Y) :
    f (homBasis Y T ⟨a, i⟩) = homPrecomp S
      (dotsHom θ Y ((List.finRange P.numStrands).flatMap fun p => List.replicate (i.1.1 p) p))
      (f (homBasis Y T ⟨a, dotlessIndex i⟩)) := by
  rw [homBasis_eq_homPrecomp_dotlessIndex Y T a i, ← Module.End.mul_apply,
    (hf _ (color_ne_red_of_mem_flatMap Y i.2.2.2.2)).eq, Module.End.mul_apply]

/-- An endomorphism that commutes with the dots preserves `𝔪M`. -/
lemma CommutesWithDots.apply_mem_dotsSpan {f : Module.End S (T.HomFrom (KLRWCat.of θ Y))}
    (hf : CommutesWithDots Y T f) {z : T.HomFrom (KLRWCat.of θ Y)} (hz : z ∈ dotsSpan Y T) :
    f z ∈ dotsSpan Y T := by
  refine LinearMap.apply_mem_of_mem_span_image (fun β hβ => ?_) hz
  obtain ⟨a, i⟩ := β
  rw [hf.apply_homBasis]
  refine homPrecomp_dotsHom_mem_dotsSpan (fun h => hβ (funext fun p => ?_))
    (color_ne_red_of_mem_flatMap Y i.2.2.2.2) _
  rw [← count_flatMap_finRange_replicate i.1.1 p, h, List.count_nil, Pi.zero_apply]

/-- An endomorphism that commutes with the dots and maps the basis elements without dots into
`𝔪M` maps everything into `𝔪M`. -/
lemma CommutesWithDots.apply_mem_dotsSpan_of_dotless
    {f : Module.End S (T.HomFrom (KLRWCat.of θ Y))} (hf : CommutesWithDots Y T f)
    (h : ∀ a i, i.1.1 = 0 → f (homBasis Y T ⟨a, i⟩) ∈ dotsSpan Y T)
    (z : T.HomFrom (KLRWCat.of θ Y)) : f z ∈ dotsSpan Y T :=
  apply_mem_of_forall_homBasis (fun ⟨a, i⟩ => by
    rw [hf.apply_homBasis]
    exact homPrecomp_dotsHom_mem_dotsSpan_of_mem (color_ne_red_of_mem_flatMap Y i.2.2.2.2)
      (h a _ rfl)) z

lemma CommutesWithDots.mul {f g : Module.End S (T.HomFrom (KLRWCat.of θ Y))}
    (hf : CommutesWithDots Y T f) (hg : CommutesWithDots Y T g) :
    CommutesWithDots Y T (f * g) :=
  fun ds hds => (hf ds hds).mul_left (hg ds hds)

lemma CommutesWithDots.add {f g : Module.End S (T.HomFrom (KLRWCat.of θ Y))}
    (hf : CommutesWithDots Y T f) (hg : CommutesWithDots Y T g) :
    CommutesWithDots Y T (f + g) :=
  fun ds hds => (hf ds hds).add_left (hg ds hds)

lemma CommutesWithDots.sub {f g : Module.End S (T.HomFrom (KLRWCat.of θ Y))}
    (hf : CommutesWithDots Y T f) (hg : CommutesWithDots Y T g) :
    CommutesWithDots Y T (f - g) :=
  fun ds hds => (hf ds hds).sub_left (hg ds hds)

variable (Y T) in
lemma commutesWithDots_homD : CommutesWithDots Y T (T.homD S _) :=
  fun _ _ => LinearMap.ext fun z => homD_homPrecomp _ z

variable (Y T) in
lemma commutesWithDots_homIdem : CommutesWithDots Y T (T.homIdem S _) :=
  fun _ _ => LinearMap.ext fun z => homIdem_homPrecomp _ z

end DotsSpan

/-! ## Weights -/

section Weight

omit [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] in
/-- The weight shift of a summand of a certificate is its grading shift plus its homological
degree. -/
lemma RawCertificate.weightShift_of_lt {c : ℕ} (hc : c < cert.summands.length) :
    cert.weightShift c = cert.summands[c].offset + cert.summands[c].hdeg := by
  rw [RawCertificate.weightShift, List.getElem?_eq_getElem hc]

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

variable (hcert : cert.check θ P fuel = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P fuel hcert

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

/-- The component of the differential from `a` to `b`, after a morphism of degree
`n - weightShift a`, has degree `n - weightShift b`. -/
lemma d_val_mul_mem_grading {n : ℤ} (a b : (𝕋).ι) {x : KLRWAlg θ P}
    (hx : x ∈ grading θ P (n - cert.weightShift (Fin.val (n := cert.summands.length) a))) :
    ((𝕋).d a b).val * x ∈
      grading θ P (n - cert.weightShift (Fin.val (n := cert.summands.length) b)) := by
  by_cases hab : (𝕋).deg a = (𝕋).deg b + 1
  · have hdeg : cert.summands[Fin.val (n := cert.summands.length) a].hdeg =
        cert.summands[Fin.val (n := cert.summands.length) b].hdeg + 1 := hab
    have key : 1 + cert.summands[Fin.val (n := cert.summands.length) a].offset -
        cert.summands[Fin.val (n := cert.summands.length) b].offset +
        (n - cert.weightShift (Fin.val (n := cert.summands.length) a)) =
        n - cert.weightShift (Fin.val (n := cert.summands.length) b) := by
      rw [RawCertificate.weightShift_of_lt a.2, RawCertificate.weightShift_of_lt b.2]
      omega
    exact key ▸ SetLike.mul_mem_graded
      (cert.toIdempotentSumComplexOfCheck_d_mem_grading θ P fuel hcert a b) hx
  · rw [(𝕋).d_eq_zero a b hab]
    exact (zero_mul x).symm ▸ zero_mem _

/-- The differential preserves the weight. -/
lemma homD_mem_weightSpan {n : ℤ} {z : (𝕋).HomFrom (KLRWCat.of θ Y)}
    (hz : z ∈ weightSpan hcert Y n) : (𝕋).homD S _ z ∈ weightSpan hcert Y n := fun b => by
  rw [homD_apply, Submodule.coe_sum]
  exact Submodule.sum_mem _ fun a _ => d_val_mul_mem_grading a b (hz a)

/-- The idempotent preserves the weight. -/
lemma homIdem_mem_weightSpan {n : ℤ} {z : (𝕋).HomFrom (KLRWCat.of θ Y)}
    (hz : z ∈ weightSpan hcert Y n) : (𝕋).homIdem S _ z ∈ weightSpan hcert Y n := fun a => by
  have h := SetLike.mul_mem_graded
    (cert.toIdempotentSumComplexOfCheck_idem_mem_grading θ P fuel hcert a) (hz a)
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
  have h0 : ∀ p, ([] : List (Fin P.numStrands)).count p = (dotlessIndex i).1.1 p :=
    fun _ => rfl
  rw [← one_smul S (homBasis Y (𝕋) _), ← RawVec.toHomFrom_conormalWord a _ h0]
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

end Weight

/-! ## The part of a given weight -/

section Projection

variable (hcert : cert.check θ P fuel = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P fuel hcert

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
    (s := Set.univ) (by rw [Set.image_univ, (homBasis Y (𝕋)).span_eq]; trivial) hz)

end Projection

/-! ## Families that are zero modulo the dots -/

section ModDots

variable {hcert : cert.check θ P fuel = true} {Y : KLRWObject P}

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P fuel hcert

/-- A raw word that starts at `Y` with a dot at `q` is the rest of the word after the dot. -/
lemma RawVec.toHomFrom_dot_append (c : ℕ) (coeff : S) (rest : List RawGen) (q : Fin P.numStrands) :
    RawVec.toHomFrom hcert Y [(c, [(coeff, ⟨Y.toList, rest ++ [.dot q.val]⟩)])] =
      homPrecomp S (dotsHom θ Y [q])
        (RawVec.toHomFrom hcert Y [(c, [(coeff, ⟨Y.toList, rest⟩)])]) := by
  rw [← RawVec.toHomFrom_precomp (u := [(1, ⟨Y.toList, ([q].map (·.val)).map RawGen.dot⟩)])
    (by rw [RawElt.interp_singleton, one_smul, interp_mk_map_dot, dotsHom_val])]
  have he := endState_map_dot Y.toList [q.val]
  simp only [List.map_cons, List.map_nil] at he
  simp [RawVec.precomp, RawElt.comp, he]

/-- A raw word that starts at `Y` with a dot at a black position `p` gives a family in
`𝔪M`. -/
lemma RawVec.toHomFrom_dot_append_mem_dotsSpan (c : ℕ) (coeff : S) (rest : List RawGen) {p : ℕ}
    (hp : p < P.numStrands) (hr : isRedAt Y.toList p = false) :
    RawVec.toHomFrom hcert Y [(c, [(coeff, ⟨Y.toList, rest ++ [.dot p]⟩)])] ∈ dotsSpan Y (𝕋) := by
  rw [show p = (⟨p, hp⟩ : Fin P.numStrands).val from rfl, RawVec.toHomFrom_dot_append]
  refine homPrecomp_dotsHom_mem_dotsSpan (List.cons_ne_nil _ _) (fun q hq hred => ?_) _
  rw [List.mem_singleton] at hq
  subst hq
  rw [isRedAt_toList Y p hp, hred] at hr
  exact absurd hr (by decide)

/-- A term that starts at `Y` with a dot at a black position is in `𝔪M`. -/
lemma RawVec.toHomFrom_mem_dotsSpan_of_startsWithDot (c : ℕ) (coeff : S) {w : RawWord V numRed}
    (hw : startsWithDot Y.toList w = true) :
    RawVec.toHomFrom hcert Y [(c, [(coeff, w)])] ∈ dotsSpan Y (𝕋) := by
  obtain ⟨src, gens⟩ := w
  simp only [startsWithDot, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨rfl, hl⟩ := hw
  cases hg : gens.getLast? with
  | none => simp [hg] at hl
  | some g =>
    obtain ⟨rest, rfl⟩ := List.getLast?_eq_some_iff.1 hg
    cases g with
    | cross k => simp at hl
    | dot p =>
      simp only [hg, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        KLRWObject.length_toList] at hl
      exact RawVec.toHomFrom_dot_append_mem_dotsSpan c coeff rest hl.1 hl.2

/-- A raw family with one component is the sum of its terms. -/
lemma RawVec.toHomFrom_singleton_cons (c : ℕ) (t : S × RawWord V numRed) (x : RawElt S V numRed) :
    RawVec.toHomFrom hcert Y [(c, t :: x)] =
      RawVec.toHomFrom hcert Y [(c, [t])] + RawVec.toHomFrom hcert Y [(c, x)] := by
  rw [← RawVec.toHomFrom_append]
  refine RawVec.toHomFrom_congr fun b => ?_
  simp only [List.singleton_append, RawVec.interp_component_cons, RawVec.component_nil,
    RawElt.interp_nil, add_zero, RawElt.interp_cons]
  split_ifs <;> simp

/-- A raw family with one component, each of whose terms has coefficient `0` or starts at `Y`
with a dot at a black position, is in `𝔪M`. -/
lemma RawVec.toHomFrom_singleton_mem_dotsSpan (c : ℕ) {x : RawElt S V numRed}
    (hx : ∀ t ∈ x, t.1 = 0 ∨ startsWithDot Y.toList t.2 = true) :
    RawVec.toHomFrom hcert Y [(c, x)] ∈ dotsSpan Y (𝕋) := by
  induction x with
  | nil =>
    rw [show RawVec.toHomFrom hcert Y [(c, [])] = 0 from
      (RawVec.toHomFrom_congr fun b => by simp [RawVec.interp_component_singleton]).trans
        RawVec.toHomFrom_nil]
    exact zero_mem _
  | cons t x ih =>
    rw [RawVec.toHomFrom_singleton_cons]
    refine add_mem ?_ (ih fun u hu => hx u (List.mem_cons_of_mem t hu))
    rcases hx t List.mem_cons_self with h | h
    · rw [show RawVec.toHomFrom hcert Y [(c, [t])] = 0 from
        (RawVec.toHomFrom_congr fun b => by simp [RawVec.interp_component_singleton, h]).trans
          RawVec.toHomFrom_nil]
      exact zero_mem _
    · exact RawVec.toHomFrom_mem_dotsSpan_of_startsWithDot c t.1 h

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

/-- A raw family all of whose terms are in a submodule is in it. -/
lemma RawVec.toHomFrom_mem_of_forall {p : Submodule S ((𝕋).HomFrom (KLRWCat.of θ Y))}
    {x : RawVec S V numRed} (h : ∀ t ∈ x, RawVec.toHomFrom hcert Y [t] ∈ p) :
    RawVec.toHomFrom hcert Y x ∈ p := by
  induction x with
  | nil => rw [RawVec.toHomFrom_nil]; exact zero_mem _
  | cons t x ih =>
    rw [RawVec.toHomFrom_cons]
    exact add_mem (h t List.mem_cons_self) (ih fun u hu => h u (List.mem_cons_of_mem t hu))

/-- **The test modulo the dots is sound.** A raw family that passes `RawVec.isZeroModDots` at the
state of `Y` is in `𝔪M`. -/
lemma RawVec.toHomFrom_mem_dotsSpan_of_isZeroModDots {st : List (StrandData V numRed)}
    (hY : Y.toList = st) {x : RawVec S V numRed}
    (h : RawVec.isZeroModDots θ P fuel st x = true) :
    RawVec.toHomFrom hcert Y x ∈ dotsSpan Y (𝕋) := by
  rw [RawVec.toHomFrom_eq_map_dedup x _ fun c => interp_normalize θ fuel (x.component c)]
  refine RawVec.toHomFrom_mem_of_forall fun t ht => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
  refine RawVec.toHomFrom_singleton_mem_dotsSpan c fun u hu => ?_
  have hu' := List.all_eq_true.1 (List.all_eq_true.1 h c hc) u hu
  simpa [hY] using hu'

end ModDots

/-! ## Reading off the check -/

section Check

variable {hcert : cert.check θ P fuel = true} {Y : KLRWObject P}
  {hom : RawStateHomotopy S V numRed}

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P fuel hcert

/-- The table of straightened basis elements of the check. -/
local notation "𝕥" => straightTable θ P fuel hom.state (hom.entries.map RawHomotopyEntry.word)

/-- The map `B` that commutes with the dots and is given on the basis elements without dots by
the boundaries of the entries. -/
local notation "𝔹" => dotsExtension hcert Y fun a v => boundaryVec hom.state (hom.boundaryTerms a v)

/-- The map `h̃` that commutes with the dots and is given on the basis elements without dots by
the images of the entries. -/
local notation "𝕙" => dotsExtension hcert Y hom.image

/-- A checked homotopy modulo the dots has a checked entry for every basis element without
dots. -/
lemma exists_checkEntryModDots (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P fuel cert hom = true) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    ∃ en, hom.entry? (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)) = some en ∧
      checkEntryModDots θ P fuel cert hom 𝕥 en = true := by
  simp only [checkStateHomotopyModDots, checkEntriesModDots, allAsync_eq_all,
    Bool.and_eq_true] at hhom
  exact exists_entry_of_all_basisWords (test := fun _ e => checkEntryModDots θ P fuel cert hom _ e)
    hY hhom.2 a i

/-- `dotsExtension` commutes with the dots. -/
lemma commutesWithDots_dotsExtension (f : ℕ → List ℕ → RawVec S V numRed) :
    CommutesWithDots Y (𝕋) (dotsExtension hcert Y f) :=
  fun _ hds => LinearMap.ext fun z => dotsExtension_homPrecomp f hds z

/-- `dotsExtension f` on a basis element without dots is the family of `f`. -/
lemma dotsExtension_homBasis_of_dotless (f : ℕ → List ℕ → RawVec S V numRed) {a : (𝕋).ι}
    {i : normalIndexSet ((𝕋).obj a).toKLRWObject Y} (hi : i.1.1 = 0) :
    dotsExtension hcert Y f (homBasis Y (𝕋) ⟨a, i⟩) = RawVec.toHomFrom hcert Y
      (f (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val))) := by
  rw [dotsExtension_homBasis (ds := []) f a i fun p => by simp [hi], dotsHom_nil, homPrecomp_id]

/-- **Test 3 of `checkEntryModDots`.** The differential and the map of the boundaries agree
modulo the dots. -/
lemma homD_sub_boundaries_mem_dotsSpan (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P fuel cert hom = true)
    (z : (𝕋).HomFrom (KLRWCat.of θ Y)) :
    ((𝕋).homD S (KLRWCat.of θ Y) - 𝔹 : Module.End S _) z ∈ dotsSpan Y (𝕋) := by
  refine CommutesWithDots.apply_mem_dotsSpan_of_dotless
    ((commutesWithDots_homD Y (𝕋)).sub (commutesWithDots_dotsExtension _)) (fun a i hi => ?_) z
  obtain ⟨en, hen, hchk⟩ := exists_checkEntryModDots hY hhom a i
  simp only [checkEntryModDots, Bool.and_eq_true] at hchk
  have h1 := RawVec.toHomFrom_mem_dotsSpan_of_isZeroModDots (hcert := hcert) hY hchk.1.2
  rw [RawVec.toHomFrom_sub, RawVec.toHomFrom_applyD, toHomFrom_straightAt_eq_homBasis hY hi hen,
    RawVec.toHomFrom_termsVec] at h1
  rwa [LinearMap.sub_apply, dotsExtension_homBasis_of_dotless _ hi,
    RawStateHomotopy.boundaryTerms_eq_of_entry? hen]

/-- **Test 4 of `checkEntryModDots`.** `B h̃ + h̃ B` is the idempotent modulo the dots, on the
basis elements without dots. -/
lemma boundaries_homotopy_sub_mem_dotsSpan (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P fuel cert hom = true) {a : (𝕋).ι}
    {i : normalIndexSet ((𝕋).obj a).toKLRWObject Y} (hi : i.1.1 = 0) :
    𝔹 (𝕙 (homBasis Y (𝕋) ⟨a, i⟩)) + 𝕙 (𝔹 (homBasis Y (𝕋) ⟨a, i⟩)) -
      (𝕋).homIdem S _ (homBasis Y (𝕋) ⟨a, i⟩) ∈ dotsSpan Y (𝕋) := by
  obtain ⟨en, hen, hchk⟩ := exists_checkEntryModDots hY hhom a i
  simp only [checkEntryModDots, Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨him, -⟩, hbd⟩, -⟩, -⟩, h2⟩ := hchk
  have e2 := RawVec.toHomFrom_mem_dotsSpan_of_isZeroModDots (hcert := hcert) hY h2
  rw [RawVec.toHomFrom_sub, RawVec.toHomFrom_applyIdem, toHomFrom_straightAt_eq_homBasis hY hi hen,
    RawVec.toHomFrom_termsVec, RawVec.toHomFrom_collectTerms, boundaryVec_append,
    RawVec.toHomFrom_append] at e2
  rwa [dotsExtension_homBasis_of_dotless _ hi, dotsExtension_homBasis_of_dotless _ hi,
    RawStateHomotopy.image_eq_of_entry? hen, RawStateHomotopy.boundaryTerms_eq_of_entry? hen,
    dotsExtension_toHomFrom_boundaryVec hY _ him,
    show hom.image = fun a v => boundaryVec hom.state (hom.imageTerms a v) from rfl,
    dotsExtension_toHomFrom_boundaryVec hY _ hbd]

/-- **Test 2 of `checkEntryModDots`.** `h̃` maps a basis element to a family of its weight. -/
lemma dotsExtension_image_mem_weightSpan (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P fuel cert hom = true)
    (β : Σ a : (𝕋).ι, normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    𝕙 (homBasis Y (𝕋) β) ∈ weightSpan hcert Y (basisWeight hcert Y β) := by
  obtain ⟨a, i⟩ := β
  rw [(commutesWithDots_dotsExtension _).apply_homBasis]
  refine homPrecomp_dotsHom_mem_weightSpan ?_ _
  obtain ⟨en, hen, hchk⟩ := exists_checkEntryModDots hY hhom a (dotlessIndex i)
  simp only [checkEntryModDots, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨-, hsrc, hword⟩ := RawStateHomotopy.entry?_spec hen
  rw [dotsExtension_homBasis_of_dotless _ rfl, RawStateHomotopy.image_eq_of_entry? hen, ← hY]
  refine RawVec.toHomFrom_boundaryVec_mem_weightSpan fun t ht => ?_
  rw [hY, hchk.1.1.2 t ht, termWeight, hsrc, hword, ← hY]
  rfl

end Check

/-! ## The error is nilpotent -/

section Nilpotent

variable {hcert : cert.check θ P fuel = true} {Y : KLRWObject P}
  {hom : RawStateHomotopy S V numRed}

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P fuel hcert

/-- The map `B` that commutes with the dots and is given on the basis elements without dots by
the boundaries of the entries. -/
local notation "𝔹" => dotsExtension hcert Y fun a v => boundaryVec hom.state (hom.boundaryTerms a v)

/-- The map `h̃` that commutes with the dots and is given on the basis elements without dots by
the images of the entries. -/
local notation "𝕙" => dotsExtension hcert Y hom.image

/-- The differential. -/
local notation "𝔻" => IdempotentSumComplex.homD S
  (cert.toIdempotentSumComplexOfCheck θ P fuel hcert) (KLRWCat.of θ Y)

/-- The idempotent. -/
local notation "𝔾" => IdempotentSumComplex.homIdem S
  (cert.toIdempotentSumComplexOfCheck θ P fuel hcert) (KLRWCat.of θ Y)

/-- The error `E = G - (D h̃ + h̃ D)` commutes with the dots. -/
lemma commutesWithDots_error : CommutesWithDots Y (𝕋) (𝔾 - (𝔻 * 𝕙 + 𝕙 * 𝔻)) :=
  (commutesWithDots_homIdem Y _).sub
    (((commutesWithDots_homD Y _).mul (commutesWithDots_dotsExtension _)).add
      ((commutesWithDots_dotsExtension _).mul (commutesWithDots_homD Y _)))

/-- **The error is zero modulo the dots.** The error `E = G - (D h̃ + h̃ D)` maps everything into
`𝔪M`. -/
lemma error_mem_dotsSpan (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P fuel cert hom = true)
    (z : (𝕋).HomFrom (KLRWCat.of θ Y)) : (𝔾 - (𝔻 * 𝕙 + 𝕙 * 𝔻)) z ∈ dotsSpan Y (𝕋) := by
  refine commutesWithDots_error.apply_mem_dotsSpan_of_dotless (fun a i hi => ?_) z
  have he : (𝔾 - (𝔻 * 𝕙 + 𝕙 * 𝔻)) (homBasis Y (𝕋) ⟨a, i⟩) =
      -(𝔹 (𝕙 (homBasis Y (𝕋) ⟨a, i⟩)) + 𝕙 (𝔹 (homBasis Y (𝕋) ⟨a, i⟩)) -
        𝔾 (homBasis Y (𝕋) ⟨a, i⟩)) - (𝔻 - 𝔹 : Module.End S _) (𝕙 (homBasis Y (𝕋) ⟨a, i⟩)) -
        𝕙 ((𝔻 - 𝔹 : Module.End S _) (homBasis Y (𝕋) ⟨a, i⟩)) := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, map_sub]
    abel
  rw [he]
  exact sub_mem (sub_mem (neg_mem (boundaries_homotopy_sub_mem_dotsSpan hY hhom hi))
    (homD_sub_boundaries_mem_dotsSpan hY hhom _))
    ((commutesWithDots_dotsExtension _).apply_mem_dotsSpan
      (homD_sub_boundaries_mem_dotsSpan hY hhom _))

/-- The error `ε = G E G` maps everything into `𝔪M`. -/
lemma errorMap_mem_dotsSpan (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P fuel cert hom = true)
    (z : (𝕋).HomFrom (KLRWCat.of θ Y)) :
    (𝔾 * (𝔾 - (𝔻 * 𝕙 + 𝕙 * 𝔻)) * 𝔾) z ∈ dotsSpan Y (𝕋) :=
  (commutesWithDots_homIdem Y _).apply_mem_dotsSpan (error_mem_dotsSpan hY hhom _)

/-- The error `ε = G E G` preserves the weight. -/
lemma errorMap_mem_weightSpan (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P fuel cert hom = true) {n : ℤ}
    {z : (𝕋).HomFrom (KLRWCat.of θ Y)} (hz : z ∈ weightSpan hcert Y n) :
    (𝔾 * (𝔾 - (𝔻 * 𝕙 + 𝕙 * 𝔻)) * 𝔾) z ∈ weightSpan hcert Y n := by
  have hk {w : (𝕋).HomFrom (KLRWCat.of θ Y)} (hw : w ∈ weightSpan hcert Y n) :
      𝕙 w ∈ weightSpan hcert Y n :=
    apply_mem_weightSpan_of_homBasis (dotsExtension_image_mem_weightSpan hY hhom) hw
  have hG := homIdem_mem_weightSpan hz
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply]
  exact homIdem_mem_weightSpan (sub_mem (homIdem_mem_weightSpan hG)
    (add_mem (homD_mem_weightSpan (hk hG)) (hk (homD_mem_weightSpan hG))))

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

/-- **The error lowers the weight without dots.** -/
lemma errorMap_homBasis_mem_span (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P fuel cert hom = true)
    (β : Σ a : (𝕋).ι, normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    (𝔾 * (𝔾 - (𝔻 * 𝕙 + 𝕙 * 𝔻)) * 𝔾) (homBasis Y (𝕋) β) ∈ Submodule.span S
      (homBasis Y (𝕋) '' {γ | dotlessWeight hcert Y γ < dotlessWeight hcert Y β}) := by
  obtain ⟨a, i⟩ := β
  have hc : CommutesWithDots Y (𝕋) (𝔾 * (𝔾 - (𝔻 * 𝕙 + 𝕙 * 𝔻)) * 𝔾) :=
    ((commutesWithDots_homIdem Y _).mul commutesWithDots_error).mul (commutesWithDots_homIdem Y _)
  rw [hc.apply_homBasis]
  refine homPrecomp_dotsHom_mem_span_lt (color_ne_red_of_mem_flatMap Y i.2.2.2.2) ?_
  have hw : basisWeight hcert Y ⟨a, dotlessIndex i⟩ = dotlessWeight hcert Y ⟨a, i⟩ := by
    simp [basisWeight, dotlessIndex, dotlessWeight]
  have h := mem_span_inter_of_mem_weightSpan (errorMap_mem_dotsSpan hY hhom _)
    (errorMap_mem_weightSpan hY hhom (homBasis_mem_weightSpan ⟨a, dotlessIndex i⟩))
  refine Submodule.span_mono (Set.image_mono fun γ hγ => ?_) h
  rw [Set.mem_ofPred_eq, ← hw, ← hγ.2]
  exact dotlessWeight_lt_basisWeight hγ.1

/-- The weights without dots of the basis elements are bounded: there are finitely many basis
elements without dots. -/
lemma exists_bounds_dotlessWeight (hY : Y.toList = hom.state) : ∃ L U : ℤ,
    ∀ β, L ≤ dotlessWeight hcert Y β ∧ dotlessWeight hcert Y β ≤ U := by
  let l := (List.finRange cert.summands.length).flatMap fun a =>
    (basisWords cert.summands[a.val].state hom.state).map fun v =>
      (conormalWord hom.state [] v).degree P + cert.weightShift a.val
  have hl (β : Σ a : (𝕋).ι, normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
      dotlessWeight hcert Y β ∈ l :=
    List.mem_flatMap.2 ⟨β.1, List.mem_finRange _, List.mem_map.2
      ⟨_, map_val_mem_basisWords hY β.1 β.2, by rw [dotlessWeight, hY]⟩⟩
  obtain ⟨L, hL⟩ := (List.finite_toSet l).bddBelow
  obtain ⟨U, hU⟩ := (List.finite_toSet l).bddAbove
  exact ⟨L, U, fun β => ⟨hL (hl β), hU (hl β)⟩⟩

/-- **The error is nilpotent.** For a checked homotopy modulo the dots, the error
`G (G - (D h̃ + h̃ D)) G` of the map `h̃` given by the images of the entries is nilpotent. -/
theorem isNilpotent_error (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P fuel cert hom = true) :
    IsNilpotent (𝔾 * (𝔾 - (𝔻 * 𝕙 + 𝕙 * 𝔻)) * 𝔾) := by
  obtain ⟨L, U, hb⟩ := exists_bounds_dotlessWeight (hcert := hcert) hY
  exact LinearMap.isNilpotent_of_lt (homBasis Y (𝕋)).span_eq hb
    (errorMap_homBasis_mem_span hY hhom)

end Nilpotent

/-! ## Soundness -/

/-- **Soundness of the check of a homotopy modulo the dots.** If a homotopy modulo the dots at
the state of `Y` passes `checkStateHomotopyModDots`, then the complex of the morphisms from `Y`
into the complex of the certificate has a contracting homotopy: an `S`-linear `h` with
`D h + h D = G`. Hence it is exact
(`CategoryTheory.IdempotentSumComplex.HasContractingHomotopy.isExactInDegree`). -/
theorem hasContractingHomotopy_of_checkStateHomotopyModDots (hcert : cert.check θ P fuel = true)
    {hom : RawStateHomotopy S V numRed} {Y : KLRWObject P} (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P fuel cert hom = true) :
    (cert.toIdempotentSumComplexOfCheck θ P fuel hcert).HasContractingHomotopy S
      (KLRWCat.of θ Y) := by
  obtain ⟨h, hh⟩ := exists_mul_add_mul_eq_of_isNilpotent (LinearMap.ext fun z => homD_homD z)
    (LinearMap.ext fun z => homIdem_homIdem z) (LinearMap.ext fun z => homD_homIdem z)
    (LinearMap.ext fun z => homIdem_homD z) (isNilpotent_error hY hhom)
  exact ⟨h, LinearMap.congr_fun hh⟩

/-- **Soundness of the check of a homotopy modulo the dots with computed boundaries.** If a
homotopy modulo the dots at the state of `Y` passes `checkStateHomotopyModDotsAuto`, which
replaces its boundaries by the candidates of `boundaryModDots` and checks the result, then the
complex of the morphisms from `Y` into the complex of the certificate has a contracting
homotopy. The candidates are not trusted. -/
theorem hasContractingHomotopy_of_checkStateHomotopyModDotsAuto
    (hcert : cert.check θ P fuel = true) {hom : RawStateHomotopy S V numRed} {Y : KLRWObject P}
    (hY : Y.toList = hom.state) (hhom : checkStateHomotopyModDotsAuto θ P fuel cert hom = true) :
    (cert.toIdempotentSumComplexOfCheck θ P fuel hcert).HasContractingHomotopy S
      (KLRWCat.of θ Y) :=
  hasContractingHomotopy_of_checkStateHomotopyModDots
    (hom := hom.withBoundariesModDots θ P fuel cert _) hcert hY
    ((checkStateHomotopyModDotsAuto_eq θ P fuel cert hom).symm.trans hhom)

end KLRW.Certificate
