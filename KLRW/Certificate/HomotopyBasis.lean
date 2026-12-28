/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Conormal
public import KLRW.Basis.DotPolynomial
public import KLRW.Basis.Enumeration
public import KLRW.Certificate.HomotopyVec

/-! # The basis of the families of morphisms, and maps that commute with the dots

For an object `Y` and a complex `T` of summands of objects of the KLRW category, the families of
morphisms from `Y` into the summands of `T` have the basis $ψ_{\bar v}\, y^e$: dots at `Y`
followed by the basis element of a normal word at a summand. The differential of `T` and its
idempotent commute with the dots at `Y`. This file constructs the basis, and shows that an
endomorphism that commutes with the dots is determined by its values on the basis elements
without dots, which can be prescribed.

## Main definitions

* `KLRW.Certificate.dotsHom`: the endomorphism $y^{ds}$ of `Y` given by dots.
* `KLRW.Certificate.homBasis`: the basis of the families of morphisms from `Y` into the summands
  of `T`, made of the bases `KLRW.conormalBasis` of the summands.
* `KLRW.Certificate.dotlessIndex`: the index of the basis element without dots under a basis
  element; `homBasis_eq_homPrecomp_dotlessIndex` writes a basis element as this one, composed
  with dots.
* `KLRW.Certificate.CommutesWithDots`: endomorphisms that commute with the dots at `Y`.
* `KLRW.Certificate.dotsExtension`: for the complex of a checked certificate, the linear map
  given on the basis elements without dots by raw families, extended to the other basis elements
  by composing with the dots.

## Main statements

* `KLRW.Certificate.CommutesWithDots.ext_dotless`: two endomorphisms that commute with the dots
  and agree on the basis elements without dots are equal.
* `KLRW.Certificate.commutesWithDots_dotsExtension`, `dotsExtension_homBasis_of_dotless`:
  `dotsExtension` commutes with the dots and has the prescribed values.
* `KLRW.Certificate.RawVec.toHomFrom_conormalWord`: a basis element as a raw family.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory IdempotentSumComplex KLRW.Straightening

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
  [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {cert : RawCertificate S V numRed}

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

variable {Y} in
/-- The part of a basis element in the degree `n`: the basis element itself if its summand has
degree `n`, and zero otherwise. -/
lemma homRestrict_homBasis (T : IdempotentSumComplex (KLRWCat θ P)) (n : ℕ) (a : T.ι)
    (i : normalIndexSet (T.obj a).toKLRWObject Y) :
    T.homRestrict S _ n (homBasis Y T ⟨a, i⟩) =
      if T.deg a = n then homBasis Y T ⟨a, i⟩ else 0 := by
  classical
  funext b
  rw [homRestrict_apply, homBasis_apply]
  by_cases hb : b = a
  · subst hb
    split_ifs <;> rfl
  · rw [Pi.single_eq_of_ne hb]
    split_ifs <;> simp [Pi.single_eq_of_ne hb]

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

/-- The positions of a list with `e p` entries `p` are black, if `e` vanishes at the red
positions. -/
lemma color_ne_red_of_count_eq {ds : List (Fin P.numStrands)} {e : Fin P.numStrands → ℕ}
    (hds : ∀ p, ds.count p = e p) (he : ∀ p, (Y.strandSeq p).color = .red → e p = 0) :
    ∀ p ∈ ds, (Y.strandSeq p).color ≠ .red := fun p hp hr =>
  (List.count_pos_iff.2 hp).ne' ((hds p).trans (he p hr))

/-- The case of `color_ne_red_of_count_eq` for the sorted list of positions. -/
lemma color_ne_red_of_mem_flatMap {e : Fin P.numStrands → ℕ}
    (he : ∀ p, (Y.strandSeq p).color = .red → e p = 0) :
    ∀ p ∈ (List.finRange P.numStrands).flatMap (fun q => List.replicate (e q) q),
      (Y.strandSeq p).color ≠ .red :=
  color_ne_red_of_count_eq Y (count_flatMap_finRange_replicate e) he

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

/-- The raw word of dots at `Y` is the word of dots. -/
lemma interp_mk_map_dot (ds : List (Fin P.numStrands)) :
    RawWord.interp θ P ⟨Y.toList, (ds.map (·.val)).map RawGen.dot⟩ =
      wordMorph θ Y (ds.map .dot) := by
  rw [RawWord.interp_mk_toList, interpGens_of_toOps?_eq_some θ (toOps?_map_dot ds)]

/-- The raw word `conormalWord` is the reflected normal diagram `KLRW.conormalMorph`. -/
lemma interp_conormalWord (ds : List (Fin P.numStrands)) (v : List (Fin (P.numStrands - 1))) :
    RawWord.interp θ P (conormalWord Y.toList (ds.map (·.val)) (v.map (·.val))) =
      conormalMorph θ Y ds v := by
  have hv : (v.map (·.val)).reverse.map RawGen.cross =
      (v.reverse.map (·.val)).map RawGen.cross := by
    simp only [List.map_reverse]
  rw [conormalWord, RawWord.interp_mk_toList, hv, interpGens_of_toOps?_eq_some θ
    (toOps?_append_of_eq (toOps?_map_cross v.reverse) (toOps?_map_dot ds)), conormalMorph,
    List.map_reverse]

end Basis

/-! ## Endomorphisms that commute with the dots -/

section CommutesWithDots

omit [DecidableRel Γ.Adj] [DecidableEq S]

variable (Y : KLRWObject P) (T : IdempotentSumComplex (KLRWCat θ P))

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
  (Submodule.span_le (p := p.comap f)).2 (Set.range_subset_iff.2 h) ((homBasis Y T).mem_span z)

/-- An endomorphism that commutes with the dots, on a basis element: the dots of the basis
element in front of its value on the basis element without dots. -/
lemma CommutesWithDots.apply_homBasis {f : Module.End S (T.HomFrom (KLRWCat.of θ Y))}
    (hf : CommutesWithDots Y T f) (a : T.ι) (i : normalIndexSet (T.obj a).toKLRWObject Y) :
    f (homBasis Y T ⟨a, i⟩) = homPrecomp S
      (dotsHom θ Y ((List.finRange P.numStrands).flatMap fun p => List.replicate (i.1.1 p) p))
      (f (homBasis Y T ⟨a, dotlessIndex i⟩)) := by
  rw [homBasis_eq_homPrecomp_dotlessIndex Y T a i, ← Module.End.mul_apply,
    (hf _ (color_ne_red_of_mem_flatMap Y i.2.2.2.2)).eq, Module.End.mul_apply]

/-- Two maps that commute with the dots and agree on the basis elements without dots are
equal. -/
lemma CommutesWithDots.ext_dotless {f g : Module.End S (T.HomFrom (KLRWCat.of θ Y))}
    (hf : CommutesWithDots Y T f) (hg : CommutesWithDots Y T g)
    (h : ∀ a i, i.1.1 = 0 → f (homBasis Y T ⟨a, i⟩) = g (homBasis Y T ⟨a, i⟩)) : f = g :=
  (homBasis Y T).ext fun ⟨a, i⟩ => by rw [hf.apply_homBasis, hg.apply_homBasis, h a _ rfl]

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

end CommutesWithDots

/-! ## Linear maps given by their values on the basis without dots -/

section Extension

variable (hcert : cert.check θ P = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

variable {hcert Y}

/-- The crossing word of an index of the basis of the morphisms from `Y` to a summand is a
basis word from the state of the summand to the state `Y`. -/
lemma map_val_mem_basisWords {st : List (StrandData V numRed)} (hY : Y.toList = st) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    i.1.2.map (·.val) ∈
      basisWords cert.summands[Fin.val (n := cert.summands.length) a].state st := by
  rw [← cert.toIdempotentSumComplexOfCheck_obj_toList θ P hcert, ← hY]
  exact (mem_basisWords_toList_iff _ _ _).2 ⟨i.1.2, rfl, i.2.1, i.2.2.1, i.2.2.2.1⟩

/-- The basis element $c\, ψ_{\bar v}\, y^{ds}$ at the summand `a`, as a raw family. -/
lemma RawVec.toHomFrom_conormalWord (a : (𝕋).ι) (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y)
    {ds : List (Fin P.numStrands)} (hds : ∀ p, ds.count p = i.1.1 p) (c : S) :
    RawVec.toHomFrom hcert Y [(Fin.val (n := cert.summands.length) a,
        [(c, conormalWord Y.toList (ds.map (·.val)) (i.1.2.map (·.val)))])] =
      c • homBasis Y (𝕋) ⟨a, i⟩ := by
  have hm : conormalMorph θ Y ds i.1.2 ∈ klrwHom θ Y ((𝕋).obj a).toKLRWObject :=
    coe_conormalBasis (θ := θ) i hds ▸ (conormalBasis θ Y _ i).2
  rw [RawVec.toHomFrom_singleton_eq_single a (Submodule.smul_mem _ c hm)
    (by rw [RawElt.interp_singleton, interp_conormalWord]), homBasis_apply, ← Pi.single_smul]
  exact congrArg _ (KLRWCat.hom_ext (congrArg (c • ·) (coe_conormalBasis i hds).symm))

/-- The basis element $c\, ψ_{\bar v}$ without dots at the summand `a`, as a raw family. -/
lemma RawVec.toHomFrom_conormalWord_nil (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) (hi : i.1.1 = 0) (c : S) :
    RawVec.toHomFrom hcert Y [(Fin.val (n := cert.summands.length) a,
        [(c, conormalWord Y.toList [] (i.1.2.map (·.val)))])] = c • homBasis Y (𝕋) ⟨a, i⟩ :=
  RawVec.toHomFrom_conormalWord a i (ds := []) (fun p => by simp [hi]) c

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

/-- `dotsExtension f` on a basis element without dots is the family of `f`. -/
lemma dotsExtension_homBasis_of_dotless (f : ℕ → List ℕ → RawVec S V numRed) {a : (𝕋).ι}
    {i : normalIndexSet ((𝕋).obj a).toKLRWObject Y} (hi : i.1.1 = 0) :
    dotsExtension hcert Y f (homBasis Y (𝕋) ⟨a, i⟩) = RawVec.toHomFrom hcert Y
      (f (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val))) := by
  rw [dotsExtension_homBasis (ds := []) f a i fun p => by simp [hi], dotsHom_nil, homPrecomp_id]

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

/-- `dotsExtension` commutes with the dots. -/
lemma commutesWithDots_dotsExtension (f : ℕ → List ℕ → RawVec S V numRed) :
    CommutesWithDots Y (𝕋) (dotsExtension hcert Y f) :=
  fun _ hds => LinearMap.ext fun z => dotsExtension_homPrecomp f hds z

end Extension

end KLRW.Certificate
