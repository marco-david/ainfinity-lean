/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.HomotopyBasis
public import KLRW.Certificate.HomotopyModDots

/-! # Families of morphisms modulo the dots

Let `M` be the module of families of morphisms from an object `Y` into the summands of a complex
`T`. This file studies the span `𝔪M` of the basis elements with at least one dot, and shows that
the test `RawVec.isZeroModDots` of the check of a homotopy modulo the dots
(`KLRW/Certificate/HomotopyModDots.lean`) detects families in `𝔪M`.

## Main definitions

* `KLRW.Certificate.dotsSpan`: the span `𝔪M` of the basis elements with at least one dot.

## Main statements

* `KLRW.Certificate.homPrecomp_dotsHom_mem_dotsSpan`: families with dots in front are in `𝔪M`.
* `KLRW.Certificate.CommutesWithDots.apply_mem_dotsSpan_of_dotless`: an endomorphism that
  commutes with the dots and maps the basis elements without dots into `𝔪M` maps everything
  into `𝔪M`.
* `KLRW.Certificate.RawVec.toHomFrom_mem_dotsSpan_of_isZeroModDots`: the test
  `RawVec.isZeroModDots` is sound: the family lies in `𝔪M`.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory IdempotentSumComplex KLRW.Straightening

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
  [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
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

variable {Y T}

/-- A linear map that maps every basis element into a submodule maps everything into it. -/
lemma apply_mem_of_forall_homBasis {N : Type*} [AddCommMonoid N] [Module S N]
    {f : T.HomFrom (KLRWCat.of θ Y) →ₗ[S] N} {p : Submodule S N}
    (h : ∀ β, f (homBasis Y T β) ∈ p) (z : T.HomFrom (KLRWCat.of θ Y)) : f z ∈ p :=
  LinearMap.apply_mem_of_mem_span_image (s := Set.univ) (fun β _ => h β)
    (by rw [Set.image_univ]; exact (homBasis Y T).mem_span z)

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

end DotsSpan

/-! ## Families that are zero modulo the dots -/

section ModDots

variable {hcert : cert.check θ P = true} {Y : KLRWObject P}

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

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

/-- A raw family with one component, each of whose terms has coefficient `0` or starts at `Y`
with a dot at a black position, is in `𝔪M`. -/
lemma RawVec.toHomFrom_singleton_mem_dotsSpan (c : ℕ) {x : RawElt S V numRed}
    (hx : ∀ t ∈ x, t.1 = 0 ∨ startsWithDot Y.toList t.2 = true) :
    RawVec.toHomFrom hcert Y [(c, x)] ∈ dotsSpan Y (𝕋) := by
  induction x with
  | nil =>
    rw [RawVec.toHomFrom_singleton_eq_zero c (RawElt.interp_nil θ)]
    exact zero_mem _
  | cons t x ih =>
    rw [RawVec.toHomFrom_singleton_cons]
    refine add_mem ?_ (ih fun u hu => hx u (List.mem_cons_of_mem t hu))
    rcases hx t List.mem_cons_self with h | h
    · rw [RawVec.toHomFrom_singleton_eq_zero c (by simp [h])]
      exact zero_mem _
    · exact RawVec.toHomFrom_mem_dotsSpan_of_startsWithDot c t.1 h

/-- **The test modulo the dots is sound.** A raw family that passes `RawVec.isZeroModDots` at the
state of `Y` is in `𝔪M`. -/
lemma RawVec.toHomFrom_mem_dotsSpan_of_isZeroModDots {st : List (StrandData V numRed)}
    (hY : Y.toList = st) {x : RawVec S V numRed}
    (h : RawVec.isZeroModDots θ P st x = true) :
    RawVec.toHomFrom hcert Y x ∈ dotsSpan Y (𝕋) := by
  rw [RawVec.toHomFrom_eq_map_dedup x _ fun c => interp_normalize θ (x.component c)]
  refine RawVec.toHomFrom_mem_of_forall fun t ht => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
  refine RawVec.toHomFrom_singleton_mem_dotsSpan c fun u hu => ?_
  have hu' := List.all_eq_true.1 (List.all_eq_true.1 h c hc) u hu
  simpa [hY] using hu'

end ModDots

end KLRW.Certificate
