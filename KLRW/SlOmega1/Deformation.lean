/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Deformation.CupComplexDeformation
public import KLRW.SlOmega1.Graded
public import KLRW.SlOmega1.Resolution

/-! # The deformations of the resolution of the cup module for `sl_{n+2}` and `ω₁`

The complex `cupComplex θ c hc` is a linear resolution of the cup module if the parameters `t`, `u`
and the coefficients `c` are units. This file shows that its differential is then rigid and
unobstructed, for all `n` and over every commutative ring, and deduces the uniqueness of its
deformations: a graded differential over parameters `θ` in a polynomial ring `k[x_i]` whose value at
`x = 0` is the differential of `cupComplex` at unit parameters is unique up to conjugation, to every
order in the variables.

## Main statements

* `KLRW.SlOmega1.isMinuscule_cupObject`: the cup object is a minuscule state.
* `KLRW.SlOmega1.isRigid_cupComplex`, `KLRW.SlOmega1.isUnobstructed_cupComplex`.
* `KLRW.SlOmega1.exists_deformation_cupComplex`, `KLRW.SlOmega1.exists_gauge_cupComplex`.
-/

public section

namespace KLRW.SlOmega1

open MvPolynomial KLRWAlg CategoryTheory

variable {n : ℕ}

/-! ## The cup object is minuscule -/

/-- The weight of the first `m + 1` strands of the cup object is `ω_m - ω_{m-1}`: its pairing with
the coroot of the vertex `j` is `1` for `j = m`, `-1` for `j = m - 1` and `0` otherwise. -/
lemma pairingBefore_cupObject (m : ℕ) (hm : m + 1 < (structureA n).numStrands) (j : Fin (n + 1)) :
    (cupObject n).pairingBefore ⟨m + 1, hm⟩ j =
      if j.val = m then 1 else if j.val + 1 = m then -1 else 0 := by
  have hn := numStrands_structureA n
  induction m with
  | zero =>
    have h := (cupObject n).pairingBefore_adjRight_of_val_eq_zero (k := ⟨0, by omega⟩) rfl j
    refine h.trans ?_
    rw [strandSeq_cupObject, show Fin.cast hn (adjLeft ⟨0, by omega⟩) = 0 from Fin.ext (by simp),
      pathStrand_zero, StrandData.pairing_red, redStrands_structureA_zero]
    simp only [Fin.ext_iff, Fin.val_zero]
    split_ifs <;> first | rfl | omega
  | succ m ih =>
    have h := (cupObject n).pairingBefore_adjRight ⟨m + 1, by omega⟩ j
    refine h.trans ?_
    have hs : (cupObject n).strandSeq (adjLeft ⟨m + 1, by omega⟩) = .black ⟨m, by omega⟩ := by
      rw [strandSeq_cupObject, ← pathStrand_succ_castSucc]
      exact congrArg _ (Fin.ext rfl)
    rw [hs, StrandData.pairing_black, show adjLeft ⟨m + 1, _⟩ = ⟨m + 1, by omega⟩ from Fin.ext rfl,
      ih (by omega)]
    simp only [Fin.ext_iff, SimpleGraph.pathGraph_adj]
    split_ifs <;> omega

/-- **The cup object is a minuscule state.** -/
theorem isMinuscule_cupObject : (cupObject n).IsMinuscule := by
  have hn := numStrands_structureA n
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p i hp => ?_⟩
  · rw [strandSeq_cupObject, show Fin.cast hn p = 0 from Fin.ext hp, pathStrand_zero]
    rfl
  · rw [strandSeq_cupObject] at hp
    obtain ⟨-, h⟩ | ⟨-, h⟩ := pathStrand_eq_red (StrandData.eq_red_redIndex _ hp) <;>
    · have := congrArg Fin.val h
      simp only [Fin.val_cast, Fin.val_zero, Fin.val_last] at this
      omega
  · rw [strandSeq_cupObject, ← pathStrand_succ_castSucc] at hp
    have h := congrArg Fin.val (pathStrand_injective n hp)
    simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_succ] at h
    rw [show p = ⟨i.val + 1, by omega⟩ from Fin.ext h, pairingBefore_cupObject, ite_eq_left rfl]

/-! ## Rigidity -/

section Rigid

variable {S : Type*} [CommRing S] {θ : KLRWParams S (SimpleGraph.pathGraph (n + 1))}
  {c : Fin (n + 2) → S} (hc : ∑ e, C (c e) * edgePoly θ e = 0)

/-- The summand of degree zero of `cupComplex`. -/
abbrev cupIndexZero (n : ℕ) : CupIndex n := ⟨(∅, 0), Nat.zero_le _⟩

/-- The cup module is concentrated in degree `0`. -/
lemma isCupModuleInDegreeZero_cupObject (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) :
    IsCupModuleInDegreeZero θ ((cupComplex θ c hc).obj (cupIndexZero n)).toKLRWObject := by
  have h := isMinuscule_cupObject.isCupModuleInDegreeZero hr ht hu
  rwa [← repState_empty] at h

/-- The complex `cupComplex` is exact at every object. -/
lemma isExactAt_cupComplex (hcu : ∀ e, IsUnit (c e)) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) (Y : KLRWObject (structureA n)) :
    IsExactAt (cupComplex θ c hc) Y :=
  ⟨fun k => isExactInDegree_succ_cupComplex θ c hc hcu ht hu k Y, fun hY =>
    isExactInDegree_zero_cupComplex_of_ne θ c hc hcu fun h => not_isViolated_cupObject (h ▸ hY)⟩

/-- In the linear complex `cupComplex` a summand of positive degree has another shift than the
summand of degree zero. -/
lemma shift_ne_of_deg_eq_succ {m : ℕ} (a : CupIndex n) (ha : a.1.1.card + 2 * a.1.2 = m + 1) :
    ((a.1.1.card + 2 * a.1.2 : ℕ) : ℤ) ≠
      (((cupIndexZero n).1.1.card + 2 * (cupIndexZero n).1.2 : ℕ) : ℤ) := by
  simp only [Finset.card_empty]
  omega

variable (hr : ∀ i, IsUnit (θ.r i)) (hcu : ∀ e, IsUnit (c e)) (ht : ∀ d, IsUnit (θ.t d))
  (hu : ∀ i, IsUnit (θ.u i))
include hr hcu ht hu

/-- **The differential of `cupComplex` is rigid at unit parameters.** -/
theorem isRigid_cupComplex :
    IsRigid (grading θ (structureA n)) (fun a => ((cupComplex θ c hc).idem a).val)
      (cupComplex θ c hc).deg (fun a => ((a.1.1.card + 2 * a.1.2 : ℕ) : ℤ))
      (dMatrix (cupComplex θ c hc)) :=
  isRigid_dMatrix (T := cupComplex θ c hc) (a₀ := cupIndexZero n)
    (isCupModuleInDegreeZero_cupObject hc hr ht hu) cupIndex_deg_eq_zero_iff rfl
    (isExactAt_cupComplex hc hcu ht hu) (isGradedComplex_cupComplex _ c hc) shift_ne_of_deg_eq_succ

/-- **The differential of `cupComplex` is unobstructed at unit parameters.** -/
theorem isUnobstructed_cupComplex :
    IsUnobstructed (grading θ (structureA n)) (fun a => ((cupComplex θ c hc).idem a).val)
      (cupComplex θ c hc).deg (fun a => ((a.1.1.card + 2 * a.1.2 : ℕ) : ℤ))
      (dMatrix (cupComplex θ c hc)) :=
  isUnobstructed_dMatrix (T := cupComplex θ c hc) (a₀ := cupIndexZero n)
    (isCupModuleInDegreeZero_cupObject hc hr ht hu) cupIndex_deg_eq_zero_iff rfl
    (isExactAt_cupComplex hc hcu ht hu) (isGradedComplex_cupComplex _ c hc) shift_ne_of_deg_eq_succ

end Rigid

/-! ## Deformations -/

section Deformation

variable {k σ : Type*} [CommRing k]
  {θ : KLRWParams (MvPolynomial σ k) (SimpleGraph.pathGraph (n + 1))} {c : Fin (n + 2) → k}
  (hc : ∑ e, C (c e) * edgePoly (θ.map constantCoeff) e = 0)

variable (hr : ∀ i, IsUnit ((θ.map constantCoeff).r i)) (hcu : ∀ e, IsUnit (c e))
  (ht : ∀ d, IsUnit ((θ.map constantCoeff).t d)) (hu : ∀ i, IsUnit ((θ.map constantCoeff).u i))
include hr hcu ht hu

/-- **The existence of deformations of `cupComplex` around unit parameters**: for every `N` its
differential extends to a graded matrix over the parameters `θ` whose square lies in the `N`-th
power of the ideal of the variables. -/
theorem exists_deformation_cupComplex (N : ℕ) :
    ∃ D ∈ gradedEnd (grading θ (structureA n))
        (fun a => idemMorph θ ((cupComplex _ c hc).obj a).toKLRWObject) (cupComplex _ c hc).deg
        (fun a => ((a.1.1.card + 2 * a.1.2 : ℕ) : ℤ)) 1,
      D.map (baseChange constantCoeff θ) = dMatrix (cupComplex _ c hc) ∧
      ∀ b a, (D * D) b a ∈ idealOfVars σ k ^ N •
        (⊤ : Submodule (MvPolynomial σ k) (KLRWAlg θ (structureA n))) :=
  exists_deformation_dMatrix (T := cupComplex _ c hc) (a₀ := cupIndexZero n)
    (isCupModuleInDegreeZero_cupObject hc hr ht hu) cupIndex_deg_eq_zero_iff (fun _ => rfl)
    (isExactAt_cupComplex hc hcu ht hu) (isGradedComplex_cupComplex _ c hc) shift_ne_of_deg_eq_succ
    N

/-- **The uniqueness of the deformations of `cupComplex` around unit parameters**: two graded
differentials over the parameters `θ` with the value `cupComplex` at `x = 0` are conjugate by some
`1 + H`, with `H = 0` at `x = 0`, to every order in the variables. -/
theorem exists_gauge_cupComplex {D D' : Matrix (CupIndex n) (CupIndex n) (KLRWAlg θ (structureA n))}
    (hD : D ∈ gradedEnd (grading θ (structureA n))
        (fun a => idemMorph θ ((cupComplex _ c hc).obj a).toKLRWObject) (cupComplex _ c hc).deg
        (fun a => ((a.1.1.card + 2 * a.1.2 : ℕ) : ℤ)) 1)
    (hD' : D' ∈ gradedEnd (grading θ (structureA n))
        (fun a => idemMorph θ ((cupComplex _ c hc).obj a).toKLRWObject) (cupComplex _ c hc).deg
        (fun a => ((a.1.1.card + 2 * a.1.2 : ℕ) : ℤ)) 1)
    (hDD : D * D = 0) (hDD' : D' * D' = 0)
    (hD₀ : D.map (baseChange constantCoeff θ) = dMatrix (cupComplex _ c hc))
    (hD₀' : D'.map (baseChange constantCoeff θ) = dMatrix (cupComplex _ c hc)) (N : ℕ) :
    ∃ H : Matrix (CupIndex n) (CupIndex n) (KLRWAlg θ (structureA n)),
      H ∈ gradedEnd (grading θ (structureA n))
        (fun a => idemMorph θ ((cupComplex _ c hc).obj a).toKLRWObject) (cupComplex _ c hc).deg
        (fun a => ((a.1.1.card + 2 * a.1.2 : ℕ) : ℤ)) 0 ∧
      H.map (baseChange constantCoeff θ) = 0 ∧
      ∀ b a, (D' * (1 + H) - (1 + H) * D) b a ∈ idealOfVars σ k ^ N •
        (⊤ : Submodule (MvPolynomial σ k) (KLRWAlg θ (structureA n))) :=
  letI : DecidableEq (cupComplex _ c hc).ι := inferInstanceAs (DecidableEq (CupIndex n))
  exists_gauge_dMatrix (T := cupComplex _ c hc) (a₀ := cupIndexZero n)
    (isCupModuleInDegreeZero_cupObject hc hr ht hu) cupIndex_deg_eq_zero_iff (fun _ => rfl)
    (isExactAt_cupComplex hc hcu ht hu) (isGradedComplex_cupComplex _ c hc) shift_ne_of_deg_eq_succ
    hD hD' hDD hDD' hD₀ hD₀' N

end Deformation

end KLRW.SlOmega1
