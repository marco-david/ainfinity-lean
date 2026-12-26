/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.HomotopyBasis

/-! # Expansions of families of morphisms in the basis

The homotopy checks work with expansions of families of morphisms in the basis
`KLRW.Certificate.homBasis`: lists of terms `KLRW.Certificate.RawBoundaryTerm`. This file shows
that a basis element only depends on the number of its dots at each position, and that collecting
the terms of an expansion does not change its family.

## Main statements

* `KLRW.Certificate.interp_conormalWord_of_perm`: the raw word of a basis element does not depend
  on the order of its dots.
* `KLRW.Certificate.sum_map_collectTerms`: collecting terms does not change a sum over the terms
  that is additive in the coefficients.
* `KLRW.Certificate.RawVec.toHomFrom_collectTerms`: collecting terms does not change a family.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory IdempotentSumComplex KLRW.Straightening

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
  [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {cert : RawCertificate S V numRed}

/-! ## Collecting the terms of an expansion -/

section Collect

variable {hcert : cert.check θ P = true} {Y : KLRWObject P}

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

end Collect

end KLRW.Certificate
