/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.CycleSlideCorrection
public import KLRW.Standard.FarCycle
public import KLRW.Standard.MoveStrand

/-! # The map between two standard modules given by moving a strand

Let `Y` be a standard state whose last block starts with the red strand at the position `a`, and let
`q₀ > a` be the position of a black strand that is far from all strands to its right. Assume that
the state `Y.pullLeft a q₀`, in which this strand is the last strand of the block before, is
standard too. This file proves that the right multiplication with the diagram
`KLRW.pushRightMorph θ Y a q₀`, which moves the strand from `a` to `q₀`, maps the left ideal
`KLRW.standardIdeal θ Y` into the left ideal `KLRW.standardIdeal θ (Y.pullLeft a q₀)`. So it gives
a linear map between the two standard modules.

## Main statements

* `KLRW.wordMorph_cross_mul_pushRightMorph_mul_farMorph_mem`: a crossing inside a block that is not
  far, above the moving strand and a far morphism, lies in the ideal of `Y.pullLeft a q₀`.
* `KLRW.mul_pushRightMorph_mem_standardIdeal`,
  `KLRW.standardIdeal_le_comap_pushRightMorph`: the right multiplication with the moving strand maps
  one ideal into the other.

## Proof

A generator of `standardIdeal θ Y` is a crossing `k` after a far morphism from `Y` to a state `W`.
The far morphism slides through the moving strand (`KLRW.farMorph_mul_pushRightMorph`). Let `q` be
the position of the moving strand in `W`. The crossing `k` is one of the following.

* It is away from the path, or it crosses two strands that the moving strand has passed. Then it
  moves to the bottom, where it is a crossing that is not far. If the braid relation has a
  correction term, this term contains a strand that moves right across a strand that is not far
  from it.
* It crosses the moving strand and its left neighbour. Then there is a double crossing, which is a
  combination of dots. They move to the bottom, up to correction terms of the same kind.
* It crosses the moving strand and its right neighbour. This is impossible, because this crossing
  is far.
-/

@[expose] public section

namespace KLRW

open KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}

/-! ## Crossings and cycles at the bottom of the moving strand -/

/-- Two positions are in the same block if all strands after the first one, up to the second one,
are black. -/
lemma KLRWObject.redBlock_eq_of_forall_black {Y : KLRWObject P} {p q : Fin P.numStrands}
    (hpq : p ≤ q) (h : ∀ r, p < r → r ≤ q → (Y.strandSeq r).color = .black) :
    Y.redBlock p = Y.redBlock q := by
  refine congrArg Finset.card (Finset.ext fun r => ?_)
  simp only [Finset.mem_filter, Finset.mem_Iic, and_congr_left_iff]
  refine fun hr => ⟨fun hrp => hrp.trans hpq, fun hrq => ?_⟩
  by_contra! hpr
  simp [h r hpr hrq] at hr

variable {W Z : KLRWObject P} {i : V} {k : Fin (P.numStrands - 1)}

/-- A crossing that is not far and whose right strand is black, after a far morphism, lies in the
ideal. -/
lemma wordMorph_cross_mul_farMorph_mem_standardIdeal_of_black (h : W.IsFarReachable Z)
    (hb : (W.strandSeq (adjRight k)).color = .black) (hfar : ¬ W.IsFarCross k) :
    wordMorph θ W [.cross k] * farMorph θ W Z ∈ standardIdeal θ Z :=
  wordMorph_cross_mul_farMorph_mem_standardIdeal h
    ((Z.redBlock_adjLeft_eq_adjRight_iff k).2 ((h.color_eq _).symm.trans hb)) hfar

/-- If `x` and `y` agree up to a left ideal whose generators are mapped into the left ideal `J` by
the right multiplication with `f`, and `y * f` is in `J`, then so is `x * f`. -/
lemma mul_mem_of_sub_mem_span {A : Type*} [Ring A] {T : Set A} {J : Ideal A} {x y f : A}
    (hxy : x - y ∈ Ideal.span T) (hT : ∀ t ∈ T, t * f ∈ J) (hy : y * f ∈ J) : x * f ∈ J := by
  have h := add_mem (mul_mem_of_mem_span hT hxy) hy
  rwa [← add_mul, sub_add_cancel] at h

section PullLeft

variable {a : ℕ} {q : Fin P.numStrands}

/-- **The correction terms lie in the ideal.** Let `s < r < q` be positions of `W` that the moving
strand has passed, so that the strands are at the positions `s + 1` and `r + 1` of `W.pullLeft a q`.
If the two strands are not far, the diagram that moves the strand at `s + 1` right to `q`, after a
far morphism, lies in the ideal. -/
lemma conormalMorph_pullLeft_mul_farMorph_mem {s r : Fin P.numStrands}
    (h : (W.pullLeft a q).IsFarReachable Z) (hq : (W.strandSeq q).color = .black)
    (hblack : ∀ p, s < p → p < q → (W.strandSeq p).color = .black) (has : a ≤ s.val)
    (hsr : s < r) (hrq : r < q) (hr : ¬ StrandData.IsFar Γ (W.strandSeq s) (W.strandSeq r)) :
    conormalMorph θ (W.pullLeft a q) [] (cycleWord (s.val + 1) q) *
      farMorph θ (W.pullLeft a q) Z ∈ standardIdeal θ Z := by
  rw [Fin.lt_def] at hsr hrq
  have hs' := strandSeq_pullLeft_of_mem hq (p' := ⟨s.val + 1, by omega⟩) has (hsr.trans hrq) rfl
  have hr' := strandSeq_pullLeft_of_mem hq (p' := ⟨r.val + 1, by omega⟩) (has.trans hsr.le) hrq rfl
  refine conormalMorph_cycleWord_mul_farMorph_mem_standardIdeal h (s := ⟨s.val + 1, by omega⟩)
    (r := ⟨r.val + 1, by omega⟩) (redBlock_eq_of_forall_black (Fin.le_def.2 (by grind)) ?_)
    (Fin.lt_def.2 (by grind)) (Fin.le_def.2 hrq) (by rwa [hs', hr'])
  intro p hsp hpq
  rw [Fin.lt_def] at hsp
  rw [Fin.le_def] at hpq
  dsimp only at hsp
  rw [← h.color_eq, strandSeq_pullLeft_of_mem hq (p := ⟨p.val - 1, by omega⟩) (p' := p)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)]
  exact hblack _ (Fin.lt_def.2 (by dsimp only; omega)) (Fin.lt_def.2 (by dsimp only; omega))

/-! ## A crossing away from the moving strand, or of two passed strands -/

/-- A crossing away from the path of the moving strand. -/
lemma cross_mul_pushRightMorph_mul_farMorph_mem_of_far (h : (W.pullLeft a q).IsFarReachable Z)
    (hq : (W.strandSeq q).color = .black) (hb : (W.strandSeq (adjRight k)).color = .black)
    (hfar : ¬ W.IsFarCross k) (hk : k.val + 1 < a ∨ q.val < k.val) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a q * farMorph θ (W.pullLeft a q) Z ∈
      standardIdeal θ Z := by
  have hl := strandSeq_pullLeft_of_far hq (p := adjLeft k) (a := a) (by rw [val_adjLeft]; omega)
  have hr := strandSeq_pullLeft_of_far hq (p := adjRight k) (a := a) (by rw [val_adjRight]; omega)
  rw [wordMorph_cross_mul_pushRightMorph_of_far θ W hk, mul_assoc]
  refine Ideal.mul_mem_left _ _ (wordMorph_cross_mul_farMorph_mem_standardIdeal_of_black h
    (hr ▸ hb) fun hc => hfar ?_)
  change StrandData.IsFar Γ ((W.pullLeft a q).strandSeq _) ((W.pullLeft a q).strandSeq _) at hc
  rwa [hl, hr] at hc

variable {k' : Fin (P.numStrands - 1)}

/-- The main term for a crossing of two strands that the moving strand has passed: the crossing is
at the bottom, one step further to the right. -/
lemma mul_cross_mul_farMorph_mem_of_mem (h : (W.pullLeft a q).IsFarReachable Z)
    (hq : (W.strandSeq q).color = .black) (hb : (W.strandSeq (adjRight k)).color = .black)
    (hfar : ¬ W.IsFarCross k) (hk : k'.val = k.val + 1) (hak : a ≤ k.val) (hkq : k.val + 1 < q.val)
    (x : KLRWAlg θ P) :
    x * wordMorph θ (W.pullLeft a q) [.cross k'] * farMorph θ (W.pullLeft a q) Z ∈
      standardIdeal θ Z := by
  obtain ⟨hl, hr⟩ := strandSeq_pullLeft_adj hq hk hak hkq
  rw [mul_assoc]
  refine Ideal.mul_mem_left _ _ (wordMorph_cross_mul_farMorph_mem_standardIdeal_of_black h
    (hr ▸ hb) fun hc => hfar ?_)
  change StrandData.IsFar Γ ((W.pullLeft a q).strandSeq _) ((W.pullLeft a q).strandSeq _) at hc
  rwa [hl, hr] at hc

/-- A crossing of two strands that the moving strand has passed, if the braid relation has a
correction term. -/
lemma cross_mul_pushRightMorph_mul_farMorph_mem_of_correction (hW : W.IsStandard)
    (h : (W.pullLeft a q).IsFarReachable Z) (hq : W.strandSeq q = .black i)
    (hkR : W.strandSeq (adjRight k) = .black i)
    (hkL : (∃ j, W.strandSeq (adjLeft k) = .black j ∧ Γ.Adj i j) ∨
      ∃ m, W.strandSeq (adjLeft k) = .red m ∧ P.redStrands m i = 1)
    (hblack : ∀ p, adjLeft k < p → (W.strandSeq p).color = .black) (hfar : ¬ W.IsFarCross k)
    (hk : k'.val = k.val + 1) (hak : a ≤ k.val) (hkq : k.val + 1 < q.val) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a q * farMorph θ (W.pullLeft a q) Z ∈
      standardIdeal θ Z := by
  have hlt : adjLeft k < adjRight k := Fin.lt_def.2 (by simp)
  have hqb : (W.strandSeq q).color = .black := by rw [hq, StrandData.color_black]
  have hRq : adjRight k < q := Fin.lt_def.2 (by rwa [val_adjRight])
  refine mul_mem_of_sub_mem_span
    (wordMorph_cross_mul_pushRightMorph_sub_mem_span θ hq hkR hkL hk hak hkq) ?_
    (mul_cross_mul_farMorph_mem_of_mem h hqb (hblack _ hlt) hfar hk hak hkq _)
  rintro _ rfl
  obtain ⟨r, hr, hrq, hfr⟩ := hW.exists_not_isFar_between (.refl W) hRq hkR hq
  exact conormalMorph_pullLeft_mul_farMorph_mem (s := adjRight k) h hqb
    (fun p hp _ => hblack p (hlt.trans hp)) (hak.trans (Nat.le_succ _)) hr hrq (hkR ▸ hfr)

/-- A crossing of two strands that the moving strand has passed. -/
lemma cross_mul_pushRightMorph_mul_farMorph_mem_of_mem (hW : W.IsStandard)
    (h : (W.pullLeft a q).IsFarReachable Z) (hq : (W.strandSeq q).color = .black)
    (hblack : ∀ p, adjLeft k < p → (W.strandSeq p).color = .black) (hfar : ¬ W.IsFarCross k)
    (hak : a ≤ k.val) (hkq : k.val + 1 < q.val) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a q * farMorph θ (W.pullLeft a q) Z ∈
      standardIdeal θ Z := by
  obtain ⟨k', hk⟩ : ∃ k' : Fin (P.numStrands - 1), k'.val = k.val + 1 :=
    ⟨⟨k.val + 1, by omega⟩, rfl⟩
  by_cases hc : ∀ i, W.strandSeq (adjRight k) = .black i → W.strandSeq q = .black i →
      ∃ j, W.strandSeq (adjLeft k) = .black j ∧ ¬ Γ.Adj i j
  · rw [wordMorph_cross_mul_pushRightMorph_of_mem θ hq hk hak hkq hc]
    exact mul_cross_mul_farMorph_mem_of_mem h hq (hblack _ (Fin.lt_def.2 (by simp))) hfar hk hak
      hkq _
  · push Not at hc
    obtain ⟨i, hkR, hqi, hc⟩ := hc
    refine cross_mul_pushRightMorph_mul_farMorph_mem_of_correction hW h hqi hkR ?_ hblack hfar hk
      hak hkq
    cases hL : W.strandSeq (adjLeft k) with
    | black j => exact .inl ⟨j, rfl, hc j hL⟩
    | red m => exact .inr ⟨m, rfl, hW.redStrands_eq_one (.refl W) ⟨hL, hkR⟩⟩

/-! ## A dot above the moving strand -/

/-- A dot on the moving strand, above its path. The hypothesis `hsep` says that every strand with
the same label that the moving strand has passed is separated from it by a strand that is not far
from them. -/
lemma dot_mul_pushRightMorph_mul_farMorph_mem (hZ : Z.IsStandard) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) (h : (W.pullLeft a q).IsFarReachable Z)
    (hq : (W.strandSeq q).color = .black) (haq : a ≤ q.val)
    (hblack : ∀ p : Fin P.numStrands, a < p.val → p < q → (W.strandSeq p).color = .black)
    (hsep : ∀ s : Fin P.numStrands, a ≤ s.val → s < q → W.strandSeq s = W.strandSeq q →
      ∃ r, s < r ∧ r < q ∧ ¬ StrandData.IsFar Γ (W.strandSeq s) (W.strandSeq r)) :
    wordMorph θ W [.dot q] * pushRightMorph θ W a q * farMorph θ (W.pullLeft a q) Z ∈
      standardIdeal θ Z := by
  refine mul_mem_of_sub_mem_span (wordMorph_dot_mul_pushRightMorph_sub_mem_span θ
    (p := ⟨a, by omega⟩) hq rfl haq) ?_ ?_
  · rintro _ ⟨s, has, hsq, hs, rfl⟩
    obtain ⟨r, hsr, hrq, hr⟩ := hsep s has hsq hs
    exact conormalMorph_pullLeft_mul_farMorph_mem h hq
      (fun p hp hpq => hblack p (has.trans_lt hp) hpq) has hsr hrq hr
  · rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (wordMorph_dot_mul_farMorph_mem_standardIdeal hZ ht hu h _)

/-- A dot to the right of the moving strand. -/
lemma dot_mul_pushRightMorph_mul_farMorph_mem_of_lt (hZ : Z.IsStandard)
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) {p : Fin P.numStrands}
    (h : (W.pullLeft a q).IsFarReachable Z) (hqp : q < p) :
    wordMorph θ W [.dot p] * pushRightMorph θ W a q * farMorph θ (W.pullLeft a q) Z ∈
      standardIdeal θ Z := by
  rw [wordMorph_dot_mul_pushRightMorph_of_far θ W (.inr hqp), mul_assoc]
  exact Ideal.mul_mem_left _ _ (wordMorph_dot_mul_farMorph_mem_standardIdeal hZ ht hu h p)

end PullLeft

/-! ## A crossing of the moving strand with its left neighbour -/

section LeftNeighbour

/-- The crossing of the moving strand with its left neighbour, with the double crossing at the
state `W.afterCross k`. -/
lemma cross_mul_pushRightMorph_adjRight_mul_farMorph {a : ℕ} (hak : a ≤ k.val) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a (adjRight k) *
        farMorph θ (W.pullLeft a (adjRight k)) Z =
      wordMorph θ (W.afterCross k) [.cross k, .cross k] *
        pushRightMorph θ (W.afterCross k) a (adjLeft k) *
          farMorph θ ((W.afterCross k).pullLeft a (adjLeft k)) Z := by
  rw [pullLeft_afterCross_adjLeft hak]
  exact congrArg (· * _) (wordMorph_cross_mul_pushRightMorph_of_succ_eq θ W hak)

/-- The strands of `W.afterCross k`, if the strand of `W` at `k + 1` is black: the strands at `k`
and `k + 1` are exchanged, and the strands to the left of `k` do not change. -/
lemma KLRWObject.strandSeq_afterCross_of_black (hb : (W.strandSeq (adjRight k)).color = .black) :
    (W.afterCross k).AtCross k (W.strandSeq (adjRight k)) (W.strandSeq (adjLeft k)) ∧
      ∀ p, p < adjLeft k → (W.afterCross k).strandSeq p = W.strandSeq p := by
  have hred : ¬ W.BothRed k := fun h => absurd (hb.symm.trans h.2) (by decide)
  simp only [AtCross, W.afterCross_strandSeq hred, Function.comp_apply, adjSwap_adjLeft,
    adjSwap_adjRight, and_self, true_and]
  intro p hp
  have hlt : adjLeft k < adjRight k := Fin.lt_def.2 (by simp)
  rw [adjSwap_apply_of_ne k hp.ne (hp.trans hlt).ne]

variable (hZ : Z.IsStandard) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
include hZ ht hu

/-- The crossing of the moving strand with its left neighbour, if this is a black strand with an
adjacent label. -/
lemma cross_mul_pushRightMorph_mul_farMorph_mem_of_adj (hW : W.IsStandard)
    {a : Fin P.numStrands} {j : V} (hij : Γ.Adj i j)
    (h : (W.pullLeft a (adjRight k)).IsFarReachable Z)
    (hblack : ∀ p, a < p → (W.strandSeq p).color = .black) (hak : a < adjLeft k)
    (hL : W.strandSeq (adjLeft k) = .black j) (hR : W.strandSeq (adjRight k) = .black i) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a (adjRight k) *
      farMorph θ (W.pullLeft a (adjRight k)) Z ∈ standardIdeal θ Z := by
  have hlt : adjLeft k < adjRight k := Fin.lt_def.2 (by simp)
  obtain ⟨hT, hTp⟩ := strandSeq_afterCross_of_black (hblack _ (hak.trans hlt))
  rw [hL, hR] at hT
  have hak' : a.val ≤ k.val := hak.le
  rw [← pullLeft_afterCross_adjLeft hak'] at h
  rw [cross_mul_pushRightMorph_adjRight_mul_farMorph hak', wordMorph_bigon_adjacent θ hij hT]
  simp only [add_mul, smul_mul_assoc]
  refine add_mem (Submodule.smul_of_tower_mem _ _ ?_) (Submodule.smul_of_tower_mem _ _
    (dot_mul_pushRightMorph_mul_farMorph_mem_of_lt hZ ht hu h hlt))
  refine dot_mul_pushRightMorph_mul_farMorph_mem hZ ht hu h (by rw [hT.1, StrandData.color_black])
    hak' (fun p hap hp => hTp p hp ▸ hblack p hap) fun s has hs hsk => ?_
  rw [hTp s hs, hT.1] at hsk
  obtain ⟨r, hsr, hrk, hr⟩ := hW.exists_not_isFar_between_of_adj (.refl W) hij hs rfl hsk hL hR
  exact ⟨r, hsr, hrk, by rwa [hTp s hs, hTp r hrk, hsk]⟩

/-- The crossing of the moving strand with its left neighbour, if this is the red strand. -/
lemma cross_mul_pushRightMorph_mul_farMorph_mem_of_red (hW : W.IsStandard) {m : Fin numRed}
    (h : (W.pullLeft (adjLeft k) (adjRight k)).IsFarReachable Z)
    (hL : W.strandSeq (adjLeft k) = .red m) (hR : W.strandSeq (adjRight k) = .black i) :
    wordMorph θ W [.cross k] * pushRightMorph θ W (adjLeft k) (adjRight k) *
      farMorph θ (W.pullLeft (adjLeft k) (adjRight k)) Z ∈ standardIdeal θ Z := by
  have hT := (strandSeq_afterCross_of_black (W := W) (k := k) (by simp [hR])).1
  rw [hL, hR] at hT
  have hak : (adjLeft k).val ≤ k.val := le_rfl
  rw [← pullLeft_afterCross_adjLeft hak] at h
  rw [cross_mul_pushRightMorph_adjRight_mul_farMorph hak, wordMorph_bigon_red_right θ hT,
    hW.redStrands_eq_one (.refl W) ⟨hL, hR⟩, pow_one, List.replicate_one]
  simp only [smul_mul_assoc]
  exact Submodule.smul_of_tower_mem _ _ (dot_mul_pushRightMorph_mul_farMorph_mem hZ ht hu h
    (by rw [hT.1, StrandData.color_black]) le_rfl (fun p hp hp' => absurd hp hp'.asymm)
    fun s hs hs' => absurd hs hs'.not_ge)

/-- The crossing of the moving strand with its left neighbour. -/
lemma cross_mul_pushRightMorph_mul_farMorph_mem_of_adjRight (hW : W.IsStandard)
    {a : Fin P.numStrands} (h : (W.pullLeft a (adjRight k)).IsFarReachable Z)
    (ha : (W.strandSeq a).color = .red) (hblack : ∀ p, a < p → (W.strandSeq p).color = .black)
    (hak : a ≤ adjLeft k) (hR : W.strandSeq (adjRight k) = .black i) (hfar : ¬ W.IsFarCross k) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a (adjRight k) *
      farMorph θ (W.pullLeft a (adjRight k)) Z ∈ standardIdeal θ Z := by
  obtain rfl | hak := hak.eq_or_lt
  · obtain ⟨m, hL⟩ : ∃ m, W.strandSeq (adjLeft k) = .red m := by
      cases hL : W.strandSeq (adjLeft k) <;> simp_all
    exact cross_mul_pushRightMorph_mul_farMorph_mem_of_red hZ ht hu hW h hL hR
  · obtain ⟨j, hL⟩ : ∃ j, W.strandSeq (adjLeft k) = .black j := by
      have := hblack _ hak
      cases hL : W.strandSeq (adjLeft k) <;> simp_all
    have hne : j ≠ i := fun hji => hW.not_sameBlack (.refl W) k i ⟨hji ▸ hL, hR⟩
    have hij : Γ.Adj j i := by_contra fun hadj => hfar ⟨j, i, ⟨hL, hR⟩, hne, hadj⟩
    exact cross_mul_pushRightMorph_mul_farMorph_mem_of_adj hZ ht hu hW hij.symm h hblack hak
      hL hR

/-! ## The generators -/

/-- **Every generator is mapped into the ideal.** Let `W` be a standard state whose last block
starts with the red strand at `a`, and `q > a` a free position. Let `Z` be a standard state whose
far class contains `W.pullLeft a q`. Then a crossing of `W` that is not far and whose right strand
is black, after the strand that moves right from `a` to `q` and the far morphism from `Z`, lies in
the left ideal of the standard module of `Z`. -/
theorem wordMorph_cross_mul_pushRightMorph_mul_farMorph_mem (hW : W.IsStandard)
    {a q : Fin P.numStrands} (h : (W.pullLeft a q).IsFarReachable Z)
    (ha : (W.strandSeq a).color = .red) (hblack : ∀ p, a < p → (W.strandSeq p).color = .black)
    (haq : a < q) (hq : W.IsRightFree i q) (hb : (W.strandSeq (adjRight k)).color = .black)
    (hfar : ¬ W.IsFarCross k) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a q * farMorph θ (W.pullLeft a q) Z ∈
      standardIdeal θ Z := by
  have hqL : q ≠ adjLeft k := by
    rintro rfl
    exact hfar hq.isFarCross
  have haR : a ≠ adjRight k := by
    rintro rfl
    simp [ha] at hb
  by_cases hqR : q = adjRight k
  · subst hqR
    exact cross_mul_pushRightMorph_mul_farMorph_mem_of_adjRight hZ ht hu hW h ha hblack
      (Nat.le_of_lt_succ haq) hq.1 hfar
  simp only [ne_eq, Fin.ext_iff, val_adjLeft, val_adjRight] at hqL haR hqR
  by_cases hk : k.val + 1 < a.val ∨ q.val < k.val
  · exact cross_mul_pushRightMorph_mul_farMorph_mem_of_far h hq.color_eq hb hfar hk
  have hak : a.val ≤ k.val := by omega
  exact cross_mul_pushRightMorph_mul_farMorph_mem_of_mem hW h hq.color_eq
    (fun p hp => hblack p (hak.trans_lt hp)) hfar hak (by omega)

end LeftNeighbour

/-! ## The ideals -/

variable {Y : KLRWObject P} {a q₀ : Fin P.numStrands}

/-- **Moving a strand maps one ideal into the other.** Let `Y` be a standard state whose last block
starts with the red strand at `a`, and let `q₀ > a` be a free position of `Y`: the position of a
black strand that is far from all strands to its right. If the state `Y.pullLeft a q₀` is standard
too, the right multiplication with the diagram that moves the strand from `a` to `q₀` maps the left
ideal of the standard module of `Y` into the left ideal of the standard module of
`Y.pullLeft a q₀`. -/
theorem mul_pushRightMorph_mem_standardIdeal (hY : Y.IsStandard)
    (hY' : (Y.pullLeft a q₀).IsStandard) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (ha : (Y.strandSeq a).color = .red) (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black)
    (haq₀ : a < q₀) (hq₀ : Y.IsRightFree i q₀) {x : KLRWAlg θ P} (hx : x ∈ standardIdeal θ Y) :
    x * pushRightMorph θ Y a q₀ ∈ standardIdeal θ (Y.pullLeft a q₀) := by
  refine mul_mem_of_mem_span ?_ hx
  rintro _ ⟨e, hb, rfl⟩
  have hW := e.isFarReachable.symm
  obtain ⟨q, haq, hq⟩ := hW.exists_isRightFree ha haq₀ hq₀
  obtain ⟨h, hmul⟩ := farMorph_mul_pushRightMorph θ hW ha haq₀ hq₀ hq
  rw [Exit.comorph, mul_assoc, hmul, ← mul_assoc]
  exact wordMorph_cross_mul_pushRightMorph_mul_farMorph_mem hY' ht hu (hW.isStandard hY) h
    ((hW.color_eq a).trans ha) (fun p hp => (hW.color_eq p).trans (hblack p hp)) haq hq hb
    e.not_isFarCross

/-- **The map between the standard modules is well defined**: the inclusion of
`KLRW.mul_pushRightMorph_mem_standardIdeal`, in the form that `Submodule.mapQ` needs. -/
theorem standardIdeal_le_comap_pushRightMorph (hY : Y.IsStandard)
    (hY' : (Y.pullLeft a q₀).IsStandard) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (ha : (Y.strandSeq a).color = .red) (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black)
    (haq₀ : a < q₀) (hq₀ : Y.IsRightFree i q₀) :
    standardIdeal θ Y ≤ Submodule.comap
      (LinearMap.toSpanSingleton (KLRWAlg θ P) (KLRWAlg θ P) (pushRightMorph θ Y a q₀))
      (standardIdeal θ (Y.pullLeft a q₀)) :=
  fun _ hx => mul_pushRightMorph_mem_standardIdeal hY hY' ht hu ha hblack haq₀ hq₀ hx

end KLRW
