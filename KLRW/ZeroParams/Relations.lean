/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.LocalReduction

/-! # The local relations at parameters zero

If the parameters `r` of the KLRW algebra are zero, the braid relation holds for all strands without
a correction term (`KLRW.wordMorph_braid_of_r_eq_zero`), whatever `t` and `u` are. If all parameters
`r`, `t` and `u` are zero (`KLRW.KLRWParams.IsZero`), two strands that cross twice are either the
identity or zero. They are the identity if the strands are *orthogonal*
(`KLRW.StrandData.IsOrthogonal`): black strands with distinct labels that are not adjacent, or a red
strand `m` and a black strand `i` with `⟨αᵢ^∨, λₘ⟩ = 0`.

## Main statements

* `KLRW.wordMorph_bigon_of_isOrthogonal`: orthogonal strands that cross twice are the identity, for
  all parameters.
* `KLRW.wordMorph_bigon_of_not_isOrthogonal`: other strands that cross twice are zero, at parameters
  zero.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} {Γ : SimpleGraph V} {numRed : ℕ}

/-- All parameters are zero. -/
structure KLRWParams.IsZero {S : Type*} [Zero S] (θ : KLRWParams S Γ) : Prop where
  /-- A dot passes a crossing of two strands with the same label. -/
  r_eq_zero : ∀ i, θ.r i = 0
  /-- The bigon of two black strands with adjacent labels is zero. -/
  t_eq_zero : ∀ d, θ.t d = 0
  /-- The bigon of a red strand and a black strand that are not orthogonal is zero. -/
  u_eq_zero : ∀ i, θ.u i = 0

variable [DecidableEq V] [Fintype V] {P : KLRWStructure Γ numRed}

variable (P) in
/-- Two strands are orthogonal if their roots and weights are: black strands with distinct labels
that are not adjacent (`KLRW.StrandData.IsFar`), or a red strand `m` and a black strand `i` with
`⟨αᵢ^∨, λₘ⟩ = 0`. The crossing of orthogonal strands is invertible. Two red strands are never
orthogonal: their crossing is zero. -/
def StrandData.IsOrthogonal : StrandData V numRed → StrandData V numRed → Prop
  | .black i, .black j => i ≠ j ∧ ¬ Γ.Adj i j
  | .black i, .red m => P.redStrands m i = 0
  | .red m, .black i => P.redStrands m i = 0
  | .red _, .red _ => False

omit [DecidableEq V] [Fintype V] in
/-- Orthogonality is symmetric. -/
lemma StrandData.isOrthogonal_comm {a b : StrandData V numRed} :
    a.IsOrthogonal P b ↔ b.IsOrthogonal P a := by
  cases a <;> cases b <;> simp only [StrandData.IsOrthogonal, ne_comm, Γ.adj_comm]

omit [DecidableEq V] [Fintype V] in
lemma StrandData.not_isOrthogonal_of_red {a b : StrandData V numRed} (ha : a.color = .red)
    (hb : b.color = .red) : ¬ a.IsOrthogonal P b := by
  rw [a.eq_red_redIndex ha, b.eq_red_redIndex hb]
  exact id

variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {N : KLRWObject P}

/-- **The bigon of orthogonal strands** is the identity, for all parameters. -/
lemma wordMorph_bigon_of_isOrthogonal (θ : KLRWParams S Γ) {k : Fin (P.numStrands - 1)}
    (h : (N.strandSeq (adjLeft k)).IsOrthogonal P (N.strandSeq (adjRight k))) :
    wordMorph θ N [.cross k, .cross k] = wordMorph θ N [] := by
  rcases hl : N.strandSeq (adjLeft k) with i | m <;>
    rcases hr : N.strandSeq (adjRight k) with j | m' <;> rw [hl, hr] at h
  · exact wordMorph_bigon_far θ ⟨hl, hr⟩ h.1 h.2
  · rw [wordMorph_bigon_red_right θ ⟨hl, hr⟩, show P.redStrands m' i = 0 from h]
    simp
  · rw [wordMorph_bigon_red_left θ ⟨hl, hr⟩, show P.redStrands m j = 0 from h]
    simp
  · exact h.elim

/-- **The bigon at parameters zero** of two strands that are not orthogonal is zero. -/
lemma wordMorph_bigon_of_not_isOrthogonal (hθ : θ.IsZero) {k : Fin (P.numStrands - 1)}
    (h : ¬ (N.strandSeq (adjLeft k)).IsOrthogonal P (N.strandSeq (adjRight k))) :
    wordMorph θ N [.cross k, .cross k] = 0 := by
  rcases hl : N.strandSeq (adjLeft k) with i | m <;>
    rcases hr : N.strandSeq (adjRight k) with j | m' <;> rw [hl, hr] at h
  · rcases eq_or_ne i j with rfl | hij
    · exact wordMorph_bigon_same θ ⟨hl, hr⟩
    · have hadj : Γ.Adj i j := not_not.1 fun hadj => h ⟨hij, hadj⟩
      rw [wordMorph_bigon_adjacent θ hadj ⟨hl, hr⟩, hθ.t_eq_zero, hθ.t_eq_zero, zero_smul S,
        zero_smul S, add_zero]
  · rw [wordMorph_bigon_red_right θ ⟨hl, hr⟩, hθ.u_eq_zero, zero_pow h, zero_smul S]
  · rw [wordMorph_bigon_red_left θ ⟨hl, hr⟩, hθ.u_eq_zero, zero_pow h, zero_smul S]
  · rw [wordMorph_cons]
    simp [wordMorph_cross_two_red θ (N := N) (k := k) ⟨by simp [hl], by simp [hr]⟩]

/-- **The braid relation for `r = 0`** has no correction term. -/
lemma wordMorph_braid_of_r_eq_zero (hr : ∀ i, θ.r i = 0) (k : Fin (P.numStrands - 2)) :
    wordMorph θ N [.cross (braidCrossRight k), .cross (braidCrossLeft k),
      .cross (braidCrossRight k)] =
      wordMorph θ N [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] := by
  by_cases hno : N.BraidHasCorrection k
  · rcases hno with ⟨i, j, h⟩ | ⟨m, i, h⟩
    · rw [wordMorph_braid_adjacent θ h, hr, zero_mul, zero_smul S, sub_zero]
    · rw [wordMorph_braid_red θ h, hr, zero_mul, zero_smul S, sub_zero]
  · exact wordMorph_braid θ hno

end KLRW
