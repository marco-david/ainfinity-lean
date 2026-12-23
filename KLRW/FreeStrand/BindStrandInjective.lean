/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.BindStrand
public import KLRW.FreeStrand.BoundDot
public import KLRW.FreeStrand.IntertwinerPush

/-! # Binding one strand is injective modulo the cyclotomic ideals

Let `blk` be a block function whose block of the position `q` is `[ρ, q]`; let `blkF` split off the
last position `q` of this block, and `blkB` the first position `ρ`. Let `Y` be a state with a red
strand at `ρ`, followed by black strands with pairing `1`, and then a black strand at `q`. Let
`Ȳ = Y.pullLeft ρ q` be the state in which the strand at `q` has moved to `ρ`.

The right multiplication by the diagram `m = pullLeftMorph θ Y ρ q` from `Y` to `Ȳ` is a map
`A e_Ȳ / J(blkB, Ȳ) → A e_Y / J(blkF, Y)` (`KLRW.mul_pullLeftMorph_mem_cyclotomicIdeal`). This file
proves that it is injective. The proof uses a map back, the right multiplication by
`m'' = interPushMorph θ Y ρ q`, in which the strand returns through intertwiners.

## Main definitions

* `KLRW.SlidesInto blkB ρ q K`: the crossings in `K` do not involve the strand that moves from `ρ`
  to `q`, and below this strand they are inside the blocks of `blkB`.

## Main results

* `KLRW.mul_interPushMorph_mem_cyclotomicIdeal`: the right multiplication by `m''` maps
  `J(blkF, Y)` to `J(blkB, Ȳ)`.
* `KLRW.exists_pullLeftMorph_mul_interPushMorph_sub_mem`: modulo `J(blkB, Ȳ)`, the composite `m m''`
  is a unit times a power of the dot of the moving strand.
* `KLRW.mem_cyclotomicIdeal_of_mul_pullLeftMorph_mem`: the right multiplication by `m` is injective
  modulo the ideals.

## Proof of the second result

The proof is an induction on the end `s` of the path. Let the moving strand have the label `i`, and
let it pass the strand `x` in the last step. If `x` is red, the composite is the double crossing of
`x`, a unit times a power of the dot. If `x` is black, there are three cases.

* The labels are far: the composite does not change.
* The labels are adjacent: the double crossing is a combination of the dots of the two strands. The
  dot of `x` slides to the bottom, where it is in the ideal, so one dot of the moving strand is
  added.
* The labels are equal: the crossing after the intertwiner is `-r_i` times the crossing, so the
  composite is `-r_i X`, where `X` contains the crossing in place of the two moves. The same
  diagram with the intertwiner in place of the crossing is in the ideal. By the definition of the
  intertwiner, `X` times the dot is `r_i` times the composite of the shorter path. As the pairing of
  `x` is `1`, the shorter composite has at least one dot, and this dot can be cancelled.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

/-! ## Words above the moving strand, inside blocks -/

section Words

variable {γ : Type*} {blkB : Fin P.numStrands → γ} {K : Set (Fin (P.numStrands - 1))}
variable {Y : KLRWObject P} {ρ q : Fin P.numStrands}

/-- The crossings `k ∈ K` do not involve the strand that moves from `ρ` to `q`, and at the bottom of
this strand they are inside the blocks of `blkB`: either `k` is a crossing of two strands that the
moving strand has passed, and `k + 1` is inside a block, or `k` is away from the path and inside a
block. -/
def SlidesInto (blkB : Fin P.numStrands → γ) (ρ q : Fin P.numStrands)
    (K : Set (Fin (P.numStrands - 1))) : Prop :=
  ∀ k ∈ K, (ρ.val ≤ k.val ∧ k.val + 1 < q.val ∧
      ∀ k' : Fin (P.numStrands - 1), k'.val = k.val + 1 → blkB (adjLeft k') = blkB (adjRight k')) ∨
    ((k.val + 1 < ρ.val ∨ q.val < k.val) ∧ blkB (adjLeft k) = blkB (adjRight k))

/-- A word whose crossings slide through the path to `q` does not move the strand at `q`. -/
lemma SlidesInto.strandSeq_strandGenSeqEnd (hK : SlidesInto blkB ρ q K) (hρq : ρ ≤ q)
    {ops : List (StrandGenOp P)} (hops : CrossingsIn K ops) :
    (strandGenSeqEnd Y ops).strandSeq q = Y.strandSeq q := by
  refine KLRWObject.strandSeq_strandGenSeqEnd_of_forall fun k hk => ?_
  rw [Fin.le_def] at hρq
  rcases hK k (hops k hk) with h | h <;> omega

variable (θ) in
/-- **One move above the moving strand** moves to the bottom and becomes a diagram inside the blocks
of `blkB`. -/
lemma SlidesInto.exists_singleton_mul_interPushMorph_eq (hK : SlidesInto blkB ρ q K)
    (hq : (Y.strandSeq q).color = .black) (op : StrandGenOp P) (hop : CrossingsIn K [op]) :
    ∃ y ∈ blockHom θ blkB (Y.pullLeft ρ q) ((op.apply Y).pullLeft ρ q),
      wordMorph θ Y [op] * interPushMorph θ Y ρ q = interPushMorph θ (op.apply Y) ρ q * y := by
  cases op with
  | dot p =>
    exact ⟨_, wordMorph_mem_blockHom (by simp) rfl, wordMorph_dot_mul_interPushMorph θ Y _ _ p⟩
  | idem =>
    refine ⟨_, idemMorph_mem_blockHom θ blkB _, ?_⟩
    rw [wordMorph_cons_idem, wordMorph_nil]
    exact (idemMorph_mul_of_mem _ (interPushMorph_mem_klrwHom θ Y ρ q)).trans
      (mul_idemMorph_of_mem _ (interPushMorph_mem_klrwHom θ Y ρ q)).symm
  | cross k =>
    rcases hK k ((crossingsIn_cons_cross k []).1 hop).1 with ⟨hρk, hkq, hb⟩ | ⟨hfar, hb⟩
    · exact ⟨_, wordMorph_mem_blockHom (ops := [.cross ⟨k.val + 1, by omega⟩])
        ((crossingsIn_cons_cross _ []).2 ⟨hb _ rfl, crossingsIn_nil⟩)
        (Y.pullLeft_afterCross_of_mem rfl hρk hkq).symm,
        wordMorph_cross_mul_interPushMorph_of_mem θ Y hq rfl hρk hkq⟩
    · exact ⟨_, wordMorph_mem_blockHom (ops := [.cross k])
        ((crossingsIn_cons_cross _ []).2 ⟨hb, crossingsIn_nil⟩)
        (Y.pullLeft_afterCross_of_far hfar).symm,
        wordMorph_cross_mul_interPushMorph_of_far θ Y hfar⟩

variable (θ) in
/-- **A word above the moving strand** moves to the bottom and becomes a diagram inside the blocks
of `blkB`. This refines `KLRW.exists_wordMorph_mul_interPushMorph_eq`, which does not say which
crossings away from the path occur at the bottom. -/
theorem SlidesInto.exists_wordMorph_mul_interPushMorph_eq (hK : SlidesInto blkB ρ q K)
    (hρq : ρ ≤ q) (hq : (Y.strandSeq q).color = .black) (ops : List (StrandGenOp P))
    (hops : CrossingsIn K ops) :
    ∃ y ∈ blockHom θ blkB (Y.pullLeft ρ q) ((strandGenSeqEnd Y ops).pullLeft ρ q),
      wordMorph θ Y ops * interPushMorph θ Y ρ q =
        interPushMorph θ (strandGenSeqEnd Y ops) ρ q * y := by
  induction ops with
  | nil =>
    exact ⟨_, idemMorph_mem_blockHom θ blkB _,
      (idemMorph_mul_of_mem _ (interPushMorph_mem_klrwHom θ Y ρ q)).trans
        (mul_idemMorph_of_mem _ (interPushMorph_mem_klrwHom θ Y ρ q)).symm⟩
  | cons op ops ih =>
    obtain ⟨hop, hops⟩ := (crossingsIn_append [op] ops).1 hops
    obtain ⟨y, hy, hy'⟩ := ih hops
    obtain ⟨z, hz, hz'⟩ := hK.exists_singleton_mul_interPushMorph_eq θ
      (Y := strandGenSeqEnd Y ops) (by rwa [hK.strandSeq_strandGenSeqEnd hρq hops]) op hop
    refine ⟨z * y, mul_mem_blockHom hy hz, ?_⟩
    rw [wordMorph_cons, mul_assoc, hy', ← mul_assoc, hz', mul_assoc]
    rfl

end Words

/-! ## The map back preserves the cyclotomic ideals -/

section MapBack

variable {α β γ : Type*}
variable {blk : Fin P.numStrands → α} {blkF : Fin P.numStrands → β} {blkB : Fin P.numStrands → γ}
variable {Y Z : KLRWObject P} {ρ q : Fin P.numStrands}

omit [DecidableEq V] in
/-- The crossings inside the blocks of `blkF` slide through the path from `ρ` to `q` into the blocks
of `blkB`. -/
lemma slidesInto_of_blocks (hblock : ∀ p, blk p = blk q ↔ ρ ≤ p ∧ p ≤ q)
    (hF : ∀ p p', blkF p = blkF p' ↔ blk p = blk p' ∧ (p = q ↔ p' = q))
    (hB : ∀ p p', blkB p = blkB p' ↔ blk p = blk p' ∧ (p = ρ ↔ p' = ρ)) :
    SlidesInto blkB ρ q {k | blkF (adjLeft k) = blkF (adjRight k)} := by
  intro k hk
  obtain ⟨hb, hkq⟩ := (hF _ _).1 hk
  have h := ((hblock (adjLeft k)).symm.trans (by rw [hb])).trans (hblock (adjRight k))
  have hρq := ((hblock q).1 rfl).1
  simp only [Fin.ext_iff, Fin.le_def, val_adjLeft, val_adjRight] at hkq h hρq
  by_cases hin : ρ.val ≤ k.val ∧ k.val + 1 < q.val
  · refine .inl ⟨hin.1, hin.2, fun k' hk' => (hB _ _).2
      ⟨((hblock _).2 ?_).trans ((hblock _).2 ?_).symm, ?_⟩⟩ <;>
      simp only [Fin.ext_iff, Fin.le_def, val_adjLeft, val_adjRight] <;> omega
  · refine .inr ⟨by omega, (hB _ _).2 ⟨hb, ?_⟩⟩
    simp only [Fin.ext_iff, val_adjLeft, val_adjRight]
    omega

/-- If the strand of `Z` at `k + 1` is red, and the crossing `k` slides through the path from `ρ` to
`q` into the blocks of `blkB`, then `Z.pullLeft ρ q` is violated for `blkB`. -/
lemma SlidesInto.isBlockViolated_pullLeft {K : Set (Fin (P.numStrands - 1))}
    (hK : SlidesInto blkB ρ q K) (hq : (Z.strandSeq q).color = .black)
    {k : Fin (P.numStrands - 1)} (hk : k ∈ K) (hred : (Z.strandSeq (adjRight k)).color = .red) :
    (Z.pullLeft ρ q).IsBlockViolated blkB := by
  rcases hK k hk with ⟨hρk, hkq, hb⟩ | ⟨hfar, hb⟩
  · refine ⟨⟨k.val + 1, by omega⟩, hb _ rfl, ?_⟩
    rwa [KLRWObject.strandSeq_pullLeft_of_mem hq (p := adjRight k) (Nat.le_succ_of_le hρk) hkq rfl]
  · refine ⟨k, hb, ?_⟩
    rwa [KLRWObject.strandSeq_pullLeft_of_far hq (by rw [val_adjRight]; omega)]

/-- **The map back is well defined.** Let `[ρ, q]` be a block of `blk`, let `blkF` split off its
last position `q`, and `blkB` its first position `ρ`. If the strand of `Y` at `q` is black, right
multiplication by the morphism in which this strand returns from `ρ` to `q` through intertwiners
maps the cyclotomic ideal of `Y` for `blkF` to the cyclotomic ideal of `Y.pullLeft ρ q` for
`blkB`. -/
theorem mul_interPushMorph_mem_cyclotomicIdeal (hblock : ∀ p, blk p = blk q ↔ ρ ≤ p ∧ p ≤ q)
    (hF : ∀ p p', blkF p = blkF p' ↔ blk p = blk p' ∧ (p = q ↔ p' = q))
    (hB : ∀ p p', blkB p = blkB p' ↔ blk p = blk p' ∧ (p = ρ ↔ p' = ρ))
    (hq : (Y.strandSeq q).color = .black) {x : KLRWAlg θ P}
    (hx : x ∈ cyclotomicIdeal θ blkF Y) :
    x * interPushMorph θ Y ρ q ∈ cyclotomicIdeal θ blkB (Y.pullLeft ρ q) := by
  have hK := slidesInto_of_blocks hblock hF hB
  have hρq := ((hblock q).1 rfl).1
  refine mul_mem_of_mem_span ?_ hx
  rintro u ⟨Z, ⟨k, hk, hred⟩, hu⟩
  refine (Submodule.span_le (p := ((cyclotomicIdeal θ blkB (Y.pullLeft ρ q)).restrictScalars
    S).comap (LinearMap.mulRight S (interPushMorph θ Y ρ q)))).2 ?_ hu
  rintro _ ⟨ops, hops, rfl, rfl⟩
  obtain ⟨y, hy, hy'⟩ := hK.exists_wordMorph_mul_interPushMorph_eq θ hρq hq ops hops
  change wordMorph θ Y ops * interPushMorph θ Y ρ q ∈ cyclotomicIdeal θ blkB (Y.pullLeft ρ q)
  rw [hy']
  refine Ideal.mul_mem_left _ _ (mem_cyclotomicIdeal_of_mem_blockHom hy
    (hK.isBlockViolated_pullLeft ?_ hk hred))
  rwa [hK.strandSeq_strandGenSeqEnd hρq hops]

end MapBack

/-! ## The last step of the composite -/

section Step

variable {W : KLRWObject P} {a : ℕ} {k : Fin (P.numStrands - 1)}

/-- **The first step of the strand that moves left** from `k + 1` to `a` is the crossing `k`. -/
lemma pullLeftMorph_succ (hak : a ≤ k.val) : pullLeftMorph θ W a (k.val + 1) =
    pullLeftMorph θ (W.afterCross k) a k.val * wordMorph θ W [.cross k] := by
  rw [pullLeftMorph, pullLeftMorph, ← cycleWord_append hak (Nat.le_succ _),
    cycleWord_eq_cons (Nat.lt_succ_self _), cycleWord_self, List.map_append, wordMorph_append]
  rfl

/-- **The composite of the two paths**, with its last steps in the middle. -/
lemma pullLeftMorph_mul_interPushMorph_succ (hak : a ≤ k.val) :
    pullLeftMorph θ W a (k.val + 1) * interPushMorph θ W a (k.val + 1) =
      pullLeftMorph θ (W.afterCross k) a k.val *
        (wordMorph θ W [.cross k] * interMorph θ (W.afterCross k) k) *
        interPushMorph θ (W.afterCross k) a k.val := by
  rw [pullLeftMorph_succ hak, interPushMorph_succ θ W hak]
  simp only [mul_assoc]

/-- If the two strands of the last step are not black with the same label, the last steps are a
double crossing. -/
lemma cross_mul_interMorph_of_not_sameBlack (h : ∀ i, ¬ (W.afterCross k).SameBlack k i) :
    wordMorph θ W [.cross k] * interMorph θ (W.afterCross k) k =
      wordMorph θ (W.afterCross k) [.cross k, .cross k] := by
  rw [interMorph_of_not_sameBlack θ h, wordMorph_mul_wordMorph θ _ _ (by simp)]
  rfl

/-- A power of the dot at `p`, with the first dot split off. -/
lemma wordMorph_replicate_dot_succ' (M : KLRWObject P) (p : Fin P.numStrands) (d : ℕ) :
    wordMorph θ M (List.replicate (d + 1) (.dot p)) =
      wordMorph θ M (List.replicate d (.dot p)) * wordMorph θ M [.dot p] := by
  rw [List.replicate_succ', wordMorph_append]
  rfl

variable {ρ : Fin P.numStrands} {i j : V}

/-- **The step past the red strand**: the composite is a unit times a power of the dot. -/
lemma pullLeftMorph_mul_interPushMorph_of_red {m : Fin numRed}
    (h : (W.afterCross k).AtCross k (.black i) (.red m)) :
    pullLeftMorph θ W k.val (k.val + 1) * interPushMorph θ W k.val (k.val + 1) =
      θ.u i ^ P.redStrands m i • wordMorph θ (W.afterCross k)
        (List.replicate (P.redStrands m i) (.dot (adjLeft k))) := by
  rw [pullLeftMorph_mul_interPushMorph_succ le_rfl, pullLeftMorph_self, interPushMorph_self,
    cross_mul_interMorph_of_not_sameBlack fun j hj => by simpa using h.2.symm.trans hj.2,
    wordMorph_bigon_red_right θ h, mul_smul_comm, smul_mul_assoc, mul_assoc,
    wordMorph_mul_idemMorph, ← wordMorph_nil, wordMorph_mul_wordMorph θ _ _ (by simp),
    List.nil_append]

/-- **The step past a black strand with a far label**: the composite does not change. -/
lemma pullLeftMorph_mul_interPushMorph_of_far (hak : a ≤ k.val) (hij : i ≠ j) (hadj : ¬ Γ.Adj i j)
    (h : (W.afterCross k).AtCross k (.black i) (.black j)) :
    pullLeftMorph θ W a (k.val + 1) * interPushMorph θ W a (k.val + 1) =
      pullLeftMorph θ (W.afterCross k) a k.val * interPushMorph θ (W.afterCross k) a k.val := by
  rw [pullLeftMorph_mul_interPushMorph_succ hak, cross_mul_interMorph_of_not_sameBlack fun l hl =>
    hij (StrandData.black.inj ((h.1.symm.trans hl.1).trans (hl.2.symm.trans h.2))),
    wordMorph_bigon_far θ h hij hadj, wordMorph_nil,
    mul_idemMorph_of_mem _ (pullLeftMorph_mem_klrwHom θ _ _ _)]

/-- **The step past a black strand with an adjacent label**, before the use of the composite of the
shorter path: the double crossing gives the dots of the two strands, which slide to the bottom. -/
lemma pullLeftMorph_mul_interPushMorph_of_adj (hρk : ρ ≤ adjLeft k) (hij : Γ.Adj i j)
    (h : (W.afterCross k).AtCross k (.black i) (.black j)) :
    pullLeftMorph θ W ρ (k.val + 1) * interPushMorph θ W ρ (k.val + 1) =
      pullLeftMorph θ (W.afterCross k) ρ k.val * interPushMorph θ (W.afterCross k) ρ k.val *
        (θ.t ⟨(i, j), hij⟩ • wordMorph θ ((W.afterCross k).pullLeft ρ k.val) [.dot ρ] +
          θ.t ⟨(j, i), hij.symm⟩ •
            wordMorph θ ((W.afterCross k).pullLeft ρ k.val) [.dot (adjRight k)]) := by
  have h₁ := wordMorph_dot_mul_interPushMorph_of_eq θ (W.afterCross k) hρk
  have h₂ := wordMorph_dot_mul_interPushMorph_of_far θ (W.afterCross k) (a := ρ) (q := k.val)
    (p := adjRight k) (.inr (Nat.lt_succ_self _))
  rw [val_adjLeft] at h₁
  rw [pullLeftMorph_mul_interPushMorph_succ hρk, cross_mul_interMorph_of_not_sameBlack fun l hl =>
    hij.ne (StrandData.black.inj ((h.1.symm.trans hl.1).trans (hl.2.symm.trans h.2))),
    wordMorph_bigon_adjacent θ hij h]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, h₁, h₂]

/-- **The step past a black strand with an adjacent label**: if the composite of the paths to `k` is
`c` times a power of the dot, modulo the cyclotomic ideal, and the ideal contains the dot of the
passed strand, then the composite of the paths to `k + 1` is `t_{ij} c` times the power with one
more dot. -/
lemma pullLeftMorph_mul_interPushMorph_sub_mem_of_adj {γ : Type*} {blkB : Fin P.numStrands → γ}
    (hρk : ρ ≤ adjLeft k) (hij : Γ.Adj i j)
    (h : (W.afterCross k).AtCross k (.black i) (.black j))
    (hy : wordMorph θ ((W.afterCross k).pullLeft ρ k.val) [.dot (adjRight k)] ∈
      cyclotomicIdeal θ blkB ((W.afterCross k).pullLeft ρ k.val)) {c : S} {d : ℕ}
    (hc : pullLeftMorph θ (W.afterCross k) ρ k.val * interPushMorph θ (W.afterCross k) ρ k.val -
      c • wordMorph θ ((W.afterCross k).pullLeft ρ k.val) (List.replicate d (.dot ρ)) ∈
        cyclotomicIdeal θ blkB ((W.afterCross k).pullLeft ρ k.val)) :
    pullLeftMorph θ W ρ (k.val + 1) * interPushMorph θ W ρ (k.val + 1) -
      (θ.t ⟨(i, j), hij⟩ * c) •
        wordMorph θ ((W.afterCross k).pullLeft ρ k.val) (List.replicate (d + 1) (.dot ρ)) ∈
      cyclotomicIdeal θ blkB ((W.afterCross k).pullLeft ρ k.val) := by
  have hz := mul_mem_cyclotomicIdeal hc
    (show wordMorph θ ((W.afterCross k).pullLeft ρ k.val) [.dot ρ] ∈ blockHom θ blkB _ _ from
      wordMorph_mem_blockHom (by simp) rfl)
  rw [sub_mul, smul_mul_assoc, ← wordMorph_replicate_dot_succ'] at hz
  rw [pullLeftMorph_mul_interPushMorph_of_adj hρk hij h, mul_add, mul_smul_comm, mul_smul_comm,
    add_sub_right_comm, ← smul_smul, ← smul_sub]
  exact add_mem (Submodule.smul_of_tower_mem _ _ hz)
    (Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_left _ _ hy))

end Step

/-! ## The step past a strand with the same label -/

section SameLabel

variable {γ : Type*} {blkB : Fin P.numStrands → γ}
variable {W : KLRWObject P} {k : Fin (P.numStrands - 1)} {ρ : Fin P.numStrands} {i : V}

/-- **A strand with the same label**: the path that moves left from `k`, after the path that moves
right to `k + 1` through intertwiners, is in the cyclotomic ideal. The first path slides through
the second one, and then a second black strand moves to the left of the red strand. -/
lemma pullLeftMorph_mul_interPushMorph_succ_mem (hρk : ρ < adjLeft k)
    (hblk : ∀ p p', ρ < p → p ≤ adjRight k → ρ < p' → p' ≤ adjRight k → blkB p = blkB p')
    (hρ : (W.strandSeq ρ).color = .red) (h : W.SameBlack k i) :
    pullLeftMorph θ W ρ k.val * interPushMorph θ W ρ (k.val + 1) ∈
      cyclotomicIdeal θ blkB (W.pullLeft ρ (k.val + 1)) := by
  have hl : (W.strandSeq (adjLeft k)).color = .black := by rw [h.1]; rfl
  have hr : (W.strandSeq (adjRight k)).color = .black := by rw [h.2]; rfl
  have hρk' : ρ.val < k.val := hρk
  have hK : SlidesInto blkB ρ (adjRight k) {l | ρ.val ≤ l.val ∧ l.val < k.val} := by
    refine fun l hl => .inl ⟨hl.1, Nat.succ_lt_succ hl.2, fun l' hl' => hblk _ _ ?_ ?_ ?_ ?_⟩ <;>
      simp only [Fin.lt_def, Fin.le_def, val_adjLeft, val_adjRight] <;>
      have := hl.1 <;> have := hl.2 <;> omega
  have hρr : ρ ≤ adjRight k := Fin.le_def.2 (Nat.le_succ_of_le hρk'.le)
  obtain ⟨y, hy, hy'⟩ := hK.exists_wordMorph_mul_interPushMorph_eq θ hρr hr
    ((cycleWord ρ k.val).map .cross) ((crossingsIn_map_cross _).2 fun l hl => mem_cycleWord.1 hl)
  refine Set.mem_of_eq_of_mem hy' (Ideal.mul_mem_left _ _ (mem_cyclotomicIdeal_of_mem_blockHom hy
    (hK.isBlockViolated_pullLeft ?_ (k := ⟨ρ.val, by omega⟩) ⟨le_rfl, hρk'⟩ ?_)))
  · exact (congrArg _ (KLRWObject.strandSeq_pullLeft_of_far hl
      (.inr (Nat.lt_succ_self _)))).trans hr
  · exact (congrArg _ (KLRWObject.strandSeq_pullLeft_of_mem hl le_rfl hρk' rfl)).trans hρ

/-- **The equation for the crossing.** Let `X` be the composite with the crossing `k` of two black
strands with the label `i` between the two paths to `k`. Modulo the cyclotomic ideal, `X` times the
dot of the moving strand is `r_i` times the composite of the two paths to `k`. -/
lemma pullLeftMorph_mul_cross_mul_interPushMorph_mul_dot_sub_mem (hρk : ρ < adjLeft k)
    (hblk : ∀ p p', ρ < p → p ≤ adjRight k → ρ < p' → p' ≤ adjRight k → blkB p = blkB p')
    (hρ : (W.strandSeq ρ).color = .red) (h : W.SameBlack k i)
    (hy : wordMorph θ (W.pullLeft ρ k.val) [.dot (adjRight k)] ∈
      cyclotomicIdeal θ blkB (W.pullLeft ρ k.val)) :
    pullLeftMorph θ W ρ k.val * wordMorph θ W [.cross k] * interPushMorph θ W ρ k.val *
        wordMorph θ (W.pullLeft ρ k.val) [.dot ρ] -
      θ.r i • (pullLeftMorph θ W ρ k.val * interPushMorph θ W ρ k.val) ∈
        cyclotomicIdeal θ blkB (W.pullLeft ρ k.val) := by
  have hW := W.afterCross_of_sameBlack h
  have hP : W.pullLeft ρ (k.val + 1) = W.pullLeft ρ k.val := by
    have := W.pullLeft_afterCross_of_eq (k := k) hρk.le
    rwa [hW] at this
  have h₀ := pullLeftMorph_mul_interPushMorph_succ_mem (θ := θ) hρk hblk hρ h
  have h₁ := wordMorph_dot_mul_interPushMorph_of_eq θ W hρk.le
  have h₂ := wordMorph_dot_mul_interPushMorph_of_far θ W (a := ρ) (q := k.val)
    (p := adjRight k) (.inr (Nat.lt_succ_self _))
  rw [val_adjLeft] at h₁
  rw [interPushMorph_succ θ W hρk.le, hW, hP, interMorph_eq_cross_mul θ h] at h₀
  simp only [mul_sub, sub_mul, mul_assoc, mul_smul_comm, smul_mul_assoc, h₁, h₂,
    idemMorph_mul_of_mem _ (interPushMorph_mem_klrwHom θ W ρ k.val)] at h₀
  have h₃ := add_mem h₀ (Ideal.mul_mem_left _ (pullLeftMorph θ W ρ k.val *
    (wordMorph θ W [.cross k] * interPushMorph θ W ρ k.val)) hy)
  convert h₃ using 1
  simp only [mul_assoc]
  abel

/-- **The step past a black strand with the same label**: if the composite of the paths to `k` is
`c` times a positive power of the dot, modulo the cyclotomic ideal, then the composite of the paths
to `k + 1` is `-r_i² c` times the power with one dot less. -/
lemma pullLeftMorph_mul_interPushMorph_sub_mem_of_sameBlack [PartialOrder γ]
    (hmono : Monotone blkB) (hρB : ∀ p, blkB p = blkB ρ → p = ρ) (hρk : ρ < adjLeft k)
    (hblk : ∀ p p', ρ < p → p ≤ adjRight k → ρ < p' → p' ≤ adjRight k → blkB p = blkB p')
    (hρ : (W.strandSeq ρ).color = .red) (h : W.SameBlack k i)
    (hy : wordMorph θ (W.pullLeft ρ k.val) [.dot (adjRight k)] ∈
      cyclotomicIdeal θ blkB (W.pullLeft ρ k.val)) {c : S} {d : ℕ}
    (hc : pullLeftMorph θ W ρ k.val * interPushMorph θ W ρ k.val -
      c • wordMorph θ (W.pullLeft ρ k.val) (List.replicate (d + 1) (.dot ρ)) ∈
        cyclotomicIdeal θ blkB (W.pullLeft ρ k.val)) :
    pullLeftMorph θ W ρ (k.val + 1) * interPushMorph θ W ρ (k.val + 1) -
      (-(θ.r i * (θ.r i * c))) • wordMorph θ (W.pullLeft ρ k.val) (List.replicate d (.dot ρ)) ∈
        cyclotomicIdeal θ blkB (W.pullLeft ρ k.val) := by
  have hl : (W.strandSeq (adjLeft k)).color = .black := by rw [h.1]; rfl
  have hX := pullLeftMorph_mul_cross_mul_interPushMorph_mul_dot_sub_mem hρk hblk hρ h hy
  have hz := add_mem hX (Submodule.smul_of_tower_mem _ (θ.r i) hc)
  rw [smul_sub, sub_add_sub_cancel, wordMorph_replicate_dot_succ', smul_smul, ← smul_mul_assoc,
    ← sub_mul] at hz
  have hz' := mem_cyclotomicIdeal_of_mul_dot_mem hmono hρB
    ((congrArg _ (KLRWObject.strandSeq_pullLeft_of_eq hl hρk.le rfl)).trans hl) ?_ hz
  · have hψ : wordMorph θ W [.cross k] * interMorph θ W k = (-θ.r i) • wordMorph θ W [.cross k] :=
      (wordMorph_cross_mul_interMorph_of_sameBlack θ h).trans
        (neg_smul (θ.r i) (wordMorph θ W [.cross k])).symm
    have hE := Submodule.smul_of_tower_mem _ (-θ.r i) hz'
    rw [pullLeftMorph_mul_interPushMorph_succ hρk.le, W.afterCross_of_sameBlack h, hψ]
    simp only [neg_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul] at hE ⊢
    exact hE
  · rw [val_adjLeft, sub_mul, smul_mul_assoc, wordMorph_mul_idemMorph, mul_assoc,
      mul_idemMorph_of_mem _ (interPushMorph_mem_klrwHom θ W ρ k.val)]

end SameLabel

/-! ## The composite and injectivity -/

section Composite

variable [DecidableRel Γ.Adj] {γ : Type*} [PartialOrder γ] {blkB : Fin P.numStrands → γ}
variable {W : KLRWObject P} {ρ s : Fin P.numStrands} {k : Fin (P.numStrands - 1)} {i j : V}

/-- The step of `KLRW.exists_pullLeftMorph_mul_interPushMorph_sub_mem_of_isMinusculeBetween` past a
black strand with the label `j`. -/
lemma exists_pullLeftMorph_mul_interPushMorph_sub_mem_succ (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hmono : Monotone blkB) (hρB : ∀ p, blkB p = blkB ρ → p = ρ)
    (hblk : ∀ p p', ρ < p → p ≤ adjRight k → ρ < p' → p' ≤ adjRight k → blkB p = blkB p')
    (hρk : ρ < adjLeft k) (hρ : (W.strandSeq ρ).color = .red)
    (hW : W.AtCross k (.black j) (.black i)) (hj : W.blockPairingBefore (adjLeft k) j = 1)
    (hy : wordMorph θ (W.pullLeft ρ (k.val + 1)) [.dot (adjRight k)] ∈
      cyclotomicIdeal θ blkB (W.pullLeft ρ (k.val + 1))) {c : S} {d : ℕ} (hc : IsUnit c)
    (hd : W.blockPairingBefore (adjLeft k) i ≤ d)
    (ih : pullLeftMorph θ (W.afterCross k) ρ k.val * interPushMorph θ (W.afterCross k) ρ k.val -
      c • wordMorph θ (W.pullLeft ρ (k.val + 1)) (List.replicate d (.dot ρ)) ∈
        cyclotomicIdeal θ blkB (W.pullLeft ρ (k.val + 1))) :
    ∃ (c' : S) (d' : ℕ), IsUnit c' ∧ W.blockPairingBefore (adjRight k) i ≤ d' ∧
      pullLeftMorph θ W ρ (k.val + 1) * interPushMorph θ W ρ (k.val + 1) -
        c' • wordMorph θ (W.pullLeft ρ (k.val + 1)) (List.replicate d' (.dot ρ)) ∈
          cyclotomicIdeal θ blkB (W.pullLeft ρ (k.val + 1)) := by
  have hP : (W.afterCross k).pullLeft ρ k.val = W.pullLeft ρ (k.val + 1) :=
    KLRWObject.pullLeft_afterCross_adjLeft hρk.le
  have hred : ¬ W.BothRed k := by simp [KLRWObject.BothRed, hW.1]
  have hW' : (W.afterCross k).AtCross k (.black i) (.black j) := by
    simp [KLRWObject.AtCross, W.afterCross_strandSeq hred, hW.1, hW.2]
  rw [W.blockPairingBefore_adjRight (by rw [hW.2]; rfl), hW.1]
  by_cases hij : i = j
  · subst hij
    rw [W.afterCross_of_sameBlack hW] at ih hP
    rw [← hP] at ih hy ⊢
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
    refine ⟨_, d, ((hr i).mul ((hr i).mul hc)).neg, ?_,
      pullLeftMorph_mul_interPushMorph_sub_mem_of_sameBlack hmono hρB hρk hblk hρ hW hy ih⟩
    rw [StrandData.pairing_black_self]
    omega
  by_cases hadj : Γ.Adj i j
  · rw [← hP] at ih hy ⊢
    refine ⟨_, d + 1, (ht _).mul hc, ?_,
      pullLeftMorph_mul_interPushMorph_sub_mem_of_adj hρk.le hadj hW' hy ih⟩
    rw [StrandData.pairing_black_of_adj hadj.symm]
    omega
  · refine ⟨c, d, hc, ?_, ?_⟩
    · rwa [StrandData.pairing_black_of_far (Ne.symm hij) fun h => hadj h.symm, add_zero]
    · rwa [pullLeftMorph_mul_interPushMorph_of_far hρk.le hij hadj hW']

/-- **The composite, for all paths.** Let `W` have a red strand at `ρ`, black strands with pairing
`1` strictly between `ρ` and `s`, and a black strand with the label `i` at `s`. This strand moves
left from `s` to `ρ` and returns through intertwiners. Modulo the cyclotomic ideal, the composite is
a unit times the `d`-th power of the dot of this strand, where `d` is at least the pairing of the
strand at `s`. -/
theorem exists_pullLeftMorph_mul_interPushMorph_sub_mem_of_isMinusculeBetween
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (hmono : Monotone blkB) (hρB : ∀ p, blkB p = blkB ρ → p = ρ) (hρs : ρ < s)
    (hblk : ∀ p p', ρ < p → p ≤ s → ρ < p' → p' ≤ s → blkB p = blkB p')
    (hW : W.IsMinusculeBetween ρ s) (hs : W.strandSeq s = .black i) :
    ∃ (c : S) (d : ℕ), IsUnit c ∧ W.blockPairingBefore s i ≤ d ∧
      pullLeftMorph θ W ρ s * interPushMorph θ W ρ s -
        c • wordMorph θ (W.pullLeft ρ s) (List.replicate d (.dot ρ)) ∈
          cyclotomicIdeal θ blkB (W.pullLeft ρ s) := by
  induction s using WellFoundedLT.induction generalizing W with
  | ind s ih =>
    obtain ⟨k, rfl⟩ := exists_adjRight_eq (Nat.zero_lt_of_lt hρs)
    have hlt : adjLeft k < adjRight k := Nat.lt_succ_self k.val
    have hP : (W.afterCross k).pullLeft ρ k.val = W.pullLeft ρ (k.val + 1) :=
      KLRWObject.pullLeft_afterCross_adjLeft (Nat.le_of_lt_succ hρs)
    have hred : ¬ W.BothRed k := by simp [KLRWObject.BothRed, hs]
    rcases (Fin.le_def.2 (Nat.le_of_lt_succ hρs) : ρ ≤ adjLeft k).eq_or_lt with rfl | hρk
    · obtain ⟨m, hk⟩ : ∃ m, W.AtCross k (.red m) (.black i) :=
        ⟨_, StrandData.eq_red_redIndex _ hW.1, hs⟩
      have hk' : (W.afterCross k).AtCross k (.black i) (.red m) :=
        ⟨by rw [W.afterCross_strandSeq hred, Function.comp_apply, adjSwap_adjLeft, hs],
          by rw [W.afterCross_strandSeq hred, Function.comp_apply, adjSwap_adjRight, hk.1]⟩
      refine ⟨_, _, (hu i).pow (P.redStrands m i), (hk.blockPairingBefore_adjRight i).le, ?_⟩
      rw [val_adjLeft, KLRWObject.pullLeft_self] at hP
      rw [val_adjLeft, val_adjRight, ← hP, pullLeftMorph_mul_interPushMorph_of_red hk', sub_self]
      exact zero_mem _
    obtain ⟨j, hj, hj1⟩ := hW.2 _ hρk hlt
    have hbr : (W.strandSeq (adjRight k)).color = .black := by rw [hs]; rfl
    obtain ⟨c, d, hc, hd, hE⟩ := ih _ hlt hρk
      (fun p p' h₁ h₂ h₃ h₄ => hblk p p' h₁ (h₂.trans hlt.le) h₃ (h₄.trans hlt.le))
      ((hW.of_le hlt.le).afterCross_of_le ⟨hj, hs⟩ hρk le_rfl)
      (by rw [W.afterCross_strandSeq hred, Function.comp_apply, adjSwap_adjLeft, hs])
    rw [KLRWObject.blockPairingBefore_afterCross_of_ne (by rw [hj]; rfl) hbr hlt.ne] at hd
    rw [val_adjLeft, hP] at hE
    have hy := wordMorph_dot_mem_cyclotomicIdeal_pullLeft hr ht hu hW hbr hblk
      (Nat.succ_lt_succ (Fin.lt_def.1 hρk)) le_rfl
    rw [val_adjRight] at hy
    exact exists_pullLeftMorph_mul_interPushMorph_sub_mem_succ hr ht hmono hρB hblk hρk hW.1
      ⟨hj, hs⟩ hj1 hy hc hd hE

variable {α β : Type*} {blk : Fin P.numStrands → α} {blkF : Fin P.numStrands → β}
variable {Y : KLRWObject P} {q : Fin P.numStrands}

/-- **The composite of the diagram that binds one strand and the map back.** Let `[ρ, q]` be a block
of `blk`, and let `blkB` split off its first position `ρ`. Let `Y` have a red strand at `ρ`, black
strands with pairing `1` strictly between `ρ` and `q`, and a black strand at `q`. If the parameters
are units, the composite is, modulo the cyclotomic ideal of `Y.pullLeft ρ q` for `blkB`, a unit
times a power of the dot of the moving strand. -/
theorem exists_pullLeftMorph_mul_interPushMorph_sub_mem (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (hblkB : Monotone blkB) (hρq : ρ < q)
    (hblock : ∀ p, blk p = blk q ↔ ρ ≤ p ∧ p ≤ q)
    (hB : ∀ p p', blkB p = blkB p' ↔ blk p = blk p' ∧ (p = ρ ↔ p' = ρ))
    (hY : Y.IsMinusculeBetween ρ q) (hq : (Y.strandSeq q).color = .black) :
    ∃ (c : S) (d : ℕ), IsUnit c ∧ pullLeftMorph θ Y ρ q * interPushMorph θ Y ρ q -
      c • wordMorph θ (Y.pullLeft ρ q) (List.replicate d (.dot ρ)) ∈
        cyclotomicIdeal θ blkB (Y.pullLeft ρ q) := by
  obtain ⟨i, hi⟩ : ∃ i, Y.strandSeq q = .black i := by
    cases h : Y.strandSeq q with
    | black i => exact ⟨i, rfl⟩
    | red m => rw [h] at hq; cases hq
  obtain ⟨c, d, hc, -, h⟩ :=
    exists_pullLeftMorph_mul_interPushMorph_sub_mem_of_isMinusculeBetween hr ht hu hblkB
      (fun p hp => ((hB p ρ).1 hp).2.2 rfl) hρq (fun p p' h₁ h₂ h₃ h₄ => (hB p p').2
        ⟨((hblock p).2 ⟨h₁.le, h₂⟩).trans ((hblock p').2 ⟨h₃.le, h₄⟩).symm,
          iff_of_false h₁.ne' h₃.ne'⟩) hY hi
  exact ⟨c, d, hc, h⟩

omit [DecidableRel Γ.Adj] in
/-- A power of the dot of a black strand that is alone in its block is injective modulo the
cyclotomic ideal. -/
lemma mem_cyclotomicIdeal_of_mul_replicate_dot_mem (hblkB : Monotone blkB)
    (hρB : ∀ p, blkB p = blkB ρ → p = ρ) (hW : (W.strandSeq ρ).color = .black)
    {x : KLRWAlg θ P} (hx : x * idemMorph θ W = x) {d : ℕ}
    (h : x * wordMorph θ W (List.replicate d (.dot ρ)) ∈ cyclotomicIdeal θ blkB W) :
    x ∈ cyclotomicIdeal θ blkB W := by
  induction d with
  | zero => rwa [List.replicate_zero, wordMorph_nil, hx] at h
  | succ d ih =>
    rw [wordMorph_replicate_dot_succ', ← mul_assoc] at h
    exact ih (mem_cyclotomicIdeal_of_mul_dot_mem hblkB hρB hW
      (by rw [mul_assoc, wordMorph_mul_idemMorph]) h)

/-- **Binding one strand is injective.** Let `[ρ, q]` be a block of `blk`, let `blkF` split off its
last position `q`, and `blkB` its first position `ρ`. Let `Y` have a red strand at `ρ`, black
strands with pairing `1` strictly between `ρ` and `q`, and a black strand at `q`, and let the
parameters be units. Then the right multiplication by the diagram that moves the strand at `q` to
`ρ` is injective, from the quotient of `A e_(Y.pullLeft ρ q)` by the cyclotomic ideal for `blkB` to
the quotient of `A e_Y` by the cyclotomic ideal for `blkF`. -/
theorem mem_cyclotomicIdeal_of_mul_pullLeftMorph_mem (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (hblkB : Monotone blkB) (hρq : ρ < q)
    (hblock : ∀ p, blk p = blk q ↔ ρ ≤ p ∧ p ≤ q)
    (hF : ∀ p p', blkF p = blkF p' ↔ blk p = blk p' ∧ (p = q ↔ p' = q))
    (hB : ∀ p p', blkB p = blkB p' ↔ blk p = blk p' ∧ (p = ρ ↔ p' = ρ))
    (hY : Y.IsMinusculeBetween ρ q) (hq : (Y.strandSeq q).color = .black) {x : KLRWAlg θ P}
    (hx : x * idemMorph θ (Y.pullLeft ρ q) = x)
    (h : x * pullLeftMorph θ Y ρ q ∈ cyclotomicIdeal θ blkF Y) :
    x ∈ cyclotomicIdeal θ blkB (Y.pullLeft ρ q) := by
  obtain ⟨c, d, hc, hE⟩ :=
    exists_pullLeftMorph_mul_interPushMorph_sub_mem hr ht hu hblkB hρq hblock hB hY hq
  have h' := sub_mem (mul_interPushMorph_mem_cyclotomicIdeal hblock hF hB hq h)
    (Ideal.mul_mem_left _ x hE)
  rw [mul_assoc, ← mul_sub, sub_sub_cancel, mul_smul_comm] at h'
  exact mem_cyclotomicIdeal_of_mul_replicate_dot_mem hblkB (fun p hp => ((hB p ρ).1 hp).2.2 rfl)
    ((congrArg _ (KLRWObject.strandSeq_pullLeft_of_eq hq hρq.le rfl)).trans hq) hx
    (mem_ideal_of_isUnit_smul_mem hc h')

end Composite

end KLRW
