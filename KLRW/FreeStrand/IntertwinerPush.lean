/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Inversions
public import KLRW.FreeStrand.Intertwiner
public import KLRW.Standard.CycleSlide

/-! # A strand that moves to the right through intertwiners

Let `W` be a state and `a ≤ q` two positions, with a black strand at `q`. This file studies the
morphism from `W.pullLeft a q` to `W` in which this strand moves right, from `a` to `q`, and passes
the other strands through intertwiners (`KLRW.interMorph`). It is the analogue of
`KLRW.pushRightMorph`, where the strand moves through crossings. The difference is that here a
crossing of two strands that the moving strand has passed moves to the bottom **without a
correction term**, and so does every dot.

## Main definitions

* `KLRW.interWordMorph θ N v`: the product of the intertwiners at the crossings of the word `v`,
  starting at the state `N`.
* `KLRW.interPushMorph θ W a q`: the morphism in which the strand that ends at `q` moves right from
  `a` to `q` through intertwiners.

## Main statements

* `KLRW.interPushMorph_eq_mul_interMorph`, `KLRW.interPushMorph_succ`: the recursions that split off
  the first and the last intertwiner.
* `KLRW.wordMorph_cross_mul_interPushMorph_of_mem`: a crossing of two strands that the moving strand
  has passed moves to the bottom, for all labels.
* `KLRW.wordMorph_cross_mul_interPushMorph_of_far`: a crossing away from the path commutes.
* `KLRW.wordMorph_dot_mul_interPushMorph`: a dot moves to the bottom.
* `KLRW.exists_wordMorph_mul_interPushMorph_eq`: a word of dots, of crossings of two strands that
  the moving strand has passed, and of crossings away from the path moves to the bottom.
* `KLRW.exists_crossingsIn_wordMorph_mul_interPushMorph_eq`: the same for a given set of crossings
  at the top, with a set of crossings that contains those at the bottom.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ)

/-! ## Words of intertwiners -/

section InterWord

/-- The product of the intertwiners at the crossings of the word `v`, starting at the state `N`. As
for `KLRW.wordMorph`, the last crossing of the list is applied first, and each intertwiner is taken
at the state where it is applied. -/
def interWordMorph (N : KLRWObject P) : List (Fin (P.numStrands - 1)) → KLRWAlg θ P
  | [] => idemMorph θ N
  | k :: v => interMorph θ (strandGenSeqEnd N (v.map .cross)) k * interWordMorph N v

variable (N : KLRWObject P)

@[simp] lemma interWordMorph_nil : interWordMorph θ N [] = idemMorph θ N := rfl

lemma interWordMorph_cons (k : Fin (P.numStrands - 1)) (v : List (Fin (P.numStrands - 1))) :
    interWordMorph θ N (k :: v) =
      interMorph θ (strandGenSeqEnd N (v.map .cross)) k * interWordMorph θ N v := rfl

/-- A word of intertwiners is a morphism to the state where the word of crossings ends. -/
lemma interWordMorph_mem_klrwHom (v : List (Fin (P.numStrands - 1))) :
    interWordMorph θ N v ∈ klrwHom θ N (strandGenSeqEnd N (v.map .cross)) := by
  induction v with
  | nil => exact idemMorph_mem_klrwHom
  | cons k v ih => exact mul_mem_klrwHom ih (interMorph_mem_klrwHom θ _ k)

/-- Splitting a word of intertwiners: `v` is applied first, then `u`. -/
lemma interWordMorph_append (u v : List (Fin (P.numStrands - 1))) :
    interWordMorph θ N (u ++ v) =
      interWordMorph θ (strandGenSeqEnd N (v.map .cross)) u * interWordMorph θ N v := by
  induction u with
  | nil => exact (idemMorph_mul_of_mem _ (interWordMorph_mem_klrwHom θ N v)).symm
  | cons k u ih =>
    rw [List.cons_append, interWordMorph_cons, ih, interWordMorph_cons, List.map_append,
      strandGenSeqEnd_append, mul_assoc]

/-- A dot after a word of intertwiners is a dot before it, at the position where the strand
starts. -/
lemma wordMorph_dot_mul_interWordMorph (v : List (Fin (P.numStrands - 1)))
    (p : Fin P.numStrands) :
    wordMorph θ (strandGenSeqEnd N (v.map .cross)) [.dot p] * interWordMorph θ N v =
      interWordMorph θ N v * wordMorph θ N [.dot ((wordPerm v)⁻¹ p)] := by
  induction v generalizing p with
  | nil => exact (wordMorph_mul_idemMorph θ N _).trans (idemMorph_mul_wordMorph θ N [.dot p]).symm
  | cons k v ih =>
    have hp : (wordPerm (k :: v))⁻¹ p = (wordPerm v)⁻¹ (adjSwap k p) := by
      simp [adjSwap, Equiv.swap_inv]
    rw [List.map_cons, strandGenSeqEnd_cons, StrandGenOp.apply_cross, interWordMorph_cons,
      ← mul_assoc, wordMorph_dot_mul_interMorph, mul_assoc, ih, hp, mul_assoc]

/-- A crossing that is distant from all crossings of a word of intertwiners commutes with it. -/
lemma wordMorph_cross_mul_interWordMorph_of_far {l : Fin (P.numStrands - 1)}
    {v : List (Fin (P.numStrands - 1))}
    (h : ∀ k ∈ v, l.val + 1 < k.val ∨ k.val + 1 < l.val) :
    wordMorph θ (strandGenSeqEnd N (v.map .cross)) [.cross l] * interWordMorph θ N v =
      interWordMorph θ (N.afterCross l) v * wordMorph θ N [.cross l] := by
  induction v with
  | nil =>
    exact (wordMorph_mul_idemMorph θ N _).trans (idemMorph_mul_wordMorph θ N [.cross l]).symm
  | cons k v ih =>
    have hv : ∀ k ∈ v, l.val + 1 < k.val ∨ k.val + 1 < l.val :=
      fun k' hk' => h k' (List.mem_cons_of_mem _ hk')
    rw [List.map_cons, strandGenSeqEnd_cons, StrandGenOp.apply_cross, interWordMorph_cons,
      ← mul_assoc, wordMorph_cross_mul_interMorph_of_far θ (h k List.mem_cons_self).symm, mul_assoc,
      ih hv, interWordMorph_cons, strandGenSeqEnd_map_cross_afterCross N hv, mul_assoc]

end InterWord

/-! ## The strand that moves to the right through intertwiners -/

section InterPush

variable (W : KLRWObject P)

/-- The morphism from `W.pullLeft a q` to `W` in which the strand at the position `a` moves right to
the position `q` and passes the strands at the positions `a + 1, …, q` through intertwiners: the
product of the intertwiners at the crossings `a, …, q - 1`, the one at `a` applied first. It is the
identity for `q ≤ a`. -/
def interPushMorph (a q : ℕ) : KLRWAlg θ P :=
  interWordMorph θ (W.pullLeft a q) (cycleWord a q).reverse

/-- A strand that moves by no step gives the identity. -/
lemma interPushMorph_of_le {a q : ℕ} (h : q ≤ a) : interPushMorph θ W a q = idemMorph θ W := by
  rw [interPushMorph, cycleWord_eq_nil_of_le h, W.pullLeft_of_le h]
  rfl

@[simp] lemma interPushMorph_self (a : ℕ) : interPushMorph θ W a a = idemMorph θ W :=
  interPushMorph_of_le θ W le_rfl

/-- `interPushMorph θ W a q` is a morphism from `W.pullLeft a q` to `W`. -/
lemma interPushMorph_mem_klrwHom (a q : ℕ) :
    interPushMorph θ W a q ∈ klrwHom θ (W.pullLeft a q) W := by
  have h := interWordMorph_mem_klrwHom θ (W.pullLeft a q) (cycleWord a q).reverse
  rwa [W.strandGenSeqEnd_pullLeft] at h

/-- The identity above the moving strand is the identity below it. -/
lemma idemMorph_mul_interPushMorph (a q : ℕ) :
    idemMorph θ W * interPushMorph θ W a q =
      interPushMorph θ W a q * idemMorph θ (W.pullLeft a q) :=
  (idemMorph_mul_of_mem _ (interPushMorph_mem_klrwHom θ W a q)).trans
    (mul_idemMorph_of_mem _ (interPushMorph_mem_klrwHom θ W a q)).symm

/-- Moving right from `a` to `b` and then to `q` is moving right from `a` to `q`. -/
lemma interPushMorph_mul_interPushMorph {a b q : ℕ} (hab : a ≤ b) (hbq : b ≤ q) :
    interPushMorph θ W b q * interPushMorph θ (W.pullLeft b q) a b = interPushMorph θ W a q := by
  rw [interPushMorph, interPushMorph, interPushMorph, W.pullLeft_pullLeft hab hbq,
    ← cycleWord_append hab hbq, List.reverse_append, interWordMorph_append,
    W.strandGenSeqEnd_pullLeft_of_le hab hbq]

variable {k : Fin (P.numStrands - 1)} {a : ℕ}

/-- **The last step.** The last intertwiner of the path from `a` to `k + 1` is the one at the
crossing `k`. Its source `W.afterCross k` has the moving strand at `k`, and
`(W.afterCross k).pullLeft a k = W.pullLeft a (k + 1)` by
`KLRW.KLRWObject.pullLeft_afterCross_adjLeft`. -/
theorem interPushMorph_succ (hak : a ≤ k.val) :
    interPushMorph θ W a (k.val + 1) =
      interMorph θ (W.afterCross k) k * interPushMorph θ (W.afterCross k) a k.val := by
  have h : (W.afterCross k).pullLeft a k.val = W.pullLeft a (k.val + 1) :=
    KLRWObject.pullLeft_afterCross_adjLeft hak
  rw [interPushMorph, interPushMorph, reverse_cycleWord_succ hak, interWordMorph_cons, ← h,
    (W.afterCross k).strandGenSeqEnd_pullLeft]

/-- The path of one step is the intertwiner. -/
lemma interPushMorph_self_succ :
    interPushMorph θ W k.val (k.val + 1) = interMorph θ (W.afterCross k) k := by
  rw [interPushMorph_succ θ W le_rfl, interPushMorph_self,
    mul_idemMorph_of_mem _ (interMorph_mem_klrwHom θ _ k)]

/-- **The first step.** The first intertwiner of the path from `k` to `q` is the one at the crossing
`k`. -/
theorem interPushMorph_eq_mul_interMorph {q : ℕ} (hkq : k.val < q) :
    interPushMorph θ W k.val q =
      interPushMorph θ W (k.val + 1) q * interMorph θ (W.pullLeft k.val q) k := by
  rw [← interPushMorph_mul_interPushMorph θ W (Nat.le_succ k.val) hkq, interPushMorph_self_succ,
    W.afterCross_pullLeft hkq]

/-! ## Dots above the moving strand -/

/-- **A dot at the top moves to the bottom.** The strand that ends at the position `p` starts at the
position `cyclePerm a q p`. -/
theorem wordMorph_dot_mul_interPushMorph (a q : ℕ) (p : Fin P.numStrands) :
    wordMorph θ W [.dot p] * interPushMorph θ W a q =
      interPushMorph θ W a q * wordMorph θ (W.pullLeft a q) [.dot (cyclePerm a q p)] := by
  have h := wordMorph_dot_mul_interWordMorph θ (W.pullLeft a q) (cycleWord a q).reverse p
  rwa [W.strandGenSeqEnd_pullLeft, wordPerm_reverse, inv_inv] at h

/-- A dot on a strand that the moving strand has passed is one step further to the right at the
bottom. -/
lemma wordMorph_dot_mul_interPushMorph_of_mem {q : ℕ} {p p' : Fin P.numStrands}
    (hq : q < P.numStrands) (hap : a ≤ p.val) (hpq : p.val < q) (hp' : p'.val = p.val + 1) :
    wordMorph θ W [.dot p] * interPushMorph θ W a q =
      interPushMorph θ W a q * wordMorph θ (W.pullLeft a q) [.dot p'] := by
  rw [wordMorph_dot_mul_interPushMorph,
    Fin.ext ((val_cyclePerm_apply_of_lt hq hap hpq).trans hp'.symm)]

/-- A dot on the moving strand stays on the moving strand. -/
lemma wordMorph_dot_mul_interPushMorph_of_eq {a q : Fin P.numStrands} (haq : a ≤ q) :
    wordMorph θ W [.dot q] * interPushMorph θ W a q =
      interPushMorph θ W a q * wordMorph θ (W.pullLeft a q) [.dot a] := by
  rw [wordMorph_dot_mul_interPushMorph, cyclePerm_apply_right haq]

/-- A dot away from the path commutes with the moving strand. -/
lemma wordMorph_dot_mul_interPushMorph_of_far {q : ℕ} {p : Fin P.numStrands}
    (hp : p.val < a ∨ q < p.val) :
    wordMorph θ W [.dot p] * interPushMorph θ W a q =
      interPushMorph θ W a q * wordMorph θ (W.pullLeft a q) [.dot p] := by
  have h : cyclePerm a q p = p := wordPerm_apply_of_forall fun l hl => by
    have := mem_cycleWord.mp hl
    omega
  rw [wordMorph_dot_mul_interPushMorph, h]

/-! ## Crossings above the moving strand -/

/-- **A crossing away from the path** commutes with the moving strand. The sources agree by
`KLRW.KLRWObject.pullLeft_afterCross_of_far`. -/
theorem wordMorph_cross_mul_interPushMorph_of_far {q : ℕ} (h : k.val + 1 < a ∨ q < k.val) :
    wordMorph θ W [.cross k] * interPushMorph θ W a q =
      interPushMorph θ (W.afterCross k) a q * wordMorph θ (W.pullLeft a q) [.cross k] := by
  have h' := wordMorph_cross_mul_interWordMorph_of_far θ (W.pullLeft a q) (l := k)
    (v := (cycleWord a q).reverse) fun l hl => by
      have := mem_cycleWord.mp (List.mem_reverse.mp hl)
      omega
  rwa [W.strandGenSeqEnd_pullLeft, ← W.pullLeft_afterCross_of_far h] at h'

/-- The path from `a` to `q`, split around the two intertwiners of a braid. -/
lemma interPushMorph_eq_mul_braid {q : ℕ} {b : Fin (P.numStrands - 2)} (hab : a ≤ b.val)
    (hbq : b.val + 1 < q) :
    interPushMorph θ W a q =
      interPushMorph θ W (b.val + 2) q *
        (interMorph θ ((W.pullLeft b.val q).afterCross (braidCrossLeft b)) (braidCrossRight b) *
          interMorph θ (W.pullLeft b.val q) (braidCrossLeft b)) *
        interPushMorph θ (W.pullLeft b.val q) a b.val := by
  have h₁ := interPushMorph_eq_mul_interMorph θ W (k := braidCrossLeft b) (q := q)
    (by rw [val_braidCrossLeft]; omega)
  have h₂ := interPushMorph_eq_mul_interMorph θ W (k := braidCrossRight b) hbq
  have h₃ := W.pullLeft_afterCross (k := braidCrossLeft b) (q := q)
    (by rw [val_braidCrossLeft]; omega)
  rw [val_braidCrossLeft] at h₁ h₃
  rw [val_braidCrossRight] at h₂
  rw [← interPushMorph_mul_interPushMorph θ W hab (by omega), h₁, h₂, h₃, mul_assoc (_ * _)]
  simp only [mul_assoc]

/-- **A crossing of two strands that the moving strand has passed** moves to the bottom, where it is
one step further to the right. There is no correction term, for all labels of the two strands. The
sources agree by `KLRW.KLRWObject.pullLeft_afterCross_of_mem`. -/
theorem wordMorph_cross_mul_interPushMorph_of_mem {k' : Fin (P.numStrands - 1)}
    {q : Fin P.numStrands} (hq : (W.strandSeq q).color = .black) (hk : k'.val = k.val + 1)
    (hak : a ≤ k.val) (hkq : k.val + 1 < q.val) :
    wordMorph θ W [.cross k] * interPushMorph θ W a q.val =
      interPushMorph θ (W.afterCross k) a q.val *
        wordMorph θ (W.pullLeft a q.val) [.cross k'] := by
  obtain ⟨b, rfl, rfl⟩ := exists_eq_braidCross hk
  rw [val_braidCrossLeft] at hak hkq
  have hN := (KLRWObject.atBraid_pullLeft hq hkq).1
  have hL := W.pullLeft_afterCross (k := braidCrossLeft b) (Nat.lt_of_succ_lt hkq)
  have h₂ : ((W.pullLeft b.val q).afterCross (braidCrossLeft b)).afterCross (braidCrossRight b) =
      W.pullLeft (b.val + 2) q.val :=
    (congrArg (·.afterCross (braidCrossRight b)) hL).trans
      (W.pullLeft_afterCross (k := braidCrossRight b) hkq)
  have h₁ := wordMorph_cross_mul_interPushMorph_of_far θ W (k := braidCrossLeft b)
    (a := b.val + 2) (q := q) (.inl (by simp))
  have h₃ := wordMorph_cross_mul_interPushMorph_of_far θ (W.pullLeft b.val q)
    (k := braidCrossRight b) (a := a) (q := b.val) (.inr (by simp))
  have hbr := congrArg (· * interPushMorph θ (W.pullLeft b.val q) a b.val)
    (wordMorph_cross_mul_interMorph_mul_interMorph θ (b := b) (hN ▸ hq))
  rw [W.pullLeft_pullLeft hak (by omega)] at h₃
  simp only [mul_assoc, h₃, h₂] at hbr
  rw [interPushMorph_eq_mul_braid θ W hak hkq, interPushMorph_eq_mul_braid θ _ hak hkq,
    W.pullLeft_afterCross_of_mem (a := b.val) hk le_rfl hkq]
  simp only [mul_assoc]
  rw [← mul_assoc, h₁, mul_assoc, hbr]

/-! ## Words above the moving strand -/

/-- **One move above the moving strand, for two sets of crossings.** Let every crossing of `K` be a
crossing of two strands that the moving strand has passed, with the next crossing in `K'`, or a
crossing of `K'` away from the path from `a` to `q`. A dot or a crossing of `K` moves to the bottom
and becomes a dot or a crossing of `K'`. -/
lemma exists_crossingsIn_singleton_mul_interPushMorph_eq {q : Fin P.numStrands}
    (hq : a ≤ q.val → (W.strandSeq q).color = .black)
    {K K' : Set (Fin (P.numStrands - 1))}
    (hK : ∀ k ∈ K, (a ≤ k.val ∧ k.val + 1 < q.val ∧
        ∀ k' : Fin (P.numStrands - 1), k'.val = k.val + 1 → k' ∈ K') ∨
      ((k.val + 1 < a ∨ q.val < k.val) ∧ k ∈ K'))
    (op : StrandGenOp P) (hop : CrossingsIn K [op]) :
    ∃ op' : StrandGenOp P, CrossingsIn K' [op'] ∧
      (∀ p', op' = .dot p' → ∃ p, op = .dot p ∧ p' = cyclePerm a q.val p) ∧
      op'.apply (W.pullLeft a q.val) = (op.apply W).pullLeft a q.val ∧
      wordMorph θ W [op] * interPushMorph θ W a q.val =
        interPushMorph θ (op.apply W) a q.val * wordMorph θ (W.pullLeft a q.val) [op'] := by
  cases op with
  | dot p =>
    exact ⟨.dot (cyclePerm a q.val p), by simp, by simp, rfl,
      wordMorph_dot_mul_interPushMorph θ W a q.val p⟩
  | idem =>
    refine ⟨.idem, by simp, by simp, rfl, ?_⟩
    rw [wordMorph_cons_idem, wordMorph_cons_idem]
    exact idemMorph_mul_interPushMorph θ W a q.val
  | cross k =>
    rcases hK k ((crossingsIn_cons_cross k []).mp hop).1 with ⟨hak, hkq, hk'⟩ | ⟨hk, hk'⟩
    · exact ⟨.cross ⟨k.val + 1, by omega⟩,
        (crossingsIn_cons_cross _ []).mpr ⟨hk' _ rfl, crossingsIn_nil⟩, by simp,
        (W.pullLeft_afterCross_of_mem rfl hak hkq).symm,
        wordMorph_cross_mul_interPushMorph_of_mem θ W (hq (by omega)) rfl hak hkq⟩
    · exact ⟨.cross k, (crossingsIn_cons_cross k []).mpr ⟨hk', crossingsIn_nil⟩, by simp,
        (W.pullLeft_afterCross_of_far hk).symm,
        wordMorph_cross_mul_interPushMorph_of_far θ W hk⟩

/-- **A word above the moving strand, for two sets of crossings.** Let `K` and `K'` be as in
`KLRW.exists_crossingsIn_singleton_mul_interPushMorph_eq`. A word `ops` with crossings in `K` after
the moving strand equals a word `ops'` before it with crossings in `K'`, whose dots are at the
positions `cyclePerm a q p` for dots `p` of `ops`. -/
theorem exists_crossingsIn_wordMorph_mul_interPushMorph_eq {q : Fin P.numStrands}
    (hq : (W.strandSeq q).color = .black)
    {K K' : Set (Fin (P.numStrands - 1))}
    (hK : ∀ k ∈ K, (a ≤ k.val ∧ k.val + 1 < q.val ∧
        ∀ k' : Fin (P.numStrands - 1), k'.val = k.val + 1 → k' ∈ K') ∨
      ((k.val + 1 < a ∨ q.val < k.val) ∧ k ∈ K'))
    (ops : List (StrandGenOp P)) (hops : CrossingsIn K ops) :
    ∃ ops' : List (StrandGenOp P), CrossingsIn K' ops' ∧
      (∀ p', .dot p' ∈ ops' → ∃ p, .dot p ∈ ops ∧ p' = cyclePerm a q.val p) ∧
      strandGenSeqEnd (W.pullLeft a q.val) ops' = (strandGenSeqEnd W ops).pullLeft a q.val ∧
      wordMorph θ W ops * interPushMorph θ W a q.val =
        interPushMorph θ (strandGenSeqEnd W ops) a q.val *
          wordMorph θ (W.pullLeft a q.val) ops' := by
  induction ops with
  | nil =>
    exact ⟨[], crossingsIn_nil, by simp, rfl, idemMorph_mul_interPushMorph θ W a q.val⟩
  | cons op ops ih =>
    rw [← List.singleton_append, crossingsIn_append] at hops
    obtain ⟨ops', hC, hD, hE, hM⟩ := ih hops.2
    have hq' (haq : a ≤ q.val) : ((strandGenSeqEnd W ops).strandSeq q).color = .black := by
      rw [KLRWObject.strandSeq_strandGenSeqEnd_of_forall fun k hk => ?_, hq]
      rcases hK k (hops.2 k hk) with h | h <;> omega
    obtain ⟨op', hC', hD', hE', hM'⟩ :=
      exists_crossingsIn_singleton_mul_interPushMorph_eq θ _ hq' hK op hops.1
    refine ⟨op' :: ops', (crossingsIn_append [op'] ops').mpr ⟨hC', hC⟩, fun p' hp' => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hp' with h | h
      · obtain ⟨p, rfl, hp⟩ := hD' p' h.symm
        exact ⟨p, List.mem_cons_self, hp⟩
      · obtain ⟨p, hp, hp'⟩ := hD p' h
        exact ⟨p, List.mem_cons_of_mem _ hp, hp'⟩
    · rw [strandGenSeqEnd_cons, hE, hE', strandGenSeqEnd_cons]
    · rw [wordMorph_cons, mul_assoc, hM, ← mul_assoc, hM', mul_assoc, ← hE, ← wordMorph_cons,
        strandGenSeqEnd_cons]

omit [DecidableEq V] in
/-- The crossings of two strands that the moving strand has passed, and those away from the path,
satisfy the condition of `KLRW.exists_crossingsIn_wordMorph_mul_interPushMorph_eq`. -/
private lemma mem_or_mem_of_mem_or_far {q : Fin P.numStrands} :
    ∀ k ∈ {k : Fin (P.numStrands - 1) |
        (a ≤ k.val ∧ k.val + 1 < q.val) ∨ k.val + 1 < a ∨ q.val < k.val},
      (a ≤ k.val ∧ k.val + 1 < q.val ∧ ∀ k' : Fin (P.numStrands - 1), k'.val = k.val + 1 →
        k' ∈ {k | (a + 1 ≤ k.val ∧ k.val + 1 ≤ q.val) ∨ k.val + 1 < a ∨ q.val < k.val}) ∨
      ((k.val + 1 < a ∨ q.val < k.val) ∧
        k ∈ {k | (a + 1 ≤ k.val ∧ k.val + 1 ≤ q.val) ∨ k.val + 1 < a ∨ q.val < k.val}) := by
  rintro k (⟨hak, hkq⟩ | hk)
  · exact .inl ⟨hak, hkq, fun k' hk' => .inl (by omega)⟩
  · exact .inr ⟨hk, .inr hk⟩

/-- **One move above the moving strand.** A dot, a crossing of two strands that the moving strand
has passed, or a crossing away from the path from `a` to `q` moves to the bottom. -/
lemma exists_wordMorph_singleton_mul_interPushMorph_eq {q : Fin P.numStrands}
    (hq : a ≤ q.val → (W.strandSeq q).color = .black) (op : StrandGenOp P)
    (hop : CrossingsIn {k | (a ≤ k.val ∧ k.val + 1 < q.val) ∨ k.val + 1 < a ∨ q.val < k.val} [op]) :
    ∃ op' : StrandGenOp P,
      CrossingsIn {k | (a + 1 ≤ k.val ∧ k.val + 1 ≤ q.val) ∨ k.val + 1 < a ∨ q.val < k.val}
        [op'] ∧
      (∀ p', op' = .dot p' → ∃ p, op = .dot p ∧ p' = cyclePerm a q.val p) ∧
      op'.apply (W.pullLeft a q.val) = (op.apply W).pullLeft a q.val ∧
      wordMorph θ W [op] * interPushMorph θ W a q.val =
        interPushMorph θ (op.apply W) a q.val * wordMorph θ (W.pullLeft a q.val) [op'] :=
  exists_crossingsIn_singleton_mul_interPushMorph_eq θ W hq mem_or_mem_of_mem_or_far op hop

/-- **A word above the moving strand moves to the bottom.** Let every crossing of the word `ops`
be a crossing of two strands that the moving strand has passed, or away from the path from `a` to
`q`. (The crossing `a - 1` is neither.) Then `ops` after the moving strand equals a word `ops'`
before it, whose crossings are again of these two kinds, and whose dots are at the positions
`cyclePerm a q p` for dots `p` of `ops`. There is no correction term, for all labels of the
strands. -/
theorem exists_wordMorph_mul_interPushMorph_eq {q : Fin P.numStrands}
    (hq : (W.strandSeq q).color = .black) (ops : List (StrandGenOp P))
    (hops : CrossingsIn
      {k | (a ≤ k.val ∧ k.val + 1 < q.val) ∨ k.val + 1 < a ∨ q.val < k.val} ops) :
    ∃ ops' : List (StrandGenOp P),
      CrossingsIn {k | (a + 1 ≤ k.val ∧ k.val + 1 ≤ q.val) ∨ k.val + 1 < a ∨ q.val < k.val}
        ops' ∧
      (∀ p', .dot p' ∈ ops' → ∃ p, .dot p ∈ ops ∧ p' = cyclePerm a q.val p) ∧
      strandGenSeqEnd (W.pullLeft a q.val) ops' = (strandGenSeqEnd W ops).pullLeft a q.val ∧
      wordMorph θ W ops * interPushMorph θ W a q.val =
        interPushMorph θ (strandGenSeqEnd W ops) a q.val *
          wordMorph θ (W.pullLeft a q.val) ops' :=
  exists_crossingsIn_wordMorph_mul_interPushMorph_eq θ W hq mem_or_mem_of_mem_or_far ops hops

end InterPush

end KLRW
