/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.CubeResolution

/-! # The cube exists

Let the blocks of a set `B` of glued crossings be minuscule words of a state `Y`, and let the
parameters `r`, `t`, `u` be units. This file constructs a complex with the shape and the leading
maps of the cube of `(Y, B)` (`KLRW/FreeStrand/Cube.lean`). By `KLRW.cubeResolution` it is a
projective resolution of `A e_Y / J_B(Y)`. So the standard module of a state whose blocks are
minuscule words has a projective resolution whose term of degree `i` is the sum of the modules
`A e_Z`, for the entries `(Z, i)` of the list `KLRW.KLRWObject.cubeStates`.

The construction starts from a complex with the summands of the cube and without components, and
fills in the components (`KLRW.withLeftComponents`). The first complex can have more summands than
one cube. The components of the other summands stay as they are, so several cubes in one complex can
be filled in one after the other.

## Main definitions

* `KLRW.blankComplex θ l`: the complex with zero differential whose summands are the modules `A e_Z`
  in the degree `i`, for the entries `(Z, i)` of a list `l`.

## Main statements

* `KLRW.exists_hasCubeMaps`, `KLRW.exists_forall_hasCubeMaps`: the components of a cube, and of a
  finite family of disjoint cubes, can be filled in.
* `KLRW.isCubeShape_blankComplex`: if a part of a list is the list of the states of a cube, its
  summands in `blankComplex` have the shape of the cube.
* `KLRW.exists_projectiveResolution_cubeStates`,
  `KLRW.exists_projectiveResolution_standardModule`: the projective resolutions of `A e_Y / J_B(Y)`
  and of the standard modules.
* `KLRW.card_deg_blankComplex_cubeStates`: in degree `i` there are `B.card.choose i` summands.

## Proof sketch

The components are filled in by induction on the cube. The two halves are filled in first. By
`KLRW.HasCubeMaps.isResolutionOn` they are resolutions. The map of the short exact sequence of the
last block maps the boundaries of the second half to boundaries of the first half
(`KLRW.KLRWObject.IsGluedMinuscule.mul_pullLeftMorph_mem`), so it extends to a chain map
(`KLRW.exists_isLeftDifferential`), whose components are the components between the halves.
-/

@[expose] public section

universe u v

namespace KLRW

open CategoryTheory KLRWObject

section Existence

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ} {lo mid hi k : ℕ} {v w : T.ι}
variable {Y : KLRWObject P} {B : Finset (Fin (P.numStrands - 1))}
variable {c : T.ι → T.ι → KLRWAlg θ P} (hc : IsLeftDifferential T c)

/-! ## Changing the components of a cube -/

/-- The shape of a cube does not depend on the differential. -/
lemma IsCubeShape.withLeftComponents (h : IsCubeShape T rank lo k Y B) :
    IsCubeShape (withLeftComponents T c hc) rank lo k Y B :=
  ⟨h.injOn, h.exists_rank, h.obj_eq, h.deg_eq, h.idem_eq⟩

/-- The leading maps of a cube do not change if only components with an end outside of the cube
change. -/
lemma HasCubeMaps.withLeftComponents (h : HasCubeMaps T rank lo Y B)
    (hcT : ∀ a b, lo ≤ rank a ∧ rank a < lo + 2 ^ B.card → lo ≤ rank b ∧ rank b < lo + 2 ^ B.card →
      c a b = leftComponent T a b) :
    HasCubeMaps (withLeftComponents T c hc) rank lo Y B :=
  HasCubeMaps.of_comap (T := T) id h (fun _ => rfl) fun a b ha hb =>
    (leftComponent_withLeftComponents hc a b).trans (hcT a b ha hb)

/-! ## Filling in the components of a cube -/

/-- The matrix whose single entry is `pullLeftMorph`, the map of a short exact sequence, between the
first summands of the two halves of a cube, consists of components of the lowest degree. -/
lemma isLowestComponentMatrix_pullLeftMorph [DecidableEq T.ι] {ρ q : Fin P.numStrands}
    {B₀ B₁ : Finset (Fin (P.numStrands - 1))} (hs₀ : IsCubeShape T rank lo k Y B₀)
    (hs₁ : IsCubeShape T rank mid (k + 1) (Y.pullLeft ρ q) B₁) (hv : rank v = lo)
    (hw : rank w = mid) (h₁ : lo < mid) (h₂ : mid < hi) :
    IsLowestComponentMatrix T rank lo mid hi k
      (Pi.single w (Pi.single v (pullLeftMorph θ Y ρ q))) := by
  have hp := pullLeftMorph_mem_klrwHom θ Y ρ q
  refine isLowestComponentMatrix_single ⟨hw.ge, hw.trans_lt h₂, hs₁.deg_of_rank_eq hw⟩
    ⟨hv.ge, hv.trans_lt h₁, hs₀.deg_of_rank_eq hv⟩ ?_ ?_
  · rw [hs₁.leftIdem_of_rank_eq hw, idemMorph_mul_of_mem _ hp]
  · rw [hs₀.leftIdem_of_rank_eq hv, mul_idemMorph_of_mem _ hp]

variable [DecidableRel Γ.Adj]
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

include hr ht hu

section Halves

variable (h : Y.IsGluedMinuscule B) (hB : B.Nonempty) (hT : IsTriangular T rank)
  (hs : IsCubeShape T rank lo k Y B) (hmid : mid = lo + 2 ^ (B.card - 1))
  (hhi : hi = lo + 2 ^ B.card) (h₀ : HasCubeMaps T rank lo Y (B.erase (B.max' hB)))
  (h₁ : HasCubeMaps T rank mid
    (Y.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB)))
    (B.erase (lastBlockFirst B hB)))
  (hiso : ∀ a b, ¬((lo ≤ rank a ∧ rank a < hi) ↔ (lo ≤ rank b ∧ rank b < hi)) →
    leftComponent T a b = 0)
  (hts : ∀ a b, mid ≤ rank a → rank a < hi → lo ≤ rank b → rank b < mid →
    leftComponent T a b = 0)

include h hT hs hmid hhi h₀ h₁ hiso hts

/-- **The components between the halves of a cube.** Suppose that the two halves of a cube have
their leading maps, that there are no components from the second half to the first, and none between
the cube and the other summands. Then there is a triangular differential whose component from the
first summand of the second half to the first summand of the first half is the map of the short
exact sequence, and that agrees with the one of `T` except for the components from the second half
to the first. -/
lemma exists_isLeftDifferential_of_halves :
    ∃ (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c),
      (∀ a b, ¬((mid ≤ rank a ∧ rank a < hi) ∧ lo ≤ rank b ∧ rank b < mid) →
        c a b = leftComponent T a b) ∧
      (∀ v w, rank v = lo → rank w = mid → c w v =
        pullLeftMorph θ Y (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB))) ∧
      IsTriangular (withLeftComponents T c hc) rank := by
  classical
  have h2 := Finset.two_pow_card_eq hB
  have hpos : 0 < 2 ^ (B.card - 1) := by positivity
  have hs₀ := hs.erase_max' hB
  have hs₁ := hs.pullLeft_erase_lastBlockFirst hB
  rw [← hmid] at hs₁
  obtain ⟨v, hv, hv'⟩ := hs₀.existsUnique_rank_eq
  obtain ⟨w, hw, hw'⟩ := hs₁.existsUnique_rank_eq
  have hr₀ := h₀.isResolutionOn hr ht hu hT (h.erase_max' hB) hs₀ hv
  have hr₁ := h₁.isResolutionOn hr ht hu hT (h.pullLeft_erase_lastBlockFirst hB) hs₁ hw
  rw [Finset.card_erase_max', ← hmid] at hr₀
  rw [card_erase_lastBlockFirst, show mid + 2 ^ (B.card - 1) = hi by omega] at hr₁
  have hm := isLowestComponentMatrix_pullLeftMorph (hi := hi) hs₀ hs₁ hv hw (by omega) (by omega)
  obtain ⟨c, hc, hcT, hcm, hT'⟩ := exists_isLeftDifferential hT (by omega) (by omega) hiso hts
    hr₀ hr₁ hm fun y _ hy => by
      rw [Submodule.mem_comap, LinearMap.proj_apply, linearCombination_single_single_apply]
      exact h.mul_pullLeftMorph_mem hB hy
  refine ⟨c, hc, hcT, fun a b ha hb => ?_, hT'⟩
  rw [hv' a ha, hw' b hb, hcm w v (by omega) (by omega) (hs₁.deg_of_rank_eq hw) (by omega)
    (by omega), Pi.single_eq_same, Pi.single_eq_same]

/-- **Filling in the components between the halves of a cube.** In the situation of
`exists_isLeftDifferential_of_halves`, the new differential has the leading maps of the cube. -/
lemma exists_hasCubeMaps_of_halves :
    ∃ (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c),
      (∀ a b, ¬((mid ≤ rank a ∧ rank a < hi) ∧ lo ≤ rank b ∧ rank b < mid) →
        c a b = leftComponent T a b) ∧
      IsTriangular (withLeftComponents T c hc) rank ∧
      HasCubeMaps (withLeftComponents T c hc) rank lo Y B := by
  obtain ⟨c, hc, hcT, hcm, hT'⟩ := exists_isLeftDifferential_of_halves hr ht hu h hB hT hs hmid hhi
    h₀ h₁ hiso hts
  subst hmid
  refine ⟨c, hc, hcT, hT', (HasCubeMaps.iff_of_nonempty hB).2 ⟨?_, ?_, fun v w hv hw =>
    (leftComponent_withLeftComponents hc w v).trans (hcm v w hv hw)⟩⟩
  · refine h₀.withLeftComponents hc fun a b ha hb => hcT a b ?_
    rw [Finset.card_erase_max'] at ha
    omega
  · exact h₁.withLeftComponents hc fun a b ha hb => hcT a b (by omega)

end Halves

/-- **The components of a cube can be filled in.** Let the blocks of `B` be minuscule words of `Y`,
and let the parameters be units. Let `T` have a triangular differential. Suppose that the summands
with ranks in `[lo, lo + 2 ^ B.card)` have the shape of the cube of `(Y, B)`, and that all
components from and to these summands are zero. Then there is a triangular differential on the
summands of `T` that has the leading maps of the cube, and that agrees with the one of `T` except
for the components between two summands of the cube. -/
theorem exists_hasCubeMaps (h : Y.IsGluedMinuscule B) (hT : IsTriangular T rank)
    (hs : IsCubeShape T rank lo k Y B)
    (hzero : ∀ a b, (lo ≤ rank a ∧ rank a < lo + 2 ^ B.card) ∨
      (lo ≤ rank b ∧ rank b < lo + 2 ^ B.card) → leftComponent T a b = 0) :
    ∃ (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c),
      (∀ a b, ¬((lo ≤ rank a ∧ rank a < lo + 2 ^ B.card) ∧
        (lo ≤ rank b ∧ rank b < lo + 2 ^ B.card)) → c a b = leftComponent T a b) ∧
      IsTriangular (withLeftComponents T c hc) rank ∧
      HasCubeMaps (withLeftComponents T c hc) rank lo Y B := by
  induction Y, B using cubeStates.induct generalizing T lo k with
  | case1 Y B hB ih₀ ih₁ =>
    have h2 := Finset.two_pow_card_eq hB
    have hc₀ := Finset.card_erase_max' hB
    have hc₁ := card_erase_lastBlockFirst hB
    have hhi : lo + 2 ^ (B.card - 1) + 2 ^ (B.card - 1) = lo + 2 ^ B.card := by omega
    rw [hc₀] at ih₀
    rw [hc₁] at ih₁
    obtain ⟨c₀, hd₀, hcT₀, hT₀, hm₀⟩ := ih₀ (h.erase_max' hB) hT (hs.erase_max' hB)
      fun a b hab => hzero a b (by omega)
    obtain ⟨c₁, hd₁, hcT₁, hT₁, hm₁⟩ := ih₁ (h.pullLeft_erase_lastBlockFirst hB) hT₀
      ((hs.pullLeft_erase_lastBlockFirst hB).withLeftComponents hd₀) fun a b hab =>
        (leftComponent_withLeftComponents hd₀ a b).trans
          ((hcT₀ a b (by omega)).trans (hzero a b (by omega)))
    rw [hhi] at hcT₁
    have hz₁ (a b) (hab) (hab') := (leftComponent_withLeftComponents hd₁ a b).trans
      ((hcT₁ a b hab).trans
        ((leftComponent_withLeftComponents hd₀ a b).trans (hcT₀ a b hab')))
    obtain ⟨c, hc, hcT, hT', hm⟩ := exists_hasCubeMaps_of_halves hr ht hu h hB hT₁
      ((hs.withLeftComponents hd₀).withLeftComponents hd₁) rfl rfl
      (hm₀.withLeftComponents hd₁ fun a b ha hb => hcT₁ a b (by rw [hc₀] at ha; omega)) hm₁
      (fun a b hab => (hz₁ a b (by omega) (by omega)).trans (hzero a b (by omega)))
      fun a b h₁ h₂ h₃ h₄ => (hz₁ a b (by omega) (by omega)).trans (hzero a b (by omega))
    exact ⟨c, .of_withLeftComponents (T := T) hd₀ (.of_withLeftComponents hd₁ hc), fun a b hab =>
      (hcT a b (by omega)).trans (hz₁ a b (by omega) (by omega)), hT', hm⟩
  | case2 Y B hB =>
    obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hB
    have hc := isLeftDifferential_leftComponent T
    exact ⟨_, hc, fun _ _ _ => rfl, fun a b hab =>
      (leftComponent_withLeftComponents hc a b).trans (hT a b hab), .nil lo Y⟩

end Existence

/-! ## Filling in several cubes -/

section Family

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ}
variable {κ : Type*} {lo k : κ → ℕ} {Y : κ → KLRWObject P}
variable {B : κ → Finset (Fin (P.numStrands - 1))}
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

include hr ht hu

/-- The components of the cubes of a finite part `s` of a family of disjoint cubes can be filled
in, one cube after the other, and all components outside these cubes stay zero. -/
lemma exists_forall_mem_hasCubeMaps (h : ∀ i, (Y i).IsGluedMinuscule (B i))
    (hs : ∀ i, IsCubeShape T rank (lo i) (k i) (Y i) (B i))
    (hdisj : ∀ i j, i ≠ j → lo i + 2 ^ (B i).card ≤ lo j ∨ lo j + 2 ^ (B j).card ≤ lo i)
    (h0 : ∀ a b, leftComponent T a b = 0) (s : Finset κ) :
    ∃ (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c),
      IsTriangular (withLeftComponents T c hc) rank ∧
      (∀ i ∈ s, HasCubeMaps (withLeftComponents T c hc) rank (lo i) (Y i) (B i)) ∧
      ∀ a b, (∀ i ∈ s, ¬((lo i ≤ rank a ∧ rank a < lo i + 2 ^ (B i).card) ∧
        (lo i ≤ rank b ∧ rank b < lo i + 2 ^ (B i).card))) → c a b = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hc := isLeftDifferential_leftComponent T
    exact ⟨_, hc, fun a b _ => (leftComponent_withLeftComponents hc a b).trans (h0 a b), by simp,
      fun a b _ => h0 a b⟩
  | insert i s hi ih =>
    obtain ⟨c, hc, hT, hm, hz⟩ := ih
    have hij (j) (hj : j ∈ s) := hdisj i j fun h => hi (h ▸ hj)
    obtain ⟨c', hc', hcT', hT', hm'⟩ := exists_hasCubeMaps hr ht hu (h i) hT
      ((hs i).withLeftComponents hc) fun a b hab => (leftComponent_withLeftComponents hc a b).trans
        (hz a b fun j hj => by have := hij j hj; omega)
    simp only [leftComponent_withLeftComponents] at hcT'
    refine ⟨c', .of_withLeftComponents hc hc', hT', fun j hj => ?_, fun a b hab => ?_⟩
    · obtain rfl | hj := Finset.mem_insert.1 hj
      · exact hm'
      · refine (hm j hj).withLeftComponents hc' fun a b ha hb =>
          (hcT' a b ?_).trans (leftComponent_withLeftComponents hc a b).symm
        have := hij j hj
        omega
    · exact (hcT' a b (hab i (Finset.mem_insert_self i s))).trans
        (hz a b fun j hj => hab j (Finset.mem_insert_of_mem hj))

/-- **The components of several cubes can be filled in.** Let the summands of `T` in the disjoint
intervals of a finite family have the shapes of cubes, and let all components of `T` be zero. Then
there is a triangular differential on the summands of `T` that has the leading maps of all cubes,
and no components between different cubes. -/
theorem exists_forall_hasCubeMaps [Finite κ] (h : ∀ i, (Y i).IsGluedMinuscule (B i))
    (hs : ∀ i, IsCubeShape T rank (lo i) (k i) (Y i) (B i))
    (hdisj : ∀ i j, i ≠ j → lo i + 2 ^ (B i).card ≤ lo j ∨ lo j + 2 ^ (B j).card ≤ lo i)
    (h0 : ∀ a b, leftComponent T a b = 0) :
    ∃ (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c),
      IsTriangular (withLeftComponents T c hc) rank ∧
      (∀ i, HasCubeMaps (withLeftComponents T c hc) rank (lo i) (Y i) (B i)) ∧
      ∀ i j, i ≠ j → ∀ a b, lo i ≤ rank a → rank a < lo i + 2 ^ (B i).card →
        lo j ≤ rank b → rank b < lo j + 2 ^ (B j).card → c a b = 0 := by
  have := Fintype.ofFinite κ
  obtain ⟨c, hc, hT, hm, hz⟩ := exists_forall_mem_hasCubeMaps hr ht hu h hs hdisj h0 Finset.univ
  refine ⟨c, hc, hT, fun i => hm i (Finset.mem_univ i), fun i j hij a b h₁ h₂ h₃ h₄ =>
    hz a b fun l _ hl => hij ?_⟩
  have hli : l = i := by_contra fun h => by have := hdisj l i h; omega
  have hlj : l = j := by_contra fun h => by have := hdisj l j h; omega
  exact hli.symm.trans hlj

end Family

/-! ## The complex without components of a list of states -/

section BlankComplex

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}

/-- The complex with zero differential whose summands are the entries `(Z, i)` of the list `l`: the
object `Z`, with the identity as idempotent, in the degree `i`. The index of a summand is its
position in the list, and this is also its rank. -/
@[reducible]
noncomputable def blankComplex (l : List (KLRWObject P × ℕ)) :
    IdempotentSumComplex (KLRWCat θ P) where
  ι := Fin l.length
  deg a := l[a].2
  obj a := .of θ l[a].1
  idem _ := 𝟙 _
  idem_idem _ := Category.comp_id _
  d _ _ := 0
  d_eq_zero _ _ _ := rfl
  idem_comp_d _ _ := Limits.comp_zero
  d_comp_idem _ _ := Limits.zero_comp
  sum_d_comp_d _ _ := Finset.sum_eq_zero fun _ _ => Limits.comp_zero

variable {l : List (KLRWObject P × ℕ)}

@[simp] lemma leftComponent_blankComplex (a b : Fin l.length) :
    leftComponent (blankComplex θ l) a b = 0 :=
  unop_flip_zero

/-- A zero differential is triangular. -/
lemma isTriangular_blankComplex : IsTriangular (blankComplex θ l) Fin.val :=
  fun a b _ => leftComponent_blankComplex θ a b

/-- **A cube in a list.** If a part of the list `l` consists of the states of the cube of `(Y, B)`,
with degrees raised by `k`, then the summands of this part have the shape of the cube. -/
theorem isCubeShape_blankComplex {k : ℕ} {Y : KLRWObject P} {B : Finset (Fin (P.numStrands - 1))}
    {l₁ l₃ : List (KLRWObject P × ℕ)}
    (hl : l = l₁ ++ (Y.cubeStates B).map (fun e => (e.1, e.2 + k)) ++ l₃) :
    IsCubeShape (blankComplex θ l) Fin.val l₁.length k Y B := by
  have hlen : l₁.length + 2 ^ B.card ≤ l.length := by
    simp [hl, ← add_assoc]
  have hget (a : Fin l.length) (j : ℕ) (hj : j < (Y.cubeStates B).length)
      (ha : a.val = l₁.length + j) : l[a] = ((Y.cubeStates B)[j].1, (Y.cubeStates B)[j].2 + k) := by
    subst hl
    rw [length_cubeStates] at hj
    simp [ha, hj]
  refine ⟨fun a a' _ _ h => Fin.ext h, fun j hj => ⟨⟨l₁.length + j, by omega⟩, rfl⟩,
    fun a j hj ha => (congrArg Prod.fst (hget a j hj ha) :), fun a j hj ha => ?_, fun _ _ _ => rfl⟩
  exact (congrArg Prod.snd (hget a j hj ha)).trans (add_comm _ _)

/-- The list of the states of a cube gives a complex with the shape of the cube. -/
lemma isCubeShape_blankComplex_cubeStates (Y : KLRWObject P)
    (B : Finset (Fin (P.numStrands - 1))) :
    IsCubeShape (blankComplex θ (Y.cubeStates B)) Fin.val 0 0 Y B :=
  isCubeShape_blankComplex θ (l₁ := []) (l₃ := []) (by simp)

/-- The number of summands of degree `i` is the number of entries of the list of degree `i`. -/
lemma card_deg_blankComplex (l : List (KLRWObject P × ℕ)) (i : ℕ) :
    (Finset.univ.filter fun a => (blankComplex θ l).deg a = i).card =
      l.countP fun e => e.2 = i := by
  rw [Finset.card_filter]
  refine (Fin.sum_univ_fun_getElem l fun e => if e.2 = i then 1 else 0).trans ?_
  induction l with
  | nil => rfl
  | cons e l ih => rw [List.map_cons, List.sum_cons, ih, List.countP_cons, add_comm]; simp

/-- The complex of the cube of `(Y, B)` has as many summands of degree `i` as `B` has subsets with
`i` elements. -/
theorem card_deg_blankComplex_cubeStates (Y : KLRWObject P)
    (B : Finset (Fin (P.numStrands - 1))) (i : ℕ) :
    (Finset.univ.filter fun a => (blankComplex θ (Y.cubeStates B)).deg a = i).card =
      B.card.choose i :=
  (card_deg_blankComplex θ _ i).trans (Y.countP_cubeStates B i)

end BlankComplex

/-! ## The projective resolutions exist -/

section Resolution

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type v} [CommRing S] {θ : KLRWParams S Γ} {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {Y : KLRWObject P} {B : Finset (Fin (P.numStrands - 1))}
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

include hr ht hu

/-- **The cube exists.** Let the blocks of `B` be minuscule words of `Y`, and let the parameters be
units. Then there is a triangular differential with the leading maps of the cube on the summands
`A e_Z` in the degree `i`, for the entries `(Z, i)` of `Y.cubeStates B`. -/
theorem exists_hasCubeMaps_cubeStates (h : Y.IsGluedMinuscule B) :
    ∃ (c : _) (hc : IsLeftDifferential (blankComplex θ (Y.cubeStates B)) c),
      IsTriangular (withLeftComponents _ c hc) Fin.val ∧
      HasCubeMaps (withLeftComponents _ c hc) Fin.val 0 Y B :=
  have ⟨c, hc, _, hT, hm⟩ := exists_hasCubeMaps hr ht hu h (isTriangular_blankComplex θ)
    (isCubeShape_blankComplex_cubeStates θ Y B) fun a b _ => leftComponent_blankComplex θ a b
  ⟨c, hc, hT, hm⟩

/-- **The projective resolution of `A e_Y / J_B(Y)`.** Let the blocks of `B` be minuscule words of
`Y`, and let the parameters be units. Then `A e_Y / J_B(Y)`, the quotient of `A e_Y` by the
cyclotomic ideal of the blocks of `B`, has a projective resolution with the summands `A e_Z` in the
degree `i`, for the entries `(Z, i)` of `Y.cubeStates B`. Its differential is triangular and has the
leading maps of the cube. -/
theorem exists_projectiveResolution_cubeStates (h : Y.IsGluedMinuscule B) :
    ∃ (c : _) (hc : IsLeftDifferential (blankComplex θ (Y.cubeStates B)) c)
      (R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
        {(Submodule.Quotient.mk (idemMorph θ Y) :
          KLRWAlg θ P ⧸ cyclotomicIdeal θ (gluedBlock B) Y)}))),
      IsTriangular (withLeftComponents _ c hc) Fin.val ∧
      HasCubeMaps (withLeftComponents _ c hc) Fin.val 0 Y B ∧
      R.complex = leftChainComplex (withLeftComponents _ c hc) :=
  have ⟨c, hc, hT, hm⟩ := exists_hasCubeMaps_cubeStates hr ht hu h
  ⟨c, hc, cubeResolution hr ht hu h hT
    ((isCubeShape_blankComplex_cubeStates θ Y B).withLeftComponents hc) hm
    fun a => a.isLt.trans_eq (Y.length_cubeStates B), hT, hm, rfl⟩

/-- **The projective resolution of a standard module.** Let the blocks of `Y` be minuscule words,
and let the parameters be units. Then the standard module of `Y` has a projective resolution with
the summands `A e_Z` in the degree `i`, for the entries `(Z, i)` of the cube of `Y` and all
crossings with a black right strand. Its differential is triangular and has the leading maps of the
cube. -/
theorem exists_projectiveResolution_standardModule (hY : Y.IsBlockMinuscule) :
    ∃ (c : _) (hc : IsLeftDifferential (blankComplex θ (Y.cubeStates Y.blackCrossings)) c)
      (R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (standardModule θ Y))),
      IsTriangular (withLeftComponents _ c hc) Fin.val ∧
      HasCubeMaps (withLeftComponents _ c hc) Fin.val 0 Y Y.blackCrossings ∧
      R.complex = leftChainComplex (withLeftComponents _ c hc) :=
  have ⟨c, hc, hT, hm⟩ := exists_hasCubeMaps_cubeStates hr ht hu hY.isGluedMinuscule
  ⟨c, hc, standardModuleResolution hr ht hu hY hT
    ((isCubeShape_blankComplex_cubeStates θ Y _).withLeftComponents hc) hm
    fun a => a.isLt.trans_eq (Y.length_cubeStates _), hT, hm, rfl⟩

end Resolution

end KLRW
