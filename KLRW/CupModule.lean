/-
Copyright (c) 2026 Hallvard Hareide. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hallvard Hareide
-/
module

public import KLRW.Minuscule
public import KLRW.ViolatedIdempotents
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The cup module

Let $A$ = `KLRWAlg θ P` be a KLRW algebra with two red strands, labeled by a minuscule dominant
weight $λ$ and by its dual $λ^*$. A *cup object* $∪_λ$ is an object whose strands are, from left
to right, the red strand $λ$, black strands labeled by a complete minuscule word for $λ$, and the
red strand $λ^*$; we write $∪_w$ when the word $w$ matters. All cup objects are isomorphic in the
KLRW category. With $f$ the violated idempotent (`KLRW/ViolatedIdempotents.lean`), the *cup
module*
$$L_λ = A e_{∪_λ} / A f A e_{∪_λ}$$
is the simple module of Webster's Lemma 7.3 and the cup module $S_θ$ of LePage–Shende
(Section 3), up to exchanging left and right modules.

This file is a sketch: the definitions are complete, and the target theorems are stated with
`sorry` proofs.

## Main definitions

* `KLRW.KLRWObject.ofWord w hw`: the cup object $∪_w$ of a word `w` with the content of `P`.
* `KLRW.IsCupObject λ X`: `X` is a cup object for `λ`.
* `KLRW.cupStructure λ`: the KLRW structure with red strands `λ` and `λ*`, whose black content is
  that of the greedy reflection word for `λ`.
* `KLRW.cupModule X`: the left ideal $\bar A \bar e_X$ of $\bar A = A/AfA$; for a cup object
  `X`, it is $L_λ$.
* `KLRW.cupModuleAt X Y`: the part $\bar e_Y \bar A \bar e_X$ of the cup module of `X` at `Y`.
* `KLRW.cupModuleCat X`: the cup module as an $A$-module.

## Main statements

* `KLRW.cupStructure_weight`: `cupStructure λ` has weight `0`.
* `KLRW.KLRWObject.nonempty_iso_ofWord`: the cup objects of any two complete minuscule words for
  `λ` are isomorphic.
* `KLRW.isCupObject_iff_nonempty_iso`: the cup objects are exactly the objects isomorphic to
  $∪_w$.
* `KLRW.nonempty_cupModule_linearEquiv_of_iso`: isomorphic objects have isomorphic cup modules.
* `KLRW.nonempty_cupModuleAt_linearEquiv`, `KLRW.cupModuleAt_eq_bot`: the delta description
  (Webster, Lemma 7.3): $e_Y L_λ ≅ S$ if `Y` is a cup object, and $e_Y L_λ = 0$ otherwise.
* `KLRW.isSimpleModule_cupModule`, `KLRW.isSimpleModule_restrictScalars_cupModule`,
  `KLRW.isSimpleModule_cupModuleCat`: over a field, $L_λ$ is simple over $A/AfA$, over $A/AgA$
  and over $A$.

## Implementation notes

* The cup module depends on an object of the KLRW category rather than on a word: isomorphism in
  the KLRW category is the equivalence that matters, and isomorphic objects have isomorphic cup
  modules. Isomorphism is taken in the KLRW category of $A$, not of a quotient: in $A/AfA$ every
  violated object is a zero object. Commutation moves of words are a tool to produce
  isomorphisms (`KLRWObject.nonempty_iso_ofWord`); words enter through `KLRWObject.ofWord`.
* `cupModule X` is the left ideal $\bar A \bar e_X$ of $\bar A = A/AfA$. It is isomorphic to
  $A e_X / A f A e_X$, since $A e_X ∩ AfA = AfA e_X$. Its elements are elements of $\bar A$, and
  its part $\bar e_Y \bar A \bar e_X$ at `Y` has the shape of the morphism spaces `klrwHom`. The
  modules over $A$ and over $A/AgA$ come from restriction of scalars along the quotient maps,
  which is the language for passing between modules over $A$ and over the cyclotomic quotient;
  `cupModuleCat` packages the $A$-module for Ext. Alternatives that were considered: a bundled
  `ModuleCat A` only (element-level proofs get heavier), a new type with `Module` instances over
  $\bar A$, $A$ and $S$ (boilerplate, risk of instance diamonds), and the quotient
  $A/(A(1 - e_X) + AfA)$.
* `cupModule X` makes sense for every object `X`; it is $L_λ$ only for cup objects, and the name
  is provisional.
* Most statements take any KLRW structure `P` with `P.redStrands = ![λ, λ.dual]` rather than
  `cupStructure λ`. KLRW algebras, objects and categories are types depending on `P`, so a
  structure that is only provably equal to `cupStructure λ` would otherwise need casts. The black
  content needs no hypothesis: a cup object of `P` fixes it.
* The hypotheses on the parameters are provisional. A black strand labeled `i` crossing the red
  strand `λ` twice is `u i` times a dot, so the dots act by zero on $L_λ$ only if `u i` is a
  unit.

## TODO

* Prove the sketch. Plan: build the delta module $D$ as an $A$-module, by giving the action of
  each generator and checking every KLRW relation on $D$; then $L_λ → D$ is surjective, and the
  vanishing and the upper bound at cup objects give injectivity.
* The action of the generators on $L_λ$: dots act by zero, crossings between cup objects
  (commutation moves) by one.

## References

* B. Webster, *Knot invariants and higher representation theory*,
  [arXiv:1309.3796v3](https://arxiv.org/abs/1309.3796v3), §7.
* E. LePage and V. Shende, *Aganagic's invariant is Khovanov homology*,
  [arXiv:2505.00327v1](https://arxiv.org/abs/2505.00327v1), §3.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*}

/-! ### Cup objects -/

section CupObjects

/-- The strands of the cup object of the word `w`: the red strand `0`, black strands labeled by
the letters of `w`, and the red strand `1`. -/
def cupStrands (w : List V) : List (StrandData V 2) :=
  .red 0 :: (w.map .black ++ [.red 1])

@[simp] lemma length_cupStrands (w : List V) : (cupStrands w).length = w.length + 2 := by
  simp [cupStrands]

/-- The red strands of `cupStrands w` are at its two ends. -/
lemma cupStrands_getElem_eq_red {w : List V} {k : ℕ} (hk : k < (cupStrands w).length)
    {m : Fin 2} (h : (cupStrands w)[k] = .red m) :
    (k = 0 ∧ m = 0) ∨ (k = w.length + 1 ∧ m = 1) := by
  rcases k with _ | k
  · simp only [cupStrands, List.getElem_cons_zero, StrandData.red.injEq] at h
    exact .inl ⟨rfl, h.symm⟩
  · simp only [cupStrands, List.getElem_cons_succ] at h
    by_cases hkw : k < w.length
    · rw [List.getElem_append_left (by simpa using hkw), List.getElem_map] at h
      exact absurd h (by simp)
    · have hkw' : k = w.length := by simp at hk; omega
      subst hkw'
      rw [List.getElem_append_right (by simp)] at h
      simp only [List.length_map, Nat.sub_self, List.getElem_cons_zero,
        StrandData.red.injEq] at h
      exact .inr ⟨rfl, h.symm⟩

/-- The black word of the cup strands of `w` is `w`. -/
lemma blackWord_cupStrands (w : List V) {m : ℕ} (h : m = (cupStrands w).length) :
    blackWord (fun p : Fin m => (cupStrands w)[p.val]'(h ▸ p.isLt)) = w := by
  subst h
  rw [blackWord, List.ofFn_getElem]
  simp [cupStrands, List.filterMap_append, List.filterMap_map]

variable [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {P : KLRWStructure Γ 2}

/-- If a word has the content of `P`, then the objects of `P` have as many strands as its cup
strands. -/
lemma numStrands_eq_length_cupStrands {w : List V} (hw : wordContent Γ w = P.blackStrands) :
    P.numStrands = (cupStrands w).length := by
  rw [length_cupStrands, KLRWStructure.numStrands, ← hw, height_wordContent, Nat.cast_id]

/-- The cup object $∪_w$ of a word `w` with the content of `P`: the red strand `0`, black strands
labeled by `w`, and the red strand `1`. -/
def KLRWObject.ofWord (w : List V) (hw : wordContent Γ w = P.blackStrands) : KLRWObject P where
  strandSeq p := (cupStrands w)[p.val]'(numStrands_eq_length_cupStrands hw ▸ p.isLt)
  content_eq := by
    rw [content_eq_wordContent_blackWord,
      blackWord_cupStrands w (numStrands_eq_length_cupStrands hw), hw]
  red_ordered p q m m' hp hq hpq := by
    have hlen := numStrands_eq_length_cupStrands hw
    rcases cupStrands_getElem_eq_red _ hp with ⟨hp0, rfl⟩ | ⟨hp1, rfl⟩ <;>
      rcases cupStrands_getElem_eq_red _ hq with ⟨hq0, rfl⟩ | ⟨hq1, rfl⟩
    · exact absurd hpq (by rw [Fin.lt_def]; omega)
    · decide
    · exact absurd hpq (by rw [Fin.lt_def]; omega)
    · exact absurd hpq (by rw [Fin.lt_def]; omega)

/-- The black word of $∪_w$ is `w`. -/
@[simp] lemma KLRWObject.blackWord_ofWord (w : List V) (hw : wordContent Γ w = P.blackStrands) :
    blackWord (KLRWObject.ofWord w hw).strandSeq = w :=
  blackWord_cupStrands w (numStrands_eq_length_cupStrands hw)

variable [DecidableRel Γ.Adj]

/-- `X` is a *cup object* $∪_λ$ for `λ`: it is not violated, so that its red strands are at the
two ends, and its black word is a complete minuscule word for `λ`. -/
def IsCupObject (lam : DominantWeight Γ) (X : KLRWObject P) : Prop :=
  ¬IsViolated X ∧ IsCompleteMinusculeWord (lam : WeightSpan Γ ℤ) (blackWord X.strandSeq)

variable [LinearOrder V] in
/-- The KLRW structure $P_λ$ with red strands `λ` and `λ*`, whose black content is that of the
greedy reflection word for `λ`. For minuscule `λ`, this is the content of every complete minuscule
word for `λ`, i.e. $λ + λ^*$ written in simple roots (`cupStructure_weight`). -/
def cupStructure (lam : DominantWeight Γ) : KLRWStructure Γ 2 where
  blackStrands := wordContent Γ
    (flattenWord (greedyReflectionWord (lam : WeightSpan Γ ℤ) (3 ^ Fintype.card V)))
  redStrands := ![lam, lam.dual]

variable [LinearOrder V] in
@[simp] lemma cupStructure_redStrands (lam : DominantWeight Γ) :
    (cupStructure lam).redStrands = ![lam, lam.dual] :=
  rfl

variable [LinearOrder V] in
/-- For a nondegenerate Cartan matrix and a minuscule dominant weight `λ`, the structure
`cupStructure λ` has weight `0`: it is Webster's $T^{λ, λ^*}_0$. -/
theorem cupStructure_weight (hΓ : Γ.cartanMatrix.det ≠ 0) {lam : DominantWeight Γ}
    (hlam : IsMinuscule (lam : WeightSpan Γ ℤ)) : (cupStructure lam).weight = 0 := by
  sorry

variable {S : Type*} [CommRing S]

/-- The cup objects of two complete minuscule words for a minuscule weight are isomorphic in the
KLRW category: the words are related by commutation moves, and a crossing of two black strands
with distinct, non-adjacent labels is an isomorphism. -/
theorem KLRWObject.nonempty_iso_ofWord (θ : KLRWParams S Γ) {lam : DominantWeight Γ}
    (hlam : IsMinuscule (lam : WeightSpan Γ ℤ)) {w w' : List V}
    (hw : IsCompleteMinusculeWord (lam : WeightSpan Γ ℤ) w)
    (hw' : IsCompleteMinusculeWord (lam : WeightSpan Γ ℤ) w')
    (h : wordContent Γ w = P.blackStrands) (h' : wordContent Γ w' = P.blackStrands) :
    Nonempty (KLRWCat.of θ (ofWord w h) ≅ KLRWCat.of θ (ofWord w' h')) := by
  sorry

variable [LinearOrder V] in
/-- The cup objects are exactly the objects isomorphic to a cup object $∪_w$. -/
theorem isCupObject_iff_nonempty_iso [Nontrivial S] {θ : KLRWParams S Γ}
    {lam : DominantWeight Γ} (hlam : IsMinuscule (lam : WeightSpan Γ ℤ))
    (hP : P.redStrands = ![lam, lam.dual]) (hu : ∀ i, IsUnit (θ.u i)) {w : List V}
    (hw : IsCompleteMinusculeWord (lam : WeightSpan Γ ℤ) w)
    (h : wordContent Γ w = P.blackStrands) (Y : KLRWObject P) :
    IsCupObject lam Y ↔ Nonempty (KLRWCat.of θ Y ≅ KLRWCat.of θ (KLRWObject.ofWord w h)) := by
  sorry

end CupObjects

/-! ### The cup module -/

section CupModule

variable [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-- The cup module of `X`: the left ideal $\bar A \bar e_X$ of $\bar A = A/AfA$, isomorphic to
$A e_X / A f A e_X$. For a cup object $X = ∪_λ$, it is the simple module $L_λ$. -/
def cupModule (X : KLRWCat θ P) : Submodule (violatedQuotient θ P) (violatedQuotient θ P) :=
  Submodule.span _ {Ideal.Quotient.mk _ (idemMorph θ X.toKLRWObject)}

/-- The part $e_Y L = \bar e_Y \bar A \bar e_X$ of the cup module of `X` at the object `Y`. As
`Y` varies, these are the values of the cup module viewed as a functor on the KLRW category. -/
def cupModuleAt (X Y : KLRWCat θ P) : Submodule S (violatedQuotient θ P) :=
  ((cupModule X).restrictScalars S).map
    (LinearMap.mulLeft S (Ideal.Quotient.mk _ (idemMorph θ Y.toKLRWObject)))

/-- The cup module of `X` as a module over the full KLRW algebra $A$, by restriction of scalars
along $A → A/AfA$. -/
noncomputable def cupModuleCat (X : KLRWCat θ P) : ModuleCat (KLRWAlg θ P) :=
  (ModuleCat.restrictScalars (Ideal.Quotient.mk (violatedIdeal θ P).asIdeal)).obj
    (ModuleCat.of _ (cupModule X))

/-- Isomorphic objects have isomorphic cup modules. -/
theorem nonempty_cupModule_linearEquiv_of_iso {X Y : KLRWCat θ P} (e : X ≅ Y) :
    Nonempty (cupModule X ≃ₗ[violatedQuotient θ P] cupModule Y) := by
  sorry

variable [DecidableRel Γ.Adj] [LinearOrder V] {P : KLRWStructure Γ 2}

/-- The delta description at a cup object (Webster, Lemma 7.3): the part of $L_λ$ at a cup object
is free of rank one. -/
theorem nonempty_cupModuleAt_linearEquiv {lam : DominantWeight Γ}
    (hlam : IsMinuscule (lam : WeightSpan Γ ℤ)) (hP : P.redStrands = ![lam, lam.dual])
    (hu : ∀ i, IsUnit (θ.u i)) {X Y : KLRWCat θ P} (hX : IsCupObject lam X.toKLRWObject)
    (hY : IsCupObject lam Y.toKLRWObject) :
    Nonempty (cupModuleAt X Y ≃ₗ[S] S) := by
  sorry

/-- The delta description away from the cup objects (Webster, Lemma 7.3): the part of $L_λ$ at an
object that is not a cup object is zero. -/
theorem cupModuleAt_eq_bot {lam : DominantWeight Γ}
    (hlam : IsMinuscule (lam : WeightSpan Γ ℤ)) (hP : P.redStrands = ![lam, lam.dual])
    (hu : ∀ i, IsUnit (θ.u i)) {X Y : KLRWCat θ P} (hX : IsCupObject lam X.toKLRWObject)
    (hY : ¬IsCupObject lam Y.toKLRWObject) :
    cupModuleAt X Y = ⊥ := by
  sorry

end CupModule

/-! ### Simplicity -/

section Simple

variable [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [LinearOrder V]
variable {S : Type*} [Field S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ 2}
variable {lam : DominantWeight Γ} {X : KLRWCat θ P}

/-- Over a field, $L_λ$ is a simple module over $A/AfA$. -/
theorem isSimpleModule_cupModule (hlam : IsMinuscule (lam : WeightSpan Γ ℤ))
    (hP : P.redStrands = ![lam, lam.dual]) (hu : ∀ i, IsUnit (θ.u i))
    (hX : IsCupObject lam X.toKLRWObject) :
    IsSimpleModule (violatedQuotient θ P) (cupModule X) := by
  sorry

/-- Over a field, $L_λ$ is a simple module over Webster's cyclotomic quotient $A/AgA$. -/
theorem isSimpleModule_restrictScalars_cupModule (hlam : IsMinuscule (lam : WeightSpan Γ ℤ))
    (hP : P.redStrands = ![lam, lam.dual]) (hu : ∀ i, IsUnit (θ.u i))
    (hX : IsCupObject lam X.toKLRWObject) :
    IsSimpleModule (cyclotomicQuotient θ P)
      ((ModuleCat.restrictScalars (cyclotomicQuotient.toViolatedQuotient (θ := θ) (P := P))).obj
        (ModuleCat.of _ (cupModule X))) := by
  sorry

/-- Over a field, $L_λ$ is a simple module over the full KLRW algebra $A$. -/
theorem isSimpleModule_cupModuleCat (hlam : IsMinuscule (lam : WeightSpan Γ ℤ))
    (hP : P.redStrands = ![lam, lam.dual]) (hu : ∀ i, IsUnit (θ.u i))
    (hX : IsCupObject lam X.toKLRWObject) :
    IsSimpleModule (KLRWAlg θ P) (cupModuleCat X) := by
  sorry

end Simple

end KLRW
