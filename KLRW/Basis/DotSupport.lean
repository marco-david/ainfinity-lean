/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.BlockSpan
public import KLRW.Basis.VariableProjection

/-! # The dots of the normal form of a word inside the blocks

Let `K` be a set of crossings and `D` a set of positions such that every crossing in `K` crosses
two positions in `D`. A word with crossings in `K` and dots at positions in `D` is a combination
of diagrams in normal form with crossings in `K` and dots at positions in `D`. The main case: the
positions are cut into blocks, `K` consists of the crossings inside the blocks, and `D` of all
positions but one, `p₀`, which is alone in its block. Then no dots appear at `p₀`.

## Main results

* `KLRW.wordMorph_cons_dot_eq_append`: a dot commutes with a word of dots and of crossings of other
  strands.
* `KLRW.wordMorph_mem_span_conormalMorph_of_dots_mem`: the statement for a set `D` of positions.
* `KLRW.wordMorph_mem_span_conormalMorph_of_dot_notMem`: the statement for one position `p₀`.

## Proof

Over a domain with nondegenerate parameters the polynomial representation is faithful. Let `E` be
the endomorphism of the polynomial ring that sends the variables outside `D` to zero and fixes the
others. The operator of a word with crossings and dots in `D` commutes with `E`. Write the word as
`g + b`, where `g` is a combination of normal diagrams with dots in `D` and `b` is a combination of
normal diagrams with a dot outside `D`. On a polynomial in the variables in `D`, the operator of
`b` has values fixed by `E`, since this holds for the word and for `g`, and these values are killed
by `E`, since `E` kills the variables outside `D`. So the operator of `b` is zero on these
polynomials. It is linear over the variables outside `D`, so it is zero, and `b = 0`. The general
case follows by base change from the universal parameters.
-/

@[expose] public section

namespace KLRW

open MvPolynomial

/-! ## Words in normal form -/

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {P : KLRWStructure Γ numRed}
variable {α : Type*}

/-- A dot commutes with a generator that does not cross its strand. -/
lemma wordMorph_cons_dot_cons_comm {S : Type*} [CommRing S] (θ : KLRWParams S Γ)
    (M : KLRWObject P) {p : Fin P.numStrands} {op : StrandGenOp P} (ops : List (StrandGenOp P))
    (h : ∀ k, op = .cross k → p ≠ adjLeft k ∧ p ≠ adjRight k) :
    wordMorph θ M (.dot p :: op :: ops) = wordMorph θ M (op :: .dot p :: ops) := by
  cases op with
  | dot q => simpa using (wordRule_dot_dot_comm θ (strandGenSeqEnd M ops) q p).context_single []
  | idem =>
    rw [wordMorph_cons_idem, wordMorph_cons, wordMorph_cons_idem, wordMorph_cons θ M _ ops]
    rfl
  | cross k =>
    obtain ⟨hl, hr⟩ := h k rfl
    simpa using (wordRule_cross_dot_far_comm θ hl hr).context_single (M := M) (post := ops) []

/-- **A dot commutes with a word that does not cross its strand.** -/
lemma wordMorph_cons_dot_eq_append {S : Type*} [CommRing S] (θ : KLRWParams S Γ)
    (M : KLRWObject P) {p : Fin P.numStrands} {ops : List (StrandGenOp P)}
    (h : CrossingsIn {k | p ≠ adjLeft k ∧ p ≠ adjRight k} ops) :
    wordMorph θ M (.dot p :: ops) = wordMorph θ M (ops ++ [.dot p]) := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    have hop := wordMorph_cons_dot_cons_comm θ M ops fun k hk => h k (hk ▸ List.mem_cons_self)
    have h' := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    rw [hop, wordMorph_cons, h', List.cons_append, wordMorph_cons θ M op (ops ++ _),
      strandGenSeqEnd_append_singleton]
    rfl

/-- If the position `p₀` is alone in its block, the crossings inside the blocks do not cross the
strand at `p₀`. -/
lemma ne_adjLeft_and_ne_adjRight_of_blk_eq {n : ℕ} {blk : Fin n → α} {p₀ : Fin n}
    (hp₀ : ∀ q, blk q = blk p₀ → q = p₀) {k : Fin (n - 1)}
    (hk : blk (adjLeft k) = blk (adjRight k)) : p₀ ≠ adjLeft k ∧ p₀ ≠ adjRight k := by
  constructor <;> rintro rfl
  · exact adjLeft_ne_adjRight k (hp₀ _ hk.symm).symm
  · exact adjLeft_ne_adjRight k (hp₀ _ hk)

section PolyRepHom

variable {V : Type*} [LinearOrder V] [Fintype V] {Γ : SimpleGraph V} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {D : Set (Fin P.numStrands)}
variable {E : MvPolynomial (Fin P.numStrands) S →ₐ[S] MvPolynomial (Fin P.numStrands) S}
variable {Y Z : KLRWObject P} {x : KLRWAlg θ P}

/-- The operator of a combination of words with crossings and dots at positions in `D` maps the
polynomials that `E` fixes to polynomials that `E` fixes. -/
lemma map_polyRepHom_of_mem_span (hE : ∀ p ∈ D, E (X p) = X p) (hE' : ∀ p ∉ D, E (X p) = 0)
    (hx : x ∈ Submodule.span S {x | ∃ ops, CrossingsIn {k | adjLeft k ∈ D ∧ adjRight k ∈ D} ops ∧
      (∀ p, StrandGenOp.dot p ∈ ops → p ∈ D) ∧ strandGenSeqEnd Y ops = Z ∧
        x = wordMorph θ Y ops})
    {f : MvPolynomial (Fin P.numStrands) S} (hf : E f = f) :
    E (polyRepHom θ Y Z x f) = polyRepHom θ Y Z x f := by
  refine LinearMap.eqOn_span (f := E.toLinearMap ∘ₗ (polyRepHom θ Y Z).flip f)
    (g := (polyRepHom θ Y Z).flip f) ?_ hx
  rintro _ ⟨ops, h, hdot, hZ, rfl⟩
  change E (polyRepHom θ Y Z _ f) = polyRepHom θ Y Z _ f
  rw [polyRepHom_wordMorph θ hZ, map_wordAction hE hE' Y h hdot, hf]

/-- `E` kills the values of the operator of a combination of words that start with dots, one of them
at a position outside `D`, followed by crossings at positions in `D`. -/
lemma map_polyRepHom_eq_zero_of_mem_span (hE : ∀ p ∈ D, E (X p) = X p)
    (hE' : ∀ p ∉ D, E (X p) = 0)
    (hx : x ∈ Submodule.span S {x | ∃ (ds : List (Fin P.numStrands))
      (b : List (Fin (P.numStrands - 1))), strandGenSeqEnd Z (b.map .cross) = Y ∧
        (∀ k ∈ b, adjLeft k ∈ D ∧ adjRight k ∈ D) ∧ (∃ p ∈ ds, p ∉ D) ∧
          x = conormalMorph θ Y ds b})
    (f : MvPolynomial (Fin P.numStrands) S) : E (polyRepHom θ Y Z x f) = 0 := by
  refine LinearMap.eqOn_span (f := E.toLinearMap ∘ₗ (polyRepHom θ Y Z).flip f) (g := 0) ?_ hx
  rintro _ ⟨ds, b, hb, hbD, ⟨p, hp, hpD⟩, rfl⟩
  change E (polyRepHom θ Y Z _ f) = 0
  rw [conormalMorph, polyRepHom_wordMorph θ (strandGenSeqEnd_reverse_map_cross_append hb ds),
    wordAction_append, LinearMap.comp_apply, map_wordAction hE hE' _ (by simpa using hbD) (by simp),
    map_wordAction_map_dot_eq_zero (hE' p hpD) Y hp, map_zero]

/-- The operator of a combination of diagrams with crossings at positions in `D` is linear over the
variables outside `D`. -/
lemma polyRepHom_X_mul_of_mem_span {p : Fin P.numStrands} (hp : p ∉ D)
    (hx : x ∈ Submodule.span S {x | ∃ (ds : List (Fin P.numStrands))
      (b : List (Fin (P.numStrands - 1))), strandGenSeqEnd Z (b.map .cross) = Y ∧
        (∀ k ∈ b, adjLeft k ∈ D ∧ adjRight k ∈ D) ∧ (∃ p ∈ ds, p ∉ D) ∧
          x = conormalMorph θ Y ds b})
    (f : MvPolynomial (Fin P.numStrands) S) :
    polyRepHom θ Y Z x (X p * f) = X p * polyRepHom θ Y Z x f := by
  refine LinearMap.eqOn_span (f := (polyRepHom θ Y Z).flip (X p * f))
    (g := LinearMap.mulLeft S (X p) ∘ₗ (polyRepHom θ Y Z).flip f) ?_ hx
  rintro _ ⟨ds, b, hb, hbD, -, rfl⟩
  change polyRepHom θ Y Z _ _ = X p * polyRepHom θ Y Z _ f
  rw [conormalMorph, polyRepHom_wordMorph θ (strandGenSeqEnd_reverse_map_cross_append hb ds)]
  refine wordAction_X_mul Y ?_ f
  simpa using fun k hk => ⟨fun h => hp (h ▸ (hbD k hk).1), fun h => hp (h ▸ (hbD k hk).2)⟩

/-- Over a domain with nondegenerate parameters: a combination of diagrams, each with crossings at
positions in `D` and a dot at a position outside `D`, is zero if it is also a combination of words
with crossings and dots at positions in `D`. -/
lemma eq_zero_of_mem_span_wordMorph_of_mem_span_conormalMorph [IsDomain S] (hθ : θ.IsNondegenerate)
    (hx : x ∈ Submodule.span S {x | ∃ ops, CrossingsIn {k | adjLeft k ∈ D ∧ adjRight k ∈ D} ops ∧
      (∀ p, StrandGenOp.dot p ∈ ops → p ∈ D) ∧ strandGenSeqEnd Y ops = Z ∧
        x = wordMorph θ Y ops})
    (hx' : x ∈ Submodule.span S {x | ∃ (ds : List (Fin P.numStrands))
      (b : List (Fin (P.numStrands - 1))), strandGenSeqEnd Z (b.map .cross) = Y ∧
        (∀ k ∈ b, adjLeft k ∈ D ∧ adjRight k ∈ D) ∧ (∃ p ∈ ds, p ∉ D) ∧
          x = conormalMorph θ Y ds b}) : x = 0 := by
  classical
  let E : MvPolynomial (Fin P.numStrands) S →ₐ[S] MvPolynomial (Fin P.numStrands) S :=
    aeval fun p => if p ∈ D then X p else 0
  have hE : ∀ p ∈ D, E (X p) = X p := fun p hp => by simp [E, hp]
  have hE' : ∀ p ∉ D, E (X p) = 0 := fun p hp => by simp [E, hp]
  have hmem : x ∈ klrwHom θ Y Z := Submodule.span_le.2
    (by rintro _ ⟨ops, -, -, rfl, rfl⟩; exact wordMorph_mem_klrwHom θ Y ops) hx
  refine polyRepHom_injOn_klrwHom hθ Y Z hmem (zero_mem _) ?_
  rw [map_zero]
  refine linearMap_eq_zero_of_forall_X_mul hE (fun f hf => ?_)
    fun p hp => polyRepHom_X_mul_of_mem_span hp hx'
  rw [← map_polyRepHom_of_mem_span hE hE' hx hf, map_polyRepHom_eq_zero_of_mem_span hE hE' hx']

end PolyRepHom

section Span

variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {K : Set (Fin (P.numStrands - 1))}
variable {Y Z : KLRWObject P} {ops : List (StrandGenOp P)}

/-- A word with crossings in `K` is the sum of a combination of diagrams in normal form with
crossings in `K` and dots in `D`, and of a combination of diagrams in normal form with crossings in
`K` and a dot outside `D`. -/
lemma wordMorph_mem_span_sup_span (D : Set (Fin P.numStrands)) (h : CrossingsIn K ops)
    (hZ : strandGenSeqEnd Y ops = Z) :
    wordMorph θ Y ops ∈
      Submodule.span S {x | ∃ (ds : List (Fin P.numStrands)) (b : List (Fin (P.numStrands - 1))),
        ((fun p => ds.count p), b) ∈ normalIndexSet Z Y ∧ (∀ k ∈ b, k ∈ K) ∧ (∀ p ∈ ds, p ∈ D) ∧
          x = conormalMorph θ Y ds b} ⊔
      Submodule.span S {x | ∃ (ds : List (Fin P.numStrands)) (b : List (Fin (P.numStrands - 1))),
        ((fun p => ds.count p), b) ∈ normalIndexSet Z Y ∧ (∀ k ∈ b, k ∈ K) ∧ (∃ p ∈ ds, p ∉ D) ∧
          x = conormalMorph θ Y ds b} := by
  refine wordMorph_mem_of_forall_unop_flip_mem h hZ fun i hi hK => ?_
  obtain ⟨ds, hds, hx⟩ := exists_unop_flip_normalMorph_eq_conormalMorph (θ := θ) i.1 hi.2.2.1
  by_cases hD : ∀ p ∈ ds, p ∈ D
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨ds, i.2, hds ▸ hi, hK, hD, hx⟩)
  · push Not at hD
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨ds, i.2, hds ▸ hi, hK, hD, hx⟩)

/-- `KLRW.wordMorph_mem_span_conormalMorph_of_dots_mem` over a domain with nondegenerate
parameters, with a linear order on the labels: there the polynomial representation is faithful. -/
lemma wordMorph_mem_span_conormalMorph_of_dots_mem_of_linearOrder {V : Type*} [LinearOrder V]
    [Fintype V] {Γ : SimpleGraph V} {P : KLRWStructure Γ numRed} {S : Type*} [CommRing S]
    [IsDomain S] {θ : KLRWParams S Γ} (hθ : θ.IsNondegenerate) {K : Set (Fin (P.numStrands - 1))}
    {D : Set (Fin P.numStrands)} (hKD : ∀ k ∈ K, adjLeft k ∈ D ∧ adjRight k ∈ D)
    {Y Z : KLRWObject P} {ops : List (StrandGenOp P)} (h : CrossingsIn K ops)
    (hZ : strandGenSeqEnd Y ops = Z) (hdot : ∀ p, StrandGenOp.dot p ∈ ops → p ∈ D) :
    wordMorph θ Y ops ∈ Submodule.span S {x | ∃ (ds : List (Fin P.numStrands))
      (b : List (Fin (P.numStrands - 1))), ((fun p => ds.count p), b) ∈ normalIndexSet Z Y ∧
        (∀ k ∈ b, k ∈ K) ∧ (∀ p ∈ ds, p ∈ D) ∧ x = conormalMorph θ Y ds b} := by
  obtain ⟨g, hg, x, hx, hgx⟩ := Submodule.mem_sup.1 (wordMorph_mem_span_sup_span (θ := θ) D h hZ)
  suffices hx0 : x = 0 by rwa [← hgx, hx0, add_zero]
  refine eq_zero_of_mem_span_wordMorph_of_mem_span_conormalMorph (D := D) (Y := Y) (Z := Z) hθ ?_
    (Submodule.span_mono ?_ hx)
  · rw [← add_sub_cancel_left g x, hgx]
    refine sub_mem (Submodule.subset_span ⟨ops, fun k hk => hKD k (h k hk), hdot, hZ, rfl⟩)
      (Submodule.span_mono ?_ hg)
    rintro _ ⟨ds, b, hb, hbK, hds, rfl⟩
    exact ⟨_, by simpa using fun k hk => hKD k (hbK k hk), by simpa using hds,
      strandGenSeqEnd_reverse_map_cross_append hb.2.2.1 ds, rfl⟩
  · rintro _ ⟨ds, b, hb, hbK, hds, rfl⟩
    exact ⟨ds, b, hb.2.2.1, fun k hk => hKD k (hbK k hk), hds, rfl⟩

/-- **The dots of the normal form of a word.** Let every crossing in `K` cross two positions in `D`.
A word with crossings in `K` and dots at positions in `D` is a combination of diagrams in normal
form with crossings in `K` and dots at positions in `D`. -/
theorem wordMorph_mem_span_conormalMorph_of_dots_mem {D : Set (Fin P.numStrands)}
    (hKD : ∀ k ∈ K, adjLeft k ∈ D ∧ adjRight k ∈ D) (h : CrossingsIn K ops)
    (hZ : strandGenSeqEnd Y ops = Z) (hdot : ∀ p, StrandGenOp.dot p ∈ ops → p ∈ D) :
    wordMorph θ Y ops ∈ Submodule.span S {x | ∃ (ds : List (Fin P.numStrands))
      (b : List (Fin (P.numStrands - 1))), ((fun p => ds.count p), b) ∈ normalIndexSet Z Y ∧
        (∀ k ∈ b, k ∈ K) ∧ (∀ p ∈ ds, p ∈ D) ∧ x = conormalMorph θ Y ds b} := by
  obtain ⟨f, rfl⟩ := exists_map_univParams θ
  let := linearOrderOfFintype V
  have hu := wordMorph_mem_span_conormalMorph_of_dots_mem_of_linearOrder
    (univParams_isNondegenerate Γ ℤ) hKD h hZ hdot
  rw [← KLRWAlg.baseChange_wordMorph]
  refine KLRWAlg.baseChange_mem_of_mem_span ?_ hu
  rintro _ ⟨ds, b, hb, hbK, hds, rfl⟩
  exact Submodule.subset_span ⟨ds, b, hb, hbK, hds, KLRWAlg.baseChange_wordMorph f _ Y _⟩

/-- **A word without dots on a strand that is alone in its block.** Let the position `p₀` be alone
in its block. A word inside the blocks without a dot at `p₀` is a combination of diagrams in normal
form inside the blocks without a dot at `p₀`. -/
theorem wordMorph_mem_span_conormalMorph_of_dot_notMem {blk : Fin P.numStrands → α}
    (h : IsBlockWord blk ops) (hZ : strandGenSeqEnd Y ops = Z) {p₀ : Fin P.numStrands}
    (hp₀ : ∀ q, blk q = blk p₀ → q = p₀) (hdot : StrandGenOp.dot p₀ ∉ ops) :
    wordMorph θ Y ops ∈ Submodule.span S {x | ∃ (ds : List (Fin P.numStrands))
      (b : List (Fin (P.numStrands - 1))), ((fun p => ds.count p), b) ∈ blockIndexSet blk Z Y ∧
        p₀ ∉ ds ∧ x = conormalMorph θ Y ds b} := by
  refine Submodule.span_mono ?_ (wordMorph_mem_span_conormalMorph_of_dots_mem (D := {p₀}ᶜ)
    (fun k hk => ?_) h hZ fun p hp hp' => hdot (hp' ▸ hp))
  · rintro _ ⟨ds, b, hb, hbK, hds, rfl⟩
    exact ⟨ds, b, ⟨hb, blk_wordPerm_apply hbK⟩, fun hp => hds p₀ hp rfl, rfl⟩
  · have h := ne_adjLeft_and_ne_adjRight_of_blk_eq hp₀ hk
    exact ⟨h.1.symm, h.2.symm⟩

end Span

end KLRW
