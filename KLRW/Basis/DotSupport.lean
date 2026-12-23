/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.BlockSpan

/-! # The dots of the normal form of a word inside the blocks

Let the positions be cut into blocks by a function `blk`, and let `D` be a set of positions such
that every crossing inside a block crosses two positions in `D`; so every position outside `D` is
alone in its block. A word inside the blocks whose dots are all at positions in `D` is a combination
of diagrams in normal form inside the blocks whose dots are all at positions in `D`. The main case
is that `D` consists of all positions but one, `p₀`, which is alone in its block: then no dots
appear at `p₀`.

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

/-! ## Homomorphisms that fix the variables of a crossing -/

section Operators

variable {V : Type*} {Γ : SimpleGraph V} {numRed : ℕ} {S : Type*} [CommRing S]
variable {σ : Type*} [DecidableEq σ] {E : MvPolynomial σ S →ₐ[S] MvPolynomial σ S} {p q : σ}

/-- An endomorphism of the polynomial ring that fixes `X p` and `X q`, and that sends the other
variables to themselves or to zero, commutes with the swap of `X p` and `X q`. -/
lemma map_rename_swap (hp : E (X p) = X p) (hq : E (X q) = X q)
    (hE : ∀ i, E (X i) = X i ∨ E (X i) = 0) (f : MvPolynomial σ S) :
    E (rename (Equiv.swap p q) f) = rename (Equiv.swap p q) (E f) := by
  suffices h : E.comp (rename (Equiv.swap p q)) = (rename (Equiv.swap p q)).comp E from
    congr($h f)
  refine algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X]
  by_cases hip : i = p
  · rw [hip, Equiv.swap_apply_left, hp, hq, rename_X, Equiv.swap_apply_left]
  by_cases hiq : i = q
  · rw [hiq, Equiv.swap_apply_right, hp, hq, rename_X, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne hip hiq]
  rcases hE i with h | h <;> simp [h, Equiv.swap_apply_of_ne_of_ne hip hiq]

/-- Such an endomorphism commutes with the divided difference in `X p` and `X q`. -/
lemma map_divDiff (hp : E (X p) = X p) (hq : E (X q) = X q)
    (hE : ∀ i, E (X i) = X i ∨ E (X i) = 0) (f : MvPolynomial σ S) :
    E (divDiff p q f) = divDiff p q (E f) := by
  rcases eq_or_ne p q with rfl | h
  · simp
  refine ((divDiff_eq_iff h).2 ?_).symm
  have h' := congrArg E (X_sub_X_mul_divDiff p q f)
  rwa [map_mul, map_sub, map_sub, hp, hq, map_rename_swap hp hq hE] at h'

variable [LinearOrder V] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

omit [DecidableEq σ] in
/-- An endomorphism of the polynomial ring that fixes `X p` and `X q` fixes the factor of a
crossing at `p` and `q`. -/
lemma map_crossFactor (hp : E (X p) = X p) (hq : E (X q) = X q) (d d' : StrandData V numRed) :
    E (crossFactor θ P d d' p q) = crossFactor θ P d d' p q := by
  rcases d with i | m <;> rcases d' with j | m'
  · by_cases h : Γ.Adj i j ∧ j < i
    · simp [crossFactor_black_black_of_adj_of_lt h.1 h.2, hp, hq]
    · simp [crossFactor_black_black_of_not h]
  all_goals simp [hq]

/-- An endomorphism of the polynomial ring that fixes `X p` and `X q`, and that sends the other
variables to themselves or to zero, commutes with a crossing at `p` and `q`. -/
lemma map_crossOp (hp : E (X p) = X p) (hq : E (X q) = X q)
    (hE : ∀ i, E (X i) = X i ∨ E (X i) = 0) (d d' : StrandData V numRed)
    (f : MvPolynomial σ S) : E (crossOp θ P d d' p q f) = crossOp θ P d d' p q (E f) := by
  by_cases h : d = d'
  · subst h
    cases d <;> simp [map_divDiff hp hq hE]
  · rw [crossOp_of_ne h, crossOp_of_ne h, map_mul, map_crossFactor hp hq, map_rename_swap hp hq hE]

end Operators

/-! ## The operators of words -/

section WordAction

variable {V : Type*} [LinearOrder V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {D : Set (Fin P.numStrands)}
variable {E : MvPolynomial (Fin P.numStrands) S →ₐ[S] MvPolynomial (Fin P.numStrands) S}

/-- The operator of a word that does not cross the strand at `p` is linear over `X p`. -/
lemma wordAction_X_mul (M : KLRWObject P) {p : Fin P.numStrands} {ops : List (StrandGenOp P)}
    (h : CrossingsIn {k | p ≠ adjLeft k ∧ p ≠ adjRight k} ops)
    (f : MvPolynomial (Fin P.numStrands) S) :
    wordAction θ M ops (X p * f) = X p * wordAction θ M ops f := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | dot q =>
      rw [wordAction_cons, LinearMap.comp_apply, ih ((crossingsIn_cons_dot q ops).1 h)]
      cases h' : (strandGenSeqEnd M ops).strandSeq q <;> simp [h', mul_left_comm]
    | idem => simpa using ih ((crossingsIn_cons_idem ops).1 h)
    | cross k =>
      obtain ⟨hk, h⟩ := (crossingsIn_cons_cross k ops).1 h
      rw [wordAction_cons, LinearMap.comp_apply, ih h]
      exact crossOp_mul_of_rename_swap_eq _ _
        (by rw [rename_X, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]) _

/-- The operator of a word with crossings and dots at positions in `D` commutes with an
endomorphism of the polynomial ring that fixes the variables in `D` and kills the others. -/
lemma map_wordAction (hE : ∀ p ∈ D, E (X p) = X p) (hE' : ∀ p ∉ D, E (X p) = 0)
    (M : KLRWObject P) {ops : List (StrandGenOp P)}
    (h : CrossingsIn {k | adjLeft k ∈ D ∧ adjRight k ∈ D} ops)
    (hdot : ∀ p, StrandGenOp.dot p ∈ ops → p ∈ D) (f : MvPolynomial (Fin P.numStrands) S) :
    E (wordAction θ M ops f) = wordAction θ M ops (E f) := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    have hdot' := fun p hp => hdot p (List.mem_cons_of_mem _ hp)
    cases op with
    | dot q =>
      have ih := ih ((crossingsIn_cons_dot q ops).1 h) hdot'
      have hq := hE q (hdot q List.mem_cons_self)
      cases h' : (strandGenSeqEnd M ops).strandSeq q <;> simp [h', ih, hq]
    | idem => simpa using ih ((crossingsIn_cons_idem ops).1 h) hdot'
    | cross k =>
      obtain ⟨hk, h⟩ := (crossingsIn_cons_cross k ops).1 h
      rw [wordAction_cons, LinearMap.comp_apply, LinearMap.comp_apply, ← ih h hdot']
      exact map_crossOp (hE _ hk.1) (hE _ hk.2) (fun i => (em (i ∈ D)).imp (hE i) (hE' i)) _ _ _

/-- An endomorphism of the polynomial ring that kills `X p` kills the values of a word of dots
with a dot at `p`. -/
lemma map_wordAction_map_dot_eq_zero {p : Fin P.numStrands} (hE : E (X p) = 0)
    (M : KLRWObject P) {ds : List (Fin P.numStrands)} (hp : p ∈ ds)
    (f : MvPolynomial (Fin P.numStrands) S) : E (wordAction θ M (ds.map .dot) f) = 0 := by
  induction ds with
  | nil => simp at hp
  | cons q ds ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · cases h : (strandGenSeqEnd M (ds.map .dot)).strandSeq p <;> simp [h, hE]
    · cases h : (strandGenSeqEnd M (ds.map .dot)).strandSeq q <;> simp [h, ih hp]

omit [LinearOrder V] in
/-- A linear endomorphism of the polynomial ring is zero if it is zero on the polynomials that `E`
fixes and linear over the variables outside `D`. -/
lemma linearMap_eq_zero_of_forall_X_mul (hE : ∀ p ∈ D, E (X p) = X p)
    {L : MvPolynomial (Fin P.numStrands) S →ₗ[S] MvPolynomial (Fin P.numStrands) S}
    (hL : ∀ g, E g = g → L g = 0) (hX : ∀ p ∉ D, ∀ g, L (X p * g) = X p * L g) : L = 0 := by
  suffices h : ∀ f g, E g = g → L (f * g) = 0 from
    LinearMap.ext fun f => by simpa using h f 1 (map_one E)
  intro f
  induction f using MvPolynomial.induction_on with
  | C a => exact fun g hg => hL _ (by rw [map_mul, hg, algHom_C]; rfl)
  | add f f' hf hf' => exact fun g hg => by rw [add_mul, map_add, hf g hg, hf' g hg, add_zero]
  | mul_X f p hf =>
    intro g hg
    by_cases hp : p ∈ D
    · rw [mul_assoc]
      exact hf _ (by rw [map_mul, hE p hp, hg])
    · rw [mul_comm f, mul_assoc, hX p hp, hf g hg, mul_zero]

end WordAction

/-! ## Words in normal form -/

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {P : KLRWStructure Γ numRed}
variable {α : Type*} {blk : Fin P.numStrands → α} {D : Set (Fin P.numStrands)}

/-- A dot commutes with a generator that does not cross its strand. -/
lemma wordMorph_cons_dot_cons_comm {S : Type*} [CommRing S] (θ : KLRWParams S Γ)
    (M : KLRWObject P) {p : Fin P.numStrands} {op : StrandGenOp P} (ops : List (StrandGenOp P))
    (h : ∀ k, op = .cross k → p ≠ adjLeft k ∧ p ≠ adjRight k) :
    wordMorph θ M (.dot p :: op :: ops) = wordMorph θ M (op :: .dot p :: ops) := by
  cases op with
  | dot q => simpa using (wordRule_dot_dot_comm θ (strandGenSeqEnd M ops) q p).context []
  | idem =>
    rw [wordMorph_cons_idem, wordMorph_cons, wordMorph_cons_idem, wordMorph_cons θ M _ ops]
    rfl
  | cross k =>
    obtain ⟨hl, hr⟩ := h k rfl
    simpa using (wordRule_cross_dot_far_comm θ hl hr).context (M := M) (post := ops) []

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
  have hmem : x ∈ klrwHom θ Y Z := by
    refine Submodule.span_le.2 ?_ hx
    rintro _ ⟨ops, -, -, rfl, rfl⟩
    exact wordMorph_mem_klrwHom θ Y ops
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
  set ds := (List.finRange P.numStrands).flatMap fun p => List.replicate (i.1 p) p
  have hds : (fun p => ds.count p) = i.1 := funext (count_flatMap_finRange_replicate i.1)
  have hx := conormalMorph_eq_unop_flip (θ := θ) ds hi.2.2.1
  rw [hds] at hx
  by_cases hD : ∀ p ∈ ds, p ∈ D
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨ds, i.2, hds ▸ hi, hK, hD, hx.symm⟩)
  · push Not at hD
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨ds, i.2, hds ▸ hi, hK, hD, hx.symm⟩)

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
  generalize wordMorph (univParams ℤ Γ) Y ops = w at hu ⊢
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ds, b, hb, hbK, hds, rfl⟩ := hx
    exact Submodule.subset_span
      ⟨ds, b, hb, hbK, hds, KLRWAlg.baseChange_wordMorph f _ Y _⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [KLRWAlg.baseChange_smul]; exact Submodule.smul_mem _ _ hx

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
