/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.KLRWCategory
public import KLRW.Straightening.Crossings

/-! # Words in the KLRW algebra

A *word* is a list of local moves `ops : List (StrandGenOp P)` with a starting object `M`. It is
read right to left: the last move of the list is applied first.

## Main definitions

* `wordMorph θ M ops`: the element of the KLRW algebra of the word `ops` started at `M`.
* `wordSum θ M x`: the value of a list `x` of pairs `(coefficient, word)`.

## Main statements

* `mul_eq_zero_of_mem_klrwHom_of_ne`: morphisms that do not fit together multiply to zero.
* `wordMorph_append`: splitting a word is a product in the algebra.
* `wordMorph_mul_wordMorph`, `wordMorph_mul_wordMorph_of_ne`: products of words.
* `wordMorph_cons_idem`: the idempotent generator in a word can be left out.
* `wordSum_mem`: a combination of words that lie in a submodule lies in it.
* `wordSum_map_append_append`: putting every word of a combination in a context.
-/

@[expose] public section

namespace KLRW

/-! ## Morphisms that do not fit together -/

section Morphisms

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

/-- Two morphisms of the KLRW category that do not fit together multiply to zero. -/
lemma mul_eq_zero_of_mem_klrwHom_of_ne {M N N' X : KLRWObject P} {x y : KLRWAlg θ P}
    (hx : x ∈ klrwHom θ N' X) (hy : y ∈ klrwHom θ M N) (h : N' ≠ N) : x * y = 0 := by
  rw [← mul_idemMorph_of_mem x hx, ← idemMorph_mul_of_mem y hy, mul_assoc,
    ← mul_assoc (idemMorph θ N'), completeOrthogonalIdempotents_idemMorph.ortho h, zero_mul,
    mul_zero]

end Morphisms

/-! ## Words and their values -/

section Words

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]
variable (θ : KLRWParams S Γ) (M N : KLRWObject P)

/-- The element of the KLRW algebra given by the word `ops` started at `M`: the product of the
generators of the moves of `ops`, the last move applied first. It is a morphism from `M` to
`strandGenSeqEnd M ops`. -/
def wordMorph (ops : List (StrandGenOp P)) : KLRWAlg θ P :=
  (klrwRel θ P).mk' (strandGenSeq S M ops)

/-- Scalars pass through the quotient map onto the KLRW algebra. -/
lemma klrwRel_mk'_smul (c : S) (x : KLRWFreeAlg S P) :
    (klrwRel θ P).mk' (c • x) = c • (klrwRel θ P).mk' x :=
  rfl

/-- The KLRW congruence is compatible with scalar multiplication. -/
lemma klrwRel_smul {V : Type*} {Γ : SimpleGraph V} {S : Type*} [CommRing S] {numRed : ℕ}
    {P : KLRWStructure Γ numRed} [DecidableEq V] [Fintype V] {θ : KLRWParams S Γ}
    {x y : KLRWFreeAlg S P} (c : S) (h : klrwRel θ P x y) : klrwRel θ P (c • x) (c • y) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact (klrwRel θ P).mul ((klrwRel θ P).refl _) h

/-- The empty word is the idempotent of its object. -/
lemma wordMorph_nil : wordMorph θ M [] = idemMorph θ M :=
  rfl

/-- Splitting a word: `ops₂` is applied first, from `M`, then `ops₁`, from where `ops₂` ends. -/
lemma wordMorph_append (ops₁ ops₂ : List (StrandGenOp P)) :
    wordMorph θ M (ops₁ ++ ops₂) =
      wordMorph θ (strandGenSeqEnd M ops₂) ops₁ * wordMorph θ M ops₂ :=
  strandGenSeq_append M ops₁ ops₂

lemma wordMorph_cons (op : StrandGenOp P) (ops : List (StrandGenOp P)) :
    wordMorph θ M (op :: ops) = wordMorph θ (strandGenSeqEnd M ops) [op] * wordMorph θ M ops :=
  wordMorph_append θ M [op] ops

/-- Splitting a word into three parts. -/
lemma wordMorph_append_append (pre mid post : List (StrandGenOp P)) :
    wordMorph θ M (pre ++ mid ++ post) =
      wordMorph θ (strandGenSeqEnd (strandGenSeqEnd M post) mid) pre *
        wordMorph θ (strandGenSeqEnd M post) mid * wordMorph θ M post := by
  rw [wordMorph_append, wordMorph_append]

/-- A word is a morphism from its start to its end. -/
lemma wordMorph_mem_klrwHom (ops : List (StrandGenOp P)) :
    wordMorph θ M ops ∈ klrwHom θ M (strandGenSeqEnd M ops) :=
  strandGenSeq_mem_klrwHom M ops

@[simp] lemma idemMorph_mul_wordMorph (ops : List (StrandGenOp P)) :
    idemMorph θ (strandGenSeqEnd M ops) * wordMorph θ M ops = wordMorph θ M ops :=
  idemMorph_mul_strandGenSeq M ops

@[simp] lemma wordMorph_mul_idemMorph (ops : List (StrandGenOp P)) :
    wordMorph θ M ops * idemMorph θ M = wordMorph θ M ops :=
  strandGenSeq_mul_idemMorph M ops

/-- The product of two words that fit together is their concatenation. -/
lemma wordMorph_mul_wordMorph {ops₁ ops₂ : List (StrandGenOp P)}
    (h : strandGenSeqEnd M ops₂ = N) :
    wordMorph θ N ops₁ * wordMorph θ M ops₂ = wordMorph θ M (ops₁ ++ ops₂) := by
  rw [wordMorph_append, h]

/-- The product of two words that do not fit together is zero. -/
lemma wordMorph_mul_wordMorph_of_ne {ops₁ ops₂ : List (StrandGenOp P)}
    (h : strandGenSeqEnd M ops₂ ≠ N) : wordMorph θ N ops₁ * wordMorph θ M ops₂ = 0 :=
  mul_eq_zero_of_mem_klrwHom_of_ne (wordMorph_mem_klrwHom θ N ops₁)
    (wordMorph_mem_klrwHom θ M ops₂) h.symm

end Words

/-! ## The idempotent generator in a word -/

section Idempotent

variable {V : Type*} [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable [DecidableEq V] {S : Type*} [CommRing S] {θ : KLRWParams S Γ} (X : KLRWObject P)

/-- The word with one idempotent generator is the idempotent. -/
lemma wordMorph_idem : wordMorph θ X [.idem] = idemMorph θ X := by
  rw [wordMorph, strandGenSeq, strandGenSeq, map_mul]
  exact (isIdempotentElem_idemMorph X).eq

/-- The idempotent generator in a word can be left out. -/
@[simp] lemma wordMorph_cons_idem (ops : List (StrandGenOp P)) :
    wordMorph θ X (.idem :: ops) = wordMorph θ X ops := by
  rw [wordMorph_cons, wordMorph_idem, idemMorph_mul_wordMorph]

end Idempotent

/-! ## Linear combinations of words -/

section WordSums

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]
variable (θ : KLRWParams S Γ) (M : KLRWObject P)

/-- The value of a formal linear combination `x` of words started at `M`: the sum of
`c • wordMorph θ M ops` over the pairs `(c, ops)` of `x`. -/
def wordSum (x : List (S × List (StrandGenOp P))) : KLRWAlg θ P :=
  (x.map fun t => t.1 • wordMorph θ M t.2).sum

@[simp] lemma wordSum_nil : wordSum θ M [] = 0 :=
  rfl

@[simp] lemma wordSum_cons (t : S × List (StrandGenOp P)) (x : List (S × List (StrandGenOp P))) :
    wordSum θ M (t :: x) = t.1 • wordMorph θ M t.2 + wordSum θ M x := by
  simp [wordSum]

@[simp] lemma wordSum_append (x y : List (S × List (StrandGenOp P))) :
    wordSum θ M (x ++ y) = wordSum θ M x + wordSum θ M y := by
  simp [wordSum]

lemma wordSum_singleton (c : S) (ops : List (StrandGenOp P)) :
    wordSum θ M [(c, ops)] = c • wordMorph θ M ops := by
  simp

/-- A combination all of whose words lie in a submodule lies in it. -/
lemma wordSum_mem {N : Submodule S (KLRWAlg θ P)} {x : List (S × List (StrandGenOp P))}
    (h : ∀ t ∈ x, wordMorph θ M t.2 ∈ N) : wordSum θ M x ∈ N :=
  list_sum_mem (List.forall_mem_map.2 fun t ht => N.smul_mem t.1 (h t ht))

/-- A combination indexed by `List.range n` is a sum over `Finset.range n`. -/
lemma wordSum_map_range (n : ℕ) (c : ℕ → S) (f : ℕ → List (StrandGenOp P)) :
    wordSum θ M ((List.range n).map fun a => (c a, f a)) =
      ∑ a ∈ Finset.range n, c a • wordMorph θ M (f a) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

/-- Putting every word of a combination in the context `pre ++ _ ++ post` multiplies the value by
the words `pre` and `post`, provided all the words end at the same object `N'`. -/
lemma wordSum_map_append_append (pre post : List (StrandGenOp P)) {N' : KLRWObject P}
    {x : List (S × List (StrandGenOp P))}
    (h : ∀ t ∈ x, strandGenSeqEnd (strandGenSeqEnd M post) t.2 = N') :
    wordSum θ M (x.map fun t => (t.1, pre ++ t.2 ++ post)) =
      wordMorph θ N' pre * wordSum θ (strandGenSeqEnd M post) x * wordMorph θ M post := by
  induction x with
  | nil => simp
  | cons t x ih =>
      rw [List.map_cons, wordSum_cons, wordSum_cons, ih fun s hs => h s (List.mem_cons_of_mem _ hs),
        wordMorph_append_append, h t List.mem_cons_self]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

end WordSums

end KLRW
