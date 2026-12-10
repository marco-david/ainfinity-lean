/-
Copyright (c) 2026 Lillian Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lillian Liu, Marco David, Hallvard Hareide
-/
module
public import Mathlib
public import KLRW.RootLattice

/-! # KLRW structures and objects 
Need to do: Add summary about file -/

@[expose] public section

namespace KLRW

/-- The two colors a strand can have. The constructors are in the same order as those of
`StrandData`. -/
inductive StrandColor where
  /-- A black strand. -/
  | black
  /-- A red strand. -/
  | red
  deriving DecidableEq, Repr

/-- There are two strand colors. (Written out by hand: on Lean 4.35, `deriving Fintype` fails
outside Mathlib.) -/
instance : Fintype StrandColor where
  elems := {.black, .red}
  complete := by intro x; cases x <;> simp

variable {V : Type*}

/-- The data of a KLRW algebra over the Dynkin diagram `Γ` with `numRed` red strands: the content
`ν ∈ Q⁺` of the black strands and the labels of the red strands, from left to right.

In practice `Γ` is a Dynkin diagram of finite type, hence a tree; the definitions do not need
this, and the theorems that do assume it. -/
structure KLRWStructure (Γ : SimpleGraph V) (numRed : ℕ) where
  /-- `ν ∈ Q⁺`: the sum of the simple roots labeling the black strands. -/
  blackStrands : RootSpan Γ ℕ
  /-- The labels of the red strands, from left to right. -/
  redStrands : Fin numRed → DominantWeight Γ

variable (V) in
/-- A strand: a black strand labeled `i : V`, standing for the simple root `αᵢ`, or the `m`-th
red strand, whose label is `P.redStrands m`. -/
inductive StrandData (n : ℕ) where
  /-- A black strand labeled by the simple root `αᵢ`. -/
  | black (i : V)
  /-- The `m`-th red strand from the left. -/
  | red (m : Fin n)
  deriving DecidableEq, Repr

/-- The color of a strand. -/
def StrandData.color {n : ℕ} : StrandData V n → StrandColor
  | .black _ => .black
  | .red _ => .red

@[simp] lemma StrandData.color_black {n : ℕ} (i : V) :
    (StrandData.black i : StrandData V n).color = .black := rfl

@[simp] lemma StrandData.color_red {n : ℕ} (m : Fin n) :
    (StrandData.red m : StrandData V n).color = .red := rfl

/-- The label of a black strand, and `none` for a red strand. -/
def StrandData.blackLabel? {n : ℕ} : StrandData V n → Option V
  | .black i => some i
  | .red _ => none

/-- The index of a strand known to be red. -/
def StrandData.redIndex {n : ℕ} : (d : StrandData V n) → d.color = .red → Fin n
  | .red m, _ => m
  | .black _, h => absurd h (by simp)

lemma StrandData.eq_red_redIndex {n : ℕ} :
    ∀ (d : StrandData V n) (h : d.color = .red), d = .red (d.redIndex h)
  | .red _, _ => rfl
  | .black _, h => absurd h (by simp)

/-- `StrandData V n` is in bijection with `V ⊕ Fin n`. -/
instance [Fintype V] {n : ℕ} : Fintype (StrandData V n) :=
  Fintype.ofEquiv (V ⊕ Fin n)
    { toFun := Sum.elim StrandData.black StrandData.red
      invFun := fun
        | .black i => .inl i
        | .red m => .inr m
      left_inv := by rintro (i | m) <;> rfl
      right_inv := by rintro (i | m) <;> rfl }

/-! ### Content -/

variable [DecidableEq V]

/-- The contribution of a strand to the content: `αᵢ` for a black strand labeled `i`; a red
strand has no black content. -/
def StrandData.content (Γ : SimpleGraph V) {n : ℕ} : StrandData V n → RootSpan Γ ℕ
  | .black i => simpleRoot Γ i
  | .red _ => 0

@[simp] lemma StrandData.content_black (Γ : SimpleGraph V) {n : ℕ} (i : V) :
    (StrandData.black i : StrandData V n).content Γ = simpleRoot Γ i := rfl

@[simp] lemma StrandData.content_red (Γ : SimpleGraph V) {n : ℕ} (m : Fin n) :
    (StrandData.red m : StrandData V n).content Γ = 0 := rfl

/-- The content of `s`: the sum of the simple roots labeling its black strands. -/
def content (Γ : SimpleGraph V) {n m : ℕ} (s : Fin m → StrandData V n) : RootSpan Γ ℕ :=
  ∑ p, (s p).content Γ

/-- Rearranging the strands does not change the content. -/
lemma content_comp_perm (Γ : SimpleGraph V) {n m : ℕ} (s : Fin m → StrandData V n)
    (e : Equiv.Perm (Fin m)) : content Γ (s ∘ e) = content Γ s := by
  simp only [content, Function.comp_apply]
  exact Equiv.sum_comp e (fun p => (s p).content Γ)

variable [Fintype V]

/-- The height of the content of `s` is its number of black strands. -/
lemma height_content (Γ : SimpleGraph V) {n m : ℕ} (s : Fin m → StrandData V n) :
    BasisSpan.height (content Γ s) =
      (Finset.univ.filter fun p => (s p).color = .black).card := by
  rw [content, BasisSpan.height_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases s p <;> simp

variable {Γ : SimpleGraph V} {numRed : ℕ} {P : KLRWStructure Γ numRed}

variable (P) in
/-- The weight `Σₘ λₘ - ν` of `P`, the `μ` of the notation `T^λ_μ`. -/
def KLRWStructure.weight [DecidableRel Γ.Adj] : WeightSpan Γ ℤ :=
  weightOf P.redStrands P.blackStrands

/-! ### Objects -/

variable (P) in
/-- The number of strands of every object of `P`: the height of `P.blackStrands` plus `numRed`. -/
abbrev KLRWStructure.numStrands : ℕ :=
  BasisSpan.height P.blackStrands + numRed

variable (P) in
/-- An object of the KLRW category: a sequence of strands with content `P.blackStrands`, in which
the red strands appear in increasing order. -/
@[ext]
structure KLRWObject where
  /-- The strand at each position, from left to right. -/
  strandSeq : Fin P.numStrands → StrandData V numRed
  /-- The simple roots labeling the black strands add up to `P.blackStrands`. -/
  content_eq : content Γ strandSeq = P.blackStrands
  /-- If red strand `m` is left of red strand `m'`, then `m < m'`. -/
  red_ordered : ∀ ⦃p q : Fin P.numStrands⦄ ⦃m m' : Fin numRed⦄,
    strandSeq p = .red m → strandSeq q = .red m' → p < q → m < m'

/-- There are finitely many KLRW objects. -/
noncomputable instance : Fintype (KLRWObject P) :=
  Fintype.ofInjective KLRWObject.strandSeq fun _ _ => KLRWObject.ext

/-! ### Every red strand appears

The content fixes the number of black strands, so an object has `numRed` red strands; by
`red_ordered` they carry distinct indices, so every index appears. -/

/-- An object has exactly `numRed` red strands. -/
lemma KLRWObject.card_red (M : KLRWObject P) :
    (Finset.univ.filter fun p => (M.strandSeq p).color = .red).card = numRed := by
  have htot : (Finset.univ.filter fun p => (M.strandSeq p).color = .red).card +
      (Finset.univ.filter fun p => ¬ (M.strandSeq p).color = .red).card =
        (Finset.univ : Finset (Fin P.numStrands)).card :=
    Finset.card_filter_add_card_filter_not ..
  have hblack : (Finset.univ.filter fun p => ¬ (M.strandSeq p).color = .red) =
      Finset.univ.filter fun p => (M.strandSeq p).color = .black :=
    Finset.filter_congr fun p _ => by cases M.strandSeq p <;> simp
  rw [hblack, Finset.card_univ, Fintype.card_fin] at htot
  have hb := height_content Γ M.strandSeq
  rw [M.content_eq] at hb
  have hn : P.numStrands = BasisSpan.height P.blackStrands + numRed := rfl
  omega

/-- Every red strand appears in an object. -/
lemma KLRWObject.red_mem (M : KLRWObject P) (m : Fin numRed) : ∃ p, M.strandSeq p = .red m := by
  let g : {p // (M.strandSeq p).color = .red} → Fin numRed := fun p =>
    (M.strandSeq p).redIndex p.2
  have hg : Function.Injective g := by
    intro p q hpq
    have hp := StrandData.eq_red_redIndex _ p.2
    have hq := StrandData.eq_red_redIndex _ q.2
    rw [show (M.strandSeq q).redIndex q.2 = (M.strandSeq p).redIndex p.2 from hpq.symm] at hq
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact absurd (M.red_ordered hp hq h) (lt_irrefl _)
    · exact Subtype.ext h
    · exact absurd (M.red_ordered hq hp h) (lt_irrefl _)
  have hcard : Fintype.card {p // (M.strandSeq p).color = .red} = Fintype.card (Fin numRed) := by
    rw [Fintype.card_subtype, Fintype.card_fin, M.card_red]
  obtain ⟨p, hp⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, hcard⟩).2 m
  exact ⟨p.1, (StrandData.eq_red_redIndex _ p.2).trans (congrArg StrandData.red hp)⟩

/-! ### Stendhal triples

For a KLRW structure `P` the red labels are fixed, so an object is the same as Webster's
Stendhal triple `(𝐢, κ)`: the sequence `𝐢` of black labels and the function `κ` counting the
black strands left of each red strand. -/

namespace KLRWObject

/-- The labels of the black strands of `M`, from left to right. -/
def blackLabels (M : KLRWObject P) : List V :=
  (List.ofFn M.strandSeq).filterMap StrandData.blackLabel?

/-- `M.kappa m` is the number of black strands left of the red strand `m`. -/
def kappa (M : KLRWObject P) (m : Fin numRed) : ℕ :=
  (Finset.univ.filter fun p =>
    (M.strandSeq p).color = .black ∧ ∀ q, M.strandSeq q = .red m → p < q).card

end KLRWObject

variable (P) in
/-- A Stendhal triple with red labels `P.redStrands`: the labels of the black strands and the
weakly increasing function `κ`. -/
structure StendhalTriple where
  /-- The labels of the black strands, from left to right. -/
  labels : Fin (BasisSpan.height P.blackStrands) → V
  /-- The number of black strands left of each red strand. -/
  kappa : Fin numRed → ℕ
  /-- A red strand further right has at least as many black strands to its left. -/
  kappa_mono : Monotone kappa
  /-- No red strand has more black strands to its left than there are black strands. -/
  kappa_le : ∀ m, kappa m ≤ BasisSpan.height P.blackStrands
  /-- The simple roots of the black labels add up to `P.blackStrands`. -/
  labels_sum : ∑ b, (simpleRoot Γ (labels b) : RootSpan Γ ℕ) = P.blackStrands

/-- The object with Stendhal triple `T`: red strand `m` is at position `κ m + m`.
TODO: the definition and the proofs. -/
noncomputable def KLRWObject.ofStendhal (T : StendhalTriple P) : KLRWObject P where
  strandSeq := by sorry
  content_eq := by sorry
  red_ordered := by sorry

end KLRW
