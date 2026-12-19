/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Homotopy

/-! # Raw witnesses of exactness for a family of states

`KLRW/Certificate/Homotopy.lean` checks a contracting homotopy of the complex of morphisms from
one state `Y` into the complex of a certificate. This file checks one witness for a whole family
of states.

Cut the positions into consecutive blocks, of the sizes `blocks`, and fix a state `Y₀`. The
*family* of `Y₀` is the set of states that have, in each block, the same strands as `Y₀` in
some order (`RawFamilyWitness.contains`). For a state `Y` of the family, the morphisms from `Y`
to the object `X_a` of a summand are spanned by the products of a diagram inside the blocks, from
`Y` to a state `Y_σ` of the family, followed by the diagram $ψ_{\bar s}$ of a *shuffle* `σ`
from `Y_σ` to `X_a`: a permutation whose inverse is increasing on each block (`KLRW.shuffleSet`,
`KLRW.klrwHom_le_span_shuffleMorph_mul`). A pair `(a, σ)` of a summand and such a shuffle whose
source `Y_σ` is in the family is a *generator*. A family witness gives, for every generator, an
entry (`RawFamilyEntry`) with

* `image`: the value `H(a, σ)` of the homotopy on the generator, a family of morphisms from
  `Y_σ` into the summands, expanded in the basis $ψ_{\bar w}\, y^{ds}$;
* `boundary`: the differential of the generator, as a list of terms `c · (β ; ψ_{\bar s'})` at
  summands `b`, with `β` a diagram inside the blocks (dots and a crossing word inside the blocks)
  and `(b, s')` a generator (`RawFamilyTerm`).

The homotopy at every state `Y` of the family is then `u ; ψ_{\bar s} ↦ u ; H(a, σ)` for the
diagrams `u` inside the blocks: this is well defined because these products are a basis
(`KLRW.exists_linearMap_of_shuffles`), and it is a contracting homotopy when, for every
generator,

1. `D (ψ_{\bar s} at a) = Σ_j c_j · (β_j ; ψ_{\bar s_j}) at b_j`, and
2. `D (H(a, σ)) + Σ_j c_j · (β_j ; H(b_j, σ_j)) = G (ψ_{\bar s} at a)`.

`checkFamilyWitness` tests these by straightening (`KLRW/Certificate/FamilySoundness.lean`
proves what it means).

## Enumerating the generators

The generators of a summand are not found by listing the states of the family (there are many),
but from the state `X` of the summand: the `i`-th block of the source of a shuffle is a sublist
of `X`, because the inverse of the shuffle is increasing on the block. So the candidates for the
source are the concatenations `B₁ ++ … ++ B_k` of sublists `B_i` of `X` of length `blocks[i]`
that are permutations of the `i`-th block of `Y₀` (`blockCandidates`), and the generators with
the source `st` are the words of `KLRW.Straightening.basisWords X st` whose permutation is a
shuffle (`isShuffleWordRaw`). With a repeated colour the same candidate comes from several
sublists; `generators` takes it once.

## Main definitions

* `KLRW.Certificate.blockOf blocks p`: the block of the position `p`.
* `KLRW.Certificate.RawFamilyWitness`: the data, with `RawFamilyTerm` and `RawFamilyEntry`.
* `KLRW.Certificate.RawFamilyWitness.contains`: the states of the family.
* `KLRW.Certificate.RawFamilyWitness.generators`: the words of the generators of a summand.
* `KLRW.Certificate.checkFamilyWitness`: the check.
* `KLRW.Certificate.checkFamilyWitnessByState`: the same check
  (`KLRW.Certificate.checkFamilyWitnessByState_eq`), evaluated so that the entries whose generators
  have the same source state share one table of straightened words. This is the one that the
  commands evaluate, on one core.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {S V : Type*} {numRed : ℕ}

/-! ## Blocks of positions -/

/-- The block of the position `p`, for consecutive blocks of the sizes `blocks`: the positions
`0, …, blocks[0] - 1` are in the block `0`, the next `blocks[1]` positions in the block `1`, and
so on. Positions after all blocks are in the block `blocks.length`. -/
def blockOf : List ℕ → ℕ → ℕ
  | [], _ => 0
  | b :: bs, p => if p < b then 0 else blockOf bs (p - b) + 1

/-- Whether every crossing of the raw word `w` crosses two positions of the same block, among the
first `n` positions. -/
def isBlockWordRaw (blocks : List ℕ) (n : ℕ) (w : List ℕ) : Bool :=
  w.all fun k => k + 1 < n && blockOf blocks k == blockOf blocks (k + 1)

/-- The inverse of the permutation of the crossing word `v` (head applied last) of `n` strands,
as the list of its values: its entry `p` is the position in the target from which the strand at
the position `p` of the source comes. -/
def invPermList (n : ℕ) (v : List ℕ) : List ℕ :=
  v.foldr swapAdj (List.range n)

/-- Whether the permutation of the crossing word `v` of `n` strands is a shuffle: whether its
inverse is increasing on each block, tested on neighbouring positions. -/
def isShuffleWordRaw (blocks : List ℕ) (n : ℕ) (v : List ℕ) : Bool :=
  (List.range (n - 1)).all fun k =>
    blockOf blocks k != blockOf blocks (k + 1) ||
      decide ((invPermList n v).getD k 0 < (invPermList n v).getD (k + 1) 0)

section Lists

variable {α : Type*} [DecidableEq α]

/-- Whether the lists `l` and `l'` have, in each of the consecutive blocks of the sizes
`blocks`, the same entries in some order. -/
def blocksPerm : List ℕ → List α → List α → Bool
  | [], _, _ => true
  | b :: bs, l, l' => (l.take b).isPerm (l'.take b) && blocksPerm bs (l.drop b) (l'.drop b)

/-- The candidates for the source state of a shuffle into the state `X`: the concatenations
`B₁ ++ … ++ B_k` of sublists `B_i` of `X` of length `blocks[i]` that have the same entries as the
`i`-th block of `l`, in some order. -/
def blockCandidates (X : List α) : List ℕ → List α → List (List α)
  | [], _ => [[]]
  | b :: bs, l => ((X.sublistsLen b).filter fun B => B.isPerm (l.take b)).flatMap fun B =>
      (blockCandidates X bs (l.drop b)).map (B ++ ·)

end Lists

/-! ## The data -/

variable (S) in
/-- A term `coeff · (β ; ψ_{\bar s})` of the boundary of a generator, at the summand `tgt`: the
diagram `β` inside the blocks has the dots `dots` at the source state of the generator, followed
by the reversed crossings of the word `block`, all inside blocks; then come the reversed
crossings of the normal word `shuffle` of a shuffle into the state of the summand `tgt`. -/
structure RawFamilyTerm where
  /-- The index of the summand. -/
  tgt : ℕ
  /-- The coefficient. -/
  coeff : S
  /-- The positions of the dots, at the source state of the generator. -/
  dots : List ℕ
  /-- A crossing word inside the blocks, not necessarily normal. -/
  block : List ℕ
  /-- The normal word of a shuffle into the state of the summand `tgt`. -/
  shuffle : List ℕ

/-- The entry of a family witness for the generator `(src, word)`: the summand `src` and the
normal word `word` of a shuffle from a state of the family into the state of `src`. The
parameters `V` and `numRed` of the states are not used by the fields. -/
structure RawFamilyEntry (S V : Type*) (numRed : ℕ) where
  /-- The index of the summand. -/
  src : ℕ
  /-- The normal word of the shuffle, from the state of the summand `src`. -/
  word : List ℕ
  /-- The expansion in the basis of the value of the homotopy on the generator, from its
  source. -/
  image : List (RawBoundaryTerm S)
  /-- The differential of the generator. -/
  boundary : List (RawFamilyTerm S)

variable (S V numRed) in
/-- A witness of exactness for the family of states that have, in each of the consecutive blocks
of the sizes `blocks`, the same strands as `state`: one entry for each generator. -/
structure RawFamilyWitness where
  /-- The sizes of the consecutive blocks. -/
  blocks : List ℕ
  /-- One state of the family. -/
  state : List (StrandData V numRed)
  /-- The entries, one for each generator. -/
  entries : List (RawFamilyEntry S V numRed)

namespace RawFamilyWitness

variable [DecidableEq V] (fam : RawFamilyWitness S V numRed)

/-- Whether the state `st` is in the family: it has, in each block, the same strands as the
state of the family, in some order. -/
def contains (st : List (StrandData V numRed)) : Bool :=
  st.length == fam.state.length && blocksPerm fam.blocks st fam.state

/-- The words of the generators at a summand with the state `X`: the normal words of shuffles
from a state of the family to `X` that never cross two red strands. Every candidate for the
source is taken once (`dedup`): when a colour is repeated, different sublists of `X` are the
same state. -/
def generators (X : List (StrandData V numRed)) : List (List ℕ) :=
  (blockCandidates X fam.blocks fam.state).dedup.flatMap fun st =>
    (basisWords X st).filter (isShuffleWordRaw fam.blocks X.length)

/-- The entry of the generator with the word `v` at the summand `a`, if there is one. -/
def entry? (a : ℕ) (v : List ℕ) : Option (RawFamilyEntry S V numRed) :=
  fam.entries.find? fun e => e.src = a && e.word = v

/-- The expansion of the value of the homotopy on the generator with the word `v` at the summand
`a`. -/
def imageTerms (a : ℕ) (v : List ℕ) : List (RawBoundaryTerm S) :=
  ((fam.entry? a v).map (·.image)).getD []

end RawFamilyWitness

/-! ## The check -/

section Check

variable [CommRing S] [DecidableEq V]

/-- Whether `v` is the word of a generator at a summand with the state `X`, with the source
`st`: a normal word from `X` to `st` that never crosses two red strands, of a shuffle. -/
def isGeneratorRaw (blocks : List ℕ) (X st : List (StrandData V numRed)) (v : List ℕ) : Bool :=
  isBasisWord X st v && isShuffleWordRaw blocks X.length v

/-- The diagram `β` inside the blocks of a boundary term, from the state `st`: the dots, then the
reversed crossings of the block word. -/
def RawFamilyTerm.blockWord (st : List (StrandData V numRed)) (t : RawFamilyTerm S) :
    RawWord V numRed :=
  conormalWord st t.dots t.block

/-- The state at which the diagram inside the blocks of a boundary term from `st` ends, the
source of its generator. -/
def RawFamilyTerm.midState (st : List (StrandData V numRed)) (t : RawFamilyTerm S) :
    List (StrandData V numRed) :=
  endState st (t.block.reverse.map .cross)

/-- The raw family of the boundary `bd` of a generator with the source `st`: the term `t` is
`t.coeff · conormalWord st t.dots (t.block ++ t.shuffle)` at the summand `t.tgt`. -/
def familyBoundaryVec (st : List (StrandData V numRed)) (bd : List (RawFamilyTerm S)) :
    RawVec S V numRed :=
  bd.map fun t => (t.tgt, [(t.coeff, conormalWord st t.dots (t.block ++ t.shuffle))])

/-- The raw family `c · (β ; H(b, s))` of a boundary term `t = c · (β ; ψ_{\bar s})` at `b`, from
the state `st`: the image of the generator `(b, s)`, composed after the diagram `β` inside the
blocks. -/
def RawFamilyWitness.termImage (fam : RawFamilyWitness S V numRed)
    (st : List (StrandData V numRed)) (t : RawFamilyTerm S) : RawVec S V numRed :=
  RawVec.precomp [(t.coeff, t.blockWord st)]
    (boundaryVec (t.midState st) (fam.imageTerms t.tgt t.shuffle))

/-- The check of a term of a boundary from the state `st`: its summand exists, its dots are at
black positions of `st`, its block word only crosses strands inside blocks, and its shuffle word
is a generator at its summand, with the source where the block word ends. -/
def checkFamilyTerm (cert : RawCertificate S V numRed) (blocks : List ℕ)
    (st : List (StrandData V numRed)) (t : RawFamilyTerm S) : Bool :=
  match cert.summands[t.tgt]? with
  | some s =>
    (t.dots.all fun p => p < st.length && !isRedAt st p) &&
      isBlockWordRaw blocks st.length t.block &&
      isGeneratorRaw blocks s.state (t.midState st) t.shuffle
  | none => false

variable [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [DecidableEq S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- The check of the entry `e` of a generator at a summand with the state `X`, with the source
`st` (the state that the word of `e` makes from `X`): the image is a family from `st`, every
boundary term passes `checkFamilyTerm`, the differential of the generator is its boundary, and
`D (image) + Σ_j c_j · (β_j ; H(b_j, s_j))` is the generator composed with the idempotent of its
summand. -/
def checkFamilyEntry (cert : RawCertificate S V numRed) (fam : RawFamilyWitness S V numRed)
    (X : List (StrandData V numRed)) (e : RawFamilyEntry S V numRed) : Bool :=
  let st := endState X (e.word.map .cross)
  let gen : RawVec S V numRed := [(e.src, [(1, conormalWord st [] e.word)])]
  RawVec.isFrom cert st (boundaryVec st e.image) &&
    e.boundary.all (checkFamilyTerm cert fam.blocks st) &&
    RawVec.isZero θ P ((RawVec.applyD cert gen).sub (familyBoundaryVec st e.boundary)) &&
    RawVec.isZero θ P ((RawVec.applyD cert (boundaryVec st e.image) ++
      e.boundary.flatMap (fam.termImage st)).sub (RawVec.applyIdem cert gen))

/-- **The check of a family witness.** The state of the family is valid, the sizes of the blocks
add up to its length, and for every summand `a` and every generator at `a` there is an entry
that passes `checkFamilyEntry`. This is the specification, for which soundness is proved; the
commands evaluate `checkFamilyWitnessByState`, which has the same value. -/
def checkFamilyWitness (cert : RawCertificate S V numRed) (fam : RawFamilyWitness S V numRed) :
    Bool :=
  RawState.isValid P fam.state && fam.blocks.sum == fam.state.length &&
    (List.range cert.summands.length).all fun a =>
      match cert.summands[a]? with
      | some s => (fam.generators s.state).all fun v =>
          match fam.entry? a v with
          | some e => checkFamilyEntry θ P cert fam s.state e
          | none => false
      | none => false

/-! ## The check, by source state

The equations of two entries whose generators have the same source state are made of words from
that state, and these share most of their sub-words. `checkFamilyWitnessByState` is the same
test as `checkFamilyWitness`, evaluated so that such entries share one table of straightened
words. -/

omit [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
/-- The part of the check of an entry that straightens nothing: the image is a family from the
source state `st` of the generator, and every boundary term passes `checkFamilyTerm`. -/
def checkFamilyEntryShape (cert : RawCertificate S V numRed) (fam : RawFamilyWitness S V numRed)
    (X : List (StrandData V numRed)) (e : RawFamilyEntry S V numRed) : Bool :=
  let st := endState X (e.word.map .cross)
  RawVec.isFrom cert st (boundaryVec st e.image) &&
    e.boundary.all (checkFamilyTerm cert fam.blocks st)

omit [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
/-- The equations of an entry: the raw elements, with words from the source state of the
generator, that the check of the entry straightens to zero. They are the components of
`D (generator) - boundary` and of `D (image) + Σ_j c_j · (β_j ; H(b_j, s_j)) - generator ; idem`. -/
def familyEntryEquations (cert : RawCertificate S V numRed) (fam : RawFamilyWitness S V numRed)
    (X : List (StrandData V numRed)) (e : RawFamilyEntry S V numRed) : List (RawElt S V numRed) :=
  let st := endState X (e.word.map .cross)
  let gen : RawVec S V numRed := [(e.src, [(1, conormalWord st [] e.word)])]
  ((RawVec.applyD cert gen).sub (familyBoundaryVec st e.boundary)).components ++
    ((RawVec.applyD cert (boundaryVec st e.image) ++
      e.boundary.flatMap (fam.termImage st)).sub (RawVec.applyIdem cert gen)).components

omit [Fintype V] in
/-- The check of an entry is its shape and its equations. -/
lemma checkFamilyEntry_eq (cert : RawCertificate S V numRed) (fam : RawFamilyWitness S V numRed)
    (X : List (StrandData V numRed)) (e : RawFamilyEntry S V numRed) :
    checkFamilyEntry θ P cert fam X e = (checkFamilyEntryShape cert fam X e &&
      (familyEntryEquations cert fam X e).all fun x => (normalizeStepwise θ P x).isZero) := by
  simp only [checkFamilyEntry, checkFamilyEntryShape, familyEntryEquations,
    RawVec.isZero_eq_all_components, List.all_append, Bool.and_assoc]

omit [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] [CommRing S] in
/-- The entries of the generators at the summand `a`, each with the source state of its
generator and the state of the summand; `none` for a generator without an entry, and if there
is no summand `a`. -/
def RawFamilyWitness.entriesAt (fam : RawFamilyWitness S V numRed)
    (cert : RawCertificate S V numRed) (a : ℕ) : List (Option
      (List (StrandData V numRed) × List (StrandData V numRed) × RawFamilyEntry S V numRed)) :=
  match cert.summands[a]? with
  | some s => (fam.generators s.state).map fun v =>
      (fam.entry? a v).map fun e => (endState s.state (e.word.map .cross), s.state, e)
  | none => [none]

/-- **The check of a family witness, by source state.** The same test as `checkFamilyWitness`
(`checkFamilyWitnessByState_eq`), in another order. First the entries of all generators are
looked up and their shapes are checked. Then the equations of the entries are straightened: the
entries with the same source state one after the other, with one table of straightened words
(`allZeroStepwiseBatches`), and the source states one after the other too. The source states
are not parallel tasks (`allAsync`): the tasks would share the witness, and at 10 strands the
check then took three times the CPU time (`KLRW/Certificate/Parallel.lean`). The families of a
large case are checked side by side instead, each in a Lean module of its own. -/
def checkFamilyWitnessByState (cert : RawCertificate S V numRed)
    (fam : RawFamilyWitness S V numRed) : Bool :=
  RawState.isValid P fam.state && fam.blocks.sum == fam.state.length &&
    let jobs := (List.range cert.summands.length).flatMap (fam.entriesAt cert)
    let js := jobs.reduceOption
    jobs.all (·.isSome) && js.all (fun j => checkFamilyEntryShape cert fam j.2.1 j.2.2) &&
      (js.map (·.1)).dedup.all fun st =>
        allZeroStepwiseBatches θ P st (fun j => familyEntryEquations cert fam j.2.1 j.2.2)
          (js.filter fun j => j.1 = st)

/-- A test of a list of options that fails on `none`: all are `some`, and the values pass. -/
lemma _root_.List.all_any_eq_all_isSome_and {β : Type*} (q : β → Bool) (l : List (Option β)) :
    (l.all fun o => o.any q) = (l.all (·.isSome) && l.reduceOption.all q) := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    cases o <;>
      simp [List.reduceOption_cons_of_some, List.reduceOption_cons_of_none, ih,
        Bool.and_left_comm]

/-- Two tests of all elements of a list are one test of both. -/
lemma _root_.List.all_and_all {α : Type*} (p q : α → Bool) (l : List α) :
    (l.all p && l.all q) = l.all fun a => p a && q a := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [← ih, Bool.and_assoc, Bool.and_left_comm]

/-- A test of all elements of a list can be made group by group, for the groups of the elements
with the same key. -/
lemma _root_.List.all_dedup_map_filter {α κ : Type*} [DecidableEq κ] (key : α → κ)
    (p : α → Bool) (l : List α) :
    ((l.map key).dedup.all fun k => (l.filter fun x => key x = k).all p) = l.all p := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_dedup, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h x hx => h _ ⟨x, hx, rfl⟩ x ⟨hx, rfl⟩, fun h _ _ x hx => h x hx.1⟩

/-- The check of a family witness in terms of the entries of the generators at the summands:
every generator has an entry, and the entry passes `checkFamilyEntry`. -/
lemma checkFamilyWitness_eq_all_entriesAt (cert : RawCertificate S V numRed)
    (fam : RawFamilyWitness S V numRed) :
    checkFamilyWitness θ P cert fam =
      (RawState.isValid P fam.state && fam.blocks.sum == fam.state.length &&
        ((List.range cert.summands.length).flatMap (fam.entriesAt cert)).all fun o =>
          o.any fun j => checkFamilyEntry θ P cert fam j.2.1 j.2.2) := by
  rw [checkFamilyWitness, List.all_flatMap]
  refine congrArg _ (List.all_congr rfl fun a => ?_)
  rw [RawFamilyWitness.entriesAt]
  cases cert.summands[a]? with
  | none => rfl
  | some s =>
    rw [List.all_map]
    refine List.all_congr rfl fun v => ?_
    rw [Function.comp_apply]
    cases fam.entry? a v <;> rfl

/-- **The check by source state is the check.** -/
theorem checkFamilyWitnessByState_eq (cert : RawCertificate S V numRed)
    (fam : RawFamilyWitness S V numRed) :
    checkFamilyWitnessByState θ P cert fam = checkFamilyWitness θ P cert fam := by
  rw [checkFamilyWitness_eq_all_entriesAt, List.all_any_eq_all_isSome_and,
    checkFamilyWitnessByState]
  simp only [allZeroStepwiseBatches_eq_all, checkFamilyEntry_eq]
  rw [List.all_dedup_map_filter Prod.fst, ← List.all_and_all]
  exact congrArg _ (Bool.and_assoc _ _ _)

end Check

end KLRW.Certificate
