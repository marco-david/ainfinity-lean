/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Chunks
public import KLRW.Certificate.Cone

/-! # Checking a cone of cubes in chunks

Let `Ys` be a list of named states. This file proves the two facts `RawCertificate.check` and
`checkCone` for a certificate whose components are given in chunks
(`KLRW/Certificate/Chunks.lean`), from tests that load only a few chunks each. So a cone of cubes
that is too large for one process can still give a projective resolution
(`KLRW.Certificate.coneCertificateResolution`).

## The chunks

Fix a label `deg a` for every summand `a`, for instance its homological degree, or the number of
a range of indices. The keys of the chunks are pairs `ℕ × (ℕ ⊕ ℕ)`:

* `(k, .inl h)` is the chunk of the components inside the block of the `k`-th named state, from its
  summands with the label `h`;
* `(k, .inr h)` is the chunk of the components from summands of the block `k` with the label `h` to
  other blocks.

So the components that start at a summand are in two chunks, which depend on its block and its
label only, and a test of some rows loads the chunks of these rows and of the summands that they
reach.

## The parts

The work is described by a list of parts (`ConePart`). A part says which chunks are loaded, and
which tests run with them: the tests of single chunks, the leading maps of the cubes of some blocks,
the components of the complex of standard modules that start at some blocks, and the rows of
`d ≫ d = 0` in a range with given labels. `checkConePart` runs these tests, and loads each chunk
once. `checkConeSummands` tests everything that needs no component, and that the parts cover all
work. How the work is divided does not matter for the theorems.

## Main definitions

* `coneSrcKeys`, `conePairKeys`: the places where the components live.
* `coneChunks`: the function from the keys to the chunks that is given by a table for each block.
* `checkConeMapsAt`, `checkConeMovesAt`: the tests of `checkConeMaps` and `checkConeMoves` for one
  block, on a part of the certificate: the chunks inside the block, or one chunk.
* `ConePart`, `checkConePart`, `checkConeSummands`: see above.
* `summandDegrees`, `degreeFrom`: the homological degrees as labels of the summands.

## Main statements

* `checkConePart_congr`, `checkConePart_of_load`: `checkConePart` depends only on the chunks that
  the part loads.
* `check_ofChunks_of_checkConePart`, `checkCone_ofChunks_of_checkConePart`: if all parts and the
  summands pass their tests, the certificate passes `RawCertificate.check` and `checkCone`.

## Implementation notes

The number of the block of a summand (`coneBlock`) is needed for every component several times, and
computing the sizes of the blocks from the states takes most of this time. So the tests of parts
compute the sizes once (`coneSizes`) and find blocks with `blockOfSizes`. Compiled code also runs
`checkCubeMaps` and `checkConeOrder` with tables (`checkCubeMaps_eq_checkCubeMapsImpl` and
`checkConeOrder_eq_checkConeOrderImpl`, `csimp` lemmas).
-/

@[expose] public section

namespace KLRW.Certificate

open KLRWObject KLRW.Straightening

variable {S V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}

/-! ## The blocks from their sizes -/

section Blocks

variable {P : KLRWStructure Γ 2}

/-- The numbers of summands of the blocks of the named states. -/
def coneSizes (Ys : List (KLRWObject P)) : List ℕ :=
  Ys.map fun Y => 2 ^ Y.blackCrossings.card

/-- The number of the block that contains the index `i`, for consecutive blocks of the given sizes.
For the sizes `coneSizes Ys` this is `coneBlock Ys i` (`blockOfSizes_coneSizes`). -/
def blockOfSizes : List ℕ → ℕ → ℕ
  | [], _ => 0
  | m :: ms, i => if i < m then 0 else blockOfSizes ms (i - m) + 1

/-- The block of a summand, from the sizes of the blocks. -/
lemma blockOfSizes_coneSizes (Ys : List (KLRWObject P)) :
    blockOfSizes (coneSizes Ys) = coneBlock Ys := by
  funext i
  induction Ys generalizing i with
  | nil => rfl
  | cons Y Ys ih => exact ite_congr rfl (fun _ => rfl) fun _ => congrArg (· + 1) (ih _)

/-- The first summand of a block lies in this block. -/
lemma coneBlock_coneOffset {Ys : List (KLRWObject P)} {k : ℕ} (hk : k < Ys.length) :
    coneBlock Ys (coneOffset Ys k) = k :=
  coneBlock_eq hk le_rfl (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))

end Blocks

/-! ## The places of the components -/

/-- The keys of the chunks that may contain components with source `a`, for the blocks `block` and
the labels `deg` of the summands. -/
def coneSrcKeys (block deg : ℕ → ℕ) (a : ℕ) : List (ℕ × (ℕ ⊕ ℕ)) :=
  [(block a, .inl (deg a)), (block a, .inr (deg a))]

/-- The keys of the chunks that may contain components from `a` to `b`, for the blocks `block` and
the labels `deg` of the summands: there is one, and it depends on whether `a` and `b` lie in the
same block. -/
def conePairKeys (block deg : ℕ → ℕ) (a b : ℕ) : List (ℕ × (ℕ ⊕ ℕ)) :=
  if block a = block b then [(block a, .inl (deg a))] else [(block a, .inr (deg a))]

/-- The chunks of a cone from tables of functions (`chunkOf`), one table for every block. The keys
of the table with the number `k` should be pairs `(k, _)`: the chunk of a key is looked up in the
table of its block only, so that a proof by `rfl` finds it in a few steps. -/
def coneChunks {α : Type*} (tables : List (List ((ℕ × (ℕ ⊕ ℕ)) × (Unit → List α))))
    (key : ℕ × (ℕ ⊕ ℕ)) : List α :=
  chunkOf (tables.getD key.1 []) key

/-! ## Faster forms of two tests -/

section Impl

/-- The check of `checkCubeMaps`, as compiled code runs it (`checkCubeMaps_eq_checkCubeMapsImpl`):
the entries of the differential are read from the table `RawCertificate.outgoingTable`. -/
@[nospecialize]
def checkCubeMapsImpl {S V : Type*} [DecidableEq V] {numRed : ℕ} [Fintype V] {Γ : SimpleGraph V}
    [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] (θ : KLRWParams S Γ)
    (P : KLRWStructure Γ numRed) (cert : RawCertificate S V numRed) (lo : ℕ) (Y : KLRWObject P)
    (B : Finset (Fin (P.numStrands - 1))) : Bool :=
  let table := cert.outgoingTable
  checkCubeMapsWith θ P
    (fun a b => ((cert.outgoingFrom table a).filter fun x => x.tgt = b).flatMap (·.elt)) lo Y B

/-- In compiled code, `checkCubeMaps` reads the entries of the differential from a table. -/
@[csimp]
theorem checkCubeMaps_eq_checkCubeMapsImpl : @checkCubeMaps = @checkCubeMapsImpl := by
  funext S V _ numRed _ Γ _ _ _ θ P cert lo Y B
  simp only [checkCubeMapsImpl, RawCertificate.outgoingFrom_outgoingTable]
  exact (checkCubeMapsWith_dElt θ P cert lo Y B).symm

/-- The check of `checkConeOrder`, as compiled code runs it
(`checkConeOrder_eq_checkConeOrderImpl`): the sizes of the blocks and the degrees of the named
states are computed once, not for every component. -/
@[nospecialize]
def checkConeOrderImpl {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {S : Type*}
    {P : KLRWStructure Γ 2} (cert : RawCertificate S V 2) (Ys : List (KLRWObject P)) : Bool :=
  let degrees := Ys.map (·.lastBlockLength)
  let sizes := coneSizes Ys
  decide (degrees.Pairwise (· ≤ ·)) &&
    cert.components.all fun x => blockOfSizes sizes x.src = blockOfSizes sizes x.tgt ||
      degrees[blockOfSizes sizes x.src]? ≠ degrees[blockOfSizes sizes x.tgt]?

/-- In compiled code, `checkConeOrder` computes the sizes and the degrees of the blocks once. -/
@[csimp]
theorem checkConeOrder_eq_checkConeOrderImpl : @checkConeOrder = @checkConeOrderImpl := by
  funext V _ _ Γ S P cert Ys
  simp only [checkConeOrderImpl, blockOfSizes_coneSizes, List.getElem?_map]
  rfl

variable [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] {numRed : ℕ}

/-- `checkCubeMaps` depends only on the entries of the differential inside the cube that go to a
summand with a smaller index. -/
lemma checkCubeMaps_congr (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}
    {cert cert' : RawCertificate S V numRed} {lo : ℕ} {Y : KLRWObject P}
    {B : Finset (Fin (P.numStrands - 1))}
    (h : ∀ a b, lo ≤ b → b < a → a < lo + 2 ^ B.card → cert.dElt a b = cert'.dElt a b) :
    checkCubeMaps θ P cert lo Y B = checkCubeMaps θ P cert' lo Y B := by
  fun_induction checkCubeMaps θ P cert lo Y B with
  | case1 lo Y B hB ih₁ ih₂ =>
    have hc := two_pow_card_eq hB
    have hpos := Nat.two_pow_pos (B.card - 1)
    rw [card_erase_max'] at ih₁
    rw [card_erase_lastBlockFirst] at ih₂
    rw [checkCubeMaps.eq_1 θ P cert', dite_eq_left hB,
      ih₁ fun a b _ _ _ => h a b (by omega) (by omega) (by omega),
      ih₂ fun a b _ _ _ => h a b (by omega) (by omega) (by omega),
      h _ _ le_rfl (by omega) (by omega)]
  | case2 lo Y B hB => rw [checkCubeMaps, dite_eq_right hB]

end Impl

/-! ## The tests of one block -/

section Tests

variable [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ 2) (s : List (RawSummand S V 2))
variable (keys : List (ℕ × (ℕ ⊕ ℕ))) (comps : ℕ × (ℕ ⊕ ℕ) → List (RawComponent S V 2))
variable (Ys : List (KLRWObject P)) (deg : ℕ → ℕ)

/-- The part of the certificate with the single chunk `key`, or with none if `key` is not one of
the keys. -/
def singleChunk (key : ℕ × (ℕ ⊕ ℕ)) : RawCertificate S V 2 :=
  .ofChunks s (keys.filter fun k => k = key) comps

/-- The part of the certificate with the chunks inside the block `k`. -/
def innerChunks (k : ℕ) : RawCertificate S V 2 :=
  .ofChunks s (keys.filter fun key => decide (key.1 = k) && key.2.isLeft) comps

/-- The test of `checkConeMaps` for the block of the `k`-th named state, with the components of the
chunks `(k, .inl _)` only. -/
def checkConeMapsAt (k : ℕ) : Bool :=
  if h : k < Ys.length then
    checkCubeMaps θ P (innerChunks s keys comps k) (coneOffset Ys k) Ys[k] Ys[k].blackCrossings
  else true

/-- The test of `checkConeMoves` for the components that start at the block of the `k`-th named
state, with the components of one chunk only: the chunk that contains the components from the first
summand of the block to other blocks. -/
def checkConeMovesAt [LinearOrder V] (k : ℕ) : Bool :=
  if h : k < Ys.length then
    let part := singleChunk s keys comps (k, .inr (deg (coneOffset Ys k)))
    (List.finRange Ys.length).all fun l =>
      Ys[k].lastBlockLength ≠ Ys[l].lastBlockLength + 1 ||
        checkMoveElt θ P part (coneOffset Ys k) (coneOffset Ys l) Ys[k] Ys[l]
  else true

variable {θ P s keys comps Ys deg}

section Soundness

variable (hk : ∀ k ∈ keys, checkChunkKeys (coneSrcKeys (coneBlock Ys) deg)
  (conePairKeys (coneBlock Ys) deg) k (comps k) = true)
include hk

omit [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] in
/-- An entry of the differential inside the block `k` is read from the chunks inside it. -/
lemma dElt_innerChunks {a b k : ℕ} (ha : coneBlock Ys a = k) (hb : coneBlock Ys b = k) :
    (innerChunks s keys comps k).dElt a b = (RawCertificate.ofChunks s keys comps).dElt a b := by
  refine RawCertificate.dElt_ofChunks_filter hk fun k' hk' _ => ?_
  rw [conePairKeys, ite_eq_left (ha.trans hb.symm), List.mem_singleton, ha] at hk'
  simp [hk']

omit [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] in
/-- An entry of the differential from the block `k` to another block is read from the chunk of its
label. -/
lemma dElt_singleChunk_inr {a b k : ℕ} (ha : coneBlock Ys a = k) (hb : coneBlock Ys b ≠ k) :
    (singleChunk s keys comps (k, .inr (deg a))).dElt a b =
      (RawCertificate.ofChunks s keys comps).dElt a b := by
  refine RawCertificate.dElt_ofChunks_filter hk fun k' hk' _ => decide_eq_true ?_
  rwa [conePairKeys, ite_eq_right fun h => hb (h.symm.trans ha), List.mem_singleton, ha] at hk'

/-- `checkConeMaps`, block by block, with one chunk for each block. -/
theorem checkConeMaps_ofChunks
    (h : ∀ k < Ys.length, checkConeMapsAt θ P s keys comps Ys k = true) :
    checkConeMaps θ P (.ofChunks s keys comps) Ys = true := by
  refine List.all_eq_true.2 fun k _ => ?_
  have hm := h k k.isLt
  rw [checkConeMapsAt, dite_eq_left k.isLt] at hm
  refine (checkCubeMaps_congr θ fun a b h₁ h₂ h₃ => ?_).symm.trans hm
  exact dElt_innerChunks hk (coneBlock_eq k.isLt (by omega) h₃)
    (coneBlock_eq k.isLt h₁ (h₂.trans h₃))

/-- `checkConeMoves`, block by block, with one chunk for each block. -/
theorem checkConeMoves_ofChunks [LinearOrder V]
    (h : ∀ k < Ys.length, checkConeMovesAt θ P s keys comps Ys deg k = true) :
    checkConeMoves θ P (.ofChunks s keys comps) Ys = true := by
  refine List.all_eq_true.2 fun k _ => List.all_eq_true.2 fun l hl => ?_
  have hm := h k k.isLt
  rw [checkConeMovesAt, dite_eq_left k.isLt] at hm
  have hm := List.all_eq_true.1 hm l hl
  rw [Bool.or_eq_true, decide_eq_true_eq] at hm ⊢
  refine or_iff_not_imp_left.2 fun hd => ?_
  have hkl : (l : ℕ) ≠ k := fun h => hd (by simp [Fin.ext h])
  have hd := hm.resolve_left hd
  rwa [checkMoveElt, dElt_singleChunk_inr hk (coneBlock_coneOffset k.isLt)
    ((coneBlock_coneOffset l.isLt).trans_ne hkl)] at hd

end Soundness

omit [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] in
/-- `checkConeOrder`, chunk by chunk. The first hypothesis is about the named states only. -/
theorem checkConeOrder_ofChunks (h₀ : checkConeOrder (⟨s, []⟩ : RawCertificate S V 2) Ys = true)
    (h : ∀ k ∈ keys, checkConeOrder ⟨s, comps k⟩ Ys = true) :
    checkConeOrder (.ofChunks s keys comps) Ys = true := by
  simp only [checkConeOrder, Bool.and_eq_true] at h₀ h ⊢
  exact ⟨h₀.1, all_components_ofChunks.2 fun k hk => (h k hk).2⟩

end Tests

/-! ## The parts of the work -/

/-- A part of the work of checking a cone of cubes in chunks: the chunks that it loads, and the
tests that `checkConePart` runs with them. -/
structure ConePart where
  /-- The keys of the chunks that the part loads. -/
  load : List (ℕ × (ℕ ⊕ ℕ))
  /-- The keys of the chunks whose components the part tests one by one. -/
  chunks : List (ℕ × (ℕ ⊕ ℕ)) := []
  /-- The blocks for which the part tests the leading maps of the cube. -/
  maps : List ℕ := []
  /-- The blocks for which the part tests the components of the complex of standard modules that
  start there. -/
  moves : List ℕ := []
  /-- The first summand of the range of rows of `d ≫ d = 0`. -/
  lo : ℕ := 0
  /-- The length of the range of rows. -/
  n : ℕ := 0
  /-- The labels of the rows of the range that the part tests. -/
  labels : List ℕ := []

namespace ConePart

/-- The rows of a part, as a part of a certificate in chunks. -/
def toChunkPart (r : ConePart) (deg : ℕ → ℕ) : ChunkPart (ℕ × (ℕ ⊕ ℕ)) where
  chunks k := decide (k ∈ r.load)
  lo := r.lo
  n := r.n
  sel a := decide (deg a ∈ r.labels)

/-- The parts `parts` cover all work for a certificate with `n` summands with the labels `deg`, `m`
blocks and the chunks `keys`: every chunk, every block and every row is tested in some part. -/
def checkCover (parts : List ConePart) (keys : List (ℕ × (ℕ ⊕ ℕ))) (deg : ℕ → ℕ) (m n : ℕ) :
    Bool :=
  (keys.all fun k => parts.any fun r => decide (k ∈ r.chunks)) &&
    ((List.range m).all fun k => parts.any fun r => decide (k ∈ r.maps)) &&
    ((List.range m).all fun k => parts.any fun r => decide (k ∈ r.moves)) &&
    (List.range n).all fun a => parts.any fun r =>
      decide (r.lo ≤ a) && decide (a < r.lo + r.n) && decide (deg a ∈ r.labels)

/-- The four conditions of `checkCover`. -/
lemma checkCover_iff {parts : List ConePart} {keys : List (ℕ × (ℕ ⊕ ℕ))} {deg : ℕ → ℕ}
    {m n : ℕ} : checkCover parts keys deg m n = true ↔
      (∀ k ∈ keys, ∃ r ∈ parts, k ∈ r.chunks) ∧ (∀ k < m, ∃ r ∈ parts, k ∈ r.maps) ∧
        (∀ k < m, ∃ r ∈ parts, k ∈ r.moves) ∧
          ∀ a < n, ∃ r ∈ parts, a ∈ (r.toChunkPart deg).rows := by
  simp only [checkCover, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    List.mem_range, ChunkPart.rows, toChunkPart, List.mem_filter, List.mem_range'_1, and_assoc]

end ConePart

/-- The homological degrees of the summands: a choice of the labels `deg` of the summands, as
`degreeFrom (summandDegrees s)`. -/
def summandDegrees (s : List (RawSummand S V 2)) : Array ℕ :=
  (s.map (·.hdeg)).toArray

/-- The label of the summand `a` in an array of labels, and `0` for an index after its end. -/
def degreeFrom (degrees : Array ℕ) (a : ℕ) : ℕ :=
  degrees.getD a 0

section Parts

variable [LinearOrder V] [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ 2) (s : List (RawSummand S V 2))
variable (keys : List (ℕ × (ℕ ⊕ ℕ))) (comps : ℕ × (ℕ ⊕ ℕ) → List (RawComponent S V 2))
variable (Ys : List (KLRWObject P)) (deg : ℕ → ℕ)

/-- The chunks of `keys` with the property `p` are among the loaded ones. -/
def checkLoaded (keys load : List (ℕ × (ℕ ⊕ ℕ))) (p : ℕ × (ℕ ⊕ ℕ) → Bool) : Bool :=
  keys.all fun key => !p key || decide (key ∈ load)

omit [DecidableEq V] [Fintype V] [LinearOrder V] [CommRing S] [DecidableEq S] in
/-- Stored chunks give the same part of the certificate as the chunks, for a part whose chunks are
all loaded. -/
lemma ofChunks_filter_chunkFrom {s : List (RawSummand S V 2)} {keys load : List (ℕ × (ℕ ⊕ ℕ))}
    {comps : ℕ × (ℕ ⊕ ℕ) → List (RawComponent S V 2)} {p : ℕ × (ℕ ⊕ ℕ) → Bool}
    (h : checkLoaded keys load p = true) :
    RawCertificate.ofChunks s (keys.filter p) (chunkFrom (loadChunks load comps)) =
      .ofChunks s (keys.filter p) comps := by
  refine RawCertificate.ofChunks_congr fun k hk => chunkFrom_loadChunks comps ?_
  obtain ⟨hkk, hp⟩ := List.mem_filter.1 hk
  simpa [hp] using List.all_eq_true.1 h k hkk

/-- The tests of a part, for a function `comps` whose values are stored: `checkConePart` applies it
to the stored chunks. The parameter `block` is the function `coneBlock Ys`, in a form that is fast
to evaluate. -/
@[nospecialize]
def checkConePartWith (block : ℕ → ℕ) (r : ConePart) : Bool :=
  let srcKeys := coneSrcKeys block deg
  (r.chunks.all fun k => decide (k ∈ r.load) &&
      checkChunk θ P s comps srcKeys (conePairKeys block deg) k &&
      checkConeOrder ⟨s, comps k⟩ Ys) &&
    (r.maps.all fun k => checkLoaded keys r.load (fun key => decide (key.1 = k) && key.2.isLeft) &&
      checkConeMapsAt θ P s keys comps Ys k) &&
    (r.moves.all fun k =>
      checkLoaded keys r.load (fun key => key = (k, .inr (deg (coneOffset Ys k)))) &&
        checkConeMovesAt θ P s keys comps Ys deg k) &&
    checkPartRows θ P s keys comps srcKeys (r.toChunkPart deg)

/-- **The test of a part of a cone of cubes in chunks.** It computes the chunks `r.load` once, and
uses no other chunk. With them it tests the chunks `r.chunks` (`checkChunk` and the test of
`checkConeOrder`), the leading maps of the cubes of the blocks `r.maps` (`checkConeMapsAt`), the
components of the complex of standard modules from the blocks `r.moves` (`checkConeMovesAt`), and
the rows of the part (`checkPartRows`). Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkConePart (r : ConePart) : Bool :=
  let loaded := loadChunks r.load comps
  let sizes := coneSizes Ys
  checkConePartWith θ P s keys (chunkFrom loaded) Ys deg (blockOfSizes sizes) r

/-- **The tests that need no component**: the summands are idempotents (`checkSummands`), the named
states represent every far class once (`checkNamedStates`), the summands are those of their cubes
(`checkConeShape`), the blocks are ordered by the degrees of the named states, and the parts cover
all work (`ConePart.checkCover`). Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkConeSummands (parts : List ConePart) : Bool :=
  checkNamedStates Ys && checkConeShape θ P ⟨s, []⟩ Ys && checkSummands θ P ⟨s, []⟩ &&
    checkConeOrder (⟨s, []⟩ : RawCertificate S V 2) Ys &&
    ConePart.checkCover parts keys deg Ys.length s.length

variable {θ P s keys comps Ys deg}

/-- **`checkConePart` depends only on the chunks that the part loads.** So a module can evaluate it
for a function `comps` that knows only these chunks. -/
theorem checkConePart_congr {comps' : ℕ × (ℕ ⊕ ℕ) → List (RawComponent S V 2)} {r : ConePart}
    (h : r.load.map comps = r.load.map comps') :
    checkConePart θ P s keys comps Ys deg r = checkConePart θ P s keys comps' Ys deg r := by
  simp only [checkConePart, loadChunks_congr h]

/-- A part that passes its test for a function `comps'` passes it for every function `comps` with
the same chunks at the keys that the part loads. The second hypothesis holds by `rfl` if both
functions are given by tables. -/
theorem checkConePart_of_load {comps' : ℕ × (ℕ ⊕ ℕ) → List (RawComponent S V 2)} {r : ConePart}
    (h : checkConePart θ P s keys comps' Ys deg r = true)
    (hc : r.load.map comps = r.load.map comps') :
    checkConePart θ P s keys comps Ys deg r = true :=
  (checkConePart_congr hc).trans h

omit [Fintype V] [LinearOrder V] in
/-- The rows of a part are the same for the stored chunks. -/
lemma checkPartRows_chunkFrom {srcKeys : ℕ → List (ℕ × (ℕ ⊕ ℕ))} {r : ConePart} :
    checkPartRows θ P s keys (chunkFrom (loadChunks r.load comps)) srcKeys (r.toChunkPart deg) =
      checkPartRows θ P s keys comps srcKeys (r.toChunkPart deg) := by
  have h : ∀ k ∈ keys.filter (r.toChunkPart deg).chunks,
      chunkFrom (loadChunks r.load comps) k = comps k := fun k hk =>
    chunkFrom_loadChunks comps (of_decide_eq_true (List.mem_filter.1 hk).2)
  simp only [checkPartRows, RawCertificate.ofChunks_congr h]

/-- **What `checkConePart` tests**: the four kinds of tests of a part, for the chunks `comps`. -/
theorem checkConePart_spec {r : ConePart} (h : checkConePart θ P s keys comps Ys deg r = true) :
    (∀ k ∈ r.chunks, checkChunk θ P s comps (coneSrcKeys (coneBlock Ys) deg)
        (conePairKeys (coneBlock Ys) deg) k = true ∧ checkConeOrder ⟨s, comps k⟩ Ys = true) ∧
      (∀ k ∈ r.maps, checkConeMapsAt θ P s keys comps Ys k = true) ∧
      (∀ k ∈ r.moves, checkConeMovesAt θ P s keys comps Ys deg k = true) ∧
      checkPartRows θ P s keys comps (coneSrcKeys (coneBlock Ys) deg) (r.toChunkPart deg) =
        true := by
  simp only [checkConePart, checkConePartWith, blockOfSizes_coneSizes, checkPartRows_chunkFrom,
    Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hm⟩, hv⟩, hr⟩ := h
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, hr⟩
  · obtain ⟨⟨hkr, h₁⟩, h₂⟩ := hc k hk
    rw [chunkFrom_loadChunks comps hkr] at h₂
    rw [checkChunk, chunkFrom_loadChunks comps hkr] at h₁
    exact ⟨h₁, h₂⟩
  · have := (hm k hk).2
    rwa [checkConeMapsAt, innerChunks, ofChunks_filter_chunkFrom (hm k hk).1] at this
  · have := (hv k hk).2
    rwa [checkConeMovesAt, singleChunk, ofChunks_filter_chunkFrom
      (by simpa only [decide_eq_true_eq] using (hv k hk).1)] at this

variable {parts : List ConePart} (h₀ : checkConeSummands θ P s keys Ys deg parts = true)
  (h : ∀ r ∈ parts, checkConePart θ P s keys comps Ys deg r = true)
include h₀ h

/-- Every chunk passes its tests. -/
lemma checkChunk_of_checkConePart {k : ℕ × (ℕ ⊕ ℕ)} (hk : k ∈ keys) :
    checkChunk θ P s comps (coneSrcKeys (coneBlock Ys) deg) (conePairKeys (coneBlock Ys) deg) k =
      true ∧ checkConeOrder ⟨s, comps k⟩ Ys = true := by
  simp only [checkConeSummands, Bool.and_eq_true] at h₀
  obtain ⟨r, hr, hkr⟩ := (ConePart.checkCover_iff.1 h₀.2).1 k hk
  exact (checkConePart_spec (h r hr)).1 k hkr

/-- **The check of a cone of cubes in chunks, first fact.** If the summands pass
`checkConeSummands` and every part passes `checkConePart`, then the certificate passes
`RawCertificate.check`. -/
theorem check_ofChunks_of_checkConePart :
    (RawCertificate.ofChunks s keys comps).check θ P = true := by
  have hc := fun k hk => (checkChunk_of_checkConePart h₀ h (k := k) hk).1
  simp only [checkConeSummands, Bool.and_eq_true] at h₀
  refine check_ofChunks (parts := parts.map (·.toChunkPart deg)) h₀.1.1.2 hc ?_ fun a ha => ?_
  · exact List.forall_mem_map.2 fun r hr => (checkConePart_spec (h r hr)).2.2.2
  · obtain ⟨r, hr, har⟩ := (ConePart.checkCover_iff.1 h₀.2).2.2.2 a ha
    exact ⟨_, List.mem_map_of_mem hr, har⟩

/-- **The check of a cone of cubes in chunks, second fact.** If the summands pass
`checkConeSummands` and every part passes `checkConePart`, then the certificate passes `checkCone`
for the named states `Ys`. -/
theorem checkCone_ofChunks_of_checkConePart :
    checkCone θ P (.ofChunks s keys comps) Ys = true := by
  have hc := fun k hk => checkChunk_of_checkConePart h₀ h (k := k) hk
  have hk := fun k hkk => (checkChunk_iff.1 (hc k hkk).1).1
  simp only [checkConeSummands, Bool.and_eq_true] at h₀
  have hp := ConePart.checkCover_iff.1 h₀.2
  refine checkCone_iff.2 ⟨h₀.1.1.1.1, h₀.1.1.1.2,
    checkTriangular_ofChunks.2 fun k hkk => (checkChunk_iff.1 (hc k hkk).1).2.2,
    checkConeMaps_ofChunks hk fun k hkl => ?_,
    checkConeOrder_ofChunks h₀.1.2 fun k hkk => (hc k hkk).2,
    checkConeMoves_ofChunks hk fun k hkl => ?_⟩
  · obtain ⟨r, hr, hkr⟩ := hp.2.1 k hkl
    exact (checkConePart_spec (h r hr)).2.1 k hkr
  · obtain ⟨r, hr, hkr⟩ := hp.2.2.1 k hkl
    exact (checkConePart_spec (h r hr)).2.2.1 k hkr

end Parts

end KLRW.Certificate
