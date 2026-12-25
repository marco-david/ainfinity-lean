/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Cube
public import KLRW.Certificate.Soundness

/-! # Checking a certificate in chunks

A certificate can be too large for one process. This file splits the components of a certificate
into *chunks*, one list for every key of a type `κ`, and proves `RawCertificate.check` from tests
that read only a few chunks each. No evaluation needs the whole certificate.

A chunk is a value `comps k` of a function, so compiled code computes it only when a test asks for
it. For the tests to find the chunks that they need, two functions say where a component may live:
`srcKeys a` lists the keys of the chunks that may contain components with source `a`, and
`pairKeys a b` lists the keys of those that may contain components from `a` to `b`. The test
`checkChunkKeys` shows that a chunk obeys these rules. Then the part of the certificate with the
chunks `srcKeys a` has the same components with source `a` as the whole certificate, and so on.

## Main definitions

* `RawCertificate.ofChunks s keys comps`: the certificate with the summands `s` and the chunks
  `comps k`, for `k` in `keys`.
* `chunkOf table`: the function `comps` that a table of keys and functions describes.
* `checkChunkKeys`: the components of a chunk live where `srcKeys` and `pairKeys` say.
* `checkChunk`: this test, `checkComponents` and `checkTriangular` for one chunk.
* `ChunkPart`: a set of rows and the chunks that the test of these rows reads.
* `checkPartRows`: the rows of a part satisfy `d ≫ d = 0`, and the part has all chunks that matter
  for them.
* `loadChunks`, `chunkFrom`: a list of chunks, computed once, and the function that reads it. A
  test that uses a chunk several times runs with `chunkFrom (loadChunks ks comps)` for `comps`.

## Main statements

* `RawCertificate.outgoing_ofChunks_filter`, `RawCertificate.dElt_ofChunks_filter`,
  `RawCertificate.twoStepPaths_ofChunks_filter`, `checkRow_ofChunks_filter`: a part with all chunks
  that matter for a row, or for an entry of the differential, has the same row or entry as the
  whole certificate.
* `check_ofChunks`: the whole certificate passes `RawCertificate.check` if its summands, its chunks
  and its parts pass their tests, and the parts cover all rows.

## Implementation notes

Compiled code runs `checkPartRows` in the form `checkPartRowsImpl`, with a table of the components
of the part (`RawCertificate.outgoingTable`), as `checkRows` does.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {κ S V : Type*} {numRed : ℕ}

/-! ## Certificates in chunks -/

/-- The certificate whose components are given in chunks: the chunk of the key `k` is the list
`comps k`, and the components are those of the chunks of all `keys`. -/
def RawCertificate.ofChunks (s : List (RawSummand S V numRed)) (keys : List κ)
    (comps : κ → List (RawComponent S V numRed)) : RawCertificate S V numRed :=
  ⟨s, keys.flatMap comps⟩

/-- The components of the certificate are those of its chunks. -/
lemma RawCertificate.mem_components_ofChunks {s : List (RawSummand S V numRed)} {keys : List κ}
    {comps : κ → List (RawComponent S V numRed)} {x : RawComponent S V numRed} :
    x ∈ (ofChunks s keys comps).components ↔ ∃ k ∈ keys, x ∈ comps k :=
  List.mem_flatMap

/-- The certificate depends only on the chunks of its keys. -/
lemma RawCertificate.ofChunks_congr {s : List (RawSummand S V numRed)} {keys : List κ}
    {comps comps' : κ → List (RawComponent S V numRed)} (h : ∀ k ∈ keys, comps k = comps' k) :
    ofChunks s keys comps = ofChunks s keys comps' :=
  congrArg (RawCertificate.mk s) (List.flatMap_congr h)

variable [DecidableEq κ]

/-- The function that a table of keys and chunks describes: the chunk of the first entry with the
key `k`, and the empty list if there is none. The chunks of the table are functions of `Unit`, so
compiled code computes a chunk only when it is asked for. -/
def chunkOf {α : Type*} (table : List (κ × (Unit → List α))) (k : κ) : List α :=
  match table.find? fun c => c.1 = k with
  | some c => c.2 ()
  | none => []

/-- The chunks of the keys `ks`, computed and stored with their keys. -/
def loadChunks {α : Type*} (ks : List κ) (comps : κ → List α) : List (κ × List α) :=
  ks.map fun k => (k, comps k)

/-- The chunk of the key `k` in a list of stored chunks, and the empty list if there is none. -/
def chunkFrom {α : Type*} (loaded : List (κ × List α)) (k : κ) : List α :=
  match loaded.find? fun c => c.1 = k with
  | some c => c.2
  | none => []

/-- Stored chunks are the chunks. -/
lemma chunkFrom_loadChunks {α : Type*} {ks : List κ} (comps : κ → List α) {k : κ} (hk : k ∈ ks) :
    chunkFrom (loadChunks ks comps) k = comps k := by
  induction ks with
  | nil => exact absurd hk List.not_mem_nil
  | cons k' ks ih =>
    by_cases h : k' = k
    · simp [chunkFrom, loadChunks, h]
    · simpa [chunkFrom, loadChunks, h] using ih ((List.mem_cons.1 hk).resolve_left (Ne.symm h))

omit [DecidableEq κ] in
/-- Two functions with the same chunks at the keys `ks` give the same stored chunks. -/
lemma loadChunks_congr {α : Type*} {ks : List κ} {comps comps' : κ → List α}
    (h : ks.map comps = ks.map comps') : loadChunks ks comps = loadChunks ks comps' :=
  List.map_congr_left fun k hk => congrArg (Prod.mk k) (List.map_inj_left.1 h k hk)

/-! ## The chunks that matter for a row -/

section Local

variable (srcKeys : ℕ → List κ) (pairKeys : ℕ → ℕ → List κ)

/-- **The place of the components.** Every component `x` of the chunk `l` with the key `k` lives
where it should: `k` is one of the keys `srcKeys x.src` for its source, and one of the keys
`pairKeys x.src x.tgt` for its source and target. -/
def checkChunkKeys (k : κ) (l : List (RawComponent S V numRed)) : Bool :=
  l.all fun x => decide (k ∈ srcKeys x.src) && decide (k ∈ pairKeys x.src x.tgt)

/-- The part of the certificate with the chunks `p` has every chunk of `keys` that may contain
components with source `a`. -/
def checkClosedAt (keys : List κ) (p : κ → Bool) (a : ℕ) : Bool :=
  (srcKeys a).all fun k => p k || !decide (k ∈ keys)

variable {srcKeys pairKeys} {s : List (RawSummand S V numRed)} {keys : List κ}
variable {comps : κ → List (RawComponent S V numRed)} {p : κ → Bool} {a b : ℕ}

omit [DecidableEq κ] in
/-- If only the chunks `p` have elements with the property `q`, the other chunks can be left out
before a filter by `q`. -/
lemma filter_flatMap_filter {α : Type*} {f : κ → List α} {q : α → Bool}
    (h : ∀ k ∈ keys, ∀ x ∈ f k, q x = true → p k = true) :
    ((keys.filter p).flatMap f).filter q = (keys.flatMap f).filter q := by
  induction keys with
  | nil => rfl
  | cons k keys ih =>
    have ih := ih fun k' hk' => h k' (List.mem_cons_of_mem _ hk')
    rw [List.flatMap_cons, List.filter_append, ← ih, List.filter_cons]
    split_ifs with hk
    · rw [List.flatMap_cons, List.filter_append]
    · rw [List.filter_eq_nil_iff.2 fun x hx hq => hk (h k List.mem_cons_self x hx hq),
        List.nil_append]

lemma checkClosedAt_iff :
    checkClosedAt srcKeys keys p a = true ↔ ∀ k ∈ srcKeys a, k ∈ keys → p k = true := by
  simp only [checkClosedAt, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, or_iff_not_imp_right, not_not]

variable (hk : ∀ k ∈ keys, checkChunkKeys srcKeys pairKeys k (comps k) = true)
include hk

lemma mem_srcKeys_of_checkChunkKeys {k : κ} (h : k ∈ keys) {x : RawComponent S V numRed}
    (hx : x ∈ comps k) : k ∈ srcKeys x.src ∧ k ∈ pairKeys x.src x.tgt := by
  simpa using List.all_eq_true.1 (hk k h) x hx

/-- **The components with source `a` of a part.** If the part has all chunks of `srcKeys a`, these
are the components with source `a` of the whole certificate. -/
theorem RawCertificate.outgoing_ofChunks_filter (h : ∀ k ∈ srcKeys a, k ∈ keys → p k = true) :
    (ofChunks s (keys.filter p) comps).outgoing a = (ofChunks s keys comps).outgoing a :=
  filter_flatMap_filter fun k hkk _ hx hq =>
    h k (of_decide_eq_true hq ▸ (mem_srcKeys_of_checkChunkKeys hk hkk hx).1) hkk

/-- **The entries of the differential of a part.** If the part has all chunks of `pairKeys a b`,
its entry from `a` to `b` is the entry of the whole certificate. -/
theorem RawCertificate.dElt_ofChunks_filter (h : ∀ k ∈ pairKeys a b, k ∈ keys → p k = true) :
    (ofChunks s (keys.filter p) comps).dElt a b = (ofChunks s keys comps).dElt a b := by
  simp only [dElt, outgoing, List.filter_filter]
  refine congrArg _ (filter_flatMap_filter fun k hkk x hx hq => h k ?_ hkk)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
  exact hq.1 ▸ hq.2 ▸ (mem_srcKeys_of_checkChunkKeys hk hkk hx).2

/-- The paths of two components from `a` in a part with all chunks that matter for `a` and for the
targets of its components with source `a`: they are those of the whole certificate. -/
theorem RawCertificate.twoStepPaths_ofChunks_filter
    (ha : ∀ k ∈ srcKeys a, k ∈ keys → p k = true)
    (hb : ∀ x ∈ (ofChunks s (keys.filter p) comps).outgoing a,
      ∀ k ∈ srcKeys x.tgt, k ∈ keys → p k = true) :
    (ofChunks s (keys.filter p) comps).twoStepPaths a = (ofChunks s keys comps).twoStepPaths a := by
  rw [twoStepPaths, List.flatMap_congr fun x hx =>
    congrArg _ (outgoing_ofChunks_filter hk (hb x hx)), outgoing_ofChunks_filter hk ha,
    twoStepPaths]

/-- **The rows of a part.** If the part has all chunks that matter for `a` and for the targets of
its components with source `a`, then its row `a` is that of the whole certificate. -/
theorem checkRow_ofChunks_filter [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    [CommRing S] [DecidableEq S] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)
    (ha : ∀ k ∈ srcKeys a, k ∈ keys → p k = true)
    (hb : ∀ x ∈ (RawCertificate.ofChunks s (keys.filter p) comps).outgoing a,
      ∀ k ∈ srcKeys x.tgt, k ∈ keys → p k = true) :
    checkRow θ P (.ofChunks s (keys.filter p) comps) a =
      checkRow θ P (.ofChunks s keys comps) a := by
  rw [checkRow, RawCertificate.twoStepPaths_ofChunks_filter hk ha hb]
  rfl

end Local

/-! ## The tests of the chunks and of the parts -/

variable (κ) in
/-- A part of a certificate in chunks: a set of rows, and the chunks that the test of these rows
(`checkPartRows`) reads. -/
structure ChunkPart where
  /-- The keys of the chunks of the part. -/
  chunks : κ → Bool
  /-- The first summand of the range of rows. -/
  lo : ℕ
  /-- The length of the range of rows. -/
  n : ℕ
  /-- The rows of the range that belong to the part. -/
  sel : ℕ → Bool

/-- The rows of a part: the selected rows of its range. -/
def ChunkPart.rows (r : ChunkPart κ) : List ℕ :=
  (List.range' r.lo r.n).filter r.sel

section Check

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable [CommRing S] [DecidableEq S] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)
variable (s : List (RawSummand S V numRed)) (keys : List κ)
variable (comps : κ → List (RawComponent S V numRed))
variable (srcKeys : ℕ → List κ) (pairKeys : ℕ → ℕ → List κ)

/-- **The test of one chunk**: its components live where they should (`checkChunkKeys`), they are
homogeneous morphisms between the summands (`checkComponents`), and they go to summands with a
smaller index (`checkTriangular`). -/
@[nospecialize]
def checkChunk (k : κ) : Bool :=
  let l := comps k
  checkChunkKeys srcKeys pairKeys k l && checkComponents θ P ⟨s, l⟩ && checkTriangular ⟨s, l⟩

/-- **The test of the rows of a part** of a certificate in chunks. It reads only the chunks of the
part. For every row `a` of the part, the part has all chunks that may contain components with source
`a`, or with the target of a component with source `a` as their source, and the part satisfies
`d ≫ d = 0` in the row `a`. Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkPartRows (r : ChunkPart κ) : Bool :=
  let part := RawCertificate.ofChunks s (keys.filter r.chunks) comps
  r.rows.all fun a => checkClosedAt srcKeys keys r.chunks a &&
    ((part.outgoing a).all fun x => checkClosedAt srcKeys keys r.chunks x.tgt) &&
      checkRow θ P part a

/-- The test of `checkPartRows`, as compiled code runs it (`checkPartRows_eq_checkPartRowsImpl`):
the components of the part are sorted by their source once (`RawCertificate.outgoingTable`), and
the states of the summands are read from an array. Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkPartRowsImpl (r : ChunkPart κ) : Bool :=
  let part := RawCertificate.ofChunks s (keys.filter r.chunks) comps
  let table := part.outgoingTable
  let summands := s.toArray
  r.rows.all fun a =>
    let out := part.outgoingFrom table a
    checkClosedAt srcKeys keys r.chunks a &&
      (out.all fun x => checkClosedAt srcKeys keys r.chunks x.tgt) &&
      let paths := out.flatMap fun x => (part.outgoingFrom table x.tgt).map fun y => (x, y)
      allZeroStepwise θ P ((summands[a]?.map (·.state)).getD [])
        (((paths.map (·.2.tgt)).dedup).map fun c =>
          (paths.filter fun p => p.2.tgt = c).flatMap fun p => p.1.elt.comp p.2.elt)

/-- In compiled code, `checkPartRows` reads the components of a summand from a table. -/
@[csimp]
theorem checkPartRows_eq_checkPartRowsImpl : @checkPartRows = @checkPartRowsImpl := by
  funext κ S V numRed _ _ Γ _ _ _ θ P s keys comps srcKeys r
  simp only [checkPartRowsImpl, RawCertificate.outgoingFrom_outgoingTable, List.getElem?_toArray]
  rfl

variable {θ P s keys comps srcKeys pairKeys}

/-- The three tests of a chunk, as separate conditions. -/
lemma checkChunk_iff {k : κ} : checkChunk θ P s comps srcKeys pairKeys k = true ↔
    checkChunkKeys srcKeys pairKeys k (comps k) = true ∧
      checkComponents θ P ⟨s, comps k⟩ = true ∧ checkTriangular ⟨s, comps k⟩ = true := by
  simp only [checkChunk, Bool.and_eq_true, and_assoc]

omit [DecidableEq κ] [DecidableEq V] [CommRing S] [DecidableEq S] in
/-- A test of all components of a certificate in chunks is a test of all components of every
chunk. -/
lemma all_components_ofChunks {q : RawComponent S V numRed → Bool} :
    (RawCertificate.ofChunks s keys comps).components.all q = true ↔
      ∀ k ∈ keys, (comps k).all q = true := by
  simp only [RawCertificate.ofChunks, List.all_flatMap, List.all_eq_true]

omit [DecidableEq κ] in
/-- `checkComponents`, chunk by chunk. -/
lemma checkComponents_ofChunks : checkComponents θ P (.ofChunks s keys comps) = true ↔
    ∀ k ∈ keys, checkComponents θ P ⟨s, comps k⟩ = true :=
  all_components_ofChunks

omit [DecidableEq κ] [DecidableEq V] [CommRing S] [DecidableEq S] in
/-- `checkTriangular`, chunk by chunk. -/
lemma checkTriangular_ofChunks :
    checkTriangular (RawCertificate.ofChunks s keys comps) = true ↔
      ∀ k ∈ keys, checkTriangular (⟨s, comps k⟩ : RawCertificate S V numRed) = true :=
  all_components_ofChunks

/-- **Soundness of `checkPartRows`.** The rows of a part that passes the test are rows of the whole
certificate that pass `checkRow`. -/
theorem checkRow_of_checkPartRows
    (hk : ∀ k ∈ keys, checkChunkKeys srcKeys pairKeys k (comps k) = true) {r : ChunkPart κ}
    (h : checkPartRows θ P s keys comps srcKeys r = true) {a : ℕ} (ha : a ∈ r.rows) :
    checkRow θ P (.ofChunks s keys comps) a = true := by
  have h := List.all_eq_true.1 h a ha
  simp only [Bool.and_eq_true, List.all_eq_true, checkClosedAt_iff] at h
  exact (checkRow_ofChunks_filter hk θ P h.1.1 h.1.2).symm.trans h.2

/-- **The check of a certificate in chunks.** If the summands pass their test, every chunk passes
`checkChunk`, every part passes `checkPartRows`, and every summand is a row of one of the parts,
then the certificate passes `RawCertificate.check`. Each hypothesis can be evaluated with a few
chunks, and the first and the last one with none. -/
theorem check_ofChunks [Fintype V] {parts : List (ChunkPart κ)}
    (hs : checkSummands θ P ⟨s, []⟩ = true)
    (hc : ∀ k ∈ keys, checkChunk θ P s comps srcKeys pairKeys k = true)
    (hr : ∀ r ∈ parts, checkPartRows θ P s keys comps srcKeys r = true)
    (hp : ∀ a < s.length, ∃ r ∈ parts, a ∈ r.rows) :
    (RawCertificate.ofChunks s keys comps).check θ P = true := by
  simp only [RawCertificate.check, Bool.and_eq_true]
  refine ⟨⟨hs, checkComponents_ofChunks.2 fun k hk => (checkChunk_iff.1 (hc k hk)).2.1⟩,
    List.all_eq_true.2 fun a ha => ?_⟩
  obtain ⟨r, hr', ha⟩ := hp a ((List.mem_range'_1.1 ha).2.trans_eq (Nat.zero_add _))
  exact checkRow_of_checkPartRows (fun k hk => (checkChunk_iff.1 (hc k hk)).1) (hr r hr') ha

end Check

end KLRW.Certificate
