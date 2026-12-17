/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Resolution
public import KLRW.Straightening.AllStates

/-! # Reduction of the states of a certificate

For the projective resolution of a certificate (`KLRW/Certificate/Resolution.lean`), the complex
of morphisms from every object `Y` into the complex of the certificate has to be exact. A
witness of exactness (a contracting homotopy, or a comparison with the Koszul complex) is
expensive to check. This file reduces the objects to a few *base states* with witnesses: at
every other state `Y`, exactness follows from a factorization of the identity,

$$ e_Y = \sum_i c_i \, u_i v_i, \qquad v_i : Y \to Z_i, \quad u_i : Z_i \to Y, $$

through states `Z_i` at which exactness is known
(`IdempotentSumComplex.IsExactInDegree.of_sum_comp_eq_id`). Such a factorization is a raw
element, each of whose words passes through such a state, and the check is one straightening.

The reductions form a *chain*: the states `Z_i` are base states or states of earlier reductions
of the list. So each factorization is short (often a single double crossing), where a
factorization through base states only would be the composite of many such steps.

A comparison with the Koszul complex shows exactness in positive degrees only, so there are two
kinds of reductions: through states at which the complex is exact in every degree (the base
states with a contracting homotopy, and the states reduced to such states), for any state, and
through arbitrary earlier states, for a state that is not violated (where exactness in degree
`0` is not needed).

## Main definitions

* `KLRW.Certificate.passesThrough`: the test whether a raw word passes through a state that
  satisfies a given test.
* `KLRW.Certificate.RawStateReduction`, `KLRW.Certificate.checkStateReduction`: a factorization
  of the identity of a state, and its check.
* `KLRW.Certificate.checkStateReductionChain`: the check of a chain of reductions. The states
  at which exactness is known are kept in tables (`Std.HashSet`).

## Main statements

* `KLRW.Certificate.isExactAt_of_checkStateReduction`: soundness of the check of a reduction.
* `KLRW.Certificate.isExactAt_of_checkStateReductionChain`: soundness of the check of a chain.
* `KLRW.Certificate.isExactAt_of_checkStateReductions`: exactness at every object, from checked
  witnesses at the base states and a checked chain of reductions of all other states
  (`KLRW.Straightening.coversAllStates`).

The checks are Boolean functions. This file does not evaluate them; a file that evaluates them
with `native_decide` must say so (see `AGENTS.md`).
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory CategoryTheory.IdempotentSumComplex KLRW.Straightening

variable {S V : Type*} {numRed : ℕ}

variable (S V numRed) in
/-- A reduction of a state: a raw element `fac` of endomorphisms of the state, meant to be the
identity of the state, each of whose words passes through a state at which exactness is
known. -/
structure RawStateReduction where
  /-- The state that is reduced. -/
  state : List (StrandData V numRed)
  /-- The factorization of the identity of the state. -/
  fac : RawElt S V numRed

/-- The states of the witnesses that are contracting homotopies. At these states the complex of
morphisms into the complex of a certificate is exact in every degree, degree `0` included. -/
def acyclicStates (ws : List (RawStateWitness S V numRed)) : List (List (StrandData V numRed)) :=
  ws.filterMap fun w =>
    match w with
    | .homotopy hom => some hom.state
    | .comparison _ => none

/-- The acyclic states of a list of lists of witnesses. -/
lemma acyclicStates_flatten (wss : List (List (RawStateWitness S V numRed))) :
    acyclicStates wss.flatten = (wss.map acyclicStates).flatten :=
  List.filterMap_flatten

/-- Whether a raw word passes through a state that satisfies the test `base`: the state reached
after some of its first generators (none, or all of them, included) does. -/
def passesThrough (base : List (StrandData V numRed) → Bool) (w : RawWord V numRed) : Bool :=
  w.gens.tails.any fun g => base (endState w.src g)

variable [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [CommRing S] [DecidableRel Γ.Adj]
variable [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed} {fuel : ℕ}
variable {cert : RawCertificate S V numRed}

variable (θ P fuel) in
/-- The check of a reduction of a state `Y`: the words of the factorization go from `Y` to `Y`,
the factorization straightens to the identity of `Y`, and either all its words pass through a
state that satisfies `acyclic`, or `Y` is not violated and all its words pass through a state
that satisfies `base`. -/
def checkStateReduction (acyclic base : List (StrandData V numRed) → Bool)
    (r : RawStateReduction S V numRed) : Bool :=
  RawElt.IsFromTo r.state r.state r.fac &&
    (normalize θ P fuel (r.fac.sub [(1, ⟨r.state, []⟩)])).IsZero &&
    ((r.fac.all fun t => passesThrough acyclic t.2) ||
      (!isViolatedRaw r.state && r.fac.all fun t => passesThrough base t.2))

variable (hcert : cert.check θ P fuel = true)

local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P fuel hcert

section Factorization

variable {base : List (StrandData V numRed) → Bool} {n : ℕ} {Y : KLRWObject P}

/-- A raw word from `Y` to `Y` that passes through a state at which the complex of morphisms is
exact in degree `n` acts by zero on the homology in degree `n` of the complex of morphisms
from `Y`. -/
lemma exists_mem_homologyAnnihilator_of_passesThrough
    (hbase : ∀ Z : KLRWObject P, base Z.toList = true →
      (𝕋).IsExactInDegree S (KLRWCat.of θ Z) n)
    {w : RawWord V numRed} (hs : w.src = Y.toList) (ht : w.target? = some Y.toList)
    (h : passesThrough base w = true) :
    ∃ e ∈ (𝕋).homologyAnnihilator S (KLRWCat.of θ Y) n, e.val = w.interp θ P := by
  obtain ⟨g₁, hg, hmem⟩ := List.any_eq_true.1 h
  obtain ⟨g₂, hg₂⟩ := (List.mem_tails _ _).1 hg
  rw [RawWord.target?, hs, runGens_toList_eq_some_iff, ← hg₂] at ht
  obtain ⟨ops, hops, hend⟩ := ht
  obtain ⟨o₂, o₁, ho₂, ho₁, rfl⟩ := toOps?_append_eq_some_iff.1 hops
  rw [strandGenSeqEnd_append] at hend
  rw [hs, endState_toList Y ho₁] at hmem
  have hu : interpGens θ (strandGenSeqEnd Y o₁) g₂ ∈ klrwHom θ (strandGenSeqEnd Y o₁) Y := by
    have := interpGens_mem_klrwHom θ (M := strandGenSeqEnd Y o₁) ho₂
    rwa [KLRWObject.toList_injective hend] at this
  let v : KLRWCat.of θ Y ⟶ KLRWCat.of θ (strandGenSeqEnd Y o₁) :=
    ⟨interpGens θ Y g₁, interpGens_mem_klrwHom θ ho₁⟩
  let u : KLRWCat.of θ (strandGenSeqEnd Y o₁) ⟶ KLRWCat.of θ Y := ⟨_, hu⟩
  refine ⟨v ≫ u, comp_mem_homologyAnnihilator (hbase _ hmem) v u, ?_⟩
  rw [KLRWCat.comp_val, RawWord.interp_of_src_eq θ hs, ← hg₂, interpGens_append θ ho₁]

/-- A raw element from `Y` to `Y`, all of whose words pass through a state at which the complex
of morphisms is exact in degree `n`, acts by zero on the homology in degree `n` of the complex
of morphisms from `Y`. -/
lemma exists_mem_homologyAnnihilator_of_all_passesThrough
    (hbase : ∀ Z : KLRWObject P, base Z.toList = true →
      (𝕋).IsExactInDegree S (KLRWCat.of θ Z) n)
    {x : RawElt S V numRed} (hx : RawElt.IsFromTo Y.toList Y.toList x = true)
    (h : (x.all fun t => passesThrough base t.2) = true) :
    ∃ e ∈ (𝕋).homologyAnnihilator S (KLRWCat.of θ Y) n, e.val = RawElt.interp θ P x := by
  induction x with
  | nil => exact ⟨0, zero_mem _, KLRWCat.zero_val⟩
  | cons t x ih =>
    simp only [RawElt.IsFromTo, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hx
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨e₁, he₁, hv₁⟩ :=
      exists_mem_homologyAnnihilator_of_passesThrough hcert hbase hx.1.1 hx.1.2 h.1
    obtain ⟨e₂, he₂, hv₂⟩ := ih hx.2 h.2
    refine ⟨t.1 • e₁ + e₂, add_mem (Submodule.smul_mem _ _ he₁) he₂, ?_⟩
    rw [RawElt.interp_cons, ← hv₁, ← hv₂]
    rfl

/-- **Exactness from a raw factorization of the identity.** If a raw element from `Y` to `Y`
straightens to the identity of `Y`, and all its words pass through states at which the complex
of morphisms is exact in degree `n`, then the complex of morphisms from `Y` is exact in
degree `n`. -/
theorem isExactInDegree_of_all_passesThrough
    (hbase : ∀ Z : KLRWObject P, base Z.toList = true →
      (𝕋).IsExactInDegree S (KLRWCat.of θ Z) n)
    {x : RawElt S V numRed} (hx : RawElt.IsFromTo Y.toList Y.toList x = true)
    (hid : (normalize θ P fuel (x.sub [(1, ⟨Y.toList, []⟩)])).IsZero = true)
    (h : (x.all fun t => passesThrough base t.2) = true) :
    (𝕋).IsExactInDegree S (KLRWCat.of θ Y) n := by
  obtain ⟨e, he, hv⟩ := exists_mem_homologyAnnihilator_of_all_passesThrough hcert hbase hx h
  have hi := interp_eq_zero_of_isZero_normalize θ hid
  rw [RawElt.interp_sub, sub_eq_zero, RawElt.interp_singleton, one_smul,
    RawWord.interp_mk_toList, interpGens_of_toOps?_eq_some θ toOps?_nil, wordMorph_nil] at hi
  rw [isExactInDegree_iff_id_mem]
  rwa [show 𝟙 (KLRWCat.of θ Y) = e from KLRWCat.hom_ext (by rw [KLRWCat.id_val, hv, hi])]

end Factorization

section Reduction

variable {acyclic base : List (StrandData V numRed) → Bool}

/-- **Soundness of the check of a reduction.** Let the complexes of morphisms from the states
that satisfy `acyclic` be exact in all degrees, and those from the states that satisfy `base` in
positive degrees. A reduction of the state of `Y` that passes `checkStateReduction` shows that
the complex of morphisms from `Y` is exact. -/
theorem isExactAt_of_checkStateReduction
    (hacyclic : ∀ Z : KLRWObject P, acyclic Z.toList = true →
      ∀ n, (𝕋).IsExactInDegree S (KLRWCat.of θ Z) n)
    (hbase : ∀ Z : KLRWObject P, base Z.toList = true →
      ∀ n, (𝕋).IsExactInDegree S (KLRWCat.of θ Z) (n + 1))
    {r : RawStateReduction S V numRed} {Y : KLRWObject P} (hY : Y.toList = r.state)
    (hr : checkStateReduction θ P fuel acyclic base r = true) : cert.IsExactAt hcert Y := by
  rw [checkStateReduction, ← hY, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true'] at hr
  obtain ⟨⟨hx, hid⟩, h | ⟨hv, h⟩⟩ := hr
  · exact ⟨fun n => isExactInDegree_of_all_passesThrough hcert
        (fun Z hZ => hacyclic Z hZ (n + 1)) hx hid h,
      fun _ => isExactInDegree_of_all_passesThrough hcert (fun Z hZ => hacyclic Z hZ 0) hx hid h⟩
  · refine ⟨fun n => isExactInDegree_of_all_passesThrough hcert
      (fun Z hZ => hbase Z hZ n) hx hid h, fun hviol => ?_⟩
    rw [← isViolatedRaw_toList, hv] at hviol
    exact absurd hviol Bool.false_ne_true

/-- A reduction that passes `checkStateReduction`, all of whose words pass through states that
satisfy `acyclic`, shows exactness in every degree. -/
theorem isExactInDegree_of_checkStateReduction_of_all_passesThrough
    (hacyclic : ∀ Z : KLRWObject P, acyclic Z.toList = true →
      ∀ n, (𝕋).IsExactInDegree S (KLRWCat.of θ Z) n)
    {r : RawStateReduction S V numRed} {Y : KLRWObject P} (hY : Y.toList = r.state)
    (hr : checkStateReduction θ P fuel acyclic base r = true)
    (h : (r.fac.all fun t => passesThrough acyclic t.2) = true) (n : ℕ) :
    (𝕋).IsExactInDegree S (KLRWCat.of θ Y) n := by
  rw [checkStateReduction, ← hY, Bool.and_eq_true, Bool.and_eq_true] at hr
  exact isExactInDegree_of_all_passesThrough hcert (fun Z hZ => hacyclic Z hZ n) hr.1.1 hr.1.2 h

end Reduction

section Chain

variable [Hashable V]

variable (θ P fuel) in
/-- The check of a chain of reductions. Each reduction is checked by `checkStateReduction`,
through the states of the tables `acyclic` and `base`; then its state is added to `base`, and
also to `acyclic` if all words of the reduction pass through states of `acyclic`. -/
def checkStateReductionChain (acyclic base : Std.HashSet (List (StrandData V numRed))) :
    List (RawStateReduction S V numRed) → Bool
  | [] => true
  | r :: rs =>
    checkStateReduction θ P fuel acyclic.contains base.contains r &&
      if r.fac.all fun t => passesThrough acyclic.contains t.2 then
        checkStateReductionChain (acyclic.insert r.state) (base.insert r.state) rs
      else checkStateReductionChain acyclic (base.insert r.state) rs

omit [DecidableRel Γ.Adj] in
/-- A property of the objects that holds at the states of a table and at the state `st` holds
at the states of the table with `st` added. -/
lemma forall_toList_mem_insert {p : KLRWObject P → Prop}
    {tbl : Std.HashSet (List (StrandData V numRed))} {st : List (StrandData V numRed)}
    (hst : ∀ Z : KLRWObject P, Z.toList = st → p Z)
    (htbl : ∀ Z : KLRWObject P, Z.toList ∈ tbl → p Z) (Z : KLRWObject P)
    (hZ : Z.toList ∈ tbl.insert st) : p Z :=
  (Std.HashSet.mem_insert.1 hZ).elim (fun h => hst Z (eq_of_beq h).symm) (htbl Z)

variable {acyclic base : Std.HashSet (List (StrandData V numRed))}

/-- **Soundness of the check of a chain of reductions.** Let the complexes of morphisms from the
states of the table `acyclic` be exact in all degrees, and those from the states of the table
`base` in positive degrees. If a chain of reductions passes `checkStateReductionChain`, the
complex of morphisms from the state of each of its reductions is exact. -/
theorem isExactAt_of_checkStateReductionChain {reds : List (RawStateReduction S V numRed)}
    (hreds : checkStateReductionChain θ P fuel acyclic base reds = true)
    (hacyclic : ∀ Z : KLRWObject P, Z.toList ∈ acyclic →
      ∀ n, (𝕋).IsExactInDegree S (KLRWCat.of θ Z) n)
    (hbase : ∀ Z : KLRWObject P, Z.toList ∈ base →
      ∀ n, (𝕋).IsExactInDegree S (KLRWCat.of θ Z) (n + 1))
    {r : RawStateReduction S V numRed} (hr : r ∈ reds) {Y : KLRWObject P}
    (hY : Y.toList = r.state) : cert.IsExactAt hcert Y := by
  induction reds generalizing acyclic base with
  | nil => exact absurd hr List.not_mem_nil
  | cons r₀ rs ih =>
    rw [checkStateReductionChain, Bool.and_eq_true] at hreds
    have hac := fun (Z : KLRWObject P) (hZ : acyclic.contains Z.toList = true) =>
      hacyclic Z (Std.HashSet.mem_iff_contains.2 hZ)
    have hex := fun (Z : KLRWObject P) (hZ : Z.toList = r₀.state) =>
      isExactAt_of_checkStateReduction hcert hac
        (fun W hW => hbase W (Std.HashSet.mem_iff_contains.2 hW)) hZ hreds.1
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hex Y hY
    · have hb := forall_toList_mem_insert (fun Z hZ => (hex Z hZ).1) hbase
      split_ifs at hreds with hall
      · exact ih hreds.2 (forall_toList_mem_insert (fun Z hZ =>
          isExactInDegree_of_checkStateReduction_of_all_passesThrough hcert hac hZ hreds.1 hall)
          hacyclic) hb hr
      · exact ih hreds.2 hacyclic hb hr

end Chain

section Reduction

variable {ws : List (RawStateWitness S V numRed)}
  (hws : ∀ w ∈ ws, checkStateWitness θ P fuel cert w = true)

include hws

/-- At a state with a checked contracting homotopy, the complex of morphisms is exact in every
degree. -/
lemma isExactInDegree_of_mem_acyclicStates {Z : KLRWObject P}
    (hZ : Z.toList ∈ acyclicStates ws) (n : ℕ) : (𝕋).IsExactInDegree S (KLRWCat.of θ Z) n := by
  obtain ⟨w, hw, hwZ⟩ := List.mem_filterMap.1 hZ
  cases w with
  | homotopy hom =>
    exact isExactInDegree_of_checkStateWitness_homotopy hcert (Option.some.inj hwZ).symm
      (hws _ hw) n
  | comparison c => exact absurd hwZ (Option.some_ne_none _).symm

/-- At the state of a checked witness, the complex of morphisms is exact. -/
lemma isExactAt_of_mem_map_state {Z : KLRWObject P} (hZ : Z.toList ∈ ws.map (·.state)) :
    cert.IsExactAt hcert Z := by
  obtain ⟨w, hw, hwZ⟩ := List.mem_map.1 hZ
  exact isExactAt_of_checkStateWitness hcert hwZ.symm (hws w hw)

end Reduction

section States

variable (cert) in
/-- Exactness at the states of two lists. From every object with a state in `states`, the
complex of morphisms into the complex of the certificate is exact in positive degrees, and in
degree `0` if the object is violated (`RawCertificate.IsExactAt`). From every object with a state
in `acyclic`, it is exact in every degree. -/
structure RawCertificate.IsExactAtStates (states acyclic : List (List (StrandData V numRed))) :
    Prop where
  /-- Exactness at the states of the first list. -/
  isExactAt (Y : KLRWObject P) (hY : Y.toList ∈ states) : cert.IsExactAt hcert Y
  /-- Exactness in every degree at the states of the second list. -/
  isExactInDegree (Y : KLRWObject P) (hY : Y.toList ∈ acyclic) (n : ℕ) :
    (𝕋).IsExactInDegree S (KLRWCat.of θ Y) n

variable {hcert}

/-- Exactness at the states of several pairs of lists is exactness at the states of their
concatenations. -/
lemma RawCertificate.IsExactAtStates.flatMap
    {chunks : List (List (List (StrandData V numRed)) × List (List (StrandData V numRed)))}
    (h : ∀ c ∈ chunks, cert.IsExactAtStates hcert c.1 c.2) :
    cert.IsExactAtStates hcert (chunks.flatMap (·.1)) (chunks.flatMap (·.2)) where
  isExactAt Y hY := by
    obtain ⟨c, hc, hYc⟩ := List.mem_flatMap.1 hY
    exact (h c hc).isExactAt Y hYc
  isExactInDegree Y hY := by
    obtain ⟨c, hc, hYc⟩ := List.mem_flatMap.1 hY
    exact (h c hc).isExactInDegree Y hYc

variable (θ P fuel) in
/-- The check of a list of witnesses of exactness with the lists of their states: every witness
passes `checkStateWitness`, the states of the witnesses are the list `states`, and the states of
the witnesses that are contracting homotopies are the list `acyclic`. -/
def checkStateWitnesses (cert : RawCertificate S V numRed)
    (ws : List (RawStateWitness S V numRed))
    (states acyclic : List (List (StrandData V numRed))) : Bool :=
  ws.all (checkStateWitness θ P fuel cert) && decide (ws.map (·.state) = states) &&
    decide (acyclicStates ws = acyclic)

variable (hcert) in
/-- **Soundness of the check of a list of witnesses.** If the witnesses `ws` pass
`checkStateWitnesses` with the lists `states` and `acyclic`, then the complexes of morphisms are
exact at the states of these lists. -/
theorem RawCertificate.isExactAtStates_of_checkStateWitnesses
    {ws : List (RawStateWitness S V numRed)} {states acyclic : List (List (StrandData V numRed))}
    (h : checkStateWitnesses θ P fuel cert ws states acyclic = true) :
    cert.IsExactAtStates hcert states acyclic := by
  simp only [checkStateWitnesses, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hws, rfl⟩, rfl⟩ := h
  exact ⟨fun Y hY => isExactAt_of_mem_map_state hcert hws hY,
    fun Y hY n => isExactInDegree_of_mem_acyclicStates hcert hws hY n⟩

/-- **Exactness at every object.** Let the complexes of morphisms be exact at the base states
of the lists `base` and `acyclic` (`RawCertificate.IsExactAtStates`), and let the chain of
reductions `reds` pass `checkStateReductionChain`, starting from these states. If the base
states and the states of the reductions are all the states with the strands of a valid state
`st` (`coversAllStates`), then the complexes of morphisms from all objects into the complex of
the certificate are exact. -/
theorem isExactAt_of_checkStateReductions [Hashable V]
    {base acyclic : List (List (StrandData V numRed))}
    (hbase : cert.IsExactAtStates hcert base acyclic)
    {reds : List (RawStateReduction S V numRed)}
    (hreds : checkStateReductionChain θ P fuel (Std.HashSet.ofList acyclic)
      (Std.HashSet.ofList base) reds = true)
    {st : List (StrandData V numRed)} (hst : RawState.IsValid P st = true)
    (hcover : coversAllStates P st (base ++ reds.map (·.state)) = true)
    (Y : KLRWObject P) : cert.IsExactAt hcert Y := by
  have hmem := fun {l : List (List (StrandData V numRed))} {Z : KLRWObject P}
      (hZ : Z.toList ∈ Std.HashSet.ofList l) =>
    List.contains_iff_mem.1 (Std.HashSet.mem_ofList.1 hZ)
  rcases List.mem_append.1 (Y.toList_mem_of_coversAllStates hst hcover) with hY | hY
  · exact hbase.isExactAt Y hY
  · obtain ⟨r, hr, hrY⟩ := List.mem_map.1 hY
    exact isExactAt_of_checkStateReductionChain hcert hreds
      (fun Z hZ n => hbase.isExactInDegree Z (hmem hZ) n)
      (fun Z hZ n => (hbase.isExactAt Z (hmem hZ)).1 n) hr hrY.symm

end States

end KLRW.Certificate
