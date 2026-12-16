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

through base states `Z_i` (`IdempotentSumComplex.IsExactInDegree.of_sum_comp_eq_id`). Such a
factorization is a raw element, each of whose words passes through a base state, and the check
is one straightening.

A comparison with the Koszul complex shows exactness in positive degrees only, so there are two
kinds of reductions: through base states with a contracting homotopy, for any state, and through
arbitrary base states, for a state that is not violated (where exactness in degree `0` is not
needed).

## Main definitions

* `KLRW.Certificate.passesThrough`: the test whether a raw word passes through a state of a
  list.
* `KLRW.Certificate.RawStateReduction`, `KLRW.Certificate.checkStateReduction`: a factorization
  of the identity of a state through base states, and its check.

## Main statements

* `KLRW.Certificate.isExactAt_of_checkStateReduction`: soundness of the check of a reduction.
* `KLRW.Certificate.isExactAt_of_checkStateReductions`: exactness at every object, from checked
  witnesses at the base states and checked reductions of all other states
  (`KLRW.Straightening.allStates`).

The checks are Boolean functions. This file does not evaluate them; a file that evaluates them
with `native_decide` must say so (see `AGENTS.md`).
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory CategoryTheory.IdempotentSumComplex KLRW.Straightening

variable {S V : Type*} {numRed : ℕ}

variable (S V numRed) in
/-- A reduction of a state: a raw element `fac` of endomorphisms of the state, meant to be the
identity of the state, each of whose words passes through a base state. -/
structure RawStateReduction where
  /-- The state that is reduced. -/
  state : List (StrandData V numRed)
  /-- The factorization of the identity of the state through the base states. -/
  fac : RawElt S V numRed

/-- The states of the witnesses that are contracting homotopies. At these states the complex of
morphisms into the complex of a certificate is exact in every degree, degree `0` included. -/
def acyclicStates (ws : List (RawStateWitness S V numRed)) : List (List (StrandData V numRed)) :=
  ws.filterMap fun w =>
    match w with
    | .homotopy hom => some hom.state
    | .comparison _ => none

variable [DecidableEq V]

/-- Whether a raw word passes through one of the states of the list `base`: the state reached
after some of its first generators (none, or all of them, included) is in the list. -/
def passesThrough (base : List (List (StrandData V numRed))) (w : RawWord V numRed) : Bool :=
  w.gens.tails.any fun g => base.contains (endState w.src g)

variable [Fintype V] {Γ : SimpleGraph V} [CommRing S] [DecidableRel Γ.Adj] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed} {fuel : ℕ}
variable {cert : RawCertificate S V numRed}

variable (θ P fuel) in
/-- The check of a reduction of a state `Y`: the words of the factorization go from `Y` to `Y`,
the factorization straightens to the identity of `Y`, and either all its words pass through a
state of the list `acyclic`, or `Y` is not violated and all its words pass through a state of
the list `base`. -/
def checkStateReduction (acyclic base : List (List (StrandData V numRed)))
    (r : RawStateReduction S V numRed) : Bool :=
  RawElt.IsFromTo r.state r.state r.fac &&
    (normalize θ P fuel (r.fac.sub [(1, ⟨r.state, []⟩)])).IsZero &&
    ((r.fac.all fun t => passesThrough acyclic t.2) ||
      (!isViolatedRaw r.state && r.fac.all fun t => passesThrough base t.2))

variable (hcert : cert.check θ P fuel = true)

local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P fuel hcert

section Factorization

variable {base : List (List (StrandData V numRed))} {n : ℕ} {Y : KLRWObject P}

/-- A raw word from `Y` to `Y` that passes through a state at which the complex of morphisms is
exact in degree `n` acts by zero on the homology in degree `n` of the complex of morphisms
from `Y`. -/
lemma exists_mem_homologyAnnihilator_of_passesThrough
    (hbase : ∀ Z : KLRWObject P, Z.toList ∈ base → (𝕋).IsExactInDegree S (KLRWCat.of θ Z) n)
    {w : RawWord V numRed} (hs : w.src = Y.toList) (ht : w.target? = some Y.toList)
    (h : passesThrough base w = true) :
    ∃ e ∈ (𝕋).homologyAnnihilator S (KLRWCat.of θ Y) n, e.val = w.interp θ P := by
  obtain ⟨g₁, hg, hmem⟩ := List.any_eq_true.1 h
  obtain ⟨g₂, hg₂⟩ := (List.mem_tails _ _).1 hg
  rw [RawWord.target?, hs, runGens_toList_eq_some_iff, ← hg₂] at ht
  obtain ⟨ops, hops, hend⟩ := ht
  obtain ⟨o₂, o₁, ho₂, ho₁, rfl⟩ := toOps?_append_eq_some_iff.1 hops
  rw [strandGenSeqEnd_append] at hend
  rw [hs, endState_toList Y ho₁, List.contains_iff_mem] at hmem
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
    (hbase : ∀ Z : KLRWObject P, Z.toList ∈ base → (𝕋).IsExactInDegree S (KLRWCat.of θ Z) n)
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
    (hbase : ∀ Z : KLRWObject P, Z.toList ∈ base → (𝕋).IsExactInDegree S (KLRWCat.of θ Z) n)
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

variable {acyclic base : List (List (StrandData V numRed))}

/-- **Soundness of the check of a reduction.** Let the complexes of morphisms from the states of
the list `acyclic` be exact in all degrees, and those from the states of the list `base` in
positive degrees. A reduction of the state of `Y` that passes `checkStateReduction` shows that
the complex of morphisms from `Y` is exact. -/
theorem isExactAt_of_checkStateReduction
    (hacyclic : ∀ Z : KLRWObject P, Z.toList ∈ acyclic →
      ∀ n, (𝕋).IsExactInDegree S (KLRWCat.of θ Z) n)
    (hbase : ∀ Z : KLRWObject P, Z.toList ∈ base →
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

/-- **Exactness at every object.** Let every witness of the list `ws` pass
`checkStateWitness`, and let every reduction of the list `reds` pass `checkStateReduction`,
through the states of the witnesses. If the states of the witnesses and of the reductions cover
the list `allStates` of all states with the strands of a valid state `st`, then the complexes of
morphisms from all objects into the complex of the certificate are exact. -/
theorem isExactAt_of_checkStateReductions {reds : List (RawStateReduction S V numRed)}
    (hreds : ∀ r ∈ reds,
      checkStateReduction θ P fuel (acyclicStates ws) (ws.map (·.state)) r = true)
    {st : List (StrandData V numRed)} (hst : RawState.IsValid P st = true)
    (hcover : ((allStates P st).all fun s =>
      (ws.map (·.state)).contains s || (reds.map (·.state)).contains s) = true)
    (Y : KLRWObject P) : cert.IsExactAt hcert Y := by
  have hY := List.all_eq_true.1 hcover _ (Y.toList_mem_allStates hst)
  rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem, List.mem_map,
    List.mem_map] at hY
  obtain ⟨w, hw, hwY⟩ | ⟨r, hr, hrY⟩ := hY
  · exact isExactAt_of_checkStateWitness hcert hwY.symm (hws w hw)
  · refine isExactAt_of_checkStateReduction hcert
      (fun Z hZ n => isExactInDegree_of_mem_acyclicStates hcert hws hZ n) (fun Z hZ n => ?_)
      hrY.symm (hreds r hr)
    obtain ⟨w, hw, hwZ⟩ := List.mem_map.1 hZ
    exact (isExactAt_of_checkStateWitness hcert hwZ.symm (hws w hw)).1 n

end Reduction

end KLRW.Certificate
