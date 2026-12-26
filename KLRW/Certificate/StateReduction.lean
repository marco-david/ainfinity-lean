/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Resolution
public import KLRW.Straightening.AllStates
public import KLRW.Straightening.BaseChange

/-! # Reduction of the states of a certificate

For the projective resolution of a certificate (`KLRW/Certificate/Resolution.lean`), the complex
of morphisms from every object `Y` into the complex of the certificate has to be exact. A
witness of exactness (a contracting homotopy, possibly modulo the dots, or a comparison with
the Koszul complex) is expensive to check. This file reduces the objects to a few *base states*
with witnesses: at every other state `Y`, exactness follows from a factorization of the
identity,

$$ e_Y = \sum_i c_i \, u_i v_i, \qquad v_i : Y \to Z_i, \quad u_i : Z_i \to Y, $$

through states `Z_i` at which exactness is known
(`KLRW.Certificate.isExactInDegree_of_all_passesThrough`). Such a factorization is a raw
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
* `KLRW.Certificate.acyclicStatesOfChain`, `KLRW.Certificate.nonAcyclicStates`: the states at
  which a chain of reductions shows exactness in every degree, and the other states of a
  covering, at which exactness in degree `0` is not shown (for the cup modules: the cup state and
  the states reduced to it).

## Main statements

* `KLRW.Certificate.isExactInDegree_of_all_passesThrough`: exactness in one degree from a raw
  factorization of the identity, for any complex of formal direct summands.
* `KLRW.Certificate.isExactAt_of_checkStateReduction`: soundness of the check of a reduction.
* `KLRW.Certificate.isExactAt_of_checkStateReductionChain`: soundness of the check of a chain.
  The stronger `KLRW.Certificate.isExactAt_and_isExactInDegree_of_checkStateReductionChain` also
  gives exactness in every degree at the states of `acyclicStatesOfChain`.
* `KLRW.Certificate.RawCertificate.isExactAt_of_checkStateReductions`: exactness at every
  object, from checked witnesses at the base states and a checked chain of reductions of all
  other states (`KLRW.Straightening.coversAllStates`).
* `KLRW.Certificate.RawCertificate.isExactInDegree_of_not_mem_nonAcyclicStates`: from the same
  data, exactness in every degree, degree `0` included, at every state that is not one of the
  `nonAcyclicStates`.

The checks are Boolean functions. This file does not evaluate them; a file that evaluates them
with `native_decide` must say so (see `AGENTS.md`).
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory CategoryTheory.IdempotentSumComplex KLRW.Straightening

/-- An element of the table made from a list is in the list. -/
lemma _root_.Std.HashSet.mem_of_mem_ofList {α : Type*} [BEq α] [LawfulBEq α] [Hashable α]
    {l : List α} {a : α} (h : a ∈ Std.HashSet.ofList l) : a ∈ l :=
  List.contains_iff_mem.1 (Std.HashSet.mem_ofList.1 h)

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

/-- The states of the witnesses that are contracting homotopies, or contracting homotopies modulo
the dots. At these states the complex of morphisms into the complex of a certificate is exact in
every degree, degree `0` included. -/
def acyclicStates (ws : List (RawStateWitness S V numRed)) : List (List (StrandData V numRed)) :=
  ws.filterMap fun w =>
    match w with
    | .homotopy hom => some hom.state
    | .homotopyModDots hom _ => some hom.state
    | .comparison _ => none

/-- Whether a raw word passes through a state that satisfies the test `base`: the state reached
after some final segment of `w.gens` (the generators that are applied first; none or all of them
included) does. -/
def passesThrough (base : List (StrandData V numRed) → Bool) (w : RawWord V numRed) : Bool :=
  w.gens.tails.any fun g => base (endState w.src g)

variable [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [CommRing S] [DecidableRel Γ.Adj]
variable [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {cert : RawCertificate S V numRed}

variable (θ P) in
/-- The check of a reduction of a state `Y`: the words of the factorization go from `Y` to `Y`,
the factorization straightens to the identity of `Y`, and either all its words pass through a
state that satisfies `acyclic`, or `Y` is not violated and all its words pass through a state
that satisfies `base`. -/
def checkStateReduction (acyclic base : List (StrandData V numRed) → Bool)
    (r : RawStateReduction S V numRed) : Bool :=
  RawElt.isFromTo r.state r.state r.fac &&
    (normalize θ P (r.fac.sub [(1, ⟨r.state, []⟩)])).isZero &&
    ((r.fac.all fun t => passesThrough acyclic t.2) ||
      (!isViolatedRaw r.state && r.fac.all fun t => passesThrough base t.2))

/-! ## Factorizations of the identity

The statements of this section are about any complex of formal direct summands of a KLRW
category, over any ring of coefficients. -/

section Factorization

variable {T : Type*} [CommRing T] {θ' : KLRWParams T Γ}
variable {𝕋' : IdempotentSumComplex (KLRWCat θ' P)}
variable {base : List (StrandData V numRed) → Bool} {n : ℕ} {Y : KLRWObject P}

omit [DecidableEq S] [DecidableRel Γ.Adj] in
/-- A raw word from `Y` to `Y` that passes through a state at which the complex of morphisms is
exact in degree `n` acts by zero on the homology in degree `n` of the complex of morphisms
from `Y`. -/
lemma exists_mem_homologyAnnihilator_of_passesThrough
    (hbase : ∀ Z : KLRWObject P, base Z.toList = true →
      𝕋'.IsExactInDegree T (KLRWCat.of θ' Z) n)
    {w : RawWord V numRed} (hs : w.src = Y.toList) (ht : w.target? = some Y.toList)
    (h : passesThrough base w = true) :
    ∃ e ∈ 𝕋'.homologyAnnihilator T (KLRWCat.of θ' Y) n, e.val = w.interp θ' P := by
  obtain ⟨g₁, hg, hmem⟩ := List.any_eq_true.1 h
  obtain ⟨g₂, hg₂⟩ := (List.mem_tails _ _).1 hg
  rw [RawWord.target?, hs, runGens_toList_eq_some_iff, ← hg₂] at ht
  obtain ⟨ops, hops, hend⟩ := ht
  obtain ⟨o₂, o₁, ho₂, ho₁, rfl⟩ := toOps?_append_eq_some_iff.1 hops
  rw [strandGenSeqEnd_append] at hend
  rw [hs, endState_toList Y ho₁] at hmem
  have hu : interpGens θ' (strandGenSeqEnd Y o₁) g₂ ∈ klrwHom θ' (strandGenSeqEnd Y o₁) Y := by
    have := interpGens_mem_klrwHom θ' (M := strandGenSeqEnd Y o₁) ho₂
    rwa [KLRWObject.toList_injective hend] at this
  let v : KLRWCat.of θ' Y ⟶ KLRWCat.of θ' (strandGenSeqEnd Y o₁) :=
    ⟨interpGens θ' Y g₁, interpGens_mem_klrwHom θ' ho₁⟩
  let u : KLRWCat.of θ' (strandGenSeqEnd Y o₁) ⟶ KLRWCat.of θ' Y := ⟨_, hu⟩
  refine ⟨v ≫ u, comp_mem_homologyAnnihilator (hbase _ hmem) v u, ?_⟩
  rw [KLRWCat.comp_val, RawWord.interp_of_src_eq θ' hs, ← hg₂, interpGens_append θ' ho₁]

omit [DecidableEq S] [DecidableRel Γ.Adj] in
/-- A raw element from `Y` to `Y`, all of whose words pass through a state at which the complex
of morphisms is exact in degree `n`, acts by zero on the homology in degree `n` of the complex of
morphisms from `Y`. -/
lemma exists_mem_homologyAnnihilator_of_all_passesThrough
    (hbase : ∀ Z : KLRWObject P, base Z.toList = true →
      𝕋'.IsExactInDegree T (KLRWCat.of θ' Z) n)
    {x : RawElt T V numRed} (hx : RawElt.isFromTo Y.toList Y.toList x = true)
    (h : (x.all fun t => passesThrough base t.2) = true) :
    ∃ e ∈ 𝕋'.homologyAnnihilator T (KLRWCat.of θ' Y) n, e.val = RawElt.interp θ' P x := by
  induction x with
  | nil => exact ⟨0, zero_mem _, KLRWCat.zero_val⟩
  | cons t x ih =>
    simp only [RawElt.isFromTo, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hx
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨e₁, he₁, hv₁⟩ :=
      exists_mem_homologyAnnihilator_of_passesThrough hbase hx.1.1 hx.1.2 h.1
    obtain ⟨e₂, he₂, hv₂⟩ := ih hx.2 h.2
    refine ⟨t.1 • e₁ + e₂, add_mem (Submodule.smul_mem _ _ he₁) he₂, ?_⟩
    rw [RawElt.interp_cons, ← hv₁, ← hv₂]
    rfl

omit [DecidableEq S] [DecidableRel Γ.Adj] in
/-- **Exactness from a raw factorization of the identity.** If a raw element from `Y` to `Y` is
the identity of `Y`, and all its words pass through states at which the complex of morphisms is
exact in degree `n`, then the complex of morphisms from `Y` is exact in degree `n`. -/
theorem isExactInDegree_of_all_passesThrough
    (hbase : ∀ Z : KLRWObject P, base Z.toList = true →
      𝕋'.IsExactInDegree T (KLRWCat.of θ' Z) n)
    {x : RawElt T V numRed} (hx : RawElt.isFromTo Y.toList Y.toList x = true)
    (hid : RawElt.interp θ' P x = idemMorph θ' Y)
    (h : (x.all fun t => passesThrough base t.2) = true) :
    𝕋'.IsExactInDegree T (KLRWCat.of θ' Y) n := by
  obtain ⟨e, he, hv⟩ := exists_mem_homologyAnnihilator_of_all_passesThrough hbase hx h
  rw [isExactInDegree_iff_id_mem]
  rwa [show 𝟙 (KLRWCat.of θ' Y) = e from KLRWCat.hom_ext (by rw [KLRWCat.id_val, hv, hid])]

end Factorization

/-! ## Reductions

A reduction is checked over the ring `S`, with the parameters `θ`. Its factorization of the
identity holds over every ring `T` with a homomorphism `f : S →+* T`, for the parameters
`θ.map f`. So a checked reduction shows exactness for the complexes of formal direct summands of
the KLRW category over `T`. The ring `S` itself is the case `f = RingHom.id S`. -/

section Reduction

variable {T : Type*} [CommRing T] {f : S →+* T} {θ' : KLRWParams T Γ} (hθ : θ.map f = θ')
variable (𝕋' : IdempotentSumComplex (KLRWCat θ' P))
variable {acyclic base : List (StrandData V numRed) → Bool}

include hθ in
/-- The factorization of a reduction that passes `checkStateReduction`, with its coefficients
mapped by `f`, is the identity of the state, for the parameters `θ.map f`. -/
lemma interp_mapCoeff_fac_of_checkStateReduction {r : RawStateReduction S V numRed}
    {Y : KLRWObject P} (hY : Y.toList = r.state)
    (hr : checkStateReduction θ P acyclic base r = true) :
    RawElt.interp θ' P (r.fac.mapCoeff f) = idemMorph θ' Y := by
  subst hθ
  rw [checkStateReduction, ← hY, Bool.and_eq_true, Bool.and_eq_true] at hr
  have hi := interp_eq_zero_of_isZero_normalize θ hr.1.2
  rw [RawElt.interp_sub, sub_eq_zero, RawElt.interp_one_nil] at hi
  rw [RawElt.interp_mapCoeff, hi, KLRWAlg.baseChange_idemMorph]

include hθ in
/-- A reduction that passes `checkStateReduction`, all of whose words pass through states at
which the complex of morphisms is exact in degree `n`, shows exactness in degree `n`. -/
theorem isExactInDegree_of_checkStateReduction {through : List (StrandData V numRed) → Bool}
    {n : ℕ} (hthrough : ∀ Z : KLRWObject P, through Z.toList = true →
      𝕋'.IsExactInDegree T (KLRWCat.of θ' Z) n)
    {r : RawStateReduction S V numRed} {Y : KLRWObject P} (hY : Y.toList = r.state)
    (hr : checkStateReduction θ P acyclic base r = true)
    (h : (r.fac.all fun t => passesThrough through t.2) = true) :
    𝕋'.IsExactInDegree T (KLRWCat.of θ' Y) n := by
  have hid := interp_mapCoeff_fac_of_checkStateReduction hθ hY hr
  rw [checkStateReduction, ← hY, Bool.and_eq_true, Bool.and_eq_true] at hr
  refine isExactInDegree_of_all_passesThrough hthrough ?_ hid ?_
  · rw [← hr.1.1]
    exact List.all_map
  · rw [← h]
    exact List.all_map

include hθ in
/-- **Soundness of the check of a reduction.** Let the complexes of morphisms from the states
that satisfy `acyclic` be exact in all degrees, and those from the states that satisfy `base` in
positive degrees. A reduction of the state of `Y` that passes `checkStateReduction` shows that
the complex of morphisms from `Y` is exact. -/
theorem isExactAt_of_checkStateReduction
    (hacyclic : ∀ Z : KLRWObject P, acyclic Z.toList = true →
      ∀ n, 𝕋'.IsExactInDegree T (KLRWCat.of θ' Z) n)
    (hbase : ∀ Z : KLRWObject P, base Z.toList = true →
      ∀ n, 𝕋'.IsExactInDegree T (KLRWCat.of θ' Z) (n + 1))
    {r : RawStateReduction S V numRed} {Y : KLRWObject P} (hY : Y.toList = r.state)
    (hr : checkStateReduction θ P acyclic base r = true) : IsExactAt 𝕋' Y := by
  have hr' := hr
  rw [checkStateReduction, ← hY, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true'] at hr'
  obtain ⟨-, h | ⟨hv, h⟩⟩ := hr'
  · exact ⟨fun n => isExactInDegree_of_checkStateReduction hθ 𝕋'
        (fun Z hZ => hacyclic Z hZ (n + 1)) hY hr h,
      fun _ => isExactInDegree_of_checkStateReduction hθ 𝕋' (fun Z hZ => hacyclic Z hZ 0) hY hr h⟩
  · refine ⟨fun n => isExactInDegree_of_checkStateReduction hθ 𝕋'
      (fun Z hZ => hbase Z hZ n) hY hr h, fun hviol => ?_⟩
    rw [← isViolatedRaw_toList, hv] at hviol
    exact absurd hviol Bool.false_ne_true

end Reduction

section Chain

variable [Hashable V]

variable (θ P) in
/-- The check of a chain of reductions. Each reduction is checked by `checkStateReduction`,
through the states of the tables `acyclic` and `base`; then its state is added to `base`, and
also to `acyclic` if all words of the reduction pass through states of `acyclic`. Not
specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkStateReductionChain (acyclic base : Std.HashSet (List (StrandData V numRed))) :
    List (RawStateReduction S V numRed) → Bool
  | [] => true
  | r :: rs =>
    checkStateReduction θ P acyclic.contains base.contains r &&
      if r.fac.all fun t => passesThrough acyclic.contains t.2 then
        checkStateReductionChain (acyclic.insert r.state) (base.insert r.state) rs
      else checkStateReductionChain acyclic (base.insert r.state) rs

/-- The table of the states at which a chain of reductions shows exactness in every degree,
degree `0` included: the states of the table `acyclic`, and the states of the reductions all of
whose words pass through states of the table built so far. This is the table `acyclic` with
which `checkStateReductionChain` ends. -/
def acyclicStatesOfChain (acyclic : Std.HashSet (List (StrandData V numRed))) :
    List (RawStateReduction S V numRed) → Std.HashSet (List (StrandData V numRed))
  | [] => acyclic
  | r :: rs =>
    if r.fac.all fun t => passesThrough acyclic.contains t.2 then
      acyclicStatesOfChain (acyclic.insert r.state) rs
    else acyclicStatesOfChain acyclic rs

/-- The states of the covering `base ++ reds` at which the reductions do not show exactness in
degree `0`: those outside the table `acyclicStatesOfChain` that starts from `acyclic`. The name is
short for "not shown to be acyclic". If the checks pass, the complex of morphisms is exact in every
degree at all other states (`isExactInDegree_of_not_mem_nonAcyclicStates`). For the cup modules
these are the cup state and the states reduced to it. The `let` makes compiled code compute the
table once. -/
def nonAcyclicStates (base acyclic : List (List (StrandData V numRed)))
    (reds : List (RawStateReduction S V numRed)) : List (List (StrandData V numRed)) :=
  let table := acyclicStatesOfChain (Std.HashSet.ofList acyclic) reds
  (base ++ reds.map (·.state)).filter fun st => !table.contains st

omit [DecidableRel Γ.Adj] [DecidableEq S] [CommRing S] in
/-- A property of the objects that holds at the states of a table and at the state `st` holds
at the states of the table with `st` added. -/
lemma forall_toList_mem_insert {p : KLRWObject P → Prop}
    {tbl : Std.HashSet (List (StrandData V numRed))} {st : List (StrandData V numRed)}
    (hst : ∀ Z : KLRWObject P, Z.toList = st → p Z)
    (htbl : ∀ Z : KLRWObject P, Z.toList ∈ tbl → p Z) (Z : KLRWObject P)
    (hZ : Z.toList ∈ tbl.insert st) : p Z :=
  (Std.HashSet.mem_insert.1 hZ).elim (fun h => hst Z (eq_of_beq h).symm) (htbl Z)

variable {T : Type*} [CommRing T] {f : S →+* T} {θ' : KLRWParams T Γ} (hθ : θ.map f = θ')
variable (𝕋' : IdempotentSumComplex (KLRWCat θ' P))
variable {acyclic base : Std.HashSet (List (StrandData V numRed))}

include hθ in
/-- **Soundness of the check of a chain of reductions, with the acyclic states.** Let the
complexes of morphisms from the states of the table `acyclic` be exact in all degrees, and those
from the states of the table `base` in positive degrees. If a chain of reductions passes
`checkStateReductionChain`, the complex of morphisms from the state of each of its reductions is
exact, and the complex of morphisms from each state of the table `acyclicStatesOfChain` is exact
in every degree. -/
theorem isExactAt_and_isExactInDegree_of_checkStateReductionChain
    {reds : List (RawStateReduction S V numRed)}
    (hreds : checkStateReductionChain θ P acyclic base reds = true)
    (hacyclic : ∀ Z : KLRWObject P, Z.toList ∈ acyclic →
      ∀ n, 𝕋'.IsExactInDegree T (KLRWCat.of θ' Z) n)
    (hbase : ∀ Z : KLRWObject P, Z.toList ∈ base →
      ∀ n, 𝕋'.IsExactInDegree T (KLRWCat.of θ' Z) (n + 1)) :
    (∀ r ∈ reds, ∀ Y : KLRWObject P, Y.toList = r.state → IsExactAt 𝕋' Y) ∧
      ∀ Z : KLRWObject P, Z.toList ∈ acyclicStatesOfChain acyclic reds →
        ∀ n, 𝕋'.IsExactInDegree T (KLRWCat.of θ' Z) n := by
  induction reds generalizing acyclic base with
  | nil => exact ⟨fun r hr => absurd hr List.not_mem_nil, hacyclic⟩
  | cons r₀ rs ih =>
    rw [checkStateReductionChain, Bool.and_eq_true] at hreds
    have hac := fun (Z : KLRWObject P) (hZ : acyclic.contains Z.toList = true) =>
      hacyclic Z (Std.HashSet.mem_iff_contains.2 hZ)
    have hex := fun (Z : KLRWObject P) (hZ : Z.toList = r₀.state) =>
      isExactAt_of_checkStateReduction hθ 𝕋' hac
        (fun W hW => hbase W (Std.HashSet.mem_iff_contains.2 hW)) hZ hreds.1
    have hb := forall_toList_mem_insert (fun Z hZ => (hex Z hZ).1) hbase
    rw [List.forall_mem_cons, and_assoc, acyclicStatesOfChain]
    refine ⟨hex, ?_⟩
    split_ifs at hreds ⊢ with hall
    · exact ih hreds.2 (forall_toList_mem_insert (fun Z hZ n =>
        isExactInDegree_of_checkStateReduction hθ 𝕋' (fun W hW => hac W hW n) hZ hreds.1 hall)
        hacyclic) hb
    · exact ih hreds.2 hacyclic hb

include hθ in
/-- **Soundness of the check of a chain of reductions.** Let the complexes of morphisms from the
states of the table `acyclic` be exact in all degrees, and those from the states of the table
`base` in positive degrees. If a chain of reductions passes `checkStateReductionChain`, the
complex of morphisms from the state of each of its reductions is exact. -/
theorem isExactAt_of_checkStateReductionChain {reds : List (RawStateReduction S V numRed)}
    (hreds : checkStateReductionChain θ P acyclic base reds = true)
    (hacyclic : ∀ Z : KLRWObject P, Z.toList ∈ acyclic →
      ∀ n, 𝕋'.IsExactInDegree T (KLRWCat.of θ' Z) n)
    (hbase : ∀ Z : KLRWObject P, Z.toList ∈ base →
      ∀ n, 𝕋'.IsExactInDegree T (KLRWCat.of θ' Z) (n + 1))
    {r : RawStateReduction S V numRed} (hr : r ∈ reds) {Y : KLRWObject P}
    (hY : Y.toList = r.state) : IsExactAt 𝕋' Y :=
  (isExactAt_and_isExactInDegree_of_checkStateReductionChain hθ 𝕋' hreds hacyclic hbase).1 r hr
    Y hY

include hθ in
/-- `isExactAt_and_isExactInDegree_of_checkStateReductionChain` for tables made from lists of
states. -/
lemma isExactAt_and_isExactInDegree_of_checkStateReductionChain_ofList
    {base acyclic : List (List (StrandData V numRed))}
    (hbase : ∀ Y : KLRWObject P, Y.toList ∈ base → IsExactAt 𝕋' Y)
    (hacyclic : ∀ Y : KLRWObject P, Y.toList ∈ acyclic →
      ∀ n, 𝕋'.IsExactInDegree T (KLRWCat.of θ' Y) n)
    {reds : List (RawStateReduction S V numRed)}
    (hreds : checkStateReductionChain θ P (Std.HashSet.ofList acyclic)
      (Std.HashSet.ofList base) reds = true) :
    (∀ r ∈ reds, ∀ Y : KLRWObject P, Y.toList = r.state → IsExactAt 𝕋' Y) ∧
      ∀ Z : KLRWObject P, Z.toList ∈ acyclicStatesOfChain (Std.HashSet.ofList acyclic) reds →
        ∀ n, 𝕋'.IsExactInDegree T (KLRWCat.of θ' Z) n :=
  isExactAt_and_isExactInDegree_of_checkStateReductionChain hθ 𝕋' hreds
    (fun Z hZ => hacyclic Z (Std.HashSet.mem_of_mem_ofList hZ))
    fun Z hZ => (hbase Z (Std.HashSet.mem_of_mem_ofList hZ)).1

include hθ in
/-- **Exactness at every object, from a chain of reductions.** Let the complexes of morphisms
from the states of the list `base` be exact (`KLRW.IsExactAt`), and those from the states of the
list `acyclic` in every degree. Let the chain of reductions `reds` pass
`checkStateReductionChain`, starting from these states. If the states of `base` and of the
reductions are all the states with the strands of a valid state `st` (`coversAllStates`), then
the complexes of morphisms from all objects are exact. -/
theorem isExactAt_of_coversAllStates {base acyclic : List (List (StrandData V numRed))}
    (hbase : ∀ Y : KLRWObject P, Y.toList ∈ base → IsExactAt 𝕋' Y)
    (hacyclic : ∀ Y : KLRWObject P, Y.toList ∈ acyclic →
      ∀ n, 𝕋'.IsExactInDegree T (KLRWCat.of θ' Y) n)
    {reds : List (RawStateReduction S V numRed)}
    (hreds : checkStateReductionChain θ P (Std.HashSet.ofList acyclic)
      (Std.HashSet.ofList base) reds = true)
    {st : List (StrandData V numRed)} (hst : RawState.isValid P st = true)
    (hcover : coversAllStates P st (base ++ reds.map (·.state)) = true)
    (Y : KLRWObject P) : IsExactAt 𝕋' Y := by
  rcases List.mem_append.1 (Y.toList_mem_of_coversAllStates hst hcover) with hY | hY
  · exact hbase Y hY
  · obtain ⟨r, hr, hrY⟩ := List.mem_map.1 hY
    exact (isExactAt_and_isExactInDegree_of_checkStateReductionChain_ofList hθ 𝕋' hbase hacyclic
      hreds).1 r hr Y hrY.symm

include hθ in
/-- **Exactness in every degree outside the non-acyclic states.** Under the hypotheses of
`isExactAt_of_coversAllStates`, the complex of morphisms from every object whose state is not
one of the `nonAcyclicStates` is exact in every degree, degree `0` included. -/
theorem isExactInDegree_of_not_mem_nonAcyclicStates
    {base acyclic : List (List (StrandData V numRed))}
    (hbase : ∀ Y : KLRWObject P, Y.toList ∈ base → IsExactAt 𝕋' Y)
    (hacyclic : ∀ Y : KLRWObject P, Y.toList ∈ acyclic →
      ∀ n, 𝕋'.IsExactInDegree T (KLRWCat.of θ' Y) n)
    {reds : List (RawStateReduction S V numRed)}
    (hreds : checkStateReductionChain θ P (Std.HashSet.ofList acyclic)
      (Std.HashSet.ofList base) reds = true)
    {st : List (StrandData V numRed)} (hst : RawState.isValid P st = true)
    (hcover : coversAllStates P st (base ++ reds.map (·.state)) = true)
    {Y : KLRWObject P} (hY : Y.toList ∉ nonAcyclicStates base acyclic reds) (n : ℕ) :
    𝕋'.IsExactInDegree T (KLRWCat.of θ' Y) n := by
  refine (isExactAt_and_isExactInDegree_of_checkStateReductionChain_ofList hθ 𝕋' hbase hacyclic
    hreds).2 Y ?_ n
  by_contra h
  refine hY (List.mem_filter.2 ⟨Y.toList_mem_of_coversAllStates hst hcover, ?_⟩)
  rwa [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ← Std.HashSet.mem_iff_contains]

end Chain

/-! ## The base states of a certificate -/

variable (hcert : cert.check θ P = true)

local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

section States

variable (cert) in
/-- Witnesses of exactness for the complex of the certificate: a `KLRW.HasExactnessWitness` at
every object with a state in `states`, and a contracting homotopy at every object with a state in
`acyclic`. The witnesses are kept, not only exactness, because they have a base change
(`KLRW/Certificate/ResolutionBaseChange.lean`). -/
structure RawCertificate.HasWitnessesAtStates
    (states acyclic : List (List (StrandData V numRed))) : Prop where
  /-- A witness of exactness at the states of the first list. -/
  hasExactnessWitness (Y : KLRWObject P) (hY : Y.toList ∈ states) : HasExactnessWitness (𝕋) Y
  /-- A contracting homotopy at the states of the second list. -/
  hasContractingHomotopy (Y : KLRWObject P) (hY : Y.toList ∈ acyclic) :
    (𝕋).HasContractingHomotopy S (KLRWCat.of θ Y)

variable {hcert}

/-- The complexes of morphisms are exact at the states of the first list. -/
lemma RawCertificate.HasWitnessesAtStates.isExactAt
    {states acyclic : List (List (StrandData V numRed))}
    (h : cert.HasWitnessesAtStates hcert states acyclic) (Y : KLRWObject P)
    (hY : Y.toList ∈ states) : IsExactAt (𝕋) Y :=
  (h.hasExactnessWitness Y hY).isExactAt

/-- Witnesses at the states of several pairs of lists are witnesses at the states of their
concatenations. -/
lemma RawCertificate.HasWitnessesAtStates.flatMap
    {chunks : List (List (List (StrandData V numRed)) × List (List (StrandData V numRed)))}
    (h : ∀ c ∈ chunks, cert.HasWitnessesAtStates hcert c.1 c.2) :
    cert.HasWitnessesAtStates hcert (chunks.flatMap (·.1)) (chunks.flatMap (·.2)) where
  hasExactnessWitness Y hY := by
    obtain ⟨c, hc, hYc⟩ := List.mem_flatMap.1 hY
    exact (h c hc).hasExactnessWitness Y hYc
  hasContractingHomotopy Y hY := by
    obtain ⟨c, hc, hYc⟩ := List.mem_flatMap.1 hY
    exact (h c hc).hasContractingHomotopy Y hYc

variable (θ P) in
/-- The check of a list of witnesses of exactness with the lists of their states: every witness
passes `checkStateWitness`, the states of the witnesses are the list `states`, and the states of
the witnesses that are contracting homotopies are the list `acyclic`. Not specialized, like
`RawCertificate.check`. -/
@[nospecialize]
def checkStateWitnesses (cert : RawCertificate S V numRed)
    (ws : List (RawStateWitness S V numRed))
    (states acyclic : List (List (StrandData V numRed))) : Bool :=
  ws.all (checkStateWitness θ P cert) && decide (ws.map (·.state) = states) &&
    decide (acyclicStates ws = acyclic)

variable (hcert) in
/-- **Soundness of the check of a list of witnesses.** If the witnesses `ws` pass
`checkStateWitnesses` with the lists `states` and `acyclic`, then they are witnesses of
exactness of the complexes of morphisms at the states of these lists. -/
theorem RawCertificate.hasWitnessesAtStates_of_checkStateWitnesses
    {ws : List (RawStateWitness S V numRed)} {states acyclic : List (List (StrandData V numRed))}
    (h : checkStateWitnesses θ P cert ws states acyclic = true) :
    cert.HasWitnessesAtStates hcert states acyclic := by
  simp only [checkStateWitnesses, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hws, rfl⟩, rfl⟩ := h
  refine ⟨fun Y hY => ?_, fun Y hY => ?_⟩
  · obtain ⟨w, hw, hwY⟩ := List.mem_map.1 hY
    exact hasExactnessWitness_of_checkStateWitness hcert hwY.symm (hws w hw)
  · obtain ⟨w, hw, hwY⟩ := List.mem_filterMap.1 hY
    cases w with
    | homotopy hom =>
      exact hasContractingHomotopy_of_checkStateWitness hcert (Option.some.inj hwY).symm
        (hws _ hw)
    | homotopyModDots hom b =>
      exact hasContractingHomotopy_of_checkStateWitness_homotopyModDots hcert
        (Option.some.inj hwY).symm (hws _ hw)
    | comparison c => exact absurd hwY (Option.some_ne_none _).symm

/-- **Exactness at every object.** Let the base states of the lists `base` and `acyclic` have
witnesses of exactness (`RawCertificate.HasWitnessesAtStates`), and let the chain of reductions
`reds` pass `checkStateReductionChain`, starting from these states. If the base states and the
states of the reductions are all the states with the strands of a valid state `st`
(`coversAllStates`), then the complexes of morphisms from all objects into the complex of the
certificate are exact. -/
theorem RawCertificate.isExactAt_of_checkStateReductions [Hashable V]
    {base acyclic : List (List (StrandData V numRed))}
    (hbase : cert.HasWitnessesAtStates hcert base acyclic)
    {reds : List (RawStateReduction S V numRed)}
    (hreds : checkStateReductionChain θ P (Std.HashSet.ofList acyclic)
      (Std.HashSet.ofList base) reds = true)
    {st : List (StrandData V numRed)} (hst : RawState.isValid P st = true)
    (hcover : coversAllStates P st (base ++ reds.map (·.state)) = true)
    (Y : KLRWObject P) : IsExactAt (𝕋) Y :=
  isExactAt_of_coversAllStates (f := RingHom.id S) θ.map_id (𝕋) hbase.isExactAt
    (fun Z hZ => (hbase.hasContractingHomotopy Z hZ).isExactInDegree) hreds hst hcover Y

/-- **Exactness in every degree outside the non-acyclic states.** Under the hypotheses of
`RawCertificate.isExactAt_of_checkStateReductions`, the complex of morphisms from every object
whose state is not one of the `nonAcyclicStates` of the covering into the complex of the
certificate is exact in every degree, degree `0` included. -/
theorem RawCertificate.isExactInDegree_of_not_mem_nonAcyclicStates [Hashable V]
    {base acyclic : List (List (StrandData V numRed))}
    (hbase : cert.HasWitnessesAtStates hcert base acyclic)
    {reds : List (RawStateReduction S V numRed)}
    (hreds : checkStateReductionChain θ P (Std.HashSet.ofList acyclic)
      (Std.HashSet.ofList base) reds = true)
    {st : List (StrandData V numRed)} (hst : RawState.isValid P st = true)
    (hcover : coversAllStates P st (base ++ reds.map (·.state)) = true)
    {Y : KLRWObject P} (hY : Y.toList ∉ nonAcyclicStates base acyclic reds) (n : ℕ) :
    (𝕋).IsExactInDegree S (KLRWCat.of θ Y) n :=
  Certificate.isExactInDegree_of_not_mem_nonAcyclicStates (f := RingHom.id S) θ.map_id (𝕋)
    hbase.isExactAt
    (fun Z hZ => (hbase.hasContractingHomotopy Z hZ).isExactInDegree) hreds hst hcover hY n

end States

end KLRW.Certificate
