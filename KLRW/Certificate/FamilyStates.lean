/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.FamilySoundness
public import KLRW.Certificate.StateReduction

/-! # The states of families with witnesses

A family witness that passes `checkFamilyWitness` gives a contracting homotopy of the complex of
morphisms from every state of its family
(`KLRW.Certificate.hasContractingHomotopy_of_checkFamilyWitness`). The proof that the complex of
a certificate is a projective resolution works with lists of states that have witnesses of
exactness (`RawCertificate.HasWitnessesAtStates`, `KLRW/Certificate/StateReduction.lean`), and
tests that these lists hold all states (`KLRW.Straightening.coversAllStates`). This file lists
the states of a family, so that family witnesses can be used there, next to the witnesses at
single states and with the same reductions.

## Main definitions and results

* `KLRW.Certificate.RawFamilyWitness.states`: the states of a family, as a list: the
  rearrangements of its state inside the blocks.
* `KLRW.Certificate.familyStates`: the states of a list of families.
* `KLRW.Certificate.checkFamilyWitnesses`: the check of a list of family witnesses.
* `KLRW.Certificate.RawCertificate.hasWitnessesAtStates_of_checkFamilyWitnesses`: the states of
  families whose witnesses pass the check have witnesses of exactness.

The list of states is not trusted to be complete: nothing here says that it holds every state
of the family. The test `coversAllStates` of the lists of all witnesses finds a state that is
missing.

The check is a Boolean function. This file does not evaluate it; a file that evaluates it with
`native_decide` must say so (see `AGENTS.md`).
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory KLRW.Straightening

variable {S V : Type*} {numRed : ℕ}

/-- The rearrangements of length `n` of the list `l`, each of them once: an entry `x` of `l`,
followed by a rearrangement of `l` without one `x`. For `n = l.length` these are the lists with
the same entries as `l`, counted with multiplicity. -/
def rearrangements {α : Type*} [DecidableEq α] : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | n + 1, l => l.dedup.flatMap fun x => (rearrangements n (l.erase x)).map (x :: ·)

/-- The rearrangements of the list `l` inside consecutive blocks of the sizes `blocks`: the
concatenations of one rearrangement of each block. -/
def blockPermutations {α : Type*} [DecidableEq α] : List ℕ → List α → List (List α)
  | [], _ => [[]]
  | b :: bs, l => (rearrangements b (l.take b)).flatMap fun B =>
      (blockPermutations bs (l.drop b)).map (B ++ ·)

variable [DecidableEq V]

/-- The states of the family, as a list: the rearrangements of the state of the family inside
the blocks, tested with `RawFamilyWitness.contains`. -/
def RawFamilyWitness.states (fam : RawFamilyWitness S V numRed) :
    List (List (StrandData V numRed)) :=
  (blockPermutations fam.blocks fam.state).filter fam.contains

lemma RawFamilyWitness.contains_of_mem_states {fam : RawFamilyWitness S V numRed}
    {st : List (StrandData V numRed)} (h : st ∈ fam.states) : fam.contains st = true :=
  (List.mem_filter.1 h).2

/-- The states of a list of families: the states of the first family, then those of the second,
and so on. -/
def familyStates (fams : List (RawFamilyWitness S V numRed)) :
    List (List (StrandData V numRed)) :=
  fams.flatMap (·.states)

variable [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {cert : RawCertificate S V numRed}

variable (θ P) in
/-- The check of a list of family witnesses: every one passes `checkFamilyWitness`, which is
evaluated by source state (`checkFamilyWitnessByState`, `checkFamilyWitnessByState_eq`), on one
core. Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkFamilyWitnesses (cert : RawCertificate S V numRed)
    (fams : List (RawFamilyWitness S V numRed)) : Bool :=
  fams.all (checkFamilyWitnessByState θ P cert)

/-- The complex of morphisms from a state of the families of family witnesses that pass
`checkFamilyWitnesses` into the complex of the certificate has a contracting homotopy. -/
theorem hasContractingHomotopy_of_checkFamilyWitnesses (hcert : cert.check θ P = true)
    {fams : List (RawFamilyWitness S V numRed)} (h : checkFamilyWitnesses θ P cert fams = true)
    {Y : KLRWObject P} (hY : Y.toList ∈ familyStates fams) :
    (cert.toIdempotentSumComplexOfCheck θ P hcert).HasContractingHomotopy S
      (KLRWCat.of θ Y) := by
  obtain ⟨fam, hfam, hst⟩ := List.mem_flatMap.1 hY
  exact hasContractingHomotopy_of_checkFamilyWitness hcert
    ((checkFamilyWitnessByState_eq θ P cert fam).symm.trans (List.all_eq_true.1 h fam hfam))
    (fam.contains_of_mem_states hst)

/-- **Soundness of the check of a list of family witnesses.** If the family witnesses `fams`
pass `checkFamilyWitnesses`, then the complex of morphisms from every state of their families
into the complex of the certificate has a contracting homotopy: the states of the families have
witnesses of exactness. -/
theorem RawCertificate.hasWitnessesAtStates_of_checkFamilyWitnesses
    (hcert : cert.check θ P = true) {fams : List (RawFamilyWitness S V numRed)}
    (h : checkFamilyWitnesses θ P cert fams = true) :
    cert.HasWitnessesAtStates hcert (familyStates fams) (familyStates fams) :=
  ⟨fun _ hY => .inl (hasContractingHomotopy_of_checkFamilyWitnesses hcert h hY),
    fun _ hY => hasContractingHomotopy_of_checkFamilyWitnesses hcert h hY⟩

end KLRW.Certificate
