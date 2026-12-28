/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Command
public import KLRW.Certificate.Deformation

/-! # A command for the rigidity of a certificate complex

`klrw_rigidity "rigidity.json" for hc` reads a witness of rigidity, written by untrusted code
(`scripts/klrw_rigidity.py`), for the certificate of a proof `hc : cert.check θ₀ P = true`,
checks it with `checkRigidity` (`KLRW/Certificate/Rigidity.lean`), and states the two theorems
that follow: the complex of the certificate is rigid (`KLRW.IsRigid`), and a deformation of its
differential over a polynomial ring of parameters is unique up to gauge equivalence, to every
order (`KLRW/Certificate/Deformation.lean`).

The certificate is usually a complex at the parameters `0`: the script writes, for every stable
envelope of a cup state, a file `envelope_N.json` in the format of the exports with the
differential `d₀` at the parameters `0`, which `klrw_certificate` reads and checks with
`KLRWParams.zero`, and a file `rigidity_N.json` with the witness.

The check is a compiled evaluation (`native_decide`): the theorems that the command declares
depend on an axiom that `native_decide` adds for it, that is, on the correctness of the Lean
compiler. A module that uses the command needs `meta import KLRW.Certificate.RigidityCommand`
and the `meta import`s that the commands of `KLRW/Certificate/Command.lean` need.
-/

public meta section

namespace KLRW.Certificate

open Lean Elab Command

/-- `klrw_rigidity "rigidity.json" for hc` reads the witness of rigidity of the JSON file
`rigidity.json`, next to the Lean file (`KLRW/Certificate/Json.lean` describes the format), for
the certificate of the proof `hc : cert.check θ₀ P = true` over a domain. It declares, in the
current namespace:

* `rigidityWitness`: the witness of the file (not compiled, like `witnesses`);
* `check_rigidity : checkRigidity θ₀ P cert rigidityWitness = true`;
* `isRigid`: the complex of the certificate is rigid;
* `exists_gauge`: for parameters `θ` in a polynomial ring that are `θ₀` at the origin, two
  deformations of the differential of the certificate (`RawCertificate.IsDeformation`) are
  gauge equivalent to every order in the variables.

A file that cannot be read is an error. The theorem `check_rigidity` is a compiled evaluation:
it and the two theorems after it depend on an axiom that `native_decide` adds for it. -/
elab "klrw_rigidity " file:str " for " hc:term : command => do
  let ctx ← liftTermElabM (CheckSyntax.ofProof hc)
  checkDataField "sigma" file
  checkDataField "tau" file
  checkReader ctx.ring file fun S _ text => discard
    (rigidityWitnessOfString? (S := S) (numRed := ctx.numRed) (finOfNat? ctx.numVertices) text)
  let (ring, Γ, θ₀, P, cert) := (ctx.ring, ctx.graph, ctx.params, ctx.struct, ctx.cert)
  let (n, numRed) := ctx.sizeLits
  let witness := mkIdent `rigidityWitness
  let check := mkIdent `check_rigidity
  let complex ← ctx.complex hc
  let (σ, θ, D, D', N) := (mkIdent `σ, mkIdent `θ, mkIdent `D, mkIdent `D', mkIdent `N)
  let (hθ, hD, hD') := (mkIdent `hθ, mkIdent `hD, mkIdent `hD')
  elabCommand (← `(
    /-- The witness of rigidity of the data file. This definition is not compiled: the compiled
    code of this module would otherwise read the data file again whenever a module that imports
    this one loads it. -/
    noncomputable def $witness : RawRigidityWitness $ring (Fin $n) $numRed :=
      rigidityWitnessOfString (finOfNat? $n) (include_str $file)

    /-- The witness passes the check of rigidity. This is a compiled evaluation: it depends on
    an axiom that `native_decide` adds for it. -/
    theorem $check : checkRigidity $θ₀ $P $cert $witness = true := by
      unfold $witness; native_decide

    /-- The complex of the certificate is rigid: a graded endomorphism of its summands of
    homological degree `-1` that anticommutes with the differential `D` is `D * h - h * D` for
    a graded endomorphism `h` of homological degree `0`. This depends on the `native_decide`
    axioms of the check of the certificate and of `check_rigidity`. -/
    theorem $(mkIdent `isRigid) :
        IsRigid (KLRWAlg.grading $θ₀ $P) (fun a => (($complex).idem a).val) ($complex).deg
          (RawCertificate.shift $cert) (dMatrix $complex) :=
      RawCertificate.isRigid_of_checkRigidity $hc _ $check

    /-- The corrected differential is unique to every order: for parameters `θ` in a polynomial
    ring that specialize to the parameters of the certificate at the origin, two deformations
    `D`, `D'` of the differential of the certificate satisfy `D' * (1 + H) ≡ (1 + H) * D`
    modulo the `N`-th power of the ideal of the variables, for a graded endomorphism `H` of
    homological degree `0` that vanishes at the origin. This depends on the `native_decide`
    axioms of the check of the certificate and of `check_rigidity`. -/
    theorem $(mkIdent `exists_gauge) {$σ:ident : Type*}
        {$θ:ident : KLRWParams (MvPolynomial $σ $ring) $Γ}
        ($hθ:ident : ($θ).map MvPolynomial.constantCoeff = $θ₀)
        {$D:ident $D':ident : Matrix (Fin (RawCertificate.summands $cert).length)
          (Fin (RawCertificate.summands $cert).length) (KLRWAlg $θ $P)}
        ($hD:ident : RawCertificate.IsDeformation $cert $θ $P $D)
        ($hD':ident : RawCertificate.IsDeformation $cert $θ $P $D') ($N:ident : ℕ) :
        ∃ H ∈ gradedEnd (KLRWAlg.grading $θ $P) (RawCertificate.stateIdem $cert $θ $P)
            (fun a => (RawCertificate.summands $cert)[a.1].hdeg) (RawCertificate.shift $cert) 0,
          H.map (KLRWAlg.baseChange MvPolynomial.constantCoeff $θ) = 0 ∧
          ∀ b a, ($D' * (1 + H) - (1 + H) * $D) b a ∈
            (MvPolynomial.idealOfVars $σ $ring ^ $N) •
              (⊤ : Submodule (MvPolynomial $σ $ring) (KLRWAlg $θ $P)) :=
      RawCertificate.exists_gauge_of_checkRigidity $hθ $hc _ $check $hD $hD' $N))

end KLRW.Certificate
