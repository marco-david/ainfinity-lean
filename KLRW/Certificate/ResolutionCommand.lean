/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.CommandSyntax
public meta import KLRW.Certificate.Json
public meta import Lean.Elab.Command

/-! # The command that assembles the projective resolution of a certificate

`klrw_resolution for hc at st from [M₁, ..., Mₖ] with "reductions.json" "factorizations.json"` shows
that the complex of a certificate is a projective resolution, from the witnesses that
`klrw_witnesses` and `klrw_families` declared in the namespaces `Mᵢ`. The definitions of this file
generate its declarations:

* `KLRW.Certificate.resolutionExactness`, `KLRW.Certificate.resolutionFirstSummand`,
  `KLRW.Certificate.resolutionStatement`: the checks, exactness, and the resolution;
* `KLRW.Certificate.resolutionCorollaries`: the grading, and the statements that hold only for some
  certificates (`KLRW.Certificate.elabCorollary`): linearity, the degree of the augmentation,
  minimality, and the resolution for all parameters that are units.

The checks are compiled evaluations: the theorems that the command declares depend on axioms that
`native_decide` adds for them. `KLRW/Certificate/Command.lean` is an overview of all commands, with
the imports that a module needs to use them.
-/

public meta section

namespace KLRW.Certificate

open Lean Elab Command Meta KLRW.Straightening CategoryTheory

/-- The declarations `factorizations` and `checkDegreeZero_cert` of `klrw_resolution`: the check in
degree `0`, with the data file `factorizationFile`. -/
def degreeZeroDecls (ctx : CheckSyntax) (factorizationFile : StrLit) : CommandElabM Command := do
  let (ring, θ, P, cert) := (ctx.ring, ctx.params, ctx.struct, ctx.cert)
  let (n, numRed) := ctx.sizeLits
  let factorizations := mkIdent `factorizations
  `(
    /-- The factorizations through violated states of the entries of the differential from
    degree `1` to degree `0`, read from the data file. -/
    def $factorizations : List (RawElt $ring (Fin $n) $numRed) :=
      factorizationsOfString (finOfNat? $n) (include_str $factorizationFile)

    /-- The certificate passes `checkDegreeZero`. This is a compiled evaluation: it depends on
    an axiom that `native_decide` adds for it. -/
    theorem $(mkIdent `checkDegreeZero_cert) :
        checkDegreeZero $θ $P $cert $factorizations = true := by
      native_decide)

/-- The declarations of `klrw_resolution` for the base states, the states of the witnesses of the
namespaces `chunks`: `baseChunks`, `baseStates`, `acyclicBaseStates` and
`hasWitnessesAtStates_baseStates`. -/
def baseStatesDecls (ctx : CheckSyntax) (hc : Term) (chunks : Array Ident) :
    CommandElabM Command := do
  let (n, numRed) := ctx.sizeLits
  let field (c : Ident) (x : Name) : Ident := mkIdentFrom c (c.getId ++ x)
  let pairs ← chunks.mapM fun c => `(($(field c `states), $(field c `acyclic)))
  let exact ← chunks.foldrM (init := ← `(fun _ h => nomatch h)) fun c proof =>
    `(List.forall_mem_cons.2 ⟨$(field c `hasWitnessesAtStates), $proof⟩)
  let baseChunks := mkIdent `baseChunks
  let baseStates := mkIdent `baseStates
  let acyclicBaseStates := mkIdent `acyclicBaseStates
  let hasWitnesses := mkIdent `hasWitnessesAtStates_baseStates
  `(
    /-- The lists of states of the modules of witnesses: for each module, the states of its
    witnesses and the states of its contracting homotopies. -/
    def $baseChunks : List (List (List (StrandData (Fin $n) $numRed)) ×
        List (List (StrandData (Fin $n) $numRed))) :=
      [$pairs,*]

    /-- The base states: the states of the witnesses. -/
    def $baseStates : List (List (StrandData (Fin $n) $numRed)) := ($baseChunks).flatMap (·.1)

    /-- The base states with a contracting homotopy. -/
    def $acyclicBaseStates : List (List (StrandData (Fin $n) $numRed)) :=
      ($baseChunks).flatMap (·.2)

    /-- The base states have witnesses of exactness of the complexes of morphisms. This
    depends on the `native_decide` axioms of the modules of witnesses. -/
    theorem $hasWitnesses :
        RawCertificate.HasWitnessesAtStates _ $hc $baseStates $acyclicBaseStates :=
      RawCertificate.HasWitnessesAtStates.flatMap (chunks := $baseChunks) $exact)

/-- The declarations of `klrw_resolution` for the reductions of the other states to the base states,
with the data file `reductionFile`: `reductions` and its two checks. -/
def reductionDecls (ctx : CheckSyntax) (st : Term) (reductionFile : StrLit) :
    CommandElabM Command := do
  let (ring, θ, P) := (ctx.ring, ctx.params, ctx.struct)
  let (n, numRed) := ctx.sizeLits
  let reductions := mkIdent `reductions
  let baseStates := mkIdent `baseStates
  let acyclicBaseStates := mkIdent `acyclicBaseStates
  let checkChain := mkIdent `checkStateReductionChain_reductions
  let covers := mkIdent `coversAllStates_baseStates_reductions
  `(
    /-- The reductions of the other states to the base states, read from the data file. -/
    def $reductions : List (RawStateReduction $ring (Fin $n) $numRed) :=
      reductionsOfString (finOfNat? $n) (include_str $reductionFile)

    /-- The chain of reductions passes `checkStateReductionChain`, starting from the base
    states. This is a compiled evaluation: it depends on an axiom that `native_decide` adds for
    it. -/
    theorem $checkChain :
        checkStateReductionChain $θ $P (Std.HashSet.ofList $acyclicBaseStates)
          (Std.HashSet.ofList $baseStates) $reductions = true := by
      native_decide

    /-- Every state with the strands of the first summand is a base state or has a reduction.
    This is a compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
    theorem $covers :
        coversAllStates $P $st ($baseStates ++ ($reductions).map (·.state)) = true := by
      native_decide)

/-- The theorems `isExactAt_cert` and `isExactAt_cert_baseChange` of `klrw_resolution`: exactness
of the complexes of morphisms. -/
def exactnessTheorems (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  let (ring, θ, P, cert) := (ctx.ring, ctx.params, ctx.struct, ctx.cert)
  let isValid := mkIdent `isValid_cupState
  let hasWitnesses := mkIdent `hasWitnessesAtStates_baseStates
  let checkChain := mkIdent `checkStateReductionChain_reductions
  let covers := mkIdent `coversAllStates_baseStates_reductions
  let (T, f, Y) := (mkIdent `T, mkIdent `f, mkIdent `Y)
  `(
    /-- The complexes of morphisms from all objects into the complex of the certificate are
    exact in positive degrees, and in degree `0` at the violated objects. This depends on
    `native_decide` axioms: those of the witnesses, of the chain of reductions and of the test
    that all states are covered. -/
    theorem $(mkIdent `isExactAt_cert) ($Y:ident : KLRWObject $P) :
        IsExactAt (RawCertificate.toIdempotentSumComplexOfCheck $θ $P $cert $hc) $Y :=
      RawCertificate.isExactAt_of_checkStateReductions $hasWitnesses $checkChain $isValid
        $covers $Y

    /-- The same over every commutative ring `T` with a homomorphism `f` from the ring of the
    checks: the complexes of morphisms from all objects into the base change of the complex of
    the certificate are exact. No check is evaluated again: this depends on the
    `native_decide` axioms of `isExactAt_cert`. -/
    theorem $(mkIdent `isExactAt_cert_baseChange) {$T:ident : Type*} [CommRing $T]
        ($f:ident : $ring →+* $T) ($Y:ident : KLRWObject $P) :
        IsExactAt ((RawCertificate.toIdempotentSumComplexOfCheck $θ $P $cert $hc).map
          (KLRWCat.baseChange $f $θ)) $Y :=
      RawCertificate.isExactAt_map_of_checkStateReductions $f $hasWitnesses $checkChain
        $isValid $covers $Y)

/-- The declarations of `klrw_resolution` up to exactness: the object of the first summand, the
check in degree `0`, the reductions, and exactness of the complexes of morphisms. -/
def resolutionExactness (ctx : CheckSyntax) (hc st : Term) (chunks : Array Ident)
    (reductionFile factorizationFile : StrLit) : CommandElabM Command :=
  return joinCommands #[← cupObjectDecls ctx st, ← degreeZeroDecls ctx factorizationFile,
    ← baseStatesDecls ctx hc chunks, ← reductionDecls ctx st reductionFile,
    ← exactnessTheorems ctx hc]

/-- The declaration `cupObject_toList` of `klrw_resolution`: the first summand of the
certificate sits at the state of `cupObject`. The kernel evaluates this if it can evaluate the
certificate. -/
def resolutionFirstSummand (ctx : CheckSyntax) : CommandElabM Command := do
  let name := mkIdent `cupObject_toList
  let cupObject := mkIdent `cupObject
  let statement ← `(($cupObject).toList = (($(ctx.cert)).summands[0]'(length_pos_of_checkDegreeZero
    $(mkIdent `checkDegreeZero_cert))).state)
  if ctx.kernelCert then `(
    /-- The first summand of the certificate sits at the state of `cupObject`. The kernel
    evaluates the equation; the statement names the proof `checkDegreeZero_cert`, so the theorem
    also depends on the axiom of that proof. -/
    theorem $name : $statement := by
      rw [$cupObject:ident, KLRWObject.toList_ofList]
      decide +kernel)
  else `(
    /-- The first summand of the certificate sits at the state of `cupObject`. The kernel cannot
    evaluate this certificate, so this is a compiled evaluation: it depends on an axiom that
    `native_decide` adds for it. -/
    theorem $name : $statement := by
      rw [$cupObject:ident, KLRWObject.toList_ofList]
      native_decide)

/-- The declarations `projectiveResolution`, `projectiveResolution_complex` and
`exists_projectiveResolution` of `klrw_resolution`: the complex of the certificate is a projective
resolution. -/
def resolutionOverRing (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  let (θ, P, cert) := (ctx.params, ctx.struct, ctx.cert)
  let checkDegreeZero := mkIdent `checkDegreeZero_cert
  let isExactAt := mkIdent `isExactAt_cert
  let resolution := mkIdent `projectiveResolution
  let complex := mkIdent `projectiveResolution_complex
  let module ← `(ModuleCat.of (KLRWAlg $θ $P) $(← ctx.cupIdeal))
  let leftComplex ←
    `(leftChainComplex (RawCertificate.toIdempotentSumComplexOfCheck $θ $P $cert $hc))
  `(
    /-- A projective resolution of the left ideal generated by `e_X` in `A / A f A`, for the
    object `X = cupObject` and the violated idempotent `f`, whose complex is the complex of
    projective left modules of the certificate (`projectiveResolution_complex`). Its type alone
    says little, since every module has a projective resolution: the result is
    `exists_projectiveResolution`. This depends on `native_decide` axioms: see there. -/
    noncomputable def $resolution : ProjectiveResolution $module :=
      RawCertificate.projectiveResolutionAt $hc $checkDegreeZero $isExactAt
        $(mkIdent `cupObject_toList)

    /-- The complex of `projectiveResolution` is the complex of projective left modules of the
    certificate. -/
    theorem $complex : ($resolution).complex = $leftComplex :=
      RawCertificate.projectiveResolutionAt_complex $hc $checkDegreeZero $isExactAt _

    /-- **The complex of the certificate is a projective resolution.** The complex of
    projective left modules of the certificate is the complex of a projective resolution of
    the left ideal generated by `e_X` in `A / A f A`, for the object `X = cupObject` and the
    violated idempotent `f`. This depends on `native_decide` axioms: those of `isExactAt_cert`
    and of `checkDegreeZero_cert`, and those of `cupObject_toList` and of the check of the
    certificate, if they have any. -/
    theorem $(mkIdent `exists_projectiveResolution) :
        ∃ R : ProjectiveResolution $module, R.complex = $leftComplex :=
      RawCertificate.exists_projectiveResolution $hc $checkDegreeZero $isExactAt
        $(mkIdent `cupObject_toList))

/-- The declaration `exists_projectiveResolution_baseChange` of `klrw_resolution`: the complex of
the certificate is a projective resolution over every ring of coefficients. -/
def resolutionBaseChange (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  let (θ, P, cert, ring) := (ctx.params, ctx.struct, ctx.cert, ctx.ring)
  let (T, f) := (mkIdent `T, mkIdent `f)
  let θ' ← `(KLRWParams.map $f $θ)
  let ideal ← cupIdealSyntax θ' P
  `(
    /-- **The complex of the certificate is a projective resolution over every ring of
    coefficients.** For a commutative ring `T` with a homomorphism `f` from the ring of the
    checks, let `A` be the KLRW algebra over `T` with the parameters `θ.map f`. The base change
    along `f` of the complex of the certificate gives a complex of projective left `A`-modules,
    and this is the complex of a projective resolution of the left ideal generated by `e_X` in
    the quotient of `A` by the two-sided ideal of the violated idempotent, for the object
    `X = cupObject`. No check is evaluated again: this depends on the `native_decide` axioms of
    `exists_projectiveResolution`. -/
    theorem $(mkIdent `exists_projectiveResolution_baseChange) {$T:ident : Type*} [CommRing $T]
        ($f:ident : $ring →+* $T) :
        ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg $θ' $P) $ideal),
          R.complex = leftChainComplex
            ((RawCertificate.toIdempotentSumComplexOfCheck $θ $P $cert $hc).map
              (KLRWCat.baseChange $f $θ)) :=
      RawCertificate.exists_projectiveResolution_baseChange $f $hc $(mkIdent `checkDegreeZero_cert)
        ($(mkIdent `isExactAt_cert_baseChange) $f) $(mkIdent `cupObject_toList))

/-- The last declarations of `klrw_resolution` that it always states: the projective resolution,
the theorem that the complex of the certificate is a projective resolution, and the same over
every ring of coefficients. -/
def resolutionStatement (ctx : CheckSyntax) (hc : Term) : CommandElabM Command :=
  return joinCommands #[← resolutionOverRing ctx hc, ← resolutionBaseChange ctx hc]

/-- Elaborate a command that holds only for some certificates. If the command has an error, it
is undone, with its messages, and the result is `false`. This is so for every error, also for one
that does not mean that the statement is false, such as a missing `meta import`:
`elabCommandOrErrors` returns the errors. -/
def elabCommandIfValid (cmd : Command) : CommandElabM Bool :=
  return (← elabCommandOrErrors cmd).isEmpty

/-- Whether every one of the error messages says that `native_decide` or `decide` has evaluated a
proposition to false: the certificate does not have the property that a corollary needs. -/
def areFalseChecks (errors : List MessageData) : CommandElabM Bool :=
  errors.allM fun error => do
    let text ← error.toString
    return (text.contains "evaluated that the proposition" ||
      text.contains "proved that the proposition") && text.contains "is false"

/-- Try the command `cmd`, which states the theorem `name` and what it needs, and which has an error
for some certificates, for the reason `reason`. If it has an error, nothing of it is declared, and
a message names the theorem and gives the errors. The function `isUsual` tells from the errors
whether the reason is the usual one:

* if it is, the message is an *information* with the reason, or there is none if `silent` is true:
  the command works as it should, and the theorem is not true or not known for this certificate;
* if not, the message is a *warning*. The theorem may well hold, and something has to be repaired: a
  `meta import` is missing, a name is declared already, or a generator of this file is wrong. It is
  not an error, since the declarations before it are complete without the corollary. -/
def elabCorollary (name : Name) (reason : String) (cmd : Command)
    (isUsual : List MessageData → CommandElabM Bool := areFalseChecks) (silent : Bool := false) :
    CommandElabM Unit := do
  let errors ← elabCommandOrErrors cmd
  if errors.isEmpty then return
  let details := indentD (MessageData.joinSep errors "\n")
  if ← isUsual errors then
    unless silent do
      logInfo m!"klrw_resolution: `{name}` is not stated, since {reason}. The error was:{details}"
  else
    logWarning m!"klrw_resolution: `{name}` is not stated, because of an unexpected error (the \
      usual reason would be that {reason}):{details}"

/-- The declaration `isGradedComplex` of `klrw_resolution`: the complex of the certificate is
graded, with the shifts of the certificate. It holds for every checked certificate. -/
def resolutionGrading (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  `(
    /-- **The complex of the certificate is graded**, with the generator of the summand `a` in
    the degree `h_a + o_a`, its homological degree plus its offset (`RawCertificate.shift`):
    every projective left module `P_n` of the complex is a graded module over the graded KLRW
    algebra, and the differential has degree `0` (`KLRW/Certificate/GradedResolution.lean`). No
    check is evaluated for this: it depends on the axioms of the check of the certificate. -/
    theorem $(mkIdent `isGradedComplex) :
        IsGradedComplex $(← ctx.complex hc) (RawCertificate.shift $(ctx.cert)) :=
      RawCertificate.isGradedComplex $hc)

/-- The declarations `offset_eq_zero` and `isGradedComplex_deg` of `klrw_resolution`: the
resolution is linear. They hold if all offsets of the certificate are `0`. -/
def resolutionLinear (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  let complex ← ctx.complex hc
  let (s, a) := (mkIdent `s, mkIdent `a)
  let offsetEqZero := mkIdent `offset_eq_zero
  `(
    /-- Every summand of the certificate has offset `0`. This is a compiled evaluation: it
    depends on an axiom that `native_decide` adds for it. -/
    theorem $offsetEqZero : ∀ $s:ident ∈ RawCertificate.summands $(ctx.cert), ($s).offset = 0 := by
      native_decide

    /-- **The resolution is linear.** The complex of the certificate is graded with the
    generator of every summand in its homological degree: the projective left module `P_n` is a
    graded module over the graded KLRW algebra generated in degree `n`, and the differential has
    degree `0`. This depends on the `native_decide` axiom of `offset_eq_zero` and on the axioms
    of the check of the certificate. -/
    theorem $(mkIdent `isGradedComplex_deg) :
        IsGradedComplex $complex fun $a:ident => (($complex).deg $a : ℤ) :=
      RawCertificate.isGradedComplex_deg $hc $offsetEqZero)

/-- The declarations `offset_eq_stateOffset` and `isGradedComplex_stateOffset` of
`klrw_resolution`: the resolution is linear with the shifts `stateOffset`. They hold if the offset
of every summand of the certificate is `stateOffset` of its state. -/
def resolutionStateOffset (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  let complex ← ctx.complex hc
  let (s, a) := (mkIdent `s, mkIdent `a)
  let offsetEq := mkIdent `offset_eq_stateOffset
  `(
    /-- The offset of every summand of the certificate is `stateOffset` of its state: the sum,
    over the maximal runs of `k` neighbouring black strands of the same colour, of
    `k (k - 1) / 2`. This is a compiled evaluation: it depends on an axiom that `native_decide`
    adds for it. -/
    theorem $offsetEq :
        ∀ $s:ident ∈ RawCertificate.summands $(ctx.cert), ($s).offset = stateOffset ($s).state := by
      native_decide

    /-- **The resolution is linear, with the shifts `stateOffset`.** The complex of the certificate
    is graded with the generator of the summand `a` in the degree `h_a + stateOffset`: the
    projective left module `P_n` is a graded module over the graded KLRW algebra generated in
    the degrees `n + stateOffset`, and the differential has degree `0`. Where no two
    neighbouring black strands have the same colour, `stateOffset` is `0`. This depends on the
    `native_decide` axiom of `offset_eq_stateOffset` and on the axioms of the check of the
    certificate. -/
    theorem $(mkIdent `isGradedComplex_stateOffset) :
        IsGradedComplex $complex fun $a:ident => (($complex).deg $a : ℤ) +
          stateOffset (RawCertificate.summands $(ctx.cert))[($a).1].state :=
      RawCertificate.isGradedComplex_stateOffset $hc $offsetEq)

/-- The declarations `offset_getElem_zero` and `projectiveResolution_π_f_zero_mem_grading` of
`klrw_resolution`: the augmentation of the resolution has degree `0`. They hold if the offset
of the first summand of the certificate is `0`. -/
def resolutionAugmentation (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  let (θ, P, cert) := (ctx.params, ctx.struct, ctx.cert)
  let complex ← ctx.complex hc
  let (j, x, hx) := (mkIdent `j, mkIdent `x, mkIdent `hx)
  let checkDegreeZero := mkIdent `checkDegreeZero_cert
  let offsetZero := mkIdent `offset_getElem_zero
  let evaluate ← if ctx.kernelCert then `(tactic| decide +kernel) else `(tactic| native_decide)
  let module ← ctx.cupIdeal
  `(
    /-- The first summand of the certificate has offset `0`. The kernel evaluates this if it
    can evaluate the certificate; otherwise it is a compiled evaluation, which depends on an
    axiom that `native_decide` adds for it. The statement names the proof
    `checkDegreeZero_cert`, so the theorem also depends on the axiom of that proof. -/
    theorem $offsetZero : ((RawCertificate.summands $cert)[0]'(length_pos_of_checkDegreeZero
        $checkDegreeZero)).offset = 0 := by
      $evaluate:tactic

    /-- **The augmentation of the resolution has degree `0`.** It maps the elements of degree
    `j` of `P_0` to elements of degree `j` of the module `A e_X / A f A e_X`, graded as a
    submodule of the graded module `A / A f A`. This depends on the `native_decide` axioms of
    `projectiveResolution`, and on that of `offset_getElem_zero`, if it has one. -/
    theorem $(mkIdent `projectiveResolution_π_f_zero_mem_grading) {$j:ident : ℤ}
        {$x:ident : leftModule $complex 0}
        ($hx:ident : $x ∈ leftGrading $complex (RawCertificate.shift $cert) 0 $j) :
        (show $module from
          (($(mkIdent `projectiveResolution)).π.f 0).hom $x) ∈
          ($module).inducedGrading
            ((TwoSidedIdeal.span {violatedIdem $θ:term $P:term}).asIdeal.quotientGrading
              (KLRWAlg.grading $θ $P)) $j :=
      RawCertificate.projectiveResolutionAt_π_f_zero_mem_grading_of_offset_eq_zero $hc
        $checkDegreeZero $(mkIdent `isExactAt_cert) $(mkIdent `cupObject_toList) $offsetZero $hx)

/-- A proof that the graph of the certificate is acyclic, as syntax, for the graphs that are known
to be so: a path, and the Dynkin diagrams of type `D` and `E` of this project. -/
def acyclicProof : CommandElabM Term :=
  `(by first
    | exact SimpleGraph.isAcyclic_pathGraph _
    | exact isAcyclic_dynkinD (by decide)
    | exact isAcyclic_dynkinE (by decide))

/-- Whether the certificate fits `exists_projectiveResolution_of_isUnit`: its parameters are
`KLRWParams.one`, and `acyclicProof` proves that its graph is acyclic. Nothing is declared. -/
def isUnitCase (ctx : CheckSyntax) : CommandElabM Bool := do
  let (ring, Γ, θ) := (ctx.ring, ctx.graph, ctx.params)
  elabCommandIfValid (← `(
    example : $θ = KLRWParams.one $ring $Γ := rfl
    example : SimpleGraph.IsAcyclic $Γ := $(← acyclicProof)))

/-- The declaration `exists_projectiveResolution_of_isUnit` of `klrw_resolution`: the complex of
the certificate is a projective resolution for all parameters that are units. It holds if the
parameters of the certificate are `KLRWParams.one` and the graph is a path or a Dynkin diagram
of type `D` or `E` of this project, which are acyclic. -/
def resolutionOfIsUnit (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  let (ring, Γ, P, cert) := (ctx.ring, ctx.graph, ctx.struct, ctx.cert)
  let (T, f, θ', i, d) := (mkIdent `T, mkIdent `f, mkIdent `θ', mkIdent `i, mkIdent `d)
  let (hr, ht, hu) := (mkIdent `hr, mkIdent `ht, mkIdent `hu)
  let (ρ, ρ', hρ, R) := (mkIdent `ρ, mkIdent `ρ', mkIdent `hρ, mkIdent `R)
  `(
    /-- **The complex of the certificate is a projective resolution for all parameters that are
    units.** Let `f` be a homomorphism from the ring of the checks to a commutative ring `T`,
    and `θ'` parameters over `T` whose values are units. Some rescaling `ρ` of the generators,
    with inverse `ρ'`, takes the parameters `1` to `θ'`, and the complex of the certificate,
    after base change along `f` and this rescaling, is the complex of a projective resolution
    of the left ideal generated by `e_X` in the quotient of the KLRW algebra with the
    parameters `θ'` by the two-sided ideal of the violated idempotent, for `X = cupObject`
    (`KLRW/Certificate/ResolutionRescaling.lean`: the graph is acyclic, so the
    algebras for all unit parameters are isomorphic). No check is evaluated again: this depends
    on the `native_decide` axioms of `exists_projectiveResolution`. -/
    theorem $(mkIdent `exists_projectiveResolution_of_isUnit) {$T:ident : Type*} [CommRing $T]
        ($f:ident : $ring →+* $T) {$θ':ident : KLRWParams $T $Γ}
        ($hr:ident : ∀ $i:ident, IsUnit (($θ').r $i))
        ($ht:ident : ∀ $d:ident, IsUnit (($θ').t $d))
        ($hu:ident : ∀ $i:ident, IsUnit (($θ').u $i)) :
        ∃ ($ρ:ident $ρ':ident : KLRWRescaling $T $Γ)
          ($hρ:ident : ($ρ).IsCompatible (KLRWParams.map $f (KLRWParams.one $ring $Γ)) $θ'),
          ($ρ).IsInverse $ρ' ∧
          ∃ $R:ident : ProjectiveResolution (ModuleCat.of (KLRWAlg $θ' $P)
              $(← cupIdealSyntax θ' P)),
            ($R).complex = leftChainComplex
              (((RawCertificate.toIdempotentSumComplexOfCheck (KLRWParams.one $ring $Γ) $P $cert
                $hc).map (KLRWCat.baseChange $f (KLRWParams.one $ring $Γ))).map
                  (KLRWCat.rescale $hρ)) :=
      RawCertificate.exists_projectiveResolution_of_isUnit $f
        $(← acyclicProof) $hc $(mkIdent `checkDegreeZero_cert)
        ($(mkIdent `isExactAt_cert_baseChange) $f)
        $(mkIdent `cupObject_toList) $hr $ht $hu)

/-- The declaration `exists_projectiveResolution_generic` of `klrw_resolution`: the complex of
the certificate is a projective resolution for the universal invertible parameters, over the ring
of Laurent polynomials in the values of the parameters. It is the case
`univUnitParams` of `exists_projectiveResolution_of_isUnit`, and holds when that theorem does. -/
def resolutionGeneric (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  let (ring, Γ, P, cert) := (ctx.ring, ctx.graph, ctx.struct, ctx.cert)
  let (ρ, ρ', hρ, R) := (mkIdent `ρ, mkIdent `ρ', mkIdent `hρ, mkIdent `R)
  let θ' ← `(univUnitParams $ring $Γ)
  let f ← `(algebraMap $ring (UnitParamRing $ring $Γ))
  `(
    /-- **The complex of the certificate is a projective resolution for generic parameters.**
    The parameters are the universal invertible ones, `univUnitParams`: their values are the
    variables of the ring `UnitParamRing` of Laurent polynomials over the ring of the checks
    (`KLRW/Rescaling/Generic.lean`). Some rescaling `ρ` of the generators, with inverse `ρ'`,
    takes the parameters `1` to them, and the complex of the certificate, after base change to
    the Laurent polynomials and this rescaling, is the complex of a projective resolution of
    the left ideal generated by `e_X` in the quotient of the KLRW algebra with these parameters
    by the two-sided ideal of the violated idempotent, for `X = cupObject`. For a homomorphism
    `f` from the ring of the checks to a commutative ring `T`, all parameters over `T` whose
    values are units are the image of these under exactly one homomorphism of rings that extends
    `f` (`existsUnique_ringHom_univUnitParams`), and the resolution specializes along it
    (`RawCertificate.exists_projectiveResolution_specialization`, with
    `isExactAt_cert_baseChange f` for the exactness over `T`). No check is evaluated again: this
    depends on the `native_decide` axioms of `exists_projectiveResolution`. -/
    theorem $(mkIdent `exists_projectiveResolution_generic) :
        ∃ ($ρ:ident $ρ':ident : KLRWRescaling (UnitParamRing $ring $Γ) $Γ)
          ($hρ:ident : ($ρ).IsCompatible (KLRWParams.map $f (KLRWParams.one $ring $Γ)) $θ'),
          ($ρ).IsInverse $ρ' ∧
          ∃ $R:ident : ProjectiveResolution (ModuleCat.of (KLRWAlg $θ' $P)
              $(← cupIdealSyntax θ' P)),
            ($R).complex = leftChainComplex
              (((RawCertificate.toIdempotentSumComplexOfCheck (KLRWParams.one $ring $Γ) $P $cert
                $hc).map (KLRWCat.baseChange $f (KLRWParams.one $ring $Γ))).map
                  (KLRWCat.rescale $hρ)) :=
      RawCertificate.exists_projectiveResolution_generic
        $(← acyclicProof) $hc $(mkIdent `checkDegreeZero_cert)
        ($(mkIdent `isExactAt_cert_baseChange) _)
        $(mkIdent `cupObject_toList))

/-- The arguments that the theorems on minimality have in common, as syntax: the checks of
`klrw_resolution`, with `checkMinimal_cert`. -/
def minimalityChecks (hc : Term) : Array Term :=
  #[hc, mkIdent `checkDegreeZero_cert, mkIdent `hasWitnessesAtStates_baseStates,
    mkIdent `checkStateReductionChain_reductions, mkIdent `isValid_cupState,
    mkIdent `coversAllStates_baseStates_reductions, mkIdent `checkMinimal_cert,
    mkIdent `cupObject_toList]

/-- The declarations `checkMinimal_cert` and `comp_leftDRestrict_eq_zero` of `klrw_resolution`: the
complex of the certificate is minimal. -/
def minimalComplexDecls (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  let (θ, P, cert) := (ctx.params, ctx.struct, ctx.cert)
  let complex ← ctx.complex hc
  let ideal ← ctx.cupIdeal
  let (n, φ) := (mkIdent `n, mkIdent `φ)
  let checkMinimal := mkIdent `checkMinimal_cert
  let checks := minimalityChecks hc
  `(
    /-- The certificate passes `checkMinimal` at the non-acyclic states of its witnesses and
    reductions: every component of the differential between two summands at such states passes
    through a violated state, or straightens to zero. This is a compiled evaluation: it depends
    on an axiom that `native_decide` adds for it. -/
    theorem $checkMinimal : checkMinimal $θ $P $cert (nonAcyclicStates $(mkIdent `baseStates)
        $(mkIdent `acyclicBaseStates) $(mkIdent `reductions)) = true := by
      native_decide

    /-- **The resolution is minimal.** Every `A`-linear map `φ` from the projective left
    module `P_n` of the complex of the certificate to `L = A e_X / A f A e_X` vanishes on the
    boundaries: the complex `Hom_A(P_•, L)` has zero differential
    (`KLRW/Certificate/Minimal.lean`). This depends on the `native_decide` axioms of
    `isExactAt_cert` and of `checkMinimal_cert`. -/
    theorem $(mkIdent `comp_leftDRestrict_eq_zero) {$n:ident : ℕ}
        ($φ:ident : leftModule $complex $n →ₗ[KLRWAlg $θ $P] $ideal) :
        $φ ∘ₗ leftDRestrict $complex $n = 0 :=
      RawCertificate.comp_leftDRestrict_eq_zero $checks* $φ)

/-- The declarations `projectiveResolution_d_comp_eq_zero` and
`projectiveResolution_extMk_bijective` of `klrw_resolution`: `projectiveResolution` is minimal, and
its morphisms to the module are the `Ext` groups. The composition of morphisms is written without
the notation `≫`, which is scoped: the namespace `CategoryTheory` need not be open where the command
is used. -/
def minimalResolutionDecls (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  let (θ, P) := (ctx.params, ctx.struct)
  let ideal ← ctx.cupIdeal
  let (n, i, j, f) := (mkIdent `n, mkIdent `i, mkIdent `j, mkIdent `f)
  let resolution := mkIdent `projectiveResolution
  let dComp := mkIdent `projectiveResolution_d_comp_eq_zero
  let checks := minimalityChecks hc
  `(
    /-- **The resolution is minimal**, for the complex of `projectiveResolution`: its
    differential, followed by any morphism to `L = A e_X / A f A e_X`, is zero. This depends on
    the `native_decide` axioms of `projectiveResolution` and of `checkMinimal_cert`. -/
    theorem $dComp ($i:ident $j:ident : ℕ)
        ($f:ident : ($resolution).complex.X $j ⟶ ModuleCat.of (KLRWAlg $θ $P) $ideal) :
        CategoryStruct.comp (($resolution).complex.d $i $j) $f = 0 :=
      RawCertificate.projectiveResolutionAt_d_comp_eq_zero $checks*
        $(mkIdent `isExactAt_cert) $i $j $f

    /-- **`Ext^n_A(L, L)` is `Hom_A(P_n, L)`**, for `L = A e_X / A f A e_X`: every morphism
    from the term of degree `n` of `projectiveResolution` to `L` is a cocycle, and its class
    (`ProjectiveResolution.extMk`) is a bijection onto `Ext^n_A(L, L)`. This depends on the
    `native_decide` axioms of `projectiveResolution` and of `checkMinimal_cert`. -/
    theorem $(mkIdent `projectiveResolution_extMk_bijective) ($n:ident : ℕ) :
        Function.Bijective fun $f:ident :
            ($resolution).complex.X $n ⟶ ModuleCat.of (KLRWAlg $θ $P) $ideal =>
          ($resolution).extMk $f ($n + 1) rfl ($dComp _ _ $f) :=
      RawCertificate.projectiveResolutionAt_extMk_bijective $checks*
        $(mkIdent `isExactAt_cert) $n)

/-- The declarations `checkMinimal_cert`, `comp_leftDRestrict_eq_zero`,
`projectiveResolution_d_comp_eq_zero` and `projectiveResolution_extMk_bijective` of
`klrw_resolution`: the resolution is minimal. They hold if the certificate passes
`checkMinimal` at the non-acyclic states of its witnesses and reductions. They are one command, so
that `elabCorollary` states all of them or none. -/
def resolutionMinimal (ctx : CheckSyntax) (hc : Term) : CommandElabM Command :=
  return joinCommands #[← minimalComplexDecls ctx hc, ← minimalResolutionDecls ctx hc]

/-- The declarations of `klrw_resolution` after the resolution: the grading of the complex, and
the statements that hold only for some certificates, each of them tried: linearity, the
shifts `stateOffset`, the degree of the augmentation, minimality, and the resolution for all
parameters that are units, with its generic case. A statement whose command has an error is left
out, and a message gives its name, the usual reason and the error (`elabCorollary`). There is no
message if `isGradedComplex_deg` fails for its usual reason, as it does in every case with a
repeated colour. -/
def resolutionCorollaries (ctx : CheckSyntax) (hc : Term) : CommandElabM Unit := do
  elabCommand (← resolutionGrading ctx hc)
  elabCorollary `isGradedComplex_deg "an offset of the certificate is not `0`"
    (← resolutionLinear ctx hc) (silent := true)
  elabCorollary `isGradedComplex_stateOffset
    "the offsets of the certificate are not the values of `stateOffset`"
    (← resolutionStateOffset ctx hc)
  elabCorollary `projectiveResolution_π_f_zero_mem_grading
    "the offset of the first summand is not `0`" (← resolutionAugmentation ctx hc)
  elabCorollary `comp_leftDRestrict_eq_zero "the certificate does not pass `checkMinimal`"
    (← resolutionMinimal ctx hc)
  let unitReason := "the parameters are not `KLRWParams.one`, or the graph is not known to be \
    acyclic"
  elabCorollary `exists_projectiveResolution_of_isUnit unitReason
    (← resolutionOfIsUnit ctx hc) (isUsual := fun _ => return !(← isUnitCase ctx))
  elabCorollary `exists_projectiveResolution_generic unitReason
    (← resolutionGeneric ctx hc) (isUsual := fun _ => return !(← isUnitCase ctx)) (silent := true)

/-- `klrw_resolution for hc at st from [M₁, ..., Mₖ] with "reductions.json" "factorizations.json"`
shows that the complex of the certificate of `hc : cert.check θ P = true` is a projective
resolution. Here `st` is the state of the first summand, the `Mᵢ` are the namespaces of uses of
`klrw_witnesses` or `klrw_families`, and the files hold the reductions of the other states and the
factorizations of the differential in degree `0`.

The result is `exists_projectiveResolution`: the complex of projective left modules of the
certificate is the complex of a projective resolution (`projectiveResolution`) of the left ideal
generated by `e_X` in `A / A f A`, for `X = cupObject` and the violated idempotent `f`. The command
also states `isExactAt_cert`, the same results over other rings of coefficients
(`exists_projectiveResolution_baseChange`), and the grading (`isGradedComplex`). It leaves out
`isValid_cupState` and `cupObject` if the current namespace has them already, for the same
structure and state.

It then tries statements that hold only for some certificates, and names those that it leaves
out, with the error (except `isGradedComplex_deg` for a certificate with an offset that is not `0`):
linearity (`isGradedComplex_deg`, `isGradedComplex_stateOffset`), the degree of the augmentation
(`projectiveResolution_π_f_zero_mem_grading`), minimality (`comp_leftDRestrict_eq_zero`,
`projectiveResolution_extMk_bijective`) and the resolution for all parameters that are units
(`exists_projectiveResolution_of_isUnit`), with the case of the universal invertible parameters
(`exists_projectiveResolution_generic`).

The checks are compiled evaluations: the theorems depend on the axioms that `native_decide` adds
for them and for the witnesses. -/
elab "klrw_resolution " "for " hc:term " at " st:term " from " "[" chunks:ident,* "]"
    " with " reductionFile:str factorizationFile:str : command => do
  let ctx ← liftTermElabM (CheckSyntax.ofProof hc)
  checkDataField "reductions" reductionFile
  checkDataField "factorizations" factorizationFile
  checkReader ctx.ring reductionFile fun S _ text => discard
    (reductionsOfString? (S := S) (numRed := ctx.numRed) (finOfNat? ctx.numVertices) text)
  checkReader ctx.ring factorizationFile fun S _ text => discard
    (factorizationsOfString? (S := S) (numRed := ctx.numRed) (finOfNat? ctx.numVertices) text)
  elabCommand (← resolutionExactness ctx hc st chunks.getElems reductionFile factorizationFile)
  elabCommand (← resolutionFirstSummand ctx)
  elabCommand (← resolutionStatement ctx hc)
  resolutionCorollaries ctx hc

end KLRW.Certificate
