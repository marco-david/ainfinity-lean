/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.CommandSyntax
public meta import Lean.Elab.Command

/-! # The command that assembles the projective resolution of a certificate

`klrw_resolution for hc at st from [M₁, ..., Mₖ] with "reductions.json" "factorizations.json"` shows
that the complex of a certificate is a projective resolution, from the witnesses that
`klrw_witnesses` and `klrw_families` declared in the namespaces `Mᵢ`. Each definition of this file
generates some of its declarations:

* `KLRW.Certificate.resolutionExactness`, `KLRW.Certificate.resolutionFirstSummand`,
  `KLRW.Certificate.resolutionStatement`: the checks, exactness, and the resolution;
* `KLRW.Certificate.resolutionCorollaries`: the grading, and the statements that hold only for some
  certificates (`KLRW.Certificate.elabCommandIfValid`): linearity, the degree of the augmentation,
  minimality, and the resolution for all parameters that are units.

The checks are compiled evaluations: the theorems that the command declares depend on axioms that
`native_decide` adds for them. `KLRW/Certificate/Command.lean` is an overview of all commands, with
the imports that a module needs to use them.
-/

public meta section

namespace KLRW.Certificate

open Lean Elab Command Meta KLRW.Straightening CategoryTheory

/-- The declarations of `klrw_resolution` up to exactness: the object of the first summand, the
check in degree `0`, the reductions, and exactness of the complexes of morphisms. -/
def resolutionExactness (ctx : CheckSyntax) (hc st : Term) (chunks : Array Ident)
    (reductionFile factorizationFile : StrLit) : CommandElabM Command := do
  let (ring, θ, P, cert) := (ctx.ring, ctx.params, ctx.struct, ctx.cert)
  let n := Syntax.mkNatLit ctx.numVertices
  let numRed := Syntax.mkNatLit ctx.numRed
  let field (c : Ident) (x : Name) : Ident := mkIdentFrom c (c.getId ++ x)
  let pairs ← chunks.mapM fun c => `(($(field c `states), $(field c `acyclic)))
  let exact ← chunks.foldrM (init := ← `(fun _ h => nomatch h)) fun c proof =>
    `(List.forall_mem_cons.2 ⟨$(field c `hasWitnessesAtStates), $proof⟩)
  let isValid := mkIdent `isValid_cupState
  let factorizations := mkIdent `factorizations
  let reductions := mkIdent `reductions
  let baseChunks := mkIdent `baseChunks
  let baseStates := mkIdent `baseStates
  let acyclicBaseStates := mkIdent `acyclicBaseStates
  let hasWitnesses := mkIdent `hasWitnessesAtStates_baseStates
  let checkChain := mkIdent `checkStateReductionChain_reductions
  let covers := mkIdent `coversAllStates_baseStates_reductions
  `(
    /-- The state of the first summand of the certificate is a state of the structure. -/
    theorem $isValid : RawState.isValid $P $st = true := by decide +kernel

    /-- The object of the first summand of the certificate. -/
    def $(mkIdent `cupObject) : KLRWObject $P := KLRWObject.ofList $st $isValid

    /-- The factorizations through violated states of the entries of the differential from
    degree `1` to degree `0`, read from the data file. -/
    def $factorizations : List (RawElt $ring (Fin $n) $numRed) :=
      factorizationsOfString (finOfNat? $n) (include_str $factorizationFile)

    /-- The certificate passes `checkDegreeZero`. This is a compiled evaluation: it depends on
    an axiom that `native_decide` adds for it. -/
    theorem $(mkIdent `checkDegreeZero_cert) :
        checkDegreeZero $θ $P $cert $factorizations = true := by
      native_decide

    /-- The reductions of the other states to the base states, read from the data file. -/
    def $reductions : List (RawStateReduction $ring (Fin $n) $numRed) :=
      reductionsOfString (finOfNat? $n) (include_str $reductionFile)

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
      RawCertificate.HasWitnessesAtStates.flatMap (chunks := $baseChunks) $exact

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
      native_decide

    /-- The complexes of morphisms from all objects into the complex of the certificate are
    exact in positive degrees, and in degree `0` at the violated objects. This depends on
    `native_decide` axioms: those of the witnesses, of the chain of reductions and of the test
    that all states are covered. -/
    theorem $(mkIdent `isExactAt_cert) (Y : KLRWObject $P) :
        IsExactAt (RawCertificate.toIdempotentSumComplexOfCheck $θ $P $cert $hc) Y :=
      RawCertificate.isExactAt_of_checkStateReductions $hasWitnesses $checkChain $isValid
        $covers Y

    /-- The same over every commutative ring `T` with a homomorphism `f` from the ring of the
    checks: the complexes of morphisms from all objects into the base change of the complex of
    the certificate are exact. No check is evaluated again: this depends on the
    `native_decide` axioms of `isExactAt_cert`. -/
    theorem $(mkIdent `isExactAt_cert_baseChange) {T : Type*} [CommRing T] (f : $ring →+* T)
        (Y : KLRWObject $P) :
        IsExactAt ((RawCertificate.toIdempotentSumComplexOfCheck $θ $P $cert $hc).map
          (KLRWCat.baseChange f $θ)) Y :=
      RawCertificate.isExactAt_map_of_checkStateReductions f $hasWitnesses $checkChain
        $isValid $covers Y)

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

/-- The last declarations of `klrw_resolution`: the projective resolution, and the theorem that
the complex of the certificate is a projective resolution. -/
def resolutionStatement (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  let (θ, P, cert, ring) := (ctx.params, ctx.struct, ctx.cert, ctx.ring)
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
        $(mkIdent `cupObject_toList)

    /-- **The complex of the certificate is a projective resolution over every ring of
    coefficients.** For a commutative ring `T` with a homomorphism `f` from the ring of the
    checks, let `A` be the KLRW algebra over `T` with the parameters `θ.map f`. The base change
    along `f` of the complex of the certificate gives a complex of projective left `A`-modules,
    and this is the complex of a projective resolution of the left ideal generated by `e_X` in
    the quotient of `A` by the two-sided ideal of the violated idempotent, for the object
    `X = cupObject`. No check is evaluated again: this depends on the `native_decide` axioms of
    `exists_projectiveResolution`. -/
    theorem $(mkIdent `exists_projectiveResolution_baseChange) {T : Type*} [CommRing T]
        (f : $ring →+* T) :
        ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg (KLRWParams.map f $θ) $P)
            (Submodule.span (KLRWAlg (KLRWParams.map f $θ) $P)
              {(Submodule.Quotient.mk (idemMorph (KLRWParams.map f $θ) $(mkIdent `cupObject)) :
                KLRWAlg (KLRWParams.map f $θ) $P ⧸ (TwoSidedIdeal.span
                  {violatedIdem (KLRWParams.map f $θ) $P:term}).asIdeal)})),
          R.complex = leftChainComplex
            ((RawCertificate.toIdempotentSumComplexOfCheck $θ $P $cert $hc).map
              (KLRWCat.baseChange f $θ)) :=
      RawCertificate.exists_projectiveResolution_baseChange f $hc $checkDegreeZero
        ($(mkIdent `isExactAt_cert_baseChange) f) $(mkIdent `cupObject_toList))

/-- Elaborate a command that holds only for some certificates. If the command has an error, it
is undone, with its messages, and the result is `false`. This is so for every error, also for one
that does not mean that the statement is false, such as a missing `meta import`. The command is
elaborated in this thread, so that its errors are known when it returns. -/
def elabCommandIfValid (cmd : Command) : CommandElabM Bool := do
  let saved ← get
  modify fun s => { s with messages := {} }
  withScope (fun scope => { scope with opts := Elab.async.set scope.opts false }) (elabCommand cmd)
  if (← get).messages.hasErrors then
    set saved
    return false
  modify fun s => { s with messages := saved.messages ++ s.messages }
  return true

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
              (Submodule.span (KLRWAlg $θ' $P)
                {(Submodule.Quotient.mk (idemMorph $θ' $(mkIdent `cupObject)) :
                  KLRWAlg $θ' $P ⧸ (TwoSidedIdeal.span {violatedIdem $θ':term $P:term}).asIdeal)})),
            ($R).complex = leftChainComplex
              (((RawCertificate.toIdempotentSumComplexOfCheck (KLRWParams.one $ring $Γ) $P $cert
                $hc).map (KLRWCat.baseChange $f (KLRWParams.one $ring $Γ))).map
                  (KLRWCat.rescale $hρ)) :=
      RawCertificate.exists_projectiveResolution_of_isUnit $f
        (by first
          | exact SimpleGraph.isAcyclic_pathGraph _
          | exact isAcyclic_dynkinD (by decide)
          | exact isAcyclic_dynkinE (by decide))
        $hc $(mkIdent `checkDegreeZero_cert) ($(mkIdent `isExactAt_cert_baseChange) $f)
        $(mkIdent `cupObject_toList) $hr $ht $hu)

/-- The declarations `checkMinimal_cert`, `comp_leftDRestrict_eq_zero`,
`projectiveResolution_d_comp_eq_zero` and `projectiveResolution_extMk_bijective` of
`klrw_resolution`: the resolution is minimal. They hold if the certificate passes
`checkMinimal` at the non-acyclic states of its witnesses and reductions. The composition of
morphisms is written without the notation `≫`, which is scoped: the namespace `CategoryTheory`
need not be open where the command is used. -/
def resolutionMinimal (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  let (θ, P, cert) := (ctx.params, ctx.struct, ctx.cert)
  let complex ← ctx.complex hc
  let ideal ← ctx.cupIdeal
  let (n, i, j, f, φ) := (mkIdent `n, mkIdent `i, mkIdent `j, mkIdent `f, mkIdent `φ)
  let resolution := mkIdent `projectiveResolution
  let checkMinimal := mkIdent `checkMinimal_cert
  let dComp := mkIdent `projectiveResolution_d_comp_eq_zero
  let checks : Array Term := #[hc, mkIdent `checkDegreeZero_cert,
    mkIdent `hasWitnessesAtStates_baseStates, mkIdent `checkStateReductionChain_reductions,
    mkIdent `isValid_cupState, mkIdent `coversAllStates_baseStates_reductions, checkMinimal,
    mkIdent `cupObject_toList]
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
      RawCertificate.comp_leftDRestrict_eq_zero $checks* $φ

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

/-- The declarations of `klrw_resolution` after the resolution: the grading of the complex, and
the statements that hold only for some certificates, each of them tried: linearity, the
shifts `stateOffset`, the degree of the augmentation, minimality, and the resolution for all
parameters that are units. A statement whose command has an error is left out; a message names it
with the usual reason, not with the error (`elabCommandIfValid`), except for
`isGradedComplex_deg`, which fails in every case with a repeated colour. -/
def resolutionCorollaries (ctx : CheckSyntax) (hc : Term) : CommandElabM Unit := do
  elabCommand (← resolutionGrading ctx hc)
  discard <| elabCommandIfValid (← resolutionLinear ctx hc)
  unless ← elabCommandIfValid (← resolutionStateOffset ctx hc) do
    logInfo "klrw_resolution: `isGradedComplex_stateOffset` is not stated, since the offsets \
      of the certificate are not the values of `stateOffset`"
  unless ← elabCommandIfValid (← resolutionAugmentation ctx hc) do
    logInfo "klrw_resolution: `projectiveResolution_π_f_zero_mem_grading` is not stated, since \
      the offset of the first summand is not `0`"
  unless ← elabCommandIfValid (← resolutionMinimal ctx hc) do
    logInfo "klrw_resolution: minimality (`comp_leftDRestrict_eq_zero`) is not stated, since \
      the certificate does not pass `checkMinimal`"
  unless ← elabCommandIfValid (← resolutionOfIsUnit ctx hc) do
    logInfo "klrw_resolution: `exists_projectiveResolution_of_isUnit` is not stated, since the \
      parameters are not `KLRWParams.one`, or the graph is not known to be acyclic"

/-- `klrw_resolution for hc at st from [M₁, ..., Mₖ] with "reductions.json" "factorizations.json"`
shows that the complex of the certificate of `hc : cert.check θ P = true` is a projective
resolution. Here `st` is the state of the first summand, the `Mᵢ` are the namespaces of uses of
`klrw_witnesses` or `klrw_families`, and the files hold the reductions of the other states and the
factorizations of the differential in degree `0`.

The result is `exists_projectiveResolution`: the complex of projective left modules of the
certificate is the complex of a projective resolution (`projectiveResolution`) of the left ideal
generated by `e_X` in `A / A f A`, for `X = cupObject` and the violated idempotent `f`. The command
also states `isExactAt_cert`, the same results over other rings of coefficients
(`exists_projectiveResolution_baseChange`), and the grading (`isGradedComplex`).

It then tries statements that hold only for some certificates, and names those that it leaves
out (except `isGradedComplex_deg`, which fails for every certificate with a repeated colour):
linearity (`isGradedComplex_deg`, `isGradedComplex_stateOffset`), the degree of the augmentation
(`projectiveResolution_π_f_zero_mem_grading`), minimality (`comp_leftDRestrict_eq_zero`,
`projectiveResolution_extMk_bijective`) and the resolution for all parameters that are units
(`exists_projectiveResolution_of_isUnit`).

The checks are compiled evaluations: the theorems depend on the axioms that `native_decide` adds
for them and for the witnesses. -/
elab "klrw_resolution " "for " hc:term " at " st:term " from " "[" chunks:ident,* "]"
    " with " reductionFile:str factorizationFile:str : command => do
  let ctx ← liftTermElabM (CheckSyntax.ofProof hc)
  checkDataField "reductions" reductionFile
  checkDataField "factorizations" factorizationFile
  elabCommand (← resolutionExactness ctx hc st chunks.getElems reductionFile factorizationFile)
  elabCommand (← resolutionFirstSummand ctx)
  elabCommand (← resolutionStatement ctx hc)
  resolutionCorollaries ctx hc

end KLRW.Certificate
