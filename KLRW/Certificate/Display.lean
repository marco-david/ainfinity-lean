/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Basic

/-! # The complex of a certificate, printed

A raw certificate (`KLRW.Certificate.RawCertificate`) is the data of a complex of projective
left modules over the KLRW algebra `A`: summands `P_a = A g_a`, with `g_a` an idempotent at a
state `X_a`, in a homological degree and with a grading shift, and components of the
differential. The functions of this file write this data as text, to read it:

* `RawCertificate.summary`: the number of summands in each homological degree, and how many of
  them have each grading shift;
* `RawCertificate.describe`: in addition every summand and every component of the differential.

For a certificate `cert` over `ℤ` or `ℚ`, with vertices `Fin n`: `#eval IO.println cert.summary`.
In a module, `#eval` needs the compiled code of what it evaluates: `KLRW/Certificate/Command.lean`
imports this file, so a module that uses its commands (with `meta import
KLRW.Certificate.Command`) can print the certificate that it defines; for a certificate of
another module, add a `meta import` of that module.

## Notation

* A state is the list of its strands from left to right: `Rm` is the `m`-th red strand from
  the left, and a number `c` is a black strand of the colour `c`, the vertex `c - 1`.
* `xp` is a dot on the strand at the position `p`, and `ψk` is the crossing of the strands at
  the positions `k` and `k + 1`. Positions are counted from `1` in the text. A word is written
  in the order of its list of generators, which is the order of the product in
  `KLRW.strandGenSeq`: the first generator is applied last.
* `P[a] = A e(X) ⟨s⟩` is the summand number `a` (counted from `0`, as in the data), at the
  state `X`, with the grading shift `s` of the data (`RawSummand.offset`); `A g e(X)` if its
  idempotent `g` is not the identity of `X`. A component from `P[a]` to `P[b]` is homogeneous
  of the degree `1 + s_a - s_b` (`RawCertificate.check` tests this).

Nothing here is used in a proof: the text is a view of the data that the checks are about.
-/

public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {S : Type*} {n numRed : ℕ}

/-- The name of a strand: `Rm` for the `m`-th red strand from the left, and `c` for a black
strand of the colour `c`, the vertex `c - 1`. -/
def strandName : StrandData (Fin n) numRed → String
  | .red m => s!"R{m.val + 1}"
  | .black i => s!"{i.val + 1}"

/-- The name of a state: the names of its strands from left to right. -/
def stateName (st : List (StrandData (Fin n) numRed)) : String :=
  " ".intercalate (st.map strandName)

/-- The name of a generator: `xp` for a dot at the position `p` and `ψk` for the crossing of the
positions `k` and `k + 1`, counted from `1`. -/
def genName : RawGen → String
  | .dot p => s!"x{p + 1}"
  | .cross k => s!"ψ{k + 1}"

/-- A term of a raw element as text: the coefficient, if it is not `1`, and the generators of
the word in the order of their list (the first one is applied last). -/
def termName [ToString S] (t : S × RawWord (Fin n) numRed) : String :=
  let coeff := toString t.1
  let word := " ".intercalate (t.2.gens.map genName)
  if coeff = "1" then (if word = "" then "1" else word)
  else if word = "" then coeff else s!"({coeff}) {word}"

/-- A raw element as text: the sum of its terms. -/
def eltName [ToString S] (x : RawElt S (Fin n) numRed) : String :=
  if x.isEmpty then "0" else " + ".intercalate (x.map termName)

/-- Whether the idempotent of a summand is written as the identity of its state: one term, with
the empty word. -/
def RawSummand.hasIdentityIdem [ToString S] (s : RawSummand S (Fin n) numRed) : Bool :=
  match s.idem with
  | [t] => toString t.1 = "1" && t.2.gens.isEmpty
  | _ => false

/-- A summand as text: `A e(X) ⟨s⟩` for the state `X` and the grading shift `s`, or
`A g e(X) ⟨s⟩, g = ...` if the idempotent is not written as the identity. -/
def RawSummand.name [ToString S] (s : RawSummand S (Fin n) numRed) : String :=
  if s.hasIdentityIdem then s!"A e({stateName s.state}) ⟨{s.offset}⟩"
  else s!"A g e({stateName s.state}) ⟨{s.offset}⟩, g = {eltName s.idem}"

/-- The largest homological degree of a summand (`0` if there is none). -/
def RawCertificate.maxDegree (cert : RawCertificate S (Fin n) numRed) : ℕ :=
  (cert.summands.map (·.hdeg)).foldl max 0

/-- The summands of the homological degree `i`, with their indices. -/
def RawCertificate.summandsOfDegree (cert : RawCertificate S (Fin n) numRed) (i : ℕ) :
    List (RawSummand S (Fin n) numRed × ℕ) :=
  cert.summands.zipIdx.filter (·.1.hdeg = i)

/-- The line of `RawCertificate.summary` for the homological degree `i`: the number of summands,
and the number of summands for each grading shift, as `shift: number`. -/
def RawCertificate.degreeLine (cert : RawCertificate S (Fin n) numRed) (i : ℕ) : String :=
  let shifts := (cert.summandsOfDegree i).map (·.1.offset)
  let counts := (shifts.dedup.mergeSort (· ≤ ·)).map fun s => s!"{s}: {shifts.count s}"
  s!"degree {i}: {shifts.length} summand{if shifts.length = 1 then "" else "s"}, \
    by shift {", ".intercalate counts}"

/-- A summary of the complex of a certificate: the numbers of summands and of components of the
differential, and for each homological degree the number of summands with each grading shift. -/
def RawCertificate.summary (cert : RawCertificate S (Fin n) numRed) : String :=
  "\n".intercalate <|
    s!"{cert.summands.length} summands in the homological degrees 0 to {cert.maxDegree}, \
      {cert.components.length} components of the differential" ::
    (List.range (cert.maxDegree + 1)).map cert.degreeLine

/-- The summands of the homological degree `i` as text, one in a line: `P[a] = A e(X) ⟨s⟩`. -/
def RawCertificate.summandLines [ToString S] (cert : RawCertificate S (Fin n) numRed) (i : ℕ) :
    List String :=
  (cert.summandsOfDegree i).map fun s => s!"  P[{s.2}] = {s.1.name}"

/-- The components of the differential that start in the homological degree `i`, as text, one
in a line: `P[a] → P[b]: x` for the component `x` from the summand `a` to the summand `b`. -/
def RawCertificate.componentLines [ToString S] (cert : RawCertificate S (Fin n) numRed) (i : ℕ) :
    List String :=
  (cert.components.filter fun x => (cert.summands[x.src]?.map (·.hdeg)) = some i).map fun x =>
    s!"  P[{x.src}] → P[{x.tgt}]: {eltName x.elt}"

/-- The complex of a certificate as text: the summary, then for each homological degree its
summands and the components of the differential that start there. Components that start in
degree `0` or at a missing summand, which `RawCertificate.check` rejects, are not printed. -/
def RawCertificate.describe [ToString S] (cert : RawCertificate S (Fin n) numRed) : String :=
  "\n".intercalate <| cert.summary :: (List.range (cert.maxDegree + 1)).flatMap fun i =>
    s!"summands of degree {i}:" :: cert.summandLines i ++
      if i = 0 then [] else s!"differential from degree {i}:" :: cert.componentLines i

end KLRW.Certificate
