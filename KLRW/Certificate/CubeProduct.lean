/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Cube

/-! # The product of two cube certificates

Let the blocks of a state `Y` with two red strands be minuscule words. The cube of `Y`
(`KLRW/FreeStrand/Cube.lean`) has one summand for every set of bound strands, so `2 ^ (m + n)`
summands if the block of the first red strand has `n` black strands and the block of the second has
`m`. A strand that leaves its block does not pass the other block. So the diagrams that only move
strands of one block are the same for every position of the strands of the other block, and the
cube of `Y` can be given as the product of two smaller cubes, as for a tensor product of complexes:

* the cube `lo` of the first block, with `2 ^ n` summands, in which the strands of the second block
  stay bound;
* the cube `hi` of the second block, with `2 ^ m` summands, in which the strands of the first block
  stay bound.

This file defines the certificate of the product. Nothing is proved about it here: a case applies
`RawCertificate.check` and `checkCube` to the product itself, so the result does not depend on the
two factors being cubes. The product only makes the data smaller: the factors have
`2 ^ m + 2 ^ n` summands, and the components of the product are theirs, up to a sign, once for
every summand of the other factor.

## Main definitions

* `KLRW.Certificate.RawCertificate.cubeProduct hi lo states`: the product, with the given states of
  its summands.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {S V : Type*} {numRed : ℕ} [Ring S]

/-- **The product of two cube certificates.** The summand number `i * n + j` of the product belongs
to the summands `i` of `hi` and `j` of `lo`, where `n` is the number of summands of `lo`; this is
the order of `KLRW.KLRWObject.cubeStates` when `hi` is the cube of the last block. Its state is the
entry `i * n + j` of `states`, its degree and its grading shift are the sums of those of the two
summands, and its idempotent is the identity. The components are those of `hi`, for every summand
`j` of `lo`, with the sign `(-1) ^ h` for the degree `h` of `j`, and those of `lo`, for every
summand `i` of `hi`. They keep their generators and coefficients, and their words start at the
state of their source in the product. -/
def RawCertificate.cubeProduct (hi lo : RawCertificate S V numRed)
    (states : List (List (StrandData V numRed))) : RawCertificate S V numRed :=
  let n := lo.summands.length
  let table := states.toArray
  let stateOf (r : ℕ) := table.getD r []
  { summands := hi.summands.zipIdx.flatMap fun a => lo.summands.zipIdx.map fun b =>
      { state := stateOf (a.2 * n + b.2), idem := [(1, ⟨stateOf (a.2 * n + b.2), []⟩)],
        hdeg := a.1.hdeg + b.1.hdeg, offset := a.1.offset + b.1.offset, label := 0 }
    components :=
      (lo.summands.zipIdx.flatMap fun b => hi.components.map fun x =>
        { src := x.src * n + b.2, tgt := x.tgt * n + b.2,
          elt := x.elt.map fun t =>
            ((-1) ^ b.1.hdeg * t.1, ⟨stateOf (x.src * n + b.2), t.2.gens⟩) }) ++
      (List.range hi.summands.length).flatMap fun i => lo.components.map fun x =>
        { src := i * n + x.src, tgt := i * n + x.tgt,
          elt := x.elt.map fun t => (t.1, ⟨stateOf (i * n + x.src), t.2.gens⟩) } }

end KLRW.Certificate
