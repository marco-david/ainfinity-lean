/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.StandardConeExistence
public import KLRW.FreeStrand.StandardConeSoundness
public import KLRW.FreeStrand.StandardDecomposition

/-! # Resolutions of the cup modules as iterated cones

Let `P` have two red strands and weight zero, and let the parameters be units. The complex of
standard modules resolves the cup modules (`KLRW/Standard/GradedExact.lean`). This file glues
projective resolutions of the standard modules along the differential of this complex.

Let `T` be an `IdempotentSumComplex` whose summands are divided into blocks, one block for every
class `i : BlockRep P`, such that the block of `i` is a resolution of the standard module of `i`,
shifted by the degree of `i`. If the components between the first summands of the blocks are the
elements `KLRW.moveElt` of the differential of the complex of standard modules, then `T` is a
resolution of the cup modules. Conversely, if the resolutions of the standard modules are given,
there are components between the blocks for which this holds.

This file collects the three parts of the argument: the decompositions into blocks
(`KLRW/FreeStrand/StandardDecomposition.lean`), the soundness
(`KLRW/FreeStrand/StandardConeSoundness.lean`) and the existence of the components
(`KLRW/FreeStrand/StandardConeExistence.lean`).

## Main definitions

* `KLRW.IsStandardDecomposition T rank lo hi v`: the block of the class `i` consists of the summands
  with rank in `[lo i, hi i)`, and its first summand is `v i`.
* `KLRW.IsStandardCone T rank lo hi v`: the blocks are resolutions of the standard modules, and the
  components between their first summands are those of the complex of standard modules.
* `KLRW.standardClasses v`: the tuple of the classes, in the standard modules, of the components of
  a tuple at the summands `v i`.
* `KLRW.cupAugmentation T v`: the augmentation to the cup modules.
* `KLRW.IsStandardCone.projectiveResolution`: the projective resolution of the cup modules.

## Main statements

* `KLRW.IsStandardCone.isResolutionOn`: the blocks of degree at least `n` are a resolution.
* `KLRW.IsStandardCone.exists_leftD_eq`: exactness in positive degrees.
* `KLRW.IsStandardCone.ker_cupAugmentation`: exactness in degree zero.
* `KLRW.IsStandardDecomposition.exists_isStandardCone`: the components between the blocks exist.

## Proof

Both main results are proved by downward induction on `n`, for the summands in the blocks of the
classes of degree at least `n`. Their boundaries of degree `n` are the tuples whose classes are in
the image of the part of degree `n + 1` under the differential of the complex of standard modules.
The blocks of degree `n` form a direct sum. The induction step is the cone lemma
(`KLRW.IsResolutionOn.cone`, `KLRW.exists_isResolutionOn_cone`), and the injectivity in the lowest
degree is the exactness of the complex of standard modules in degree `n + 1`.
-/
