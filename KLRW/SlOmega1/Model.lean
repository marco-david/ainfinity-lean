/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.SlOmega1.Model.Contraction
public import KLRW.SlOmega1.Model.Koszul
public import KLRW.SlOmega1.Model.Operators

/-! # The commutative model of the resolution of the cup module for `sl_{n+2}` and `ω₁`

Let `E` be a finite linearly ordered set (the edges of a path), `R` a commutative ring and
`a`, `b`, `c : E → R`. The files collected here study a differential on the functions `x` on the
pairs `(J, j)` of a set `J` of edges and a number `j`. The functions that vanish at the pairs with
`|E| ≤ |J| + j` (`Model.IsTruncated`) describe the morphisms from an object into the resolution of
the cup module (`KLRW/SlOmega1/Complex.lean`), and the differential and the contraction preserve
them. The files are pure commutative algebra and do not mention KLRW algebras.

The differential `Model.diff a b c` is the sum of the Koszul differential of `a` in the variable
`J` and of the exterior multiplication with `∑ e, c e * b e * ε_e`, which lowers `j`:

`(D x) (J, j) = ∑_{e ∉ J} ± a e * x (J ∪ {e}, j) + ∑_{e ∈ J} ± c e * b e * x (J ∖ {e}, j + 1)`.

It squares to zero if `∑ e, c e * (a e * b e) = 0` (`Model.diff_diff`).

This module collects three files: the elementary operators and their relations
(`KLRW/SlOmega1/Model/Operators.lean`), the differential and its contraction
(`KLRW/SlOmega1/Model/Contraction.lean`), and the comparison of the reduced functions with a Koszul
complex (`KLRW/SlOmega1/Model/Koszul.lean`).

## Main definitions

* `Model.diff a b c`: the differential.
* `Model.contractEdge e`, `Model.wedgeEdge e`: the contraction and the exterior multiplication at
  one edge. All cancellations of signs are in their Clifford relations.
* `Model.IsTruncated m x`, `Model.IsConcentrated k x`, `Model.IsReduced f x`: `x` vanishes
  at the pairs with `m < |J| + j`, with `|J| + 2 j ≠ k`, and outside the pairs `(J, 0)` with
  `f ∉ J`.
* `Model.projection a b c f u`: the map `1 - D H - H D` for `H = Model.homotopy f u`, where
  `c f * b f * u = 1`. Its values are reduced functions.
* `Model.contraction a b c f u g`: the contracting homotopy of the model.
* `Model.koszulRestrict emb`, `Model.koszulExtend emb f`: the passage between the reduced
  functions and the functions on the sets of edges other than `f`.

## Main statements

* `Model.diff_diff`: the differential squares to zero.
* `Model.isReduced_projection`: the projection takes values in the reduced functions.
* `Model.diff_contraction_add`: the contracting homotopy, if `a g = 1` for an edge `g ≠ f`.
* `Model.koszulRestrict_diff`, `Model.diff_koszulExtend`: on the reduced functions the
  differential is the Koszul differential of `a` on the edges other than `f`.
-/
