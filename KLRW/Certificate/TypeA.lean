/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! # Dynkin diagrams of type `A` in certificate checks

The Dynkin diagram of type `Aₙ` is `SimpleGraph.pathGraph n`. Checking a certificate evaluates
the adjacency of its vertices many times, in the kernel or in compiled code. Mathlib decides this
adjacency through the covering relation of `Fin n`, which is slow to evaluate; this file provides
a scoped instance that compares the values of the vertices instead.
-/

@[expose] public section

namespace KLRW.Certificate

open SimpleGraph

/-- Adjacency in the path graph (the Dynkin diagram of type `A`), decided by comparing the values
of the vertices. -/
scoped instance (priority := high) decidableRelPathGraphAdj (n : ℕ) :
    DecidableRel (pathGraph n).Adj :=
  fun _ _ => decidable_of_iff' _ pathGraph_adj

end KLRW.Certificate
