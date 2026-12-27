/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import Std.Data.HashSet

/-! # Hash sets made from lists

A lemma on `Std.HashSet.ofList` that the certificate checks use to look up elements of a list.
It does not mention anything specific to KLRW algebras and is a candidate for Mathlib.
-/

public section

namespace Std.HashSet

/-- An element of the table made from a list is in the list. -/
lemma mem_of_mem_ofList {α : Type*} [BEq α] [LawfulBEq α] [Hashable α]
    {l : List α} {a : α} (h : a ∈ Std.HashSet.ofList l) : a ∈ l :=
  List.contains_iff_mem.1 (Std.HashSet.mem_ofList.1 h)

end Std.HashSet
