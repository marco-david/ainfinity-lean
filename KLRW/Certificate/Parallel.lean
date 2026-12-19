/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Data.List.Basic

/-! # Checks whose parts are evaluated as parallel tasks

The checks of the witnesses of exactness are conjunctions of many independent Boolean checks: one
for every summand of the complex. When such a check is evaluated by compiled code
(`native_decide`), its parts can run on several cores.

`KLRW.Certificate.allAsync l p` is the Boolean `l.all p`, written so that compiled code computes
every value `p a` as a task of its own (`Task.spawn`) and then waits for the results. For the
logic a task is its value, so `allAsync l p = l.all p` (`allAsync_eq_all`, a `simp` lemma), and
the kernel can still evaluate a check written with it. Nothing new is trusted: a proof by
`native_decide` already trusts the compiled evaluation of the check, of which tasks are a part.

Mathlib's `List.mapAsyncChunked` is the same idea for `List.map`; it has no lemma that relates it
to `List.map`, which the soundness proofs of the checks need.

Tasks pay off when a part does work of its own, as the straightening of the products of a
witness at a single state. They do not when the parts mostly read shared data: the reference
counts of data that several threads share are updated atomically, and the threads wait for each
other. For this reason the rows of `d ≫ d = 0` (`checkRows`) are checked one after the other, and
so are the source states of a family witness (`checkFamilyWitnessByState`): for a family of a
case with 10 strands, tasks made that check 15% faster on four cores and three times as
expensive in CPU time, while four such checks in processes of their own run side by side at
nearly full speed.
-/

@[expose] public section

namespace KLRW.Certificate

variable {α : Type*}

/-- The conjunction of `p a` over the elements `a` of the list `l`, with every value `p a`
computed as a task of its own, so that compiled code evaluates them in parallel. As a term it is
`l.all p` (`allAsync_eq_all`). All the tasks are started, also when one of them returns `false`
early. -/
def allAsync (l : List α) (p : α → Bool) : Bool :=
  (l.map fun a => Task.spawn fun _ => p a).all Task.get

@[simp]
theorem allAsync_eq_all (l : List α) (p : α → Bool) : allAsync l p = l.all p := by
  simp [allAsync, List.all_map, Function.comp_def, Task.spawn]

theorem allAsync_eq_true {l : List α} {p : α → Bool} :
    allAsync l p = true ↔ ∀ a ∈ l, p a = true := by
  simp

end KLRW.Certificate
