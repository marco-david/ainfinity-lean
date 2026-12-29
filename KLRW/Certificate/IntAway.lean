/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Json
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.RingTheory.Localization.Away.Basic

/-! # The ring `ℤ[1 / N]` as a coefficient ring of certificates

`intAway N` is the subring `ℤ[1 / N]` of `ℚ`: the rational numbers `q` for which some `q * N ^ k` is
an integer. Its operations are those of `ℚ`, so compiled code can run the checks of a certificate
with coefficients in `intAway N`, at the cost of the checks over `ℚ`. For `N ≠ 0` it is the
localization of `ℤ` away from `N`. So a certificate that was checked over `intAway N` has a base
change to every commutative ring in which `N` is a unit (`intAwayLift`), and not only to
`ℚ`-algebras.

## Main definitions

* `KLRW.Certificate.intAway N`: the subring `ℤ[1 / N]` of `ℚ`.
* `KLRW.Certificate.intAway.ofRat?`: a rational number as an element of `ℤ[1 / N]`, if its
  denominator divides a power of `N`.
* `KLRW.Certificate.instFromJsonIntAway`: the reader of coefficients, in the format of `ℚ`. A
  number whose denominator does not divide a power of `N` is an error.
* `KLRW.Certificate.intAwayLift`: the homomorphism from `ℤ[1 / N]` to a commutative ring in which
  `N` is a unit.
-/

@[expose] public section

namespace KLRW.Certificate

/-- The subring `ℤ[1 / N]` of `ℚ`: the numbers `q` for which some `q * N ^ k` is an integer. (For
`N = 0` this is `ℚ`.) -/
def intAway (N : ℕ) : Subring ℚ where
  carrier := {q | ∃ (k : ℕ) (a : ℤ), q * N ^ k = a}
  mul_mem' := by
    rintro p q ⟨k, a, ha⟩ ⟨l, b, hb⟩
    exact ⟨k + l, a * b, by rw [pow_add, mul_mul_mul_comm, ha, hb, Int.cast_mul]⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro p q ⟨k, a, ha⟩ ⟨l, b, hb⟩
    refine ⟨k + l, a * N ^ l + b * N ^ k, ?_⟩
    push_cast
    rw [← ha, ← hb]
    ring
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro q ⟨k, a, ha⟩
    exact ⟨k, -a, by rw [neg_mul, ha, Int.cast_neg]⟩

namespace intAway

variable {N : ℕ}

lemma mem_iff {q : ℚ} : q ∈ intAway N ↔ ∃ (k : ℕ) (a : ℤ), q * N ^ k = a := Iff.rfl

/-- A rational number whose denominator divides a power of `N` is in `ℤ[1 / N]`. -/
lemma mem_of_den_dvd {q : ℚ} {k : ℕ} (h : q.den ∣ N ^ k) : q ∈ intAway N := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k, q.num * c, ?_⟩
  rw [← Nat.cast_pow, hc, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul,
    Int.cast_natCast]

/-- The rational number `q` as an element of `ℤ[1 / N]`, if its denominator divides a power of
`N`. The exponent of a prime in the denominator is at most the binary logarithm of the
denominator, so one power is enough for the test. -/
def ofRat? (N : ℕ) (q : ℚ) : Option (intAway N) :=
  if h : q.den ∣ N ^ (Nat.log2 q.den + 1) then some ⟨q, mem_of_den_dvd h⟩ else none

/-- The number `1 / c` in `ℤ[1 / N]`, if `c` divides a power of `N`, and `0` otherwise. -/
def inv (N : ℕ) (c : ℤ) : intAway N := (ofRat? N (c : ℚ)⁻¹).getD 0

/-- The number `N` is a unit in `ℤ[1 / N]`. -/
lemma isUnit_natCast (hN : N ≠ 0) : IsUnit (N : intAway N) := by
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN
  exact IsUnit.of_mul_eq_one ⟨(N : ℚ)⁻¹, 1, 1, by simp [hN']⟩ (Subtype.ext (by simp [hN']))

/-- For `N ≠ 0`, the subring `intAway N` of `ℚ` is the localization of `ℤ` away from `N`. -/
theorem isLocalizationAway (hN : N ≠ 0) : IsLocalization.Away (N : ℤ) (intAway N) where
  map_units := by
    rintro ⟨_, k, rfl⟩
    simpa using (isUnit_natCast hN).pow k
  surj := by
    rintro ⟨q, k, a, h⟩
    exact ⟨(a, ⟨(N : ℤ) ^ k, k, rfl⟩), Subtype.ext (by simpa using h)⟩
  exists_of_eq h := ⟨1, by simpa using h⟩

end intAway

open Lean in
/-- Read an element of `ℤ[1 / N]`: a rational number in the format of `instFromJsonRat`, whose
denominator divides a power of `N`. -/
scoped instance instFromJsonIntAway (N : ℕ) : FromJson (intAway N) where
  fromJson? j := do
    let q : ℚ ← fromJson? j
    match intAway.ofRat? N q with
    | some x => pure x
    | none => throw s!"the denominator of {q} does not divide a power of {N}"

variable {N : ℕ} {R : Type*} [CommRing R]

open intAway in
/-- The homomorphism from `ℤ[1 / N]` to a commutative ring in which `N` is a unit. -/
noncomputable def intAwayLift (hN : N ≠ 0) (h : IsUnit (N : R)) : intAway N →+* R :=
  have := isLocalizationAway hN
  IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom R) (by simpa using h)

/-- A nonzero natural number is a unit in a `ℚ`-algebra. -/
lemma isUnit_natCast_of_algebraRat [Algebra ℚ R] (hN : N ≠ 0) : IsUnit (N : R) := by
  simpa using (IsUnit.mk0 (N : ℚ) (Nat.cast_ne_zero.2 hN)).map (algebraMap ℚ R)

end KLRW.Certificate
