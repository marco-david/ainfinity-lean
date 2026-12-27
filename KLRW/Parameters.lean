/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.KLRWAlgebra

/-! # The parameters of the KLRW algebra

Basic facts on the parameters `KLRWParams S Γ` of a KLRW algebra and on their specialization
`KLRWParams.map f` along a ring homomorphism `f`.

## Main definitions

* `KLRWParams.one S Γ`, `KLRWParams.zero S Γ`: the parameters that are all equal to `1`, and those
  that are all equal to `0`.

## Main statements

* `KLRWParams.one_map`, `KLRWParams.zero_map`: specializing the parameters `1` gives `1`, and
  specializing `0` gives `0`.
* `KLRWParams.map_id`, `KLRWParams.map_comp`: functoriality in the ring homomorphism.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} {Γ : SimpleGraph V}
variable {S T U : Type*}

namespace KLRWParams

@[ext]
lemma ext {θ θ' : KLRWParams S Γ} (hr : θ.r = θ'.r) (ht : θ.t = θ'.t) (hu : θ.u = θ'.u) :
    θ = θ' := by
  cases θ
  cases θ'
  congr

/-- The parameters that are all equal to `1`. -/
def one (S : Type*) [One S] (Γ : SimpleGraph V) : KLRWParams S Γ where
  r _ := 1
  t _ := 1
  u _ := 1

@[simp] lemma one_r [One S] (i : V) : (one S Γ).r i = 1 := rfl

@[simp] lemma one_t [One S] (d : Γ.Dart) : (one S Γ).t d = 1 := rfl

@[simp] lemma one_u [One S] (i : V) : (one S Γ).u i = 1 := rfl

/-- The parameters that are all equal to `0`: the origin of the space of parameters. -/
def zero (S : Type*) [Zero S] (Γ : SimpleGraph V) : KLRWParams S Γ where
  r _ := 0
  t _ := 0
  u _ := 0

@[simp] lemma zero_r [Zero S] (i : V) : (zero S Γ).r i = 0 := rfl

@[simp] lemma zero_t [Zero S] (d : Γ.Dart) : (zero S Γ).t d = 0 := rfl

@[simp] lemma zero_u [Zero S] (i : V) : (zero S Γ).u i = 0 := rfl

variable [CommRing S] [CommRing T] [CommRing U] (f : S →+* T) (θ : KLRWParams S Γ)

/-- Specializing the parameters `1` gives the parameters `1`. -/
@[simp] lemma one_map : (one S Γ).map f = one T Γ := by
  ext <;> simp [map]

/-- Specializing the parameters `0` gives the parameters `0`. -/
@[simp] lemma zero_map : (zero S Γ).map f = zero T Γ := by
  ext <;> simp [map]

@[simp] lemma map_r (i : V) : (θ.map f).r i = f (θ.r i) := rfl

@[simp] lemma map_t (d : Γ.Dart) : (θ.map f).t d = f (θ.t d) := rfl

@[simp] lemma map_u (i : V) : (θ.map f).u i = f (θ.u i) := rfl

/-- Specializing along the identity does not change the parameters. -/
@[simp] lemma map_id : θ.map (RingHom.id S) = θ := rfl

/-- Specializing along a composite is specializing twice. -/
lemma map_comp (g : T →+* U) : θ.map (g.comp f) = (θ.map f).map g := rfl

end KLRWParams

end KLRW
