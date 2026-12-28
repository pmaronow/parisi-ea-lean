-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Mathlib.Basic.ENNReal.Basic

@[expose] public section

namespace FunctionalInequalities.Energy

structure Functional (X : Type*) where

  toFun : X → ENNReal

namespace Functional

variable {X : Type*}

instance : CoeFun (Functional X) fun _ ↦ X → ENNReal where
  coe energy := energy.toFun

@[simp]
theorem mk_apply (energy : X → ENNReal) (x : X) : mk energy x = energy x := rfl

@[ext]
theorem ext {left right : Functional X} (h : ∀ x, left x = right x) : left = right := by
  cases left with
  | mk left =>
    cases right with
    | mk right =>
      congr
      funext x
      exact h x

def comap {Y : Type*} (energy : Functional Y) (f : X → Y) : Functional X where
  toFun x := energy (f x)

@[simp]
theorem comap_apply {Y : Type*} (energy : Functional Y) (f : X → Y) (x : X) :
    energy.comap f x = energy (f x) :=
  rfl

def FiniteAt (energy : Functional X) (x : X) : Prop :=
  energy x ≠ ⊤

theorem finiteAt_iff_lt_top (energy : Functional X) (x : X) :
    energy.FiniteAt x ↔ energy x < ⊤ := by
  rw [FiniteAt, lt_top_iff_ne_top]

def domain (energy : Functional X) : Set X :=
  {x | energy.FiniteAt x}

@[simp]
theorem mem_domain (energy : Functional X) (x : X) :
    x ∈ energy.domain ↔ energy.FiniteAt x :=
  Iff.rfl

def finiteValue (energy : Functional X) (x : energy.domain) : NNReal :=
  (energy x.1).toNNReal

@[simp]
theorem coe_finiteValue (energy : Functional X) (x : energy.domain) :
    (energy.finiteValue x : ENNReal) = energy x.1 :=
  ENNReal.coe_toNNReal x.2

instance : Zero (Functional X) where
  zero := ⟨fun _ ↦ 0⟩

@[simp]
theorem zero_apply (x : X) : (0 : Functional X) x = 0 := rfl

@[simp]
theorem zero_finiteAt (x : X) : (0 : Functional X).FiniteAt x := by
  simp [FiniteAt]

@[simp]
theorem domain_zero : (0 : Functional X).domain = Set.univ := by
  ext x
  simp

@[simp]
theorem finiteValue_zero (x : (0 : Functional X).domain) :
    (0 : Functional X).finiteValue x = 0 :=
  rfl

end Functional

def ZeroEnergy {X : Type*} [Zero X] (energy : Functional X) : Prop :=
  energy 0 = 0

namespace ZeroEnergy

variable {X : Type*} [Zero X] {energy : Functional X}

theorem finiteAt_zero (h : ZeroEnergy energy) : energy.FiniteAt 0 := by
  change energy.toFun 0 ≠ ⊤
  change energy.toFun 0 = 0 at h
  rw [h]
  exact ENNReal.zero_ne_top

theorem zero_mem_domain (h : ZeroEnergy energy) : (0 : X) ∈ energy.domain :=
  h.finiteAt_zero

@[simp]
theorem zero : ZeroEnergy (0 : Functional X) :=
  rfl

end ZeroEnergy

end FunctionalInequalities.Energy
