module
public import Parisi.Cascade.Interface

@[expose] public section
open MeasureTheory ProbabilityTheory Set

namespace Parisi.ParisiMinimum
open Cascade Contracts

def MomentMixStatement : Prop :=
  ∀ (μ ν : OrderLaw) (θ : UnitQ), moment (mix μ ν θ) 2 =
    (1 - θ.val) * moment μ 2 + θ.val * moment ν 2

def StrictAverageStatement : Prop :=
  ParisiConvexityStatement → Targets.recursion_uniqueStatement →
  ∀ (p : Parameters) (μ ν : OrderLaw), μ ≠ ν →
    ∀ θ : UnitQ, θ.val ∈ Ioo (0 : ℝ) 1 →
      (∫ h, phi p (mix μ ν θ) h ∂gaussianReal 0 p.γ.toNNReal) <
        (1 - θ.val) * (∫ h, phi p μ h ∂gaussianReal 0 p.γ.toNNReal) +
        θ.val * (∫ h, phi p ν h ∂gaussianReal 0 p.γ.toNNReal)

def BoundaryMixStatement : Prop :=
  ∀ (μ ν : OrderLaw) (θ : UnitQ), (μ = ν ∨ θ.val = 0 ∨ θ.val = 1) →
    ∀ F : OrderLaw → ℝ, F (mix μ ν θ) = (1 - θ.val) * F μ + θ.val * F ν

def StrictFunctionalStatement : Prop :=
  ParisiConvexityStatement → Targets.recursion_uniqueStatement →
  ∀ (p : Parameters) (μ ν : OrderLaw), μ ≠ ν →
    ∀ θ : UnitQ, θ.val ∈ Ioo (0 : ℝ) 1 →
      functional p (mix μ ν θ) <
        (1 - θ.val) * functional p μ + θ.val * functional p ν

def ConvexFunctionalStatement : Prop :=
  ParisiConvexityStatement → Targets.recursion_uniqueStatement →
  ∀ (p : Parameters) (μ ν : OrderLaw) (θ : UnitQ),
    functional p (mix μ ν θ) ≤
      (1 - θ.val) * functional p μ + θ.val * functional p ν

end Parisi.ParisiMinimum
