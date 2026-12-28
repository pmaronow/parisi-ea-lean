module
public import Parisi.Cascade.Defs
public import Parisi.Vendor.Spin.SpinGlassOrder.External
public import Parisi.Vendor.Scalar.SKMB.Paper.ParisiSolution
public import Parisi.Vendor.Scalar.SKMB.Paper.JTVariational

@[expose] public section
noncomputable section
namespace Parisi.ParisiConvexity
open Set Parisi.Cascade

def shiftedPotential (p : Parameters) (ν : OrderLaw) (h : ℝ) : ℝ :=
  Real.log 2 + Paper.parisiPotential (Real.sqrt p.t) ν (0, h)

def PotentialExtensionStatement : Prop :=
  ∀ p : Parameters, SpinGlass.IsFixedFieldGridExtension p.t (shiftedPotential p)

def MixtureStatement : Prop :=
  ∀ (μ ν : OrderLaw) (θ : UnitQ), mix μ ν θ = Paper.parisiMix μ ν θ.val

def AllFieldsStatement : Prop :=
  ∀ (p : Parameters) (μ ν : OrderLaw), μ ≠ ν →
    ∀ θ : UnitQ, θ.val ∈ Ioo (0 : ℝ) 1 → ∀ h : ℝ,
      Paper.parisiPotential (Real.sqrt p.t) (Paper.parisiMix μ ν θ.val) (0, h) <
        (1 - θ.val) * Paper.parisiPotential (Real.sqrt p.t) μ (0, h) +
        θ.val * Paper.parisiPotential (Real.sqrt p.t) ν (0, h)

def PublicMixStrictStatement : Prop :=
  ∀ (p : Parameters) (μ ν : OrderLaw), μ ≠ ν →
    ∀ θ : UnitQ, θ.val ∈ Ioo (0 : ℝ) 1 → ∀ h : ℝ,
      Paper.parisiPotential (Real.sqrt p.t) (mix μ ν θ) (0, h) <
        (1 - θ.val) * Paper.parisiPotential (Real.sqrt p.t) μ (0, h) +
        θ.val * Paper.parisiPotential (Real.sqrt p.t) ν (0, h)

def ShiftedStrictStatement : Prop :=
  ∀ (p : Parameters) (μ ν : OrderLaw), μ ≠ ν →
    ∀ θ : UnitQ, θ.val ∈ Ioo (0 : ℝ) 1 → ∀ h : ℝ,
      shiftedPotential p (mix μ ν θ) h <
        (1 - θ.val) * shiftedPotential p μ h + θ.val * shiftedPotential p ν h

def PotentialDataStatement : Prop :=
  PotentialExtensionStatement ∧ ShiftedStrictStatement

end Parisi.ParisiConvexity
