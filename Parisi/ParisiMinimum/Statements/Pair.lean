module
public import Parisi.ParisiMinimum.Statements.Grid
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarTrialDensity

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace Parisi.ParisiMinimum
open Contracts

def ScaleStatement : Prop :=
  ∀ p : Parameters, SpinGlass.IsFixedFieldGridExtension p.t (phi p) →
    ∀ ν : OrderLaw, Integrable (phi p ν) (gaussianReal 0 p.γ.toNNReal) →
      Integrable (fun z => phi p ν (Real.sqrt p.γ * z)) SpinGlass.standardNormal ∧
      (∫ h, phi p ν h ∂gaussianReal 0 p.γ.toNNReal) =
        ∫ z, phi p ν (Real.sqrt p.γ * z) ∂SpinGlass.standardNormal

def AveragedIdentityStatement : Prop :=
  FiniteRecursionStatement → ∀ p : Parameters,
    functional p = SpinGlass.averagedScalarFunctional p.t p.γ (phi p)

def FunctionalStatement : Prop :=
  FiniteRecursionStatement → ∀ p : Parameters,
    SpinGlass.IsParisiFunctional p.t p.γ (functional p)

def FunctionalUniqueStatement : Prop :=
  FiniteRecursionStatement → ∀ (p : Parameters) (F : OrderLaw → ℝ),
    SpinGlass.IsParisiFunctional p.t p.γ F ↔ F = functional p

def MinimizerEquivStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw),
    SpinGlass.IsParisiMinimizer (functional p) ν ↔ Minimizes p ν

def SelectedEqualityStatement : Prop :=
  FiniteRecursionStatement → ParisiMinimumStatement →
    ∀ (p : Parameters) (F : OrderLaw → ℝ) (μ : OrderLaw),
      SpinGlass.IsParisiPair p.t p.γ F μ ↔ F = functional p ∧ μ = parisiMeasure p

def SelectedPairStatement : Prop :=
  FiniteRecursionStatement → ParisiMinimumStatement →
    ∀ p : Parameters, SpinGlass.IsParisiPair p.t p.γ (functional p) (parisiMeasure p)

end Parisi.ParisiMinimum
