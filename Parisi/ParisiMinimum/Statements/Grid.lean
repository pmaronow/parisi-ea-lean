module
public import Parisi.Cascade.Interface
public import Parisi.Vendor.Spin.SpinGlassOrder.External

@[expose] public section
open MeasureTheory
namespace Parisi.ParisiMinimum
open Contracts

def TrialLiftStatement : Prop :=
  ∀ (ν : OrderLaw) (L : List ℝ), SpinGlass.IsTrialGrid ν L →
    ∃ g : List UnitQ, g.map Subtype.val = L ∧ g.Pairwise (· < ·) ∧
      ∀ᵐ q ∂ν.toMeasure, q ∈ g

def GridMatchStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (g : List UnitQ),
    SpinGlass.IsTrialGrid ν (g.map Subtype.val) →
    gridPhi p ν g = SpinGlass.gridValue p.t ν (g.map Subtype.val)

def TrialAgreementStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (L : List ℝ), SpinGlass.IsTrialGrid ν L →
    ∃ g : List UnitQ, g.Pairwise (· < ·) ∧ (∀ᵐ q ∂ν.toMeasure, q ∈ g) ∧
      gridPhi p ν g = SpinGlass.gridValue p.t ν L

def GridExtensionStatement : Prop :=
  FiniteRecursionStatement →
    ∀ p : Parameters, SpinGlass.IsFixedFieldGridExtension p.t (phi p)

end Parisi.ParisiMinimum
