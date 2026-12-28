module
public import Parisi.Cascade.Interface
public import Parisi.Vendor.Spin.SpinGlassOrder.Principal

@[expose] public section
namespace Parisi.AtVariation
open MeasureTheory

def SelectedLawStatement : Prop :=
  Contracts.FiniteRecursionStatement → Contracts.ParisiMinimumStatement →
    ∀ p : Parameters,
      SpinGlass.IsParisiPair p.t p.γ (functional p) (parisiMeasure p) ∧
      ∀ j : ℕ, Measurable (fun x : UnitQ => x.val ^ j) ∧
        Integrable (fun x : UnitQ => x.val ^ j) (parisiMeasure p).toMeasure ∧
        SpinGlass.overlapMoment (parisiMeasure p) j = moment (parisiMeasure p) j

def SelectedVarianceStatement : Prop :=
  ∀ p : Parameters,
    SpinGlass.IsParisiPair p.t p.γ (functional p) (parisiMeasure p) ∧
    SpinGlass.overlapVariance (parisiMeasure p) = variance p

end Parisi.AtVariation
