module
public import Parisi.Cascade.Interface
public import Parisi.Vendor.Scalar.SpinGlassOrder.ParameterWitnesses

@[expose] public section
namespace Parisi.AtVariation
open MeasureTheory

def StabilityIntegralStatement : Prop :=
  ∀ (p : Parameters) (q : UnitQ),
    Measurable (fun z => (Real.cosh (fieldAt p q z))⁻¹ ^ 4) ∧
    Integrable (fun z => (Real.cosh (fieldAt p q z))⁻¹ ^ 4) standard ∧
    SpinGlass.pointMassStabilityIntegral p.t p.γ q.val =
      ∫ z, (Real.cosh (fieldAt p q z))⁻¹ ^ 4 ∂standard

def InstabilityAdapterStatement : Prop :=
  ∀ (p : Parameters) (q : UnitQ), IsFixed p q →
    1 < p.t * SpinGlass.pointMassStabilityIntegral p.t p.γ q.val →
    ∀ ν : OrderLaw, SpinGlass.IsParisiPair p.t p.γ (functional p) ν →
      0 < SpinGlass.overlapVariance ν

def StrictInputStatement : Prop :=
  ∀ p : Parameters, 1 < atValue p →
    IsFixed p (fixedPoint p) ∧
    1 < p.t * SpinGlass.pointMassStabilityIntegral p.t p.γ (fixedPoint p).val

def InstabilityStatement : Prop :=
  ∀ p : Parameters, SpinGlass.IsParisiPair p.t p.γ (functional p) (parisiMeasure p) →
    1 < atValue p → 0 < SpinGlass.overlapVariance (parisiMeasure p)

end Parisi.AtVariation
