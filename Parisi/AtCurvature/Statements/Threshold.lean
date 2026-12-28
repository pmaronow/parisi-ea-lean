module
public import Parisi.Model.Public
public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.WIT.Statements

@[expose] public section
namespace Parisi.AtCurvature
open MeasureTheory Set

def FieldIdentitiesStatement : Prop :=
  ∀ (p : Parameters) (q : UnitQ),
    (Integrable (fun z => Real.tanh (fieldAt p q z) ^ 2) standard ∧
      (∫ z, Real.tanh (fieldAt p q z) ^ 2 ∂standard) =
        SpinGlass.BP.WIT.tanhSquareAverage (p.γ + p.t * q.val)) ∧
    (Integrable (fun z => (Real.cosh (fieldAt p q z))⁻¹ ^ 4) standard ∧
      (∫ z, (Real.cosh (fieldAt p q z))⁻¹ ^ 4 ∂standard) =
        SpinGlass.pointMassStabilityIntegral p.t p.γ q.val)

def SelectedPointStatement : Prop :=
  ∀ p : Parameters, IsFixed p (fixedPoint p) →
    (fixedPoint p).val ∈ Ioo (0 : ℝ) 1 ∧
    (fixedPoint p).val =
      SpinGlass.BP.WIT.tanhSquareAverage (p.γ + p.t * (fixedPoint p).val) ∧
    atValue p = p.t * SpinGlass.pointMassStabilityIntegral p.t p.γ (fixedPoint p).val

def ChenStatement : Prop :=
  ∀ (p : Parameters) (q : UnitQ), q.val ∈ Ioo (0 : ℝ) 1 →
    q.val = SpinGlass.BP.WIT.tanhSquareAverage (p.γ + p.t * q.val) →
    p.t * SpinGlass.pointMassStabilityIntegral p.t p.γ q.val ≤ 1 →
    ∀ μ : OrderLaw, SpinGlass.IsParisiPair p.t p.γ (functional p) μ →
      μ = SpinGlass.orderDirac q

def DiracLawStatement : Prop :=
  ∀ q : UnitQ, SpinGlass.orderDirac q = diracProba q

def StableOnPairStatement : Prop :=
  ∀ p : Parameters, IsFixed p (fixedPoint p) →
    SpinGlass.IsParisiPair p.t p.γ (functional p) (parisiMeasure p) →
    atValue p ≤ 1 → parisiMeasure p = diracProba (fixedPoint p)

end Parisi.AtCurvature
