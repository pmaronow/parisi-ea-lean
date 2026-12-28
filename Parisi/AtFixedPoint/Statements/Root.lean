module
public import Parisi.Core.Targets
public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.WIT.Statements

@[expose] public section
open MeasureTheory Set
namespace Parisi.AtFixedPoint

def FieldAverageStatement : Prop :=
  ∀ (p : Parameters) (s : UnitQ),
    Measurable (fun z => Real.tanh (fieldAt p s z) ^ 2) ∧
    Integrable (fun z => Real.tanh (fieldAt p s z) ^ 2) standard ∧
    SpinGlass.BP.WIT.tanhSquareAverage (p.γ + p.t * s.val) =
      ∫ z, Real.tanh (fieldAt p s z) ^ 2 ∂standard

def InteriorRootAdapterStatement : Prop :=
  FieldAverageStatement → ∀ p : Parameters, ∃! q : UnitQ, IsFixed p q

def SelectedRootStatement : Prop :=
  ∀ p : Parameters, IsFixed p (fixedPoint p) ∧
    ∀ r : ℝ, r ∈ Ioo (0 : ℝ) 1 →
      r = SpinGlass.BP.WIT.tanhSquareAverage (p.γ + p.t * r) → r = (fixedPoint p).val

end Parisi.AtFixedPoint
