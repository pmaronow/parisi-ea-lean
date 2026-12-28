module
public import Parisi.AtFixedPoint.Statements.Root
public import Parisi.Vendor.Scalar.SKMB.Paper.GaussianDifferentiation

namespace Parisi.AtFixedPoint.Proofs

open MeasureTheory

private theorem fieldAt_tanh_sq_continuous (p : Parameters) (s : UnitQ) :
    Continuous (fun z => Real.tanh (Parisi.fieldAt p s z) ^ 2) := by
  unfold Parisi.fieldAt
  have hc : Continuous (fun z : ℝ => Real.sqrt (p.γ + p.t * s.val) * z) :=
    continuous_const.mul continuous_id
  exact (Paper.gaussian_continuous_tanh.comp hc).pow 2

private theorem fieldAt_tanh_sq_integrable (p : Parameters) (s : UnitQ) :
    Integrable (fun z => Real.tanh (Parisi.fieldAt p s z) ^ 2) Parisi.standard := by
  have h := Paper.integrable_gaussian_tanh_sq 1 0 (p.γ + p.t * s.val)
  have e : (fun z => Real.tanh (Parisi.fieldAt p s z) ^ 2)
      = (fun z => Real.tanh (Paper.gaussianField 1 0 (p.γ + p.t * s.val) z) ^ 2) := by
    funext z
    simp only [Parisi.fieldAt, Paper.gaussianField, one_mul, add_zero]
  rw [e]
  exact h

private theorem tanhSquareAverage_eq_integral (p : Parameters) (s : UnitQ) :
    SpinGlass.BP.WIT.tanhSquareAverage (p.γ + p.t * s.val) =
      ∫ z, Real.tanh (Parisi.fieldAt p s z) ^ 2 ∂Parisi.standard := by
  unfold SpinGlass.BP.WIT.tanhSquareAverage SpinGlass.scalarGaussianHeat
    SpinGlass.standardNormal Parisi.standard Parisi.fieldAt
  simp only [zero_add]

public theorem FieldAverage : Parisi.AtFixedPoint.FieldAverageStatement := by
  unfold Parisi.AtFixedPoint.FieldAverageStatement
  intro p s
  exact ⟨(fieldAt_tanh_sq_continuous p s).measurable,
    fieldAt_tanh_sq_integrable p s,
    tanhSquareAverage_eq_integral p s⟩

end Parisi.AtFixedPoint.Proofs
