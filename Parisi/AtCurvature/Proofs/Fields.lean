module
public import Parisi.AtCurvature.Statements.Threshold
public import Parisi.Vendor.Scalar.SKMB.Paper.Gaussian

namespace Parisi.AtCurvature.Proofs
open MeasureTheory

private lemma tanh_sq_integrable_field (p : Parameters) (q : UnitQ) :
    Integrable (fun z => Real.tanh (fieldAt p q z) ^ 2) standard := by
  have h := Paper.integrable_gaussian_tanh_sq 1 0 (p.γ + p.t * q.val)
  have hf : (fun z => Real.tanh (fieldAt p q z) ^ 2) =
      (fun z => Real.tanh (Paper.gaussianField 1 0 (p.γ + p.t * q.val) z) ^ 2) := by
    funext z
    simp [fieldAt, Paper.gaussianField]
  rw [hf]
  exact h

private lemma cosh_inv_pow4_integrable_field (p : Parameters) (q : UnitQ) :
    Integrable (fun z => (Real.cosh (fieldAt p q z))⁻¹ ^ 4) standard := by
  have h := Paper.integrable_gaussian_sech_pow 0 (Real.sqrt (p.γ + p.t * q.val)) 4
  have hf : (fun z => (Real.cosh (fieldAt p q z))⁻¹ ^ 4) =
      (fun z => Paper.sech (0 + Real.sqrt (p.γ + p.t * q.val) * z) ^ 4) := by
    funext z
    simp [fieldAt, Paper.sech, one_div]
  rw [hf]
  exact h

private lemma tanh_sq_integral_field (p : Parameters) (q : UnitQ) :
    (∫ z, Real.tanh (fieldAt p q z) ^ 2 ∂standard) =
      SpinGlass.BP.WIT.tanhSquareAverage (p.γ + p.t * q.val) := by
  unfold SpinGlass.BP.WIT.tanhSquareAverage SpinGlass.scalarGaussianHeat
  simp only [zero_add, fieldAt]
  rfl

private lemma cosh_inv_pow4_integral_field (p : Parameters) (q : UnitQ) :
    (∫ z, (Real.cosh (fieldAt p q z))⁻¹ ^ 4 ∂standard) =
      SpinGlass.pointMassStabilityIntegral p.t p.γ q.val := by
  unfold SpinGlass.pointMassStabilityIntegral
  simp only [fieldAt]
  rfl

public theorem Fields : Parisi.AtCurvature.FieldIdentitiesStatement := by
  unfold Parisi.AtCurvature.FieldIdentitiesStatement
  intro p q
  exact ⟨⟨tanh_sq_integrable_field p q, tanh_sq_integral_field p q⟩,
    ⟨cosh_inv_pow4_integrable_field p q, cosh_inv_pow4_integral_field p q⟩⟩

end Parisi.AtCurvature.Proofs
