module
public import Parisi.AtVariation.Statements.Instability
public import Parisi.Vendor.Scalar.SKMB.Paper.GaussianDifferentiation

namespace Parisi.AtVariation.Proofs

open MeasureTheory

private theorem fieldAt_continuous (p : Parisi.Parameters) (q : Parisi.UnitQ) :
    Continuous (fun z : ℝ => Parisi.fieldAt p q z) := by
  unfold Parisi.fieldAt
  exact continuous_const.mul continuous_id

private theorem integrand_eq_sech (p : Parisi.Parameters) (q : Parisi.UnitQ) (z : ℝ) :
    (Real.cosh (Parisi.fieldAt p q z))⁻¹ ^ 4 = Paper.sech (Parisi.fieldAt p q z) ^ 4 := by
  rw [Paper.sech, one_div]

private theorem measurable_integrand (p : Parisi.Parameters) (q : Parisi.UnitQ) :
    Measurable (fun z : ℝ => (Real.cosh (Parisi.fieldAt p q z))⁻¹ ^ 4) := by
  have hs : Continuous (fun z : ℝ => Paper.sech (Parisi.fieldAt p q z) ^ 4) :=
    (Paper.gaussian_continuous_sech.comp (fieldAt_continuous p q)).pow 4
  have he : (fun z : ℝ => (Real.cosh (Parisi.fieldAt p q z))⁻¹ ^ 4) =
      fun z : ℝ => Paper.sech (Parisi.fieldAt p q z) ^ 4 :=
    funext (integrand_eq_sech p q)
  rw [he]
  exact hs.measurable

private theorem integrable_integrand (p : Parisi.Parameters) (q : Parisi.UnitQ) :
    Integrable (fun z : ℝ => (Real.cosh (Parisi.fieldAt p q z))⁻¹ ^ 4) Parisi.standard := by
  have h := Paper.integrable_gaussian_sech_pow 0 (Real.sqrt (p.γ + p.t * q.val)) 4
  have he : (fun z : ℝ => (Real.cosh (Parisi.fieldAt p q z))⁻¹ ^ 4) =
      fun z : ℝ => Paper.sech (0 + Real.sqrt (p.γ + p.t * q.val) * z) ^ 4 := by
    funext z
    simp only [Parisi.fieldAt, zero_add, Paper.sech, one_div]
  rw [he]
  exact h

private theorem pointMass_eq (p : Parisi.Parameters) (q : Parisi.UnitQ) :
    SpinGlass.pointMassStabilityIntegral p.t p.γ q.val =
      ∫ z, (Real.cosh (Parisi.fieldAt p q z))⁻¹ ^ 4 ∂Parisi.standard :=
  rfl

public theorem StabilityIntegral : Parisi.AtVariation.StabilityIntegralStatement := by
  unfold Parisi.AtVariation.StabilityIntegralStatement
  intro p q
  exact ⟨measurable_integrand p q, integrable_integrand p q, pointMass_eq p q⟩

end Parisi.AtVariation.Proofs
