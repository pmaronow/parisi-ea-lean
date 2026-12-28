module
public import Parisi.PinLikelihood.Statements.Scalar

namespace Parisi.PinLikelihood.Proofs

open MeasureTheory

private lemma sepNegFactor (q r : ℝ) (hq : 0 < q) (hr : 0 ≤ r)
    (hsq : Parisi.plSquareStatement) :
    Integrable (fun h : ℝ => Real.exp ((-(q * r)) * h ^ 2 / 2)) Parisi.standard ∧
      (∫ h, Real.exp ((-(q * r)) * h ^ 2 / 2) ∂Parisi.standard) =
        (Real.sqrt (1 + q * r))⁻¹ := by
  have h0 : 0 ≤ q * r := mul_nonneg hq.le hr
  have hc : -(q * r) < 1 := by linarith
  obtain ⟨hi, hI⟩ := hsq (-(q * r)) hc
  have e : (Real.sqrt (1 - -(q * r)))⁻¹ = (Real.sqrt (1 + q * r))⁻¹ := by
    rw [sub_neg_eq_add]
  exact ⟨hi, hI.trans e⟩

private lemma sepPosFactor (q r : ℝ) (hqr : q * r < 1)
    (hsq : Parisi.plSquareStatement) :
    Integrable (fun h : ℝ => Real.exp ((q * r) * h ^ 2 / 2)) Parisi.standard ∧
      (∫ h, Real.exp ((q * r) * h ^ 2 / 2) ∂Parisi.standard) =
        (Real.sqrt (1 - q * r))⁻¹ := by
  obtain ⟨hi, hI⟩ := hsq (q * r) hqr
  exact ⟨hi, hI⟩

private lemma sqrt_split (q r : ℝ) (hq : 0 < q) (hr : 0 ≤ r) :
    Real.sqrt (1 - q ^ 2 * r ^ 2) = Real.sqrt (1 + q * r) * Real.sqrt (1 - q * r) := by
  have h0 : 0 ≤ q * r := mul_nonneg hq.le hr
  rw [← Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 1 + q * r)]
  congr 1
  ring

public theorem plSeparatedMoment : Parisi.plSeparatedMomentStatement := by
  unfold Parisi.plSeparatedMomentStatement
  intro hsq q r hq hr hqr
  have h0 : 0 ≤ q * r := mul_nonneg hq.le hr
  obtain ⟨hi1, hI1⟩ := sepNegFactor q r hq hr hsq
  obtain ⟨hi2, hI2⟩ := sepPosFactor q r hqr hsq
  have : IsProbabilityMeasure Parisi.standard := by
    unfold Parisi.standard
    infer_instance
  have hmeas : Measurable (Parisi.plSeparated q r) := by
    unfold Parisi.plSeparated
    fun_prop
  have hint : Integrable (Parisi.plSeparated q r) (Parisi.standard.prod Parisi.standard) := by
    exact (hi1.mul_prod hi2).const_mul (Real.rpow (1 - r ^ 2) (q / 2))
  have hprod :
      ∫ z, Parisi.plSeparated q r z ∂(Parisi.standard.prod Parisi.standard) =
        Real.rpow (1 - r ^ 2) (q / 2) *
          ((∫ h, Real.exp ((-(q * r)) * h ^ 2 / 2) ∂Parisi.standard) *
            (∫ h, Real.exp ((q * r) * h ^ 2 / 2) ∂Parisi.standard)) := by
    rw [← integral_prod_mul (fun h : ℝ => Real.exp ((-(q * r)) * h ^ 2 / 2))
      (fun h : ℝ => Real.exp ((q * r) * h ^ 2 / 2)), ← integral_const_mul]
    rfl
  refine ⟨hmeas, hint, ?_⟩
  unfold Parisi.plMoment
  rw [hprod, hI1, hI2, sqrt_split q r hq hr,
    div_eq_mul_inv _ (Real.sqrt (1 + q * r) * Real.sqrt (1 - q * r)), mul_inv]

end Parisi.PinLikelihood.Proofs
