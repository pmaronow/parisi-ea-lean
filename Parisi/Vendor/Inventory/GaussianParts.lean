module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Parisi.Inventory

private theorem densityDerivative (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal m v)
      (-(v : ℝ)⁻¹ * (gaussianPDFReal m v x * (x - m))) x := by
  rw [gaussianPDFReal_def]
  have hd := (((((hasDerivAt_id' x).sub_const m).pow 2).neg.div_const
    (2 * (v : ℝ))).exp).const_mul (Real.sqrt (2 * Real.pi * v))⁻¹
  convert hd using 1
  simp only [Nat.cast_ofNat, Pi.neg_apply, Pi.pow_apply, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem integrableDensity {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {f : ℝ → ℝ} (hf : Integrable f (gaussianReal m v)) :
    Integrable (fun x ↦ gaussianPDFReal m v x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hf
  simpa only [toReal_gaussianPDF, smul_eq_mul] using hf

theorem gaussianParts {m : ℝ} {v : ℝ≥0} {f g : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (g x) x)
    (hf : Integrable f (gaussianReal m v)) (hg : Integrable g (gaussianReal m v))
    (hxf : Integrable (fun x ↦ (x - m) * f x) (gaussianReal m v)) :
    (∫ x, (x - m) * f x ∂gaussianReal m v) = v * ∫ x, g x ∂gaussianReal m v := by
  by_cases hv : v = 0
  · simp [hv, gaussianReal_zero_var]
  let P := gaussianPDFReal m v
  let D := fun x ↦ -(v : ℝ)⁻¹ * (P x * (x - m))
  have he (x : ℝ) : D x * f x = -(v : ℝ)⁻¹ * (P x * ((x - m) * f x)) := by
    simp only [D, mul_assoc]
  have hD : Integrable (D * f) := by
    simp only [Pi.mul_def, he]
    exact (integrableDensity hv hxf).const_mul _
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := P) (u' := D) (v := f) (v' := g)
    (fun x _ ↦ densityDerivative m v x) (fun x _ ↦ hd x)
    (integrableDensity hv hg) hD (integrableDensity hv hf)
  simp_rw [he, integral_const_mul, neg_mul, neg_neg] at h
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  rw [h, mul_inv_cancel_left₀ (show (v : ℝ) ≠ 0 by exact_mod_cast hv)]

end Parisi.Inventory
