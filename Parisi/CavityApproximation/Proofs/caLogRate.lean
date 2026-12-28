module
public import Parisi.CavityApproximation.Statements.Rate

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory

public theorem caLogRate : Parisi.caLogRateStatement := by
  intro hInt hYoung hDist hWeighted X _ μ _ f g K n hn hf hg hfg
  have hlf : Integrable (fun y => Real.log (f y)) μ := hInt X μ f K hf
  have hlg : Integrable (fun y => Real.log (g y)) μ := hInt X μ g K hg
  have hfpos : ∀ y, 0 < f y := hf.2.1
  have hgpos : ∀ y, 0 < g y := hg.2.1
  have hfinv : caSq μ (fun y => (f y)⁻¹) K := hf.2.2.2
  have hginv : caSq μ (fun y => (g y)⁻¹) K := hg.2.2.2
  have hW := hWeighted X μ f g K n hn hfg hfinv hginv
  have hbI : Integrable (fun y => n * (f y - g y)^2 + (((f y)⁻¹)^2 + ((g y)⁻¹)^2) / 2) μ :=
    hW.1
  have hbB : (∫ y, (n * (f y - g y)^2 + (((f y)⁻¹)^2 + ((g y)⁻¹)^2) / 2) ∂μ) ≤ 2 * K :=
    hW.2
  have hF : Integrable (fun y => Real.log (f y) - Real.log (g y)) μ := hlf.sub hlg
  have hAbsF : Integrable (fun y => |Real.log (f y) - Real.log (g y)|) μ := hF.abs
  have hsub : (∫ y, Real.log (f y) ∂μ) - (∫ y, Real.log (g y) ∂μ)
      = ∫ y, (Real.log (f y) - Real.log (g y)) ∂μ :=
    (integral_sub hlf hlg).symm
  have habs : |∫ y, (Real.log (f y) - Real.log (g y)) ∂μ|
      ≤ ∫ y, |Real.log (f y) - Real.log (g y)| ∂μ :=
    abs_integral_le_integral_abs
  have hpt : ∀ y, Real.sqrt n * |Real.log (f y) - Real.log (g y)|
      ≤ n * (f y - g y)^2 + (((f y)⁻¹)^2 + ((g y)⁻¹)^2) / 2 :=
    fun y => hYoung hDist n hn.le (f y) (g y) (hfpos y) (hgpos y)
  have hmono : (∫ y, Real.sqrt n * |Real.log (f y) - Real.log (g y)| ∂μ)
      ≤ ∫ y, (n * (f y - g y)^2 + (((f y)⁻¹)^2 + ((g y)⁻¹)^2) / 2) ∂μ :=
    integral_mono (hAbsF.const_mul (Real.sqrt n)) hbI (fun y => hpt y)
  have hscale : (∫ y, Real.sqrt n * |Real.log (f y) - Real.log (g y)| ∂μ)
      = Real.sqrt n * ∫ y, |Real.log (f y) - Real.log (g y)| ∂μ := by
    rw [MeasureTheory.integral_const_mul]
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have h2 : Real.sqrt n * (∫ y, |Real.log (f y) - Real.log (g y)| ∂μ) ≤ 2 * K := by
    rw [← hscale]
    exact hmono.trans hbB
  have key : (∫ y, |Real.log (f y) - Real.log (g y)| ∂μ) * Real.sqrt n ≤ 2 * K := by
    rw [mul_comm]
    exact h2
  calc |(∫ y, Real.log (f y) ∂μ) - (∫ y, Real.log (g y) ∂μ)|
      = |∫ y, (Real.log (f y) - Real.log (g y)) ∂μ| := by rw [hsub]
    _ ≤ ∫ y, |Real.log (f y) - Real.log (g y)| ∂μ := habs
    _ ≤ 2 * K / Real.sqrt n := (le_div_iff₀ hsqrt).2 key

end Parisi.CavityApproximation.Proofs
