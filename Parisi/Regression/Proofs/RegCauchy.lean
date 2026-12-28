module
public import Parisi.Regression.Statements.Approximation

namespace Parisi.Regression.Proofs

open MeasureTheory

private lemma regCauchy_abs_memLp {X : Type} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (hu : Measurable u) (hu2 : Integrable (fun x => u x ^ 2) μ) :
    MemLp (fun x => |u x|) 2 μ := by
  have hm : Measurable (fun x => |u x|) := continuous_abs.measurable.comp hu
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  simpa only [sq_abs] using hu2

private lemma regCauchy_holder {X : Type} [MeasurableSpace X] {μ : Measure X}
    {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu2 : Integrable (fun x => u x ^ 2) μ) (hv2 : Integrable (fun x => v x ^ 2) μ) :
    ∫ x, |u x| * |v x| ∂μ ≤
      (∫ x, u x ^ 2 ∂μ) ^ (1 / (2:ℝ)) * (∫ x, v x ^ 2 ∂μ) ^ (1 / (2:ℝ)) := by
  have hA := regCauchy_abs_memLp hu hu2
  have hB := regCauchy_abs_memLp hv hv2
  have hH : ∫ x, |u x| * |v x| ∂μ ≤
      (∫ x, |u x| ^ (2:ℝ) ∂μ) ^ (1 / (2:ℝ)) * (∫ x, |v x| ^ (2:ℝ) ∂μ) ^ (1 / (2:ℝ)) :=
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ fun x => abs_nonneg (u x)) (ae_of_all _ fun x => abs_nonneg (v x))
      (by rw [ENNReal.ofReal_ofNat]; exact hA) (by rw [ENNReal.ofReal_ofNat]; exact hB)
  simpa only [Real.rpow_two, sq_abs] using hH

public theorem RegCauchy : Parisi.RegCauchyStatement := by
  intro X inst μ u v f B D hu hv hf hfb
  unfold Parisi.regL2 at hu hv
  obtain ⟨hum, hu2, huB⟩ := hu
  obtain ⟨hvm, hv2, hvD⟩ := hv
  have hBnn : 0 ≤ ∫ x, u x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg (u x)
  have hDnn : 0 ≤ ∫ x, v x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg (v x)

  have hmaj : Integrable (fun x => (u x ^ 2 + v x ^ 2) / 2) μ :=
    (hu2.add hv2).div_const 2
  have hprod : Integrable (fun x => |u x| * |v x|) μ := by
    have hm : Measurable (fun x => |u x| * |v x|) :=
      (continuous_abs.measurable.comp hum).mul (continuous_abs.measurable.comp hvm)
    refine Integrable.mono' hmaj hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    show ‖|u x| * |v x|‖ ≤ (u x ^ 2 + v x ^ 2) / 2
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    nlinarith [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]

  have hpt : ∀ x, ‖f x‖ ≤ |u x| * |v x| := fun x =>
    (hfb x).trans ((le_abs_self _).trans (abs_mul _ _).le)
  have hfint : Integrable f μ :=
    Integrable.mono' hprod hf.aestronglyMeasurable (ae_of_all _ fun x => hpt x)
  refine ⟨hfint, ?_⟩
  have hI : ∫ x, ‖f x‖ ∂μ ≤ ∫ x, |u x| * |v x| ∂μ :=
    integral_mono hfint.norm hprod hpt
  have hH := regCauchy_holder hum hvm hu2 hv2
  have h1 : (∫ x, u x ^ 2 ∂μ) ^ (1 / (2:ℝ)) ≤ Real.sqrt B := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow hBnn huB (by norm_num)
  have h2 : (∫ x, v x ^ 2 ∂μ) ^ (1 / (2:ℝ)) ≤ Real.sqrt D := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow hDnn hvD (by norm_num)
  have hnn : 0 ≤ (∫ x, v x ^ 2 ∂μ) ^ (1 / (2:ℝ)) := Real.rpow_nonneg hDnn _
  calc ∫ x, ‖f x‖ ∂μ ≤ ∫ x, |u x| * |v x| ∂μ := hI
    _ ≤ (∫ x, u x ^ 2 ∂μ) ^ (1 / (2:ℝ)) * (∫ x, v x ^ 2 ∂μ) ^ (1 / (2:ℝ)) := hH
    _ ≤ Real.sqrt B * Real.sqrt D := mul_le_mul h1 h2 hnn (Real.sqrt_nonneg _)

end Parisi.Regression.Proofs
