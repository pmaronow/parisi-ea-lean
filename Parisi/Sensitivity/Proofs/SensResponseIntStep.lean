module
public import Parisi.Sensitivity.Statements.Site

namespace Parisi.Sensitivity.Proofs

open MeasureTheory ProbabilityTheory

private lemma abs_id_integrable_gaussian (v : NNReal) :
    Integrable (fun h : ℝ => |h|) (gaussianReal 0 v) :=
  (memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := 0) (v := v) 1)).abs

public theorem SensResponseIntStep : Parisi.SensResponseIntStepStatement := by
  unfold Parisi.SensResponseIntStepStatement Parisi.SensResponseIntStatement
  intro hMag hMeas hOdd p V hF hD K ψ hψ i
  obtain ⟨hcont, _, hlin⟩ := hOdd ψ hψ
  obtain ⟨hR, hRb⟩ := hMeas hMag p V K i
  refine Integrable.mono' ((abs_id_integrable_gaussian p.γ.toNNReal).const_mul 2)
    (hcont.measurable.mul hR).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun h => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |ψ h| * |Parisi.sensResponse p K i h|
      ≤ (2 * |h|) * 1 := mul_le_mul (hlin h) (hRb h) (abs_nonneg _) (by positivity)
    _ = 2 * |h| := mul_one _

end Parisi.Sensitivity.Proofs
