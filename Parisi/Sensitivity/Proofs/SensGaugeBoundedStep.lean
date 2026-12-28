module
public import Parisi.Sensitivity.Statements.Path

namespace Parisi.Sensitivity.Proofs

open MeasureTheory Parisi.Local

public theorem SensGaugeBoundedStep : Parisi.SensGaugeBoundedStepStatement := by
  unfold Parisi.SensGaugeBoundedStepStatement Parisi.SensGaugeBoundedStatement
  intro hG V hF hD a f B hB hf hbd
  unfold Parisi.Contracts.GaugeStatement at hG
  have hBne : B ≠ 0 := ne_of_gt hB
  have hgm : Measurable (fun z => f z / B) := hf.div_const B
  have hgb : ∀ z, |f z / B| ≤ 1 := by
    intro z
    rw [abs_div, abs_of_pos hB, div_le_one hB]
    exact hbd z

  have key : (∫ z, ∑ σ, spinWeight a z σ * (f (gaugeNoise σ z) / B)
      ∂(iid (Features V)).toMeasure) = ∫ z, f z / B ∂marginalGauge a :=
    (hG V a).2.2.2.1 (fun z => f z / B) hgm hgb

  have h1 : ∀ z, (∑ σ, spinWeight a z σ * (f (gaugeNoise σ z) / B)) =
      (∑ σ, spinWeight a z σ * f (gaugeNoise σ z)) / B := by
    intro z
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => by ring

  have hobs : sensObs a f =
      ∫ z, ∑ σ, spinWeight a z σ * f (gaugeNoise σ z) ∂(iid (Features V)).toMeasure := rfl
  have h2 : (∫ z, ∑ σ, spinWeight a z σ * (f (gaugeNoise σ z) / B)
      ∂(iid (Features V)).toMeasure) = sensObs a f / B := by
    simp_rw [h1]
    rw [integral_div, hobs]
  have hR : (∫ z, f z / B ∂marginalGauge a) = (∫ z, f z ∂marginalGauge a) / B :=
    integral_div B f
  rw [h2, hR] at key
  exact (div_left_inj' hBne).mp key

end Parisi.Sensitivity.Proofs
