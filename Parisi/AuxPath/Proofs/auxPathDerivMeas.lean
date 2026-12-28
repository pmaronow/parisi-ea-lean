module
public import Parisi.AuxPath.Statements.Walk

namespace Parisi.AuxPath.Proofs

open Filter Topology

private theorem slope_measurable {A : Type} [MeasurableSpace A] (f : A → ℝ → ℝ) (t h : ℝ)
    (hf : ∀ s : ℝ, Measurable (fun y => f y s)) :
    Measurable (fun y => h⁻¹ * (f y (t + h) - f y t)) :=
  ((hf (t + h)).sub (hf t)).const_mul h⁻¹

private theorem slope_tendsto {A : Type} (f : A → ℝ → ℝ) (t : ℝ)
    (hd : ∀ y s, HasDerivAt (f y) (deriv (f y) s) s) :
    Tendsto (fun (h : ℝ) (y : A) => h⁻¹ * (f y (t + h) - f y t)) (𝓝[≠] (0 : ℝ))
      (𝓝 (fun y => deriv (f y) t)) := by
  rw [tendsto_pi_nhds]
  intro y
  have hy := (hd y t).tendsto_slope_zero
  simpa only [smul_eq_mul] using hy

public theorem auxPathDerivMeas : Parisi.auxPathDerivMeasStatement := by
  intro A _inst f hf hd t
  exact measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℝ))
    (fun h => slope_measurable f t h hf) (slope_tendsto f t hd)

end Parisi.AuxPath.Proofs
