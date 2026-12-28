module
public import Parisi.Stability.Statements.Limit

namespace Parisi.Stability.Proofs

open MeasureTheory

public theorem stabilityTailIntegral : Parisi.stabilityTailIntegralStatement := by
  intro p Y h hφ hm
  have : IsProbabilityMeasure Y.toMeasure := inferInstance
  have hc : Integrable (fun _ : Parisi.OrderLaw => h) Y.toMeasure := integrable_const h
  have h1 : Integrable (fun ν => Parisi.phi p ν h - h) Y.toMeasure := hφ.sub hc
  have hone : Integrable (fun ν : Parisi.OrderLaw => (1 : ℝ) - Parisi.moment ν 1) Y.toMeasure :=
    (integrable_const (1 : ℝ)).sub hm
  have h2 : Integrable (fun ν : Parisi.OrderLaw => p.t / 2 * (1 - Parisi.moment ν 1)) Y.toMeasure :=
    hone.const_mul (p.t / 2)
  dsimp only
  refine ⟨h1.sub h2, ?_⟩
  rw [integral_sub h1 h2, integral_sub hφ hc, integral_const_mul,
    integral_sub (integrable_const (1 : ℝ)) hm]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one]
  unfold Parisi.Local.mixI Parisi.stabilityMoment
  rfl

end Parisi.Stability.Proofs
