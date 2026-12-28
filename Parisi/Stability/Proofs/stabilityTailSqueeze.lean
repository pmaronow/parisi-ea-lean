module
public import Parisi.Stability.Statements.Limit

namespace Parisi.Stability.Proofs

open Filter Topology

private lemma tailSqueeze_exp_tendsto (t : ℝ) :
    Tendsto (fun h : ℝ => Real.exp (2 * t - 2 * h)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun h : ℝ => 2 * h) atTop atTop :=
    Tendsto.const_mul_atTop zero_lt_two tendsto_id
  have hneg : Tendsto (fun h : ℝ => Real.exp (-(2 * h))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hmul : Tendsto (fun h : ℝ => Real.exp (2 * t) * Real.exp (-(2 * h))) atTop
      (𝓝 (Real.exp (2 * t) * 0)) :=
    hneg.const_mul (Real.exp (2 * t))
  rw [mul_zero] at hmul
  refine Tendsto.congr (fun h => ?_) hmul
  rw [← Real.exp_add]
  congr 1

public theorem stabilityTailSqueeze : Parisi.stabilityTailSqueezeStatement := by
  intro t b f hf
  have hres : Tendsto (fun h => f h - b) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tailSqueeze_exp_tendsto t)
    · filter_upwards [eventually_ge_atTop 0] with h hh
      exact (hf h hh).1
    · filter_upwards [eventually_ge_atTop 0] with h hh
      exact (hf h hh).2
  have hshift := hres.add_const b
  simpa using hshift

end Parisi.Stability.Proofs
