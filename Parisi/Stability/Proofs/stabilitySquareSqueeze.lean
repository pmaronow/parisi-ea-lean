module
public import Parisi.Stability.Statements.Segment

namespace Parisi.Stability.Proofs

open Filter Topology

public theorem stabilitySquareSqueeze : Parisi.stabilitySquareSqueezeStatement := by
  intro c L hc x e h he
  have hbound : ∀ n, (x n) ^ 2 ≤ L * e n / c := fun n => by
    rw [le_div_iff₀ hc]
    have := h n
    linarith
  have hsq : Tendsto (fun n => (x n) ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sq_nonneg (x n)) hbound
    have := (he.const_mul L).div_const c
    simpa [mul_zero, zero_div] using this
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have h2 := hsq.sqrt
  rw [Real.sqrt_zero] at h2
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h2

end Parisi.Stability.Proofs
