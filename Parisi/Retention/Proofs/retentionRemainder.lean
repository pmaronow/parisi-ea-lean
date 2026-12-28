module
public import Parisi.Retention.Statements.Integration

namespace Parisi.Retention.Proofs

open Filter Topology

public theorem retentionRemainder : Parisi.retentionRemainderStatement := by
  unfold Parisi.retentionRemainderStatement
  intro N r t hN hr
  have h1 : Tendsto (fun n => 1 / (N n : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hN
  have h2 : Tendsto (fun n => r n - (1 - 1 / (N n : ℝ))) atTop
      (𝓝 (1 - (1 - 0))) :=
    hr.sub (tendsto_const_nhds.sub h1)
  have h3 : Tendsto (fun n => max (r n - (1 - 1 / (N n : ℝ))) 0) atTop
      (𝓝 (max (1 - (1 - 0)) 0)) :=
    h2.max tendsto_const_nhds
  have h4 : Tendsto (fun n => t / 4 * max (r n - (1 - 1 / (N n : ℝ))) 0) atTop
      (𝓝 (t / 4 * max (1 - (1 - 0)) 0)) :=
    h3.const_mul (t / 4)
  have hlim : t / 4 * max (1 - (1 - 0 : ℝ)) 0 = 0 := by
    simp
  rw [hlim] at h4
  exact h4

end Parisi.Retention.Proofs
