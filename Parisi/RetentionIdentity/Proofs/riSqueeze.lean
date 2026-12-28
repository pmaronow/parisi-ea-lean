module
public import Parisi.RetentionIdentity.Statements.Endpoints

namespace Parisi.RetentionIdentity.Proofs

open Filter Set Topology

private theorem riSqueeze_linear_tendsto (C : ℝ) :
    Tendsto (fun a : ℝ => a * C) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcont : Continuous (fun a : ℝ => a * C) := continuous_id.mul continuous_const
  have h0 : Tendsto (fun a : ℝ => a * C) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) * C)) :=
    hcont.tendsto 0
  rw [zero_mul] at h0
  exact h0.mono_left nhdsWithin_le_nhds

public theorem riSqueeze : Parisi.riSqueezeStatement := by
  unfold Parisi.riSqueezeStatement
  intro F C hF
  have hup : Tendsto (fun a : ℝ => a * C) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    riSqueeze_linear_tendsto C
  have hlow : Tendsto (fun a : ℝ => -(a * C)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hup.neg
    rwa [neg_zero] at h
  have hbounds : ∀ᶠ a in 𝓝[>] (0 : ℝ), -(a * C) ≤ F a ∧ F a ≤ a * C := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a ha
    exact abs_le.mp (hF a ha)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
    (hbounds.mono fun a ha => ha.1) (hbounds.mono fun a ha => ha.2)

end Parisi.RetentionIdentity.Proofs
