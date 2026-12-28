module
public import Parisi.MixedPairs.Statements.Range

namespace Parisi.MixedPairs.Proofs

open Filter Topology

private theorem dim_natCast_tendsto :
    Tendsto (fun d : Dim => ((d.val : ℕ) : ℝ)) atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_PNat_val_atTop_atTop

private theorem sqrt_dim_tendsto :
    Tendsto (fun d : Dim => Real.sqrt ((d.val : ℕ) : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp dim_natCast_tendsto

private theorem const_div_sqrt_dim_tendsto (C : ℝ) :
    Tendsto (fun d : Dim => C / Real.sqrt ((d.val : ℕ) : ℝ)) atTop (𝓝 0) :=
  sqrt_dim_tendsto.const_div_atTop C

private theorem sqrt_sum_tendsto (u v : Dim → ℝ)
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop atTop) :
    Tendsto (fun d => Real.sqrt (4 * u d ^ 2 + (v d)⁻¹)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun d => 4 * u d ^ 2) atTop (𝓝 (4 * (0 : ℝ) ^ 2)) :=
    (hu.pow 2).const_mul 4
  have h2 : Tendsto (fun d => (v d)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hv
  have h3 : Tendsto (fun d => 4 * u d ^ 2 + (v d)⁻¹) atTop
      (𝓝 (4 * (0 : ℝ) ^ 2 + 0)) :=
    h1.add h2
  have h4 := (Real.continuous_sqrt.tendsto (4 * (0 : ℝ) ^ 2 + 0)).comp h3
  have h5 : Real.sqrt (4 * (0 : ℝ) ^ 2 + 0) = 0 := by simp
  rw [h5] at h4
  exact h4

public theorem MixedPairsCostLimit : Parisi.MixedPairsCostLimitStatement := by
  unfold Parisi.MixedPairsCostLimitStatement
  intro C u v hu hv
  have h := (const_div_sqrt_dim_tendsto C).add (sqrt_sum_tendsto u v hu hv)
  rw [add_zero] at h
  exact h

end Parisi.MixedPairs.Proofs
