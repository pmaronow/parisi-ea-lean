module
public import Parisi.Stability.Statements.Comparison

namespace Parisi.Stability.Proofs

open Filter Topology

private lemma tendsto_two_sqrt_mul_zero (c : ℝ) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => 2 * Real.sqrt (c * a n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => c * a n) atTop (𝓝 (c * 0)) := ha.const_mul c
  rw [mul_zero] at h1
  have h2 : Tendsto (fun n => Real.sqrt (c * a n)) atTop (𝓝 (Real.sqrt 0)) :=
    h1.sqrt
  rw [Real.sqrt_zero] at h2
  have h3 : Tendsto (fun n => 2 * Real.sqrt (c * a n)) atTop (𝓝 (2 * 0)) :=
    h2.const_mul 2
  rw [mul_zero] at h3
  exact h3

private lemma tendsto_sqrt_half_mul_zero (c : ℝ) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt (c * a n / 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => c * a n / 2) atTop (𝓝 (c * 0 / 2)) :=
    (ha.const_mul c).div_const 2
  rw [mul_zero, zero_div] at h1
  have h2 : Tendsto (fun n => Real.sqrt (c * a n / 2)) atTop
      (𝓝 (Real.sqrt 0)) := h1.sqrt
  rw [Real.sqrt_zero] at h2
  exact h2

public theorem stabilityCostLimits : Parisi.stabilityCostLimitsStatement := by
  intro p C D K' hK
  have hA : Tendsto (fun n => Parisi.Local.amplitudeCost p (D n).K (K' n) /
      (Fintype.card (D n).V : ℝ)) atTop (𝓝 0) := hK
  constructor
  · refine (tendsto_two_sqrt_mul_zero p.γ hA).congr (fun n => ?_)
    simp only [mul_div_assoc]
  · refine (tendsto_sqrt_half_mul_zero (p.t * C.val) hA).congr (fun n => ?_)
    congr 1
    ring

end Parisi.Stability.Proofs
