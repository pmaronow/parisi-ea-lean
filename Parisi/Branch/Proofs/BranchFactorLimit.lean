module
public import Parisi.Branch.Statements.Limit

open Filter Topology

namespace Parisi.Branch.Proofs

private theorem mean_nonneg_of_nonneg {V : Type} [Fintype V] (a : V → ℝ)
    (h : ∀ i, 0 ≤ a i) : 0 ≤ Parisi.mean a := by
  unfold Parisi.mean
  exact div_nonneg (Finset.sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

public theorem BranchFactorLimit : Parisi.BranchFactorLimitStatement := by
  intro hF n d D hr k hk
  obtain ⟨M, hM0, hM⟩ := hk
  obtain ⟨B, _hB0, hB⟩ := hF d.p d.C n d.L M d.hn d.hL hM0
  have hbound : ∀ j, Parisi.Branch.size D (fun j i => (d.site D hr j i).cov k) j ≤
      B * Real.sqrt (Parisi.Local.thin (D j).K) := by
    intro j
    exact (hB (D j).V (D j).K d.F (Parisi.Branch.wave k d.ω) (D j).valid (hr.1 j) d.hF hM).2
  have hnonneg : ∀ j, 0 ≤ Parisi.Branch.size D (fun j i => (d.site D hr j i).cov k) j := by
    intro j
    unfold Parisi.Branch.size
    exact mean_nonneg_of_nonneg _ (fun i => norm_nonneg _)
  have hsqrt : Tendsto (fun j => B * Real.sqrt (Parisi.Local.thin (D j).K)) atTop (𝓝 0) := by
    have h1 := hr.2.2.2.sqrt
    have h2 := h1.const_mul B
    rw [Real.sqrt_zero, mul_zero] at h2
    exact h2
  unfold Parisi.Branch.zeroLimit
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
    (fun j => hnonneg j) (fun j => hbound j)

end Parisi.Branch.Proofs
