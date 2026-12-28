module
public import Parisi.Branch.Statements.Limit

namespace Parisi.Branch.Proofs

open Filter Topology

private lemma eventually_sum_small (A : ℕ → ℝ) (S : ℕ → ℝ) (ε c δ : ℝ)
    (hA : Tendsto A atTop (𝓝 0)) (hS : Tendsto S atTop (𝓝 0))
    (hεc : 0 < ε * c * δ / 2) :
    ∀ᶠ k in atTop, S k + A k < ε * c * δ / 2 := by
  have h1 : Tendsto (fun k => S k + A k) atTop (𝓝 (0 + 0)) :=
    Filter.Tendsto.add hS hA
  rw [add_zero] at h1
  exact (tendsto_order.1 h1).2 _ hεc

private lemma tilt_bound (c K δ ε : ℝ) (hc : 0 < c) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hε : ε = c * δ / (2 * (K + 1))) :
    0 < ε ∧ K * ε < c * δ / 2 := by
  have hK1 : 0 < K + 1 := by linarith
  have hεpos : 0 < ε := by
    rw [hε]
    exact div_pos (mul_pos hc hδ) (by linarith)
  have hεK : ε * (K + 1) = c * δ / 2 := by
    rw [hε]
    field_simp
  have hKε : K * ε = c * δ / 2 - ε := by
    linear_combination hεK
  refine ⟨hεpos, ?_⟩
  rw [hKε]
  linarith

public theorem BranchLinear : Parisi.BranchLinearStatement := by
  intro A B S c K hc hK hB hA hS hmain
  have hδ' : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, |B k - 0| < δ := by
    intro δ hδ
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = c * δ / (2 * (K + 1)) := ⟨_, rfl⟩
    obtain ⟨hεpos, hKε⟩ := tilt_bound c K δ ε hc hK hδ hε
    have hεc : 0 < ε * c * δ / 2 := by
      have : 0 < ε * c * δ := by
        have := mul_pos hεpos hc
        exact mul_pos this hδ
      linarith
    have hSA : ∀ᶠ k in atTop, S ε k + A k < ε * c * δ / 2 :=
      eventually_sum_small (A) (S ε) ε c δ hA (hS ε hεpos) hεc
    filter_upwards [hSA] with k hk
    have hmk := hmain ε hεpos k
    have hsq : K * ε ^ 2 = ε * (K * ε) := by ring
    have hlt : ε * (K * ε) < ε * (c * δ / 2) :=
      mul_lt_mul_of_pos_left hKε hεpos
    have key : (ε * c) * B k < (ε * c) * δ := by
      nlinarith
    have hBlt : B k < δ := lt_of_mul_lt_mul_left key (le_of_lt (mul_pos hεpos hc))
    rw [sub_zero, abs_of_nonneg (hB k)]
    exact hBlt
  unfold Parisi.Branch.zeroLimit
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [hδ' δ hδ] with k hk
  rw [Real.dist_eq]
  exact hk

end Parisi.Branch.Proofs
