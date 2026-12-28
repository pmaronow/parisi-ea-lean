module
public import Parisi.CavityApproximation.Statements.Rate

namespace Parisi.CavityApproximation.Proofs

open Filter Topology

private lemma caComplete_cauchy (f r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hf : ∀ m n : ℕ, 0 < n → n < m → |f n - f m| ≤ r n) : CauchySeq f := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN0, hNε⟩ : ∃ N : ℕ, 0 < N ∧ r N < ε := by
    have h1 : ∀ᶠ n in atTop, r n < ε := hr.eventually (gt_mem_nhds hε)
    have h2 : ∀ᶠ n : ℕ in atTop, 0 < n := Filter.eventually_gt_atTop 0
    obtain ⟨N, hN1, hN2⟩ := (h1.and h2).exists
    exact ⟨N, hN2, hN1⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hn.eq_or_lt with h | h
  · subst h
    simp [hε]
  · rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt (hf n N hN0 h) hNε

public theorem caComplete : Parisi.caCompleteStatement := by
  unfold Parisi.caCompleteStatement
  intro f r hr hf
  have hC : CauchySeq f := caComplete_cauchy f r hr hf
  have hL : Tendsto f atTop (𝓝 (limUnder atTop f)) := hC.tendsto_limUnder
  refine ⟨hL, fun n hn => ?_⟩
  have hlim : Tendsto (fun m => |f n - f m|) atTop (𝓝 |f n - limUnder atTop f|) :=
    (hL.const_sub (f n)).abs
  have hev : ∀ᶠ m in atTop, |f n - f m| ≤ r n := by
    filter_upwards [Filter.eventually_gt_atTop n] with m hm
    exact hf m n hn hm
  exact le_of_tendsto hlim hev

end Parisi.CavityApproximation.Proofs
