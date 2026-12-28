module
public import Parisi.Branch.Statements.Limit

namespace Parisi.Branch.Proofs

open Filter Topology

private lemma exists_eps_small (c J K b : ℝ) (hc : 0 < c) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ε * c * J + K * ε ^ 2 < b / 2 := by
  have hcJ : 0 ≤ c * J := mul_nonneg hc.le hJ
  have hM : 0 < 2 * (c * J + K + 1) := by linarith
  have hε0 : 0 < min 1 (b / (2 * (c * J + K + 1))) := lt_min one_pos (div_pos hb hM)
  have hε1 : min 1 (b / (2 * (c * J + K + 1))) ≤ 1 := min_le_left _ _
  have hε2 : min 1 (b / (2 * (c * J + K + 1))) ≤ b / (2 * (c * J + K + 1)) := min_le_right _ _
  generalize min 1 (b / (2 * (c * J + K + 1))) = ε at hε0 hε1 hε2 ⊢
  have h3 : ε * (2 * (c * J + K + 1)) ≤ b := (le_div_iff₀ hM).1 hε2
  have h4 : K * ε ^ 2 ≤ K * ε := mul_le_mul_of_nonneg_left (by nlinarith) hK
  have h5 : ε * c * J = ε * (c * J) := by ring
  refine ⟨ε, hε0, ?_⟩
  nlinarith

public theorem BranchConstant : Parisi.BranchConstantStatement := by
  intro A S c J K hc hJ hK hA hS hbound
  show Tendsto A atTop (𝓝 0)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · exact Eventually.of_forall fun k => lt_of_lt_of_le ha (hA k)
  · obtain ⟨ε, hε, hεb⟩ := exists_eps_small c J K b hc hJ hK hb
    have hS' : Tendsto (S ε) atTop (𝓝 0) := hS ε hε
    have hSev : ∀ᶠ k in atTop, S ε k < b / 2 :=
      (tendsto_order.1 hS').2 (b / 2) (by linarith)
    filter_upwards [hSev] with k hk
    have := hbound ε hε k
    linarith

end Parisi.Branch.Proofs
