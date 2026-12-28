module
public import Parisi.Branch.Statements.Limit

namespace Parisi.Branch.Proofs

open Filter

private lemma remove_radius (K a : ℝ) (ha : 0 < a) :
    ∃ R : ℝ, 0 < R ∧ K / R < a / 2 := by
  have hR : 0 < 4 * (|K| + 1) / a := div_pos (by positivity) ha
  refine ⟨4 * (|K| + 1) / a, hR, ?_⟩
  rw [div_lt_iff₀ hR]
  have ha' : a ≠ 0 := ne_of_gt ha
  have key : a / 2 * (4 * (|K| + 1) / a) = 2 * (|K| + 1) := by
    field_simp
    ring
  rw [key]
  linarith [le_abs_self K, abs_nonneg K]

public theorem BranchRemove : Parisi.BranchRemoveStatement := by
  unfold Parisi.BranchRemoveStatement
  intro f u K hf hu hbound
  unfold Parisi.Branch.zeroLimit at hu ⊢
  rw [tendsto_order]
  refine ⟨fun a ha => Filter.Eventually.of_forall fun k => lt_of_lt_of_le ha (hf k), ?_⟩
  intro a ha
  obtain ⟨R, hR, hKR⟩ := remove_radius K a ha
  have hlim := (tendsto_order.1 (hu R hR)).2 (a / 2) (half_pos ha)
  filter_upwards [hlim] with k hk
  have hk' := hbound R hR k
  linarith

end Parisi.Branch.Proofs
