module
public import Parisi.LocalChain.Statements.Norm

namespace Parisi.LocalChain.Proofs

private theorem one_le_dim_real (d : Dim) : (1 : ℝ) ≤ (d.val : ℝ) := by
  have h : (1 : ℕ) ≤ d.val := d.pos
  exact_mod_cast h

private theorem q_bounds (d : Dim) :
    0 < 1 / (2 * (d.val : ℝ)) ∧ 1 / (2 * (d.val : ℝ)) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ (d.val : ℝ) := one_le_dim_real d
  have h2 : (0 : ℝ) < 2 * (d.val : ℝ) := by linarith
  refine ⟨one_div_pos.mpr h2, ?_⟩
  rw [div_le_one h2]
  linarith

private theorem torusK_zero_bounds {d : Dim} {L : Side} (s : Torus d L) :
    0 ≤ torusK d L 0 s ∧ torusK d L 0 s ≤ 1 / (2 * (d.val : ℝ)) := by
  have h1 : (1 : ℝ) ≤ (d.val : ℝ) := one_le_dim_real d
  have h2 : (0 : ℝ) < 2 * (d.val : ℝ) := by linarith
  unfold torusK
  split_ifs
  · rw [one_div]
    exact ⟨(inv_pos.mpr h2).le, le_refl _⟩
  · exact ⟨le_refl _, (one_div_pos.mpr h2).le⟩

public theorem LCNormKScalar : Parisi.LCNormKScalarStatement := by
  unfold Parisi.LCNormKScalarStatement
  intro d L s
  dsimp only
  obtain ⟨hq0, hq1⟩ := q_bounds d
  obtain ⟨hk0, hk1⟩ := torusK_zero_bounds s
  exact ⟨hq0, hq1, hk0, hk1⟩

end Parisi.LocalChain.Proofs
