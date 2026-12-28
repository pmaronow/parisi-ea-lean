module
public import Parisi.ScheduleBounds.Statements.Support

namespace Parisi.ScheduleBounds.Proofs

private theorem sbLogCost_real (A c m j : ℕ) (hA : c + 4 ≤ A) (hm : 1 ≤ m) (hj : j ≤ m) :
    2 + (j : ℝ) * ((c : ℝ) * (m : ℝ) ^ 2 + 2) ≤ (A : ℝ) * (m : ℝ) ^ 3 := by
  have hcA : (c : ℝ) + 4 ≤ (A : ℝ) := by exact_mod_cast hA
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hjm : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
  have hK : (0 : ℝ) ≤ (c : ℝ) * (m : ℝ) ^ 2 + 2 := by positivity
  have hcube : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  have hjK : (j : ℝ) * ((c : ℝ) * (m : ℝ) ^ 2 + 2) ≤ (m : ℝ) * ((c : ℝ) * (m : ℝ) ^ 2 + 2) :=
    mul_le_mul_of_nonneg_right hjm hK
  have hmK : (m : ℝ) * ((c : ℝ) * (m : ℝ) ^ 2 + 2) = (c : ℝ) * (m : ℝ) ^ 3 + 2 * (m : ℝ) := by
    ring
  have hm3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
    have h := pow_le_pow_right₀ hm1 (by norm_num : 1 ≤ 3)
    simpa using h
  have h1m3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
  have h4 : 2 + 2 * (m : ℝ) ≤ 4 * (m : ℝ) ^ 3 := by linarith
  have hfin : ((c : ℝ) + 4) * (m : ℝ) ^ 3 ≤ (A : ℝ) * (m : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right hcA hcube
  have hsplit : ((c : ℝ) + 4) * (m : ℝ) ^ 3 = (c : ℝ) * (m : ℝ) ^ 3 + 4 * (m : ℝ) ^ 3 := by
    ring
  linarith

public theorem sbLogCost : Parisi.sbLogCostStatement := by
  unfold Parisi.sbLogCostStatement
  intro A c m j hA hm hj
  exact sbLogCost_real A c m j hA hm hj

end Parisi.ScheduleBounds.Proofs
