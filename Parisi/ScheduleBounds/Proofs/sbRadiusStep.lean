module
public import Parisi.ScheduleBounds.Statements.Support

namespace Parisi.ScheduleBounds.Proofs

private theorem sb_real_step (K R E X : ℝ) (hK : K ≤ 2 * E) (hR : 2 ≤ R)
    (hE : 0 ≤ E) (hX : 4 ≤ X) : K * (2 + R) ≤ R * (E * X) := by
  have h1 : K * (2 + R) ≤ (2 * E) * (2 * R) :=
    mul_le_mul hK (by linarith) (by linarith) (by linarith)
  have hRE : 0 ≤ R * E := mul_nonneg (by linarith) hE
  have h2 : (R * E) * 4 ≤ (R * E) * X := mul_le_mul_of_nonneg_left hX hRE
  calc K * (2 + R) ≤ (2 * E) * (2 * R) := h1
    _ = (R * E) * 4 := by ring
    _ ≤ (R * E) * X := h2
    _ = R * (E * X) := by ring

private theorem sb_ceil_exp_le (z : ℝ) (hz : 0 ≤ z) :
    ((⌈Real.exp z⌉₊ : ℕ) : ℝ) ≤ 2 * Real.exp z := by
  have h1 : 1 ≤ Real.exp z := Real.one_le_exp hz
  have h2 : ((⌈Real.exp z⌉₊ : ℕ) : ℝ) < Real.exp z + 1 :=
    Nat.ceil_lt_add_one (Real.exp_nonneg z)
  linarith

private theorem sb_ceil_exp_one_le (z : ℝ) : 1 ≤ ⌈Real.exp z⌉₊ := by
  have h := Nat.ceil_pos.mpr (Real.exp_pos z)
  omega

public theorem sbRadiusStep : Parisi.sbRadiusStepStatement := by
  unfold Parisi.sbRadiusStepStatement
  intro h4 c m R hR
  have hz : (0:ℝ) ≤ (c:ℝ) * (m:ℝ)^2 := by positivity
  have hR2 : (2:ℝ) ≤ (R:ℝ) := by exact_mod_cast hR
  unfold Parisi.Spatial.growRadius
  refine ⟨?_, ?_⟩
  · have hK1 := sb_ceil_exp_one_le ((c:ℝ) * (m:ℝ)^2)
    have h2 : 2 ≤ 2 + R := by omega
    calc 2 ≤ 2 + R := h2
      _ = 1 * (2 + R) := by ring
      _ ≤ ⌈Real.exp ((c:ℝ) * (m:ℝ)^2)⌉₊ * (2 + R) := Nat.mul_le_mul_right _ hK1
  · rw [Real.exp_add]
    push_cast
    exact sb_real_step _ _ _ _ (sb_ceil_exp_le _ hz) hR2 (Real.exp_nonneg _) h4

end Parisi.ScheduleBounds.Proofs
