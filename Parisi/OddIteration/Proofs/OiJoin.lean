module
public import Parisi.OddIteration.Statements.Tree

namespace Parisi.OddIteration.Proofs

public theorem OiJoin : Parisi.oiJoinStatement := by
  intro P z y H a s hP hH ha haH h1 h2
  obtain ⟨_, hmono, hcomb⟩ := hP
  have hH0 : (0:ℝ) ≤ H := by linarith
  have hX1 : (1:ℝ) ≤ (2*H)^s := one_le_pow₀ (by linarith)
  have hX0 : (0:ℝ) ≤ (2*H)^s := by linarith
  have hpos : (0:ℝ) ≤ a * (2*H)^s := mul_nonneg ha hX0
  have e : (fun i => (1:ℝ) * (z i - y i) + y i) = z := funext fun i => by ring
  have e2 : (|(1:ℝ)| * H + a * (2*H)^s) = H + a * (2*H)^s := by simp
  have h4 : P (|(1:ℝ)| * H + a * (2*H)^s) (fun i => (1:ℝ) * (z i - y i) + y i) :=
    hcomb H (a * (2*H)^s) 1 (fun i => z i - y i) y hH0 hpos h1 h2
  rw [e2, e] at h4
  have hA : H * 1 ≤ H * (2*H)^s := mul_le_mul_of_nonneg_left hX1 hH0
  have hB : a * (2*H)^s ≤ H * (2*H)^s := mul_le_mul_of_nonneg_right haH hX0
  have hle : H + a * (2*H)^s ≤ (2*H)^(s+1) := by
    rw [pow_succ]
    nlinarith
  exact hmono (H + a * (2*H)^s) ((2*H)^(s+1)) z (add_nonneg hH0 hpos) hle h4

end Parisi.OddIteration.Proofs
