module
public import Parisi.PinSeries.Statements.Growth

namespace Parisi.PinSeries.Proofs

private theorem psGOrder_one_le_q (A m : ℕ) (hA : 1 ≤ A) (hm : 4 ≤ m) :
    1 ≤ 100 * (A:ℝ) * (m:ℝ)^6 := by
  have hA' : (1:ℝ) ≤ (A:ℝ) := by exact_mod_cast hA
  have hm' : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by linarith
  have h6 : (1:ℝ) ≤ (m:ℝ)^6 := one_le_pow₀ hm1
  have hc : (1:ℝ) ≤ 100 * (A:ℝ) := by linarith
  exact one_le_mul_of_one_le_of_one_le hc h6

private theorem psGOrder_sq_pos (m : ℕ) (hm : 4 ≤ m) : 0 < (m:ℝ)^2 := by
  have hm' : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  exact pow_pos (by linarith) 2

private theorem psGOrder_eq (A m : ℕ) (hm2 : 0 < (m:ℝ)^2) :
    100 * (A:ℝ) * (m:ℝ)^6 / (m:ℝ)^2 = ((100 * A * m^4 : ℕ) : ℝ) := by
  rw [div_eq_iff hm2.ne']
  push_cast
  ring

public theorem PsGOrder : Parisi.PsGOrderStatement := by
  intro A m hA hm
  dsimp only
  have hm2 := psGOrder_sq_pos m hm
  exact ⟨psGOrder_one_le_q A m hA hm, hm2, psGOrder_eq A m hm2⟩

end Parisi.PinSeries.Proofs
