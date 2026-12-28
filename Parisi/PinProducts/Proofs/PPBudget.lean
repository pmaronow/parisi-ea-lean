module
public import Parisi.PinProducts.Statements.Finish

namespace Parisi.PinProducts.Proofs

private theorem exponent_le (A K D : ℝ) (b m r : ℕ) (hA : 0 < A) (hK : 0 < K) (hD : 1 ≤ D)
    (hr : r ≤ b^2 + m) :
    K * (r : ℝ) * D + (A * (b : ℝ)^3 - D^2) ≤ (A + K) * Parisi.PP.size b m D - D^2 := by
  have hr' : (r : ℝ) ≤ (b : ℝ)^2 + (m : ℝ) := by exact_mod_cast hr
  have hD0 : 0 ≤ D := by linarith
  have hKD : 0 ≤ K * D := mul_nonneg hK.le hD0
  have h1 : K * (r : ℝ) * D ≤ K * ((b : ℝ)^2 + (m : ℝ)) * D := by
    have := mul_le_mul_of_nonneg_right hr' hKD
    linarith [this]
  have hb3 : 0 ≤ (b : ℝ)^3 := pow_nonneg (Nat.cast_nonneg b) 3
  have hbm : 0 ≤ ((b : ℝ)^2 + (m : ℝ)) * D := mul_nonneg (by positivity) hD0
  have h2 : 0 ≤ A * (((b : ℝ)^2 + (m : ℝ)) * D) := mul_nonneg hA.le hbm
  have h3 : 0 ≤ K * (b : ℝ)^3 := mul_nonneg hK.le hb3
  have key : (A + K) * Parisi.PP.size b m D - D^2
      = (A * (b : ℝ)^3 - D^2) + (K * ((b : ℝ)^2 + (m : ℝ)) * D
          + A * (((b : ℝ)^2 + (m : ℝ)) * D) + K * (b : ℝ)^3) := by
    unfold Parisi.PP.size
    ring
  rw [key]
  linarith [h1, h2, h3]

public theorem PPBudget : Parisi.PPBudgetStatement := by
  intro A K D b m r N hA hK hD hr hN
  have hexp : 0 < Real.exp (A * (b : ℝ)^3 - D^2) := Real.exp_pos _
  have h1 : N * Real.exp (A * (b : ℝ)^3 - D^2)
      ≤ Real.exp (K * (r : ℝ) * D) * Real.exp (A * (b : ℝ)^3 - D^2) :=
    mul_le_mul_of_nonneg_right hN hexp.le
  rw [← Real.exp_add] at h1
  exact h1.trans (Real.exp_le_exp.mpr (exponent_le A K D b m r hA hK hD hr))

end Parisi.PinProducts.Proofs
