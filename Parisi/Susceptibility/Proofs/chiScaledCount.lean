module
public import Parisi.Susceptibility.Statements.Estimates

namespace Parisi.Susceptibility.Proofs

private theorem chiScaledCount_real (n r k : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hsr : s ≤ (r : ℝ)) (hk : (2 * r) ^ n ≤ k) : (2 * s) ^ n ≤ (k : ℝ) := by
  have h1 : (2 * s) ^ n ≤ (2 * (r : ℝ)) ^ n :=
    pow_le_pow_left₀ (mul_nonneg zero_le_two hs)
      (mul_le_mul_of_nonneg_left hsr zero_le_two) n
  have h2 : (((2 * r) ^ n : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have h3 : (((2 * r) ^ n : ℕ) : ℝ) = (2 * (r : ℝ)) ^ n := by
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_two]
  linarith

public theorem chiScaledCount : Parisi.chiScaledCountStatement := by
  intro n r k s hs hsr hk
  have h := chiScaledCount_real n r k s hs hsr hk
  have hm : s ^ n * (2 : ℝ) ^ n = (2 * s) ^ n := by
    rw [mul_pow]
    exact mul_comm _ _
  rw [hm]
  exact h

end Parisi.Susceptibility.Proofs
