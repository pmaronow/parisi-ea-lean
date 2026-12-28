module
public import Parisi.SwapRemainder.Statements.Signed

namespace Parisi.SwapRemainder.Proofs

private theorem wordCost_two_mul (C : ℝ) (n m : ℕ) :
    Parisi.Spatial.wordCost (2*C) n m = (2:ℝ)^(4*m) * Parisi.Spatial.wordCost C n m := by
  unfold Parisi.Spatial.wordCost
  have h : 2*C*((n+m : ℕ):ℝ) = 2*(C*((n+m : ℕ):ℝ)) := by ring
  rw [h, mul_pow]

private theorem wordCost_nonneg (C : ℝ) (n m : ℕ) (hC : 1 ≤ C) :
    0 ≤ Parisi.Spatial.wordCost C n m := by
  unfold Parisi.Spatial.wordCost
  have hC0 : 0 ≤ C := by linarith
  exact pow_nonneg (mul_nonneg hC0 (Nat.cast_nonneg _)) _

private theorem sq_scale (r h : ℝ) (m : ℕ) :
    ((2*(1+r))^m * h)^2 = (2:ℝ)^(2*m) * ((1+r)^m * h)^2 := by
  have h1 : (2*(1+r))^m = (2:ℝ)^m * (1+r)^m := mul_pow 2 (1+r) m
  rw [h1]
  calc ((2:ℝ)^m * (1+r)^m * h)^2 = ((2:ℝ)^m)^2 * ((1+r)^m * h)^2 := by ring
    _ = (2:ℝ)^(2*m) * ((1+r)^m * h)^2 := by rw [← pow_mul, mul_comm m 2]

private theorem two_pow_le (m : ℕ) : (2:ℝ)^(2*m) ≤ (2:ℝ)^(4*m) :=
  pow_le_pow_right₀ (by norm_num) (by omega)

public theorem SRMomentCost : Parisi.SRMomentCostStatement := by
  intro n m C r h M hC hr hh hsqrt
  have hy : 0 ≤ (2*(1+r))^m * h :=
    mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (by linarith)) _) hh
  have hM : M ≤ ((2*(1+r))^m * h)^2 := (Real.sqrt_le_iff.mp hsqrt).2
  have hX : ((2*(1+r))^m * h)^2 = (2:ℝ)^(2*m) * ((1+r)^m * h)^2 := sq_scale r h m
  have hWC : 0 ≤ Parisi.Spatial.wordCost C n m := wordCost_nonneg C n m hC
  have hX0 : 0 ≤ ((1+r)^m * h)^2 := sq_nonneg _
  have h24 : (2:ℝ)^(2*m) ≤ (2:ℝ)^(4*m) := two_pow_le m
  calc Parisi.Spatial.wordCost C n m * M
      ≤ Parisi.Spatial.wordCost C n m * ((2:ℝ)^(2*m) * ((1+r)^m * h)^2) := by
        apply mul_le_mul_of_nonneg_left _ hWC
        rw [← hX]
        exact hM
    _ = (Parisi.Spatial.wordCost C n m * (2:ℝ)^(2*m)) * ((1+r)^m * h)^2 := by ring
    _ ≤ ((2:ℝ)^(4*m) * Parisi.Spatial.wordCost C n m) * ((1+r)^m * h)^2 := by
        apply mul_le_mul_of_nonneg_right _ hX0
        rw [mul_comm (Parisi.Spatial.wordCost C n m)]
        exact mul_le_mul_of_nonneg_right h24 hWC
    _ = Parisi.Spatial.wordCost (2*C) n m * ((1+r)^m * h)^2 := by
        rw [wordCost_two_mul C n m]

end Parisi.SwapRemainder.Proofs
