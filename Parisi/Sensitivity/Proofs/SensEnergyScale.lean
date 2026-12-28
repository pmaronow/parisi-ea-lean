module
public import Parisi.Sensitivity.Statements.Energy

namespace Parisi.Sensitivity.Proofs

private theorem sensEnergyScale_aux (N t C D x y : ℝ) (hN : 0 < N) (ht : 0 < t)
    (hC : 1 ≤ C) (hD : 0 ≤ D)
    (h : |2 * N * y - 2 * N * x| ≤ 2 * Real.sqrt (t * C * N / 2) * Real.sqrt D) :
    |y - x| ≤ Real.sqrt (t * C * D / (2 * N)) := by
  have hC0 : 0 ≤ C := by linarith
  have hA : 0 ≤ t * C * N / 2 := by
    have := mul_nonneg (mul_nonneg ht.le hC0) hN.le
    linarith

  have h1 : |2 * N * y - 2 * N * x| = 2 * N * |y - x| := by
    rw [show 2 * N * y - 2 * N * x = 2 * N * (y - x) by ring,
      abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * N)]
  have e : 2 * Real.sqrt (t * C * N / 2) * Real.sqrt D
      = 2 * (Real.sqrt (t * C * N / 2) * Real.sqrt D) := by ring
  rw [h1, e] at h

  have h2 : N * |y - x| ≤ Real.sqrt (t * C * N / 2) * Real.sqrt D := by linarith
  have hS0 : 0 ≤ Real.sqrt (t * C * N / 2) * Real.sqrt D :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hNu : 0 ≤ N * |y - x| := mul_nonneg hN.le (abs_nonneg _)
  have hm : (N * |y - x|) * (N * |y - x|)
      ≤ (Real.sqrt (t * C * N / 2) * Real.sqrt D) * (Real.sqrt (t * C * N / 2) * Real.sqrt D) :=
    mul_self_le_mul_self hNu h2
  have hSS : (Real.sqrt (t * C * N / 2) * Real.sqrt D) * (Real.sqrt (t * C * N / 2) * Real.sqrt D)
      = t * C * N / 2 * D := by
    rw [show (Real.sqrt (t * C * N / 2) * Real.sqrt D) * (Real.sqrt (t * C * N / 2) * Real.sqrt D)
        = (Real.sqrt (t * C * N / 2) * Real.sqrt (t * C * N / 2)) * (Real.sqrt D * Real.sqrt D) by ring,
      Real.mul_self_sqrt hA, Real.mul_self_sqrt hD]
  rw [hSS] at hm

  have hkey : |y - x| ^ 2 ≤ t * C * D / (2 * N) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * N)]
    have h3 : N * (|y - x| ^ 2 * (2 * N)) ≤ N * (t * C * D) := by
      nlinarith [hm]
    exact le_of_mul_le_mul_left h3 hN
  exact Real.abs_le_sqrt (by simpa only [sq_abs] using hkey)

public theorem SensEnergyScale : Parisi.SensEnergyScaleStatement := by
  intro N t C D x y hN ht hC hD h
  exact sensEnergyScale_aux N t C D x y hN ht hC hD h

end Parisi.Sensitivity.Proofs
