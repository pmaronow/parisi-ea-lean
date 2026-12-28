module
public import Parisi.Branch.Statements.Shift

namespace Parisi.Branch.Proofs

private theorem exp_sub_le_mul (t v : ℝ) :
    Real.exp t - Real.exp v ≤ Real.exp t * (t - v) := by
  have h1 := Real.add_one_le_exp (v - t)
  have h2 : Real.exp t * Real.exp (v - t) = Real.exp v := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le
  nlinarith [h2, h3]

private theorem exp_abs_sub_le (s r : ℝ) :
    |Real.exp s - Real.exp r| ≤ (Real.exp s + Real.exp r) * |s - r| := by
  have key : ∀ t v : ℝ, v ≤ t →
      |Real.exp t - Real.exp v| ≤ (Real.exp t + Real.exp v) * |t - v| := by
    intro t v h
    have h1 := exp_sub_le_mul t v
    have hge : Real.exp v ≤ Real.exp t := Real.exp_le_exp.mpr h
    rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [Real.exp_pos v, mul_nonneg (Real.exp_pos v).le (sub_nonneg.mpr h)]
  rcases le_total r s with h | h
  · exact key s r h
  · have h2 := key r s h
    rw [abs_sub_comm (Real.exp s) (Real.exp r), abs_sub_comm s r,
      add_comm (Real.exp s) (Real.exp r)]
    exact h2

private theorem cap_diff_le (x y R u : ℝ) (hx : 0 < x) (hy : 0 < y) (hR : 0 < R)
    (hu : 0 ≤ u) (hd : |x - y| ≤ (x + y) * u) :
    |R * x / (R + x) - R * y / (R + y)| ≤ R * u := by
  have hx' : R + x ≠ 0 := (by linarith : (0:ℝ) < R + x).ne'
  have hy' : R + y ≠ 0 := (by linarith : (0:ℝ) < R + y).ne'
  have hA : 0 < (R + x) * (R + y) := by
    have : (0:ℝ) < R + x := by linarith
    have : (0:ℝ) < R + y := by linarith
    positivity
  have hD : R * x / (R + x) - R * y / (R + y)
      = R ^ 2 * (x - y) / ((R + x) * (R + y)) := by
    rw [div_sub_div _ _ hx' hy']
    ring
  rw [hD, abs_div, abs_mul, abs_of_pos hA, abs_of_pos (pow_pos hR 2)]
  rw [div_le_iff₀ hA]
  have e1 : R ^ 2 * |x - y| ≤ R ^ 2 * ((x + y) * u) :=
    mul_le_mul_of_nonneg_left hd (sq_nonneg R)
  have e2 : R ^ 2 * ((x + y) * u) ≤ R * u * ((R + x) * (R + y)) := by
    nlinarith [mul_nonneg (mul_nonneg hR.le hu) (add_nonneg (sq_nonneg R) (mul_pos hx hy).le)]
  exact le_trans e1 e2

public theorem BranchCapLip : Parisi.BranchCapLipStatement := by
  unfold Parisi.BranchCapLipStatement
  intro p a R hR h k
  unfold Parisi.Branch.cap Parisi.Branch.rn
  have hs : (a * h - a ^ 2 / 2) / p.γ - (a * k - a ^ 2 / 2) / p.γ = a / p.γ * (h - k) := by
    ring
  have hd := exp_abs_sub_le ((a * h - a ^ 2 / 2) / p.γ) ((a * k - a ^ 2 / 2) / p.γ)
  rw [hs, abs_mul] at hd
  have key := cap_diff_le (Real.exp ((a * h - a ^ 2 / 2) / p.γ))
    (Real.exp ((a * k - a ^ 2 / 2) / p.γ)) R (|a / p.γ| * |h - k|)
    (Real.exp_pos _) (Real.exp_pos _) hR (by positivity) hd
  calc _ ≤ R * (|a / p.γ| * |h - k|) := key
    _ = R * |a / p.γ| * |h - k| := by ring

end Parisi.Branch.Proofs
