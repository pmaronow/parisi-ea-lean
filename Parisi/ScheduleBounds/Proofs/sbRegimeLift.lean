module
public import Parisi.ScheduleBounds.Statements.Support

namespace Parisi.ScheduleBounds.Proofs

private theorem sbRegime_coeff_nat (A : ℕ) (hA : 1 ≤ A) : A ≤ 8 * A ^ 2 := by
  have h1 : A ^ 1 ≤ A ^ 2 := pow_le_pow_right₀ hA (by norm_num)
  have h2 : A ^ 2 ≤ 8 * A ^ 2 := Nat.le_mul_of_pos_left _ (by norm_num)
  simp only [pow_one] at h1
  exact le_trans h1 h2

private theorem sbRegime_coeff_real (A : ℕ) (hA : 1 ≤ A) :
    (A : ℝ) ≤ ((8 * A ^ 2 : ℕ) : ℝ) := by
  exact_mod_cast sbRegime_coeff_nat A hA

private theorem sbRegime_log_nonneg (d : Parisi.Dim) : 0 ≤ Real.log (d.val : ℝ) := by
  have h : 1 ≤ d.val := d.pos
  have h' : (1 : ℝ) ≤ (d.val : ℝ) := by exact_mod_cast h
  exact Real.log_nonneg h'

public theorem sbRegimeLift : Parisi.sbRegimeLiftStatement := by
  intro d A m b n R hA hm hlog hb hn1 hnA hR
  have hnat : A ≤ 8 * A ^ 2 := sbRegime_coeff_nat A hA
  have hcoef : (A : ℝ) ≤ ((8 * A ^ 2 : ℕ) : ℝ) := sbRegime_coeff_real A hA
  have hlog0 : 0 ≤ Real.log (d.val : ℝ) := sbRegime_log_nonneg d
  have hone : 1 ≤ 8 * A ^ 2 := le_trans hA hnat
  have hlogp : (m : ℝ) ^ 20 ≤ ((8 * A ^ 2 : ℕ) : ℝ) * Real.log (d.val : ℝ) :=
    le_trans hlog (mul_le_mul_of_nonneg_right hcoef hlog0)
  have hnp : n ≤ 8 * A ^ 2 * m ^ 4 :=
    le_trans hnA (Nat.mul_le_mul hnat le_rfl)
  have hRp : Real.log (2 + (R : ℝ)) ≤ ((8 * A ^ 2 : ℕ) : ℝ) * (m : ℝ) ^ 3 :=
    le_trans hR (mul_le_mul_of_nonneg_right hcoef (by positivity))
  unfold Parisi.Spatial.extended Parisi.Spatial.regime
  exact ⟨⟨hone, hm, hn1, hlogp, hnp, hb⟩, hn1, hnp, hRp⟩

end Parisi.ScheduleBounds.Proofs
