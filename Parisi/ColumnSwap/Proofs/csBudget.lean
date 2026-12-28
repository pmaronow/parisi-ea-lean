module
public import Parisi.ColumnSwap.Statements.Reduction

namespace Parisi.ColumnSwap.Proofs

private lemma csBudget_exp_le (A m : ℕ) (x S : ℝ) (hx : 0 < x) (hS : 0 < S)
    (hA : (1:ℝ) ≤ A) (hm : (4:ℝ) ≤ m) (hdlog : (m:ℝ) ^ 20 ≤ A * Real.log x)
    (hlogS : Real.log S ≤ ((A:ℝ) + 11) * m) :
    S ≤ x ^ ((A:ℝ) * ((A:ℝ) + 11) / (m:ℝ)) := by
  have hm0 : (0:ℝ) < m := by linarith
  have hm2 : (m:ℝ) ^ 2 ≤ (m:ℝ) ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hkey : (m:ℝ) ^ 2 ≤ A * Real.log x := le_trans hm2 hdlog
  have hA11 : (0:ℝ) ≤ (A:ℝ) + 11 := by positivity
  have hgoal : ((A:ℝ) + 11) * m ≤ (A:ℝ) * ((A:ℝ) + 11) / (m:ℝ) * Real.log x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    nlinarith [mul_le_mul_of_nonneg_left hkey hA11]
  apply (Real.log_le_log_iff hS (Real.rpow_pos_of_pos hx _)).mp
  rw [Real.log_rpow hx]
  exact le_trans hlogS hgoal

public theorem csBudget : Parisi.csBudgetStatement := by
  intro hlog d A m b n v R D hD hext
  have hlogS : Real.log (2 * ((v:ℝ) * 2 ^ (4 * m + 2))) ≤ ((A:ℝ) + 11) * m :=
    hlog d A m b n v R hext
  obtain ⟨⟨hA, hm4, -, hdlog, -, -⟩, hv1, -, -⟩ := hext
  have hm : (4:ℝ) ≤ m := by exact_mod_cast hm4
  have hA1 : (1:ℝ) ≤ A := by exact_mod_cast hA
  have hv : (1:ℝ) ≤ v := by exact_mod_cast hv1
  have hx1 : (1:ℝ) ≤ ((d.val : ℕ) : ℝ) := by exact_mod_cast d.pos
  have hx : (0:ℝ) < ((d.val : ℕ) : ℝ) := by linarith
  have hm0 : (0:ℝ) < m := by linarith
  have hDm : (0:ℝ) ≤ D / (m:ℝ) := div_nonneg hD.le hm0.le
  have hW : (0:ℝ) < (v:ℝ) * 2 ^ (4 * m + 2) :=
    mul_pos (by linarith) (by positivity)
  have hQ : 2 * ((v:ℝ) * 2 ^ (4 * m + 2))
      ≤ ((d.val : ℕ) : ℝ) ^ ((A:ℝ) * ((A:ℝ) + 11) / (m:ℝ)) :=
    csBudget_exp_le A m _ _ hx (by linarith) hA1 hm hdlog hlogS
  have hP : (1:ℝ) ≤ ((d.val : ℕ) : ℝ) ^ (D / (m:ℝ)) := Real.one_le_rpow hx1 hDm
  have hsplit : ((d.val : ℕ) : ℝ) ^ ((D + (A:ℝ) * ((A:ℝ) + 11)) / (m:ℝ))
      = ((d.val : ℕ) : ℝ) ^ (D / (m:ℝ)) * ((d.val : ℕ) : ℝ) ^ ((A:ℝ) * ((A:ℝ) + 11) / (m:ℝ)) := by
    rw [← Real.rpow_add hx, add_div]
  show (1 + ((d.val : ℕ) : ℝ) ^ (D / (m:ℝ))) * ((v:ℝ) * 2 ^ (4 * m + 2))
      ≤ ((d.val : ℕ) : ℝ) ^ ((D + (A:ℝ) * ((A:ℝ) + 11)) / (m:ℝ))
  rw [hsplit]
  have hP0 : (0:ℝ) ≤ ((d.val : ℕ) : ℝ) ^ (D / (m:ℝ)) := le_trans zero_le_one hP
  nlinarith [mul_nonneg (sub_nonneg.mpr hP) hW.le, mul_le_mul_of_nonneg_left hQ hP0]

end Parisi.ColumnSwap.Proofs
