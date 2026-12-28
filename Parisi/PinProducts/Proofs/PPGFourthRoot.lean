module
public import Parisi.PinProducts.Statements.Gaussian

namespace Parisi.PinProducts.Proofs

private lemma log_pow_quarter_le (K X : ℝ) (m : ℕ) (hK : 1 ≤ K) (hX : 0 < X)
    (hL : 1 ≤ Real.log X) :
    Real.log ((K * X ^ 2) ^ m) * (1 / 4 : ℝ) ≤
      (Real.log K + 2) / 4 * (m : ℝ) * Real.log X := by
  have hK0 : 0 < K := by linarith
  have hlk : 0 ≤ Real.log K := Real.log_nonneg hK
  have hlogB : Real.log (K * X ^ 2) = Real.log K + 2 * Real.log X := by
    rw [Real.log_mul hK0.ne' (pow_ne_zero 2 hX.ne'), Real.log_pow]
    norm_num
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have key : 0 ≤ (m : ℝ) * Real.log K * (Real.log X - 1) :=
    mul_nonneg (mul_nonneg hm hlk) (by linarith)
  rw [Real.log_pow, hlogB]
  nlinarith [key]

public theorem PPGFourthRoot : Parisi.PPGFourthRootStatement := by
  intro K hK
  refine ⟨(Real.log K + 2) / 4, ?_, ?_⟩
  · have := Real.log_nonneg hK
    linarith
  · intro d hd m q hq0 hq
    have hd0 : 0 < d.val := d.property
    have hX : (0 : ℝ) < (d.val : ℝ) := by exact_mod_cast hd0
    have hB : 0 < K * (d.val : ℝ) ^ 2 := mul_pos (by linarith) (pow_pos hX 2)
    calc Real.rpow q (1 / 4 : ℝ)
        ≤ Real.rpow ((K * (d.val : ℝ) ^ 2) ^ m) (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hq0 hq (by norm_num)
      _ = Real.exp (Real.log ((K * (d.val : ℝ) ^ 2) ^ m) * (1 / 4 : ℝ)) :=
          Real.rpow_def_of_pos (pow_pos hB m) _
      _ ≤ Real.exp ((Real.log K + 2) / 4 * (m : ℝ) * Real.log (d.val : ℝ)) :=
          Real.exp_le_exp.2 (log_pow_quarter_le K (d.val : ℝ) m hK hX hd)

end Parisi.PinProducts.Proofs
