module
public import Parisi.LocalChain.Statements.Offset

namespace Parisi.LocalChain.Proofs

private lemma sqrt_two_div_eq (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (2 / x) = Real.sqrt 2 * x ^ ((-1 : ℝ) / 2) := by
  calc
    Real.sqrt (2 / x) = Real.sqrt 2 / Real.sqrt x :=
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) x
    _ = Real.sqrt 2 * (Real.sqrt x)⁻¹ := by rw [div_eq_mul_inv]
    _ = Real.sqrt 2 * x ^ ((-1 : ℝ) / 2) := by
      rw [show (-1 : ℝ) / 2 = -(1 / 2) by norm_num,
        Real.rpow_neg hx, ← Real.sqrt_eq_rpow]

private lemma weight_scalar_succ (d : Parisi.Dim) (k : ℕ)
    (hη : 0 ≤ Parisi.Spatial.eta d) (hηone : 2 * Parisi.Spatial.eta d ≤ 1) :
    (2 * Parisi.Spatial.eta d) ^ (k + 1) ≤ 2 * Parisi.Spatial.eta d ∧
      Real.sqrt (2 / (d.val : ℝ)) * (2 * Parisi.Spatial.eta d) ^ k
        ≤ Real.sqrt 2 * (d.val : ℝ) ^ ((-1 : ℝ) / 2) := by
  have hbase : 0 ≤ 2 * Parisi.Spatial.eta d := by positivity
  have hp : (2 * Parisi.Spatial.eta d) ^ k ≤ 1 :=
    pow_le_one₀ hbase hηone
  have hd : 0 ≤ (d.val : ℝ) := by positivity
  have hsqrt := sqrt_two_div_eq (d.val : ℝ) hd
  constructor
  · calc
      (2 * Parisi.Spatial.eta d) ^ (k + 1) =
          (2 * Parisi.Spatial.eta d) ^ k * (2 * Parisi.Spatial.eta d) := by
            rw [pow_succ]
      _ ≤ 1 * (2 * Parisi.Spatial.eta d) :=
        mul_le_mul_of_nonneg_right hp hbase
      _ = 2 * Parisi.Spatial.eta d := one_mul _
  · calc
      Real.sqrt (2 / (d.val : ℝ)) * (2 * Parisi.Spatial.eta d) ^ k =
          Real.sqrt 2 * (d.val : ℝ) ^ ((-1 : ℝ) / 2) *
            (2 * Parisi.Spatial.eta d) ^ k := by rw [hsqrt]
      _ ≤ Real.sqrt 2 * (d.val : ℝ) ^ ((-1 : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = Real.sqrt 2 * (d.val : ℝ) ^ ((-1 : ℝ) / 2) := by ring

public theorem LCWeightScalar : Parisi.LCWeightScalarStatement := by
  intro d j hηlower hηupper
  have hη : 0 ≤ Parisi.Spatial.eta d :=
    le_trans (by positivity) hηlower
  cases j with
  | zero =>
      constructor
      · norm_num [Parisi.Spatial.w]
      · simp [Parisi.Spatial.wRow]
  | succ k =>
      have hηone : 2 * Parisi.Spatial.eta d ≤ 1 := by linarith
      have hsucc := weight_scalar_succ d k hη hηone
      simpa [Parisi.Spatial.w, Parisi.Spatial.wRow] using hsucc

end Parisi.LocalChain.Proofs

public theorem Parisi.LCWeightScalar : Parisi.LCWeightScalarStatement :=
  Parisi.LocalChain.Proofs.LCWeightScalar
