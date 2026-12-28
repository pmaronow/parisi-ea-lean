module
public import Parisi.OddIteration.Statements.Cost

namespace Parisi.OddIteration.Proofs

private theorem oiLogX_real (C M Y : ℝ) (hC : 0 < C) (hM : 4 ≤ M) (hY : 2 ≤ Y) :
    Real.log ((C+1)*(Y+100*M^3)) ≤ (C+110)*(M+Real.log Y) := by
  have hM0 : 0 < M := by linarith
  have hM2 : 16 ≤ M^2 := by nlinarith
  have hM3 : 64 ≤ M^3 := by nlinarith
  have hM3one : 1 ≤ M^3 := by linarith
  have hYpos : 0 < Y := by linarith
  have hC1 : 0 < C+1 := by linarith
  have hK : 0 < Y+100*M^3 := by nlinarith
  have hKle : Y+100*M^3 ≤ 101*Y*M^3 := by
    nlinarith [mul_nonneg hYpos.le (by linarith : (0:ℝ) ≤ M^3 - 1),
      mul_nonneg (by linarith : (0:ℝ) ≤ M^3) (by linarith : (0:ℝ) ≤ Y - 1)]
  have h101Y : 0 < 101*Y := by linarith
  have hlogK : Real.log (Y+100*M^3) ≤ Real.log 101 + Real.log Y + 3*Real.log M := by
    have h1 : Real.log (Y+100*M^3) ≤ Real.log (101*Y*M^3) := Real.log_le_log hK hKle
    have h2 : Real.log (101*Y*M^3) = Real.log (101*Y) + Real.log (M^3) :=
      Real.log_mul h101Y.ne' (pow_pos hM0 3).ne'
    have h3 : Real.log (101*Y) = Real.log 101 + Real.log Y :=
      Real.log_mul (by norm_num) hYpos.ne'
    have h4 : Real.log (M^3) = 3 * Real.log M := by
      rw [Real.log_pow]; norm_num
    linarith
  have hlog101 : Real.log 101 ≤ 100 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 101)
    linarith
  have hlogC : Real.log (C+1) ≤ C := by
    have := Real.log_le_sub_one_of_pos hC1
    linarith
  have hlogM : Real.log M ≤ M := by
    have := Real.log_le_sub_one_of_pos hM0
    linarith
  have hlogY0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hsplit : Real.log ((C+1)*(Y+100*M^3)) = Real.log (C+1) + Real.log (Y+100*M^3) :=
    Real.log_mul hC1.ne' hK.ne'
  rw [hsplit]
  nlinarith [mul_nonneg hC.le (by linarith : (0:ℝ) ≤ M - 1), mul_nonneg hC.le hlogY0]

public theorem OiLogX : Parisi.oiLogXStatement := by
  unfold Parisi.oiLogXStatement
  intro C m n v b hC hm hn hv
  unfold Parisi.oiX
  have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hv' : (1:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
  have hb' : (0:ℝ) ≤ (b:ℝ) := Nat.cast_nonneg b
  have hY : (2:ℝ) ≤ (n:ℝ)+v+b := by linarith
  have hM : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  exact oiLogX_real C (m:ℝ) ((n:ℝ)+v+b) hC hM hY

end Parisi.OddIteration.Proofs
