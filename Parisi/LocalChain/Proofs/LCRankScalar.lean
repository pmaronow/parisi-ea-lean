module
public import Parisi.LocalChain.Statements.Offset

namespace Parisi.LocalChain.Proofs

private lemma lcRank_pow_five {x : ℝ} (hx : 2 ≤ x) : 32 ≤ x ^ 5 := by
  have h : (2:ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx 5
  calc (32:ℝ) = 2 ^ 5 := by norm_num
    _ ≤ x ^ 5 := h

private lemma lcRank_exponent {x : ℝ} (hx : 2 ≤ x) : 5 ≤ x ^ 6 / 2 - 2 * x := by
  have h5 : 32 ≤ x ^ 5 := lcRank_pow_five hx
  have hx0 : (0:ℝ) ≤ x := by linarith
  have h6 : x * 32 ≤ x * x ^ 5 := mul_le_mul_of_nonneg_left h5 hx0
  have h7 : x * x ^ 5 = x ^ 6 := by ring
  linarith

private lemma lcRank_exp_ge {y : ℝ} (hy : 5 ≤ y) : 32 ≤ Real.exp y := by
  have h1 : (2:ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1:ℝ)
    linarith
  have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h32 : (32:ℝ) ≤ Real.exp 5 := by
    rw [h5]
    calc (32:ℝ) = 2 ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
  exact le_trans h32 (Real.exp_le_exp.mpr hy)

private lemma lcRank_core {x : ℝ} (hx : 2 ≤ x) :
    2 * Real.exp (-(x ^ 6) / 2) ≤ Real.exp (-(2 * x)) / 16 := by
  have hy : 5 ≤ x ^ 6 / 2 - 2 * x := lcRank_exponent hx
  have hE : 32 ≤ Real.exp (x ^ 6 / 2 - 2 * x) := lcRank_exp_ge hy
  have hsplit : Real.exp (-(x ^ 6) / 2)
      = Real.exp (-(2 * x)) * Real.exp (-(x ^ 6 / 2 - 2 * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod : Real.exp (-(x ^ 6 / 2 - 2 * x)) * Real.exp (x ^ 6 / 2 - 2 * x) = 1 := by
    rw [← Real.exp_add]
    simp
  have hp : 0 ≤ Real.exp (-(x ^ 6 / 2 - 2 * x)) := (Real.exp_pos _).le
  have hinv : Real.exp (-(x ^ 6 / 2 - 2 * x)) ≤ 1 / 32 := by
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hE)]
  have hq : 0 ≤ Real.exp (-(2 * x)) := (Real.exp_pos _).le
  have hmul : Real.exp (-(2 * x)) * Real.exp (-(x ^ 6 / 2 - 2 * x))
      ≤ Real.exp (-(2 * x)) * (1 / 32) :=
    mul_le_mul_of_nonneg_left hinv hq
  rw [hsplit]
  linarith

private lemma lcRank_rhs {D : ℝ} (hD : 0 < D) :
    (1 / (4 * D)) ^ 2 = Real.exp (-(2 * Real.log D)) / 16 := by
  have h1 : Real.exp (-Real.log D) = D⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hD]
  have h2 : Real.exp (-(2 * Real.log D)) = D⁻¹ * D⁻¹ := by
    rw [← h1, ← Real.exp_add]
    congr 1
    ring
  rw [h2]
  ring

public theorem LCRankScalar : Parisi.LCRankScalarStatement := by
  intro D hD6 hlog
  have hDpos : 0 < D := by linarith
  rw [lcRank_rhs hDpos]
  exact lcRank_core hlog

end Parisi.LocalChain.Proofs

namespace Parisi

public theorem LCRankScalar : Parisi.LCRankScalarStatement :=
  Parisi.LocalChain.Proofs.LCRankScalar

end Parisi
