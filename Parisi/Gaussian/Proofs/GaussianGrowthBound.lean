module
public import Parisi.Gaussian.Statements.Analysis

namespace Parisi.Gaussian.Proofs

private lemma growth_majorant_eq (C x : ℝ) :
    Real.exp C * Real.exp ((C + 1) * |x|) =
      Real.exp (C * (1 + |x|)) * Real.exp |x| := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma one_le_exp_abs (x : ℝ) : 1 ≤ Real.exp |x| := by
  have h := Real.add_one_le_exp |x|
  linarith [abs_nonneg x]

private lemma abs_le_exp_abs (x : ℝ) : |x| ≤ Real.exp |x| := by
  have h := Real.add_one_le_exp |x|
  linarith [abs_nonneg x]

public theorem GaussianGrowthBound : Parisi.GaussianGrowthBoundStatement := by
  intro C x u v h
  dsimp only
  rw [growth_majorant_eq C x]
  have hE0 : 0 ≤ Real.exp (C * (1 + |x|)) := (Real.exp_pos _).le
  have hu : |u| ≤ Real.exp (C * (1 + |x|)) :=
    le_trans (le_add_of_nonneg_right (abs_nonneg v)) h
  have hv : |v| ≤ Real.exp (C * (1 + |x|)) :=
    le_trans (le_add_of_nonneg_left (abs_nonneg u)) h
  have hb : Real.exp (C * (1 + |x|)) ≤ Real.exp (C * (1 + |x|)) * Real.exp |x| :=
    le_mul_of_one_le_right hE0 (one_le_exp_abs x)
  refine ⟨le_trans hu hb, le_trans hv hb, ?_⟩
  rw [abs_mul, mul_comm |x| |u|]
  exact mul_le_mul hu (abs_le_exp_abs x) (abs_nonneg x) hE0

end Parisi.Gaussian.Proofs
